-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Ensembles

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

open Discrete
variable {t : ℕ → Sample} {σ : ∀ n, Operators d (t n)} {a E : ℝ}

variable (P : ∀ n, Ensemble d j (t n) (σ n) l n)

abbrev Outcome (n : ℕ) := Fin (P n).data.count
def kernels (n : ℕ) (i : Outcome P n) := (P n).data.kernel i
def coeff (n : ℕ) := (P n).data.cut.coeff
def blocks (n : ℕ) := (P n).data.cut.blocks
def steps (n : ℕ) := (P n).data.cut.step
def weights (n : ℕ) (i : Outcome P n) := (P n).data.mass i
def losses (n : ℕ) (i : Outcome P n) := (P n).data.loss i
def laws (n : ℕ) (i : Outcome P n) := (P n).law i
def tests (n : ℕ) (i : Outcome P n) (g : C(Torus d l,ℝ)) :=
  observe (t n) g (kernels P n i).sites

theorem sequence_bounds (ht : Scaling d t (𝓝 l.val))
    (hb : Tendsto (fun n => scaledState d j (t n) (σ n)) atTop (𝓝 a)) :
    Scales d (fun n => (t n).L/l.val) (coeff P) (blocks P) (steps P) ∧
    Brackets (weights P) (torCost d t l (coeff P) (blocks P) (steps P) (kernels P))
      (missing j (kernels P)) (losses P) a := by
  have hr := fun n => (t n).R_pos d
  have hs := cut_scales hr (fun n => (P n).data.cut)
  have hd : Scales d (fun n => (t n).L/l.val) (fun n => (P n).data.cut.coeff)
      (fun n => (P n).data.cut.blocks) (fun n => (P n).data.cut.step) := by
    refine ⟨hs.valid,hs.coefficient,hs.least,?_⟩
    have hh := (ht.2.div_const l.val)
    rw [div_self l.property.ne'] at hh
    have hlim := hs.diameter.div hh one_ne_zero
    rw [zero_div] at hlim
    refine hlim.congr' (Eventually.of_forall fun n => ?_)
    dsimp only [Sample.ratio,Pi.div_apply]
    have := hr n
    have := l.property
    have := NeZero.pos (t n).L
    field_simp
  refine ⟨hd,?_⟩
  have hu := brackets hr hb (fun n => (P n).data)
  refine ⟨hu.weights,?_,hu.miss,hu.loss,?_,hu.small⟩
  · intro n i
    obtain ⟨_,_,_,h⟩ := resolve ((P n).data.admissible i)
    have ha := (P n).data.cut.valid.1
    refine add_nonneg (mul_nonneg (sq_nonneg _)
      (h.lower ((P n).data.admissible i) ⟨ha.1.le,ha.2.le.trans (alpha_le_one d)⟩ _ _ _)) ?_
    have := exchange_pos d
    have := l.property
    positivity
  obtain ⟨u,hlim,hup⟩ := hu.upper
  have hh := (factors ht).mul hlim
  rw [one_mul] at hh
  refine ⟨_,hh,fun n => ?_⟩
  have hge : 1 ≤ factor d l (t n) := le_max_left _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hup n) (zero_le_one.trans hge))
  rw [mul_add,← mean_scale]
  exact add_le_add ((P n).data.weights.mono fun i =>
    scaled_up d (t n) l ((P n).data.admissible i) (P n).data.cut)
    (le_mul_of_one_le_left ((P n).data.weights.le_mean (hu.loss n)) hge)



theorem loss_vanish (ht : Scaling d t (𝓝 l.val))
    (hb : Tendsto (fun n => scaledState d j (t n) (σ n)) atTop (𝓝 (cost (periodic d l) j))) :
    Tendsto (fun n => (P n).loss) atTop (𝓝 0) := by
  obtain ⟨hs,hu⟩ := sequence_bounds P ht hb
  have hf := torus_floor (j := j) (K := kernels P) ht hs (fun n => (P n).data.admissible)
  obtain ⟨F,hF,hc⟩ := Mixture.charge hu
  obtain ⟨i,_,hi⟩ := hF.minima
  have he := energy_close hF (hc.lower hu.cost hf) i hi
  have hl := (hc.equal hu.cost hu.loss hf (k := id) i strictMono_id he).2
  exact hl.congr fun n => (P n).fixed (i n)

end Joint

end HubbardRegion
