-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Large.Floor

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Large
open HubbardSurface HubbardSurface.Sec1 HubbardSurface.Sec5
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {W R M E ε : ℝ}

variable {Q : Box d.toNat} {σ : State Q}
open HubbardSurface.CellMeas

open Mixture Readout Orbital Relocate Discrete
variable {B : ℕ} {p : Space d}

variable {τ η g : ℝ}

lemma missing_le_one (h : Projected d j s ρ) : missing s Q W ρ ≤ 1 := by
  rw [missing,hole_sum (d := d) (s := s),← sum_basisProb_eq_one h.2.2.1]
  exact Finset.sum_le_sum fun S _ =>
    mul_le_of_le_one_left (basisProb_nonneg h.2.1 S) (by unfold miss; split <;> norm_num)

lemma modified_bound {t : ℕ → Sample} {σ : ∀ n, Operators d (t n)} {D : ℕ → Box d.toNat}
    (hM : 1 ≤ M) (hr : Tendsto (fun n => (t n).R d) atTop atTop)
    (hW : 0 < W) (hτ : 0 < τ) (hε : 0 < ε) (hc : Controls d j W τ (ε/2))
    (A : ∀ n, Marked d j M W (t n) (σ n) n (D n))
    (hu : ∀ n, scaledState d j (t n) (σ n) ≤
      cost (whole d) j + τ * (missing (t n) (D n) W (σ n) - ε)) : False := by
  let F := fun n => (A n).box.data
  let R := fun n => (t n).R d
  let K := fun n => (F n).kernel
  let Y := latCost d R (fun n => (F n).cut.coeff) (fun n => (F n).cut.blocks)
    (fun n => (F n).cut.step) K
  let Z := fun n i => Y n i + τ * (1 - (A n).bad i)
  have hp (n) := (t n).R_pos d
  have hf : CostFloor Z (Mixture.missing j K) (cost (whole d) j + τ * (1 - ε/2)) :=
    marked_floor (cut_scales hp (fun n => (F n).cut)) hp hr
      (fun n => (F n).admissible) (M := 4*M) (by linarith) (fun n => (A n).box.confine)
      (fun n => (A n).range) (fun n => (A n).bound) hW hτ (half_pos hε) hc
  have h : Brackets (fun n => (F n).mass) Z (Mixture.missing j K) (fun n => (F n).loss)
      (cost (whole d) j + τ * (1 - ε)) := by
    refine ⟨fun n => (F n).weights,?_,fun n i => sub_nonneg.mpr ((F n).trace i),
      fun n => (F n).nonneg,?_,?_⟩
    · intro n i
      refine add_nonneg ?_ (mul_nonneg hτ.le (sub_nonneg.mpr (((A n).range i).2)))
      obtain ⟨_,_,_,hh⟩ := resolve ((F n).admissible i)
      have ha := (F n).cut.valid.1
      refine add_nonneg (mul_nonneg (sq_nonneg _)
        (hh.lower ((F n).admissible i) ⟨ha.1.le,ha.2.le.trans (alpha_le_one d)⟩ _ _ _)) ?_
      have hR : 0 < R n := hp n
      have he := exchange_pos d
      positivity
    · have ht := tol_zero.const_add (cost (whole d) j + τ * (1 - ε))
      rw [add_zero] at ht
      refine ⟨_,ht,fun n => ?_⟩
      have he : mean (F n).mass (Y n) + mean (F n).mass (F n).loss ≤
          scaledState d j (t n) (σ n) + tol n := (F n).expense
      have hmean : mean (F n).mass (A n).bad = missing (t n) (D n) W (σ n) := (A n).avg
      simp only [Z,mean_add,mean_scale,mean_sub,(F n).weights.const,hmean]
      linarith only [he,hu n]
    exact squeeze_zero (fun n => (F n).weights.le_mean fun i => sub_nonneg.mpr ((F n).trace i))
      (fun n => (F n).short) tol_zero
  linarith only [h.lower hf,mul_pos hτ hε]

theorem uniform_charge (hj : 1 ≤ j) (hM : 1 ≤ M) (hW : 0 < W) (hτ : 0 < τ)
    (hε : 0 < ε) (hc : Controls d j W τ (ε/2)) :
    ∃ A : ℝ, ∀ (s : Sample) (ρ : Operators d s) (Q : Box d.toNat),
      A ≤ s.R d → Boxes.TorusAt d M s → boxSides d Q M (s.R d) → InBox d s ρ Q →
      Projected d j s ρ → cost (whole d) j + τ * (missing s Q W ρ - ε) ≤
        scaledState d j s ρ := by
  by_contra! hbad
  have hn (n : ℕ) : ∃ (s : Sample) (ρ : Operators d s) (Q : Box d.toNat),
      (n:ℝ) ≤ s.R d ∧ Nonempty (Marked d j M W s ρ n Q) ∧
      scaledState d j s ρ ≤ cost (whole d) j + τ * (missing s Q W ρ - ε) := by
    have he := cost_nonnegative (whole d) j
    obtain ⟨A,hA⟩ := marked_exists (d := d) (E := cost (whole d) j + τ + 1) hj hM
      (by positivity) hW n
    obtain ⟨s,ρ,Q,hR,hL,hQ,hb,hp,hl⟩ := hbad (max A (n:ℝ))
    obtain ⟨ha,hN⟩ := max_le_iff.mp hR
    refine ⟨s,ρ,Q,hN,hA s ρ Q ha hL hQ hb hp ?_,hl.le⟩
    have hm := missing_le_one (Q := Q) (W := W) hp
    linarith only [hl,mul_le_mul_of_nonneg_left hm hτ.le,mul_pos hτ hε]
  choose t σ D hr hm hu using hn
  exact modified_bound hM (tendsto_atTop_mono hr tendsto_natCast_atTop_atTop)
    hW hτ hε hc (fun n => Classical.choice (hm n)) hu

end Large

end HubbardRegion
