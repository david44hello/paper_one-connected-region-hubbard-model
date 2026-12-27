-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Large.BoxRead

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

def withinCube (p : Space d) (W R : ℝ) (z : Lattice d) :=
  ∀ a, |(z a : ℝ)/R - p a| ≤ W/5

open Classical in
def captured (p : Space d) (W R : ℝ) (K : Kernel (Lattice d)) :=
  ∑ z ∈ K.sites with withinCube p W R z, (K.Γ z z).trace.re

lemma chart_point (hL : ∀ i, Q.side i + 2 * B ≤ s.L) (z : ↥Q.sites) (i : Fin d.toNat) :
    (chart d s Q B).place (toTorus s.L z.val) i = z.val i - Q.lo i + B := by
  have hi := Finset.mem_Ico.mp ((Fintype.mem_piFinset.mp z.property) i)
  have hl := hL i
  change ((((z.val i:ZMod s.L) - Q.lo i + B).val:ℕ):ℤ) = _
  rw [← Int.cast_natCast (R := ZMod s.L) B,← Int.cast_sub,← Int.cast_add,ZMod.val_intCast,
    Int.emod_eq_of_lt (by omega) (by omega)]

lemma chart_near (hL : ∀ i, Q.side i + 2 * B ≤ s.L) (hW : 0 < W)
    {X : Finset (Sites d s)}
    (hc : ∀ x ∈ X, withinCube p W (s.R d) ((chart d s Q B).place x)) :
    NearBox Q (s.R d) W (readBox s Q X) := by
  intro x hx y hy
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,fun a => ?_⟩
  have h₁ := abs_le.mp (hc _ (Finset.mem_filter.mp hx).2 a)
  have h₂ := abs_le.mp (hc _ (Finset.mem_filter.mp hy).2 a)
  rw [chart_point hL] at h₁ h₂
  have hR := s.R_pos d
  push_cast at h₁ h₂ ⊢
  field_simp at h₁ h₂
  constructor <;> linarith [mul_pos hW hR]

lemma miss_count (hL : ∀ i, Q.side i + 2 * B ≤ s.L) (hW : 0 < W)
    (A : Finset (Sites d s)) (hp : ∀ x ∈ A, withinCube p W (s.R d) ((chart d s Q B).place x))
    {X : Finset (Sites d s)} (hX : X.card = j) :
    miss s Q W X + (∑ x ∈ X, if x ∈ A then (1:ℝ) else 0) ≤ j := by
  classical
  have he : (∑ x ∈ X, if x ∈ A then (1:ℝ) else 0) = ((X.filter (· ∈ A)).card:ℝ) := by
    rw [← Finset.sum_filter]
    simp
  rw [he,miss]
  split
  · rw [zero_add,← hX]
    exact_mod_cast Finset.card_filter_le _ _
  rename_i hbad
  have hl : (X.filter (· ∈ A)).card < j := by
    by_contra! hn
    have ht := Finset.eq_of_subset_of_card_le (Finset.filter_subset (fun x => x ∈ A) X)
      (hX.trans_le hn)
    exact hbad (chart_near hL hW fun x hx => hp _ (Finset.mem_filter.mp (ht.symm ▸ hx :
      x ∈ X.filter (· ∈ A))).2)
  rw [add_comm]
  exact_mod_cast hl

def missLabel (Q : Box d.toNat) (W : ℝ) (u : Label d j s) :=
  ∑ X, miss s Q W X * ‖u.f X‖^2

lemma miss_range (Q : Box d.toNat) (W : ℝ) (u : Label d j s) :
    missLabel Q W u ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun X _ => mul_nonneg (by unfold miss; split <;> norm_num) (sq_nonneg _)
  refine le_trans (Finset.sum_le_sum ?_) u.norm.unit.le
  exact fun X _ => mul_le_of_le_one_left (sq_nonneg _) (by unfold miss; split <;> norm_num)

lemma miss_plus (hL : ∀ i, Q.side i + 2 * B ≤ s.L) (hW : 0 < W)
    (u : Label d j s) (Ω : Finset (Sites d s)) (p : Space d) :
    missLabel Q W u + captured p W (s.R d) (move (chart d s Q B) (u.kernel Ω)) ≤ j := by
  classical
  let c := chart d s Q B
  let A := Ω.filter fun x => withinCube p W (s.R d) (c.place x)
  let g := fun x => if x ∈ A then (1:ℝ) else 0
  have he : captured p W (s.R d) (move c (u.kernel Ω)) = ∑ x, g x * (corr u.sg u.f x x).re := by
    rw [captured,show (move c (u.kernel Ω)).sites = Ω.image c.place from rfl,
      Finset.sum_filter,Finset.sum_image c.inverse.injective.injOn,← Finset.sum_subset
        (Finset.subset_univ Ω) (f := fun x => g x * (corr u.sg u.f x x).re)
          (fun x _ hx => by simp [g,A,hx])]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [move_Γ,Label.kernel,trace_site _ _ u.unit hx]
    simp [g,A,hx,ite_mul]
  rw [he,u.norm.density,missLabel,← Finset.sum_add_distrib]
  have hm : (∑ X, (j:ℝ)*‖u.f X‖^2) = (j:ℝ) := by rw [← Finset.mul_sum,u.norm.unit,mul_one]
  refine le_trans (Finset.sum_le_sum ?_) hm.le
  intro X _
  rw [← add_mul]
  by_cases hx : X.card = j
  · exact mul_le_mul_of_nonneg_right (miss_count (p := p) hL hW A
      (fun x hx => (Finset.mem_filter.mp hx).2) hx) (sq_nonneg _)
  simp [u.norm.holes X hx]

end Large

end HubbardRegion
