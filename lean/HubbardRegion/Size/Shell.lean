-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Radius

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Growth
variable {d : Dim} {j N : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [T2Space X] {D : Geometry d X} {G : Field d X j}
  {A : Set X} {R r s t : ℝ} {p : Space d}

lemma shell_sum {m : ℝ} (hs : 4 ≤ s)
    (f : ℝ → ℝ) (hn : ∀ z, 0 ≤ f z) (hu : ∀ z ≤ s, f z ≤ m) :
    ∃ t, s/2 ≤ t ∧ t+1 ≤ s ∧ (s/4)*(f (t+1) - f t) ≤ m := by
  let K := ⌊s/2⌋₊
  have hl : s/4 ≤ (K:ℝ) := by unfold K; linarith [Nat.lt_floor_add_one (s/2)]
  have hk : (K:ℝ) ≤ s/2 := Nat.floor_le (by linarith)
  have hp : 0 < K := Nat.cast_pos.mp (show (0:ℝ) < K by linarith)
  let v := fun i : ℕ => f (s/2 + i)
  have he : (∑ i ∈ Finset.range K, (v (i+1) - v i)) ≤ m := by
    rw [Finset.sum_range_sub]
    exact (sub_le_self _ (hn _)).trans (hu _ (by linarith))
  by_contra! hbad
  have hh : (∑ i ∈ Finset.range K, m) <
      ∑ i ∈ Finset.range K, (s/4)*(v (i+1)-v i) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hp.ne') ?_
    intro i hi
    have hh : (i:ℝ)+1 ≤ (K:ℝ) := by exact_mod_cast Finset.mem_range.mp hi
    simpa only [v,Nat.cast_add,Nat.cast_one,add_assoc] using
      hbad (s/2 + i) (by simp) (by linarith)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← Finset.mul_sum] at hh
  have hm := (hn s).trans (hu s le_rfl)
  exact hh.not_ge ((mul_le_mul_of_nonneg_left he (by linarith)).trans
    (mul_le_mul_of_nonneg_right hl hm))

end Size

end HubbardRegion
