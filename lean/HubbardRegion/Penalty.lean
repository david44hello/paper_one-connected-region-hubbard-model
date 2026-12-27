-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Partitions

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ}

def shortfall {r : ℕ} (j : ℕ) (n : Fin r → ℕ) := (j : ℝ) - ∑ i, (n i : ℝ)

def dispersed {r : ℕ} (j : ℕ) (n : Fin r → ℕ) :=
  shortfall j n + ∑ i with (n i : ℝ) < j, (n i : ℝ)

/-- Every outcome of the box measurement either fits into one full box,
pays the strict split gap, or loses at least one of the retained particles. -/
theorem penalty (h : StrictBinding d) (j : ℕ) (hj : 1 ≤ j) :
    ∃ g : ℝ, 0 < g ∧ ∀ (r : ℕ) (n : Fin r → ℕ), ∑ i, n i ≤ j →
      g / j * dispersed j n + cost (whole d) j ≤
        (∑ i, cost (whole d) (n i)) + (cost (whole d) 1 + g) * shortfall j n := by
  obtain ⟨g, hg, hgap⟩ := split_penalty h j
  refine ⟨g, hg, ?_⟩
  intro r n hn
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hp : 0 < g / j := div_pos hg hj'
  have h₁ : dispersed j n ≤ j := by
    have h₂ : (∑ i with (n i : ℝ) < j, (n i : ℝ)) ≤ ∑ i, (n i : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => Nat.cast_nonneg _)
    unfold dispersed shortfall
    linarith
  have hbudget := mul_le_mul_of_nonneg_left h₁ hp.le
  rw [div_mul_cancel₀ _ hj'.ne'] at hbudget
  have hb : cost (whole d) j ≤ (∑ i, cost (whole d) (n i)) + shortfall j n * cost (whole d) 1 :=
    box_defect h n j hn
  rcases hn.eq_or_lt with he|hl
  · have hz : shortfall j n = 0 := by
      unfold shortfall
      rw [← Nat.cast_sum, he, sub_self]
    by_cases hs : ∃ i, 0 < n i ∧ n i < j
    · have hg' := hgap _ n he hs
      rw [hz, mul_zero, add_zero]
      linarith
    · have hzero : dispersed j n = 0 := by
        unfold dispersed
        rw [hz, zero_add]
        apply Finset.sum_eq_zero
        intro i hi
        have hlt : n i < j := by exact_mod_cast (Finset.mem_filter.mp hi).2
        have hi₀ : n i = 0 := Nat.eq_zero_of_not_pos fun h => hs ⟨i, h, hlt⟩
        rw [hi₀, Nat.cast_zero]
      rw [hz] at hb
      rw [hzero, hz]
      linarith
  · have hm : 1 ≤ shortfall j n := by
      unfold shortfall
      rw [le_sub_iff_add_le, ← Nat.cast_sum]
      exact_mod_cast (show 1 + ∑ i, n i ≤ j by omega)
    linarith [mul_le_mul_of_nonneg_left hm hg.le]

end HubbardRegion
