-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cluster
public import HubbardRegion.TorusLimit

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

variable {d : Dim} {j : ℕ}

/-- Expected retention and a lower energy estimate for the localized boxes
give a lower bound at the original particle count. -/
theorem weighted_lower (h : StrictBinding d) {δ M : ℝ} {s : Sample} {ρ : Operators d s}
    (hb : WeightedBoxes d j δ M s ρ) :
    cost (whole d) j ≤ scaledState d j s ρ + (1 + cost (whole d) 1) * δ := by
  obtain ⟨r, m, p, n, _, hp, hsum, hn, _, hlost, _, hcost⟩ := hb
  have hadd : ∀ a, p a * cost (whole d) j ≤
      p a * ((∑ i, cost (whole d) (n a i)) + shortfall j (n a) * cost (whole d) 1) :=
    fun a => mul_le_mul_of_nonneg_left (box_defect h _ _ (hn a)) (hp a)
  have hav := Finset.sum_le_sum (s := Finset.univ) fun a _ => hadd a
  simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hsum, one_mul] at hav
  linarith [mul_le_mul_of_nonneg_right hlost (cost_nonnegative (whole d) 1)]

theorem lower_large_of_boxes (hj : 1 ≤ j) (h : StrictBinding d) (hb : LocalizationEstimate d j) :
    ProjectedLower (whole d) j atTop := by
  intro t ht c hc
  let K := 1 + cost (whole d) 1
  have hK : 0 < K := by unfold K; linarith [cost_nonnegative (whole d) 1]
  let δ := (cost (whole d) j - c) / (2 * K)
  have hd : 0 < δ := div_pos (sub_pos.mpr hc) (by positivity)
  obtain ⟨M, B, _, _, hbox⟩ := hb δ hd
  filter_upwards [ht.1.eventually (eventually_ge_atTop (max B 100)),
    ht.2.eventually (eventually_ge_atTop (max B 1)),
    enough_sites ht one_pos (eventually_ge_atTop 1) j] with n hr hl hN
  have hpos := (t n).R_pos d
  obtain ⟨hB, hR⟩ := max_le_iff.mp hr
  obtain ⟨hL, hone⟩ := max_le_iff.mp hl
  have hL₀ : 100 ≤ (t n).L := by
    have hle := (le_div_iff₀ hpos).mp hone
    rw [one_mul] at hle
    exact_mod_cast hR.trans hle
  by_contra! hy
  obtain ⟨ρ, hρ, _, hρc⟩ := projected_test_state hj (t n) hL₀ hN
    ((cost (whole d) j + 3*c) / 4) (by linarith)
  have hlow := weighted_lower h (hbox (t n) hB ((le_div_iff₀ hpos).mp hL) ρ hρ)
  have he : K * δ = (cost (whole d) j - c) / 2 := by
    unfold δ
    field_simp
  unfold K at he
  linarith

end HubbardRegion
