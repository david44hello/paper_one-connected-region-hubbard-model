-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardPlane.Body.LineTotal
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardPlane.Body.LineTotal
import all HubbardPlane.Body.LineTotal
public import HubbardRegion.Plane.Body.LineGood

/-! The coefficient-dependent estimates of HubbardPlane.Body.LineTotal with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardPlane.Ln

variable [Tuning]

open HubbardDoping.Spin HubbardDoping.Body Finset

open scoped ComplexConjugate

variable {L : ℕ} [NeZero L]

namespace Dat

variable {d : Dat L}

open Classical in
theorem sharp_pairs_sum (hl : 5 ≤ d.l) (hL : 2 * d.l ≤ L) (hb : 1 ≤ d.b) (hκ : 0 ≤ d.κ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hκδ : d.κ ≤ δ) (s : ℕ) (hs : d.l ≤ s) :
    sharp_torQ δ d.cb d.Fg d.a s ≤
      (1 + 1000 * δ) * (d.EgS + slopeA * d.EjW) +
        200000 / δ * (3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
          2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) +
        ∑ x, 4 * ‖d.g x‖ ^ 2 * (if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) := by
  have hl0 : (0 : ℝ) < d.l := by exact_mod_cast (by omega : 0 < d.l)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  have ha : (0 : ℝ) ≤ slopeA := slope_pos.le
  set Rg : T2 L → ℝ := fun x =>
    (1 + 1000 * δ) * ((∑ i ∈ range s, d.gS (stp d.a x i)) ^ 2 + slopeA * (∑ i ∈ range s, d.jW (stp d.a x i)) ^ 2) +
      200000 / δ * ((∑ i ∈ range s, d.gW (stp d.a x i)) ^ 2 + δ ^ 2 / d.l * ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 +
        (∑ i ∈ range s, d.nS (stp d.a x i)) ^ 2 + (∑ i ∈ range s, d.nK (stp d.a x i)) ^ 2 + d.hW x + d.hW (stp d.a x s)) with hRg
  have hRg0 : ∀ x, 0 ≤ Rg x := by
    intro x
    have h1 := d.hW_nonneg x
    have h2 := d.hW_nonneg (stp d.a x s)
    have h3 : 0 ≤ ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [hRg]
    positivity
  set fB : T2 L → ℝ := fun x => if d.Bad δ x s then 2 * ‖d.g x‖ ^ 2 else 0 with hfB
  have hfB0 : ∀ x, 0 ≤ fB x := by intro x; simp only [hfB]; split_ifs <;> positivity

  have one : ∀ x, sharp_formXY δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) ≤
      Rg x + fB x + fB (stp d.a x s) := by
    intro x
    by_cases hg : d.Good δ x s
    · have h1 := sharp_good_point_two hl hL hb hκ hδ hδ1 hκδ x s hg
      have h2 : (∑ i ∈ range s, d.tn (stp d.a x i)) ^ 2 ≤ δ ^ 2 / d.l * ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 := by
        have h3 := tn_window hl hL x (range s)
        have h4 : ∑ i ∈ range s, d.ta (stp d.a x i) ≤ δ ^ 2 := by
          refine le_trans ?_ hg.2.1
          calc _ = ∑ i ∈ range s, d.ta (stp d.a (bk d.a x (4 * d.l)) (4 * d.l + i)) := sum_congr rfl fun i _ => by rw [stp_bk_add]
            _ ≤ ∑ i ∈ range (4 * d.l), d.ta (stp d.a (bk d.a x (4 * d.l)) i) +
                ∑ i ∈ range s, d.ta (stp d.a (bk d.a x (4 * d.l)) (4 * d.l + i)) :=
                le_add_of_nonneg_left (sum_nonneg fun _ _ => d.ta_nonneg _)
            _ = ∑ i ∈ range (4 * d.l + s), d.ta (stp d.a (bk d.a x (4 * d.l)) i) := (sum_range_add _ _ _).symm
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => d.ta_nonneg _
        have h5 : 0 ≤ ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        rw [div_mul_eq_mul_div, le_div_iff₀ hl0, mul_comm]
        exact h3.trans (mul_le_mul_of_nonneg_right h4 h5)
      have h6 : sharp_formXY δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) ≤ Rg x := by
        refine h1.trans ?_
        simp only [hRg]
        gcongr
      linarith [hfB0 x, hfB0 (stp d.a x s)]
    · obtain ⟨b1, b2⟩ := bad_of_pair hg
      have h1 := (sharp_formXY_le δ (d.cb_unit x) (d.cb_unit (stp d.a x s)) (d.Fg (stp d.a x s) - d.Fg x)).trans (sq2_sub _ _)
      rw [sq2_Fg, sq2_Fg] at h1
      have e1 : fB x = 2 * ‖d.g x‖ ^ 2 := ite_eq_left b1
      have e2 : fB (stp d.a x s) = 2 * ‖d.g (stp d.a x s)‖ ^ 2 := ite_eq_left b2
      linarith [hRg0 x]
  have hsum := sum_le_sum fun x (_ : x ∈ (univ : Finset (T2 L))) => one x
  rw [sum_add_distrib, sum_add_distrib, sum_stp d.a fB s] at hsum

  have hRs : ∑ x, Rg x ≤ (s : ℝ) ^ 2 * ((1 + 1000 * δ) * (d.EgS + slopeA * d.EjW) +
        200000 / δ * (3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
          2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW))) := by
    have t1 := window_sq d.a d.gS s
    have t2 := window_sq d.a d.jW s
    have t3 := wall_window_sq (by omega) hL d.v d.a d.gW gW_wall s hs
    have t4 := sum_window d.a (fun x => d.nW x ^ 2) s
    have t5 := window_sq d.a d.nS s
    have t6 := wall_window_sq (by omega) hL d.v d.a d.nK nK_wall s hs
    have t7 := sum_stp d.a d.hW s
    have t8 : ∑ x, d.hW x = (d.l : ℝ) ^ 2 * d.EjW + d.EnW := by
      unfold hW EjW EnW; rw [sum_add_distrib, mul_sum]
    have e : ∑ x, Rg x = (1 + 1000 * δ) * (∑ x, (∑ i ∈ range s, d.gS (stp d.a x i)) ^ 2 +
          slopeA * ∑ x, (∑ i ∈ range s, d.jW (stp d.a x i)) ^ 2) +
        200000 / δ * (∑ x, (∑ i ∈ range s, d.gW (stp d.a x i)) ^ 2 + δ ^ 2 / d.l * ∑ x, ∑ i ∈ range s, d.nW (stp d.a x i) ^ 2 +
          ∑ x, (∑ i ∈ range s, d.nS (stp d.a x i)) ^ 2 + ∑ x, (∑ i ∈ range s, d.nK (stp d.a x i)) ^ 2 +
          ∑ x, d.hW x + ∑ x, d.hW (stp d.a x s)) := by
      simp only [hRg, sum_add_distrib, ← mul_sum]
    rw [e, t4, t7, t8]
    calc _ ≤ (1 + 1000 * δ) * ((s : ℝ) ^ 2 * d.EgS + slopeA * ((s : ℝ) ^ 2 * d.EjW)) +
          200000 / δ * (3 * (s : ℝ) ^ 2 / d.l * d.EgW + δ ^ 2 / d.l * (s * d.EnW) + (s : ℝ) ^ 2 * d.EnS +
            3 * (s : ℝ) ^ 2 / d.l * d.EnK + ((d.l : ℝ) ^ 2 * d.EjW + d.EnW) + ((d.l : ℝ) ^ 2 * d.EjW + d.EnW)) := by
          unfold EgS EjW EgW EnW EnS EnK
          gcongr
      _ = _ := by field_simp; ring
  have hfin : sharp_torQ δ d.cb d.Fg d.a s = 1 / (s : ℝ) ^ 2 *
      ∑ x, sharp_formXY δ (chiP (d.cb x)) (chiP (d.cb (stp d.a x s))) (d.Fg (stp d.a x s) - d.Fg x) := rfl
  have hB : ∑ x, 4 * ‖d.g x‖ ^ 2 * (if d.Bad δ x s then 1 / (s : ℝ) ^ 2 else 0) = 1 / (s : ℝ) ^ 2 * (∑ x, fB x + ∑ x, fB x) := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    simp only [hfB]
    split_ifs <;> ring
  rw [hfin, hB]
  calc _ ≤ 1 / (s : ℝ) ^ 2 * ((s : ℝ) ^ 2 * ((1 + 1000 * δ) * (d.EgS + slopeA * d.EjW) +
        200000 / δ * (3 / d.l * d.EgW + δ ^ 2 / (d.l * s) * d.EnW + d.EnS + 3 / d.l * d.EnK +
          2 / (s : ℝ) ^ 2 * ((d.l : ℝ) ^ 2 * d.EjW + d.EnW))) + (∑ x, fB x + ∑ x, fB x)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith
    _ = _ := by rw [mul_add, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul]

end Dat

end HubbardPlane.Ln
