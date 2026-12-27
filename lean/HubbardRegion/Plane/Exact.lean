-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardPlane.Flip.Dipole
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardRegion.Energy
public import HubbardPlane.Flip.Dipole
import all HubbardPlane.Flip.Dipole
import all HubbardPlane.Flip.Gamma

@[expose] public section
noncomputable section
namespace HubbardPlane
open Classical MeasureTheory

def sharpK : ℝ := 1 / (Real.pi-2)
def limitA : ℝ := sharpK / (1+sharpK)
lemma sharpK_pos : 0 < sharpK := one_div_pos.mpr (by linarith [Real.pi_gt_three])
lemma sharpK_le : sharpK ≤ 1 := by
  rw [sharpK,div_le_iff₀ (by linarith [Real.pi_gt_three])]
  linarith [Real.pi_gt_three]
lemma limitA_eq : limitA = HubbardRegion.alpha .d2 := by
  rw [HubbardRegion.alpha_two,limitA,sharpK]
  have h : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  have h' : 0 < Real.pi - 1 := by linarith
  field_simp
  ring

theorem sharp_dipole (u : Z2 → ℂ) (hu : u.support.Finite) :
    sharpK * ∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2 ≤
      ∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then ‖u (x + ez a) - u x‖ ^ 2 else 0 := by
  have hpi : (1.2732 : ℝ) ≤ 4 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d4]
  have hpi' : 4 / Real.pi ≤ 2 := by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  have hcoef : 0 ≤ 2 - 4 / Real.pi := by linarith
  have hg : 2 - 4 / Real.pi ≤ (0.7268 : ℝ) := by linarith
  have hsum : dipSz u ≤ (2 - 4 / Real.pi) * ∑ a, fullEn (parP u a) := by
    unfold dipSz
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    have h := dipole_full (parP u a) (parP_support u hu a) a
    obtain ⟨hp, hm⟩ := parP_values u a
    have hv : parP u a (ez a) - parP u a (-ez a) = u (ez a) - u (-ez a) := by
      rw [hp, hm]
      ring
    rw [hv] at h
    exact h
  have hbound : dipSz u ≤ (2 - 4 / Real.pi) * (freeEn u + dipSz u / 2) :=
    hsum.trans (mul_le_mul_of_nonneg_left (dp_par_en u hu) hcoef)
  change sharpK * dipSz u ≤ freeEn u
  have hh : 0 < Real.pi - 2 := by linarith [Real.pi_gt_three]
  rw [sharpK,div_mul_eq_mul_div,div_le_iff₀ hh]
  have hpos := Real.pi_pos
  field_simp at hbound
  linarith only [hbound]

lemma limitA_pos : 0 < limitA := by rw [limitA_eq]; exact HubbardRegion.alpha_pos _
lemma limitA_le : limitA ≤ 1 := by rw [limitA_eq]; exact HubbardRegion.alpha_le_one _
lemma limitA_floor : 0.466 < limitA := by
  rw [limitA_eq,HubbardRegion.alpha_two,lt_div_iff₀ (by linarith [Real.pi_gt_three])]
  linarith [Real.pi_lt_d4]

end HubbardPlane
