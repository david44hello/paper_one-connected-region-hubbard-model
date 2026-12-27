-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardTexture.Flip.Dipole
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardRegion.Energy
public import HubbardTexture.Flip.Dipole
import all HubbardTexture.Flip.Dipole
import all HubbardTexture.Flip.Gamma

@[expose] public section
noncomputable section
namespace HubbardTexture
open Classical MeasureTheory

theorem gam_floor : 1/6 ≤ gam := by
  rw [gamma_eq_moment_tsum]
  refine le_trans ?_ (summable_gamma_moments.le_tsum 0
    (fun k _ => div_nonneg (even_moment_nonneg _) (by positivity)))
  rw [lam_moment_formula _ (by decide)]
  norm_num [returnMoment,Finset.sum_range_succ,Nat.choose]

def sharpK : ℝ := (1-gam)/(2*gam)
def limitA : ℝ := sharpK / (1+sharpK)
lemma sharpK_pos : 0 < sharpK := by
  have hg : 0 < gam := by linarith [gam_floor]
  exact div_pos (by linarith [gamma_lt]) (by positivity)
lemma sharpK_le : sharpK ≤ 5/2 := by
  have hg : 0 < gam := by linarith [gam_floor]
  rw [sharpK,div_le_iff₀ (by positivity)]
  linarith [gam_floor]
lemma sharpK_ge : 1 < sharpK := by
  have hg : 0 < gam := by linarith [gam_floor]
  rw [sharpK,lt_div_iff₀ (by positivity)]
  linarith [gamma_lt]
lemma limitA_eq : limitA = HubbardRegion.alpha .d3 := by
  rw [limitA,HubbardRegion.alpha,HubbardRegion.gamma_three,div_eq_div_iff
    (by have := sharpK_pos; positivity) (by linarith [gam_floor])]
  have hg : 0 < gam := by linarith [gam_floor]
  unfold sharpK
  field_simp
  ring

theorem sharp_dipole (u : Z3 → ℂ) (hu : u.support.Finite) :
    sharpK * ∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2 ≤
      ∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then ‖u (x + ez a) - u x‖ ^ 2 else 0 := by
  obtain ⟨v, hv, hvD, hvE⟩ := dipole_parity_decomposition u hu
  have hsum : dipoleSize u ≤ (2 * gam) * ∑ a, dipoleFullEnergy (v a) := by
    calc
      dipoleSize u = ∑ a, ‖v a (ez a) - v a (-ez a)‖ ^ 2 := by
        unfold dipoleSize
        apply Finset.sum_congr rfl
        intro a ha
        exact (hvD a).symm
      _ ≤ ∑ a, (2 * gam) * dipoleFullEnergy (v a) := by
        apply Finset.sum_le_sum
        intro a ha
        exact (dipole_fourier_estimates (v a) (hv a) green_integrable).2 a
      _ = (2 * gam) * ∑ a, dipoleFullEnergy (v a) := by
        rw [Finset.mul_sum]
  have hcoef : 0 ≤ 2 * gam := by
    positivity [dipole_gam_nonneg]
  have hbound : dipoleSize u ≤
      (2 * gam) * (dipoleFreeEnergy u + dipoleSize u / 2) :=
    hsum.trans (mul_le_mul_of_nonneg_left hvE hcoef)
  change sharpK * dipoleSize u ≤ dipoleFreeEnergy u
  have hg : 0 < gam := by linarith [gam_floor]
  rw [sharpK,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hbound]

lemma limitA_pos : 0 < limitA := by rw [limitA_eq]; exact HubbardRegion.alpha_pos _
lemma limitA_le : limitA ≤ 1 := by rw [limitA_eq]; exact HubbardRegion.alpha_le_one _
lemma limitA_floor : 1/2 < limitA := by
  rw [limitA,lt_div_iff₀ (by have := sharpK_pos; positivity)]
  linarith [sharpK_ge]

end HubbardTexture
