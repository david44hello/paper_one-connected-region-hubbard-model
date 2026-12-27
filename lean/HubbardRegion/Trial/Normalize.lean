-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open scoped ComplexConjugate
variable {b u v : Spinor} {r : ℝ}

def normalize (z : Spinor) : Spinor := ‖z‖⁻¹ • z

lemma normed {z : Spinor} (hz : 1 ≤ ‖z‖) : ‖normalize z‖ = 1 := by
  have hp : 0 < ‖z‖ := by linarith
  simp [normalize,norm_smul,hp.ne']

lemma vertical (hb : ‖b‖ = 1) (hu : ⟪b,u⟫_ℂ = 0) :
    ‖b+u‖^2 = 1 + ‖u‖^2 := by
  rw [norm_add_sq (𝕜 := ℂ),hb,hu]
  simp

lemma tilt_lb (hb : ‖b‖ = 1) (hu : ⟪b,u⟫_ℂ = 0) :
    1 ≤ ‖b+u‖ := by nlinarith [vertical hb hu,norm_nonneg (b+u),sq_nonneg ‖u‖]

lemma normalized_error (hb : ‖b‖ = 1) (hu : ⟪b,u⟫_ℂ = 0) :
    ‖normalize (b+u) - (b+u)‖ ≤ ‖u‖^2 := by
  have hl := tilt_lb hb hu
  have hn : 0 < ‖b+u‖ := by linarith
  rw [normalize,show ‖b+u‖⁻¹ • (b+u) - (b+u) = (‖b+u‖⁻¹-1) • (b+u) by rw [sub_smul,one_smul], norm_smul, Real.norm_eq_abs]
  rw [abs_of_nonpos (sub_nonpos.mpr (inv_le_one_of_one_le₀ hl)),neg_mul,sub_mul,
    inv_mul_cancel₀ hn.ne']
  nlinarith only [hl,vertical hb hu]

lemma norm_times {u : Spinor} (hu : 1 ≤ ‖u‖) : ‖u‖ • normalize u = u := by
  rw [normalize,smul_smul,mul_inv_cancel₀ (by linarith : ‖u‖ ≠ 0),one_smul]

lemma norm_contract (hu : 1 ≤ ‖u‖) (hv : 1 ≤ ‖v‖) :
    ‖normalize u - normalize v‖ ≤ ‖u-v‖ := by
  have hz : ‖u-v‖^2 = (‖u‖-‖v‖)^2 + ‖u‖*‖v‖*‖normalize u - normalize v‖^2 := by
    conv_lhs => rw [← norm_times hu,← norm_times hv]
    simp only [norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
      norm_smul,normed hu,normed hv,Real.norm_eq_abs,abs_norm]
    ring
  have hp : 1 ≤ ‖u‖*‖v‖ := one_le_mul_of_one_le_of_one_le hu hv
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  linarith only [hz,sq_nonneg (‖u‖-‖v‖),
    le_mul_of_one_le_left (sq_nonneg ‖normalize u - normalize v‖) hp]

lemma norm_distance (hb : ‖b‖ = 1) (hu : ⟪b,u⟫_ℂ = 0) (hv : ⟪b,v⟫_ℂ = 0) :
    ‖normalize (b+u) - normalize (b+v)‖ ≤ ‖u-v‖ := by
  simpa only [add_sub_add_left_eq_sub] using norm_contract (tilt_lb hb hu) (tilt_lb hb hv)

lemma near_inner (hb : ‖b‖ = 1) (hu : ⟪b,u⟫_ℂ = 0) (hv : ⟪b,v⟫_ℂ = 0)
    (hr : r ≤ 1) (hu' : ‖u‖ ≤ r) (hv' : ‖v‖ ≤ r) :
    ‖1 - ⟪normalize (b+u),normalize (b+v)⟫_ℂ‖ ≤ 4*r^2 := by
  have h1 : ⟪b+u,b+v⟫_ℂ = 1 + ⟪u,v⟫_ℂ := by
    have h := inner_eq_zero_symm.mp hu
    simp [inner_add_left,inner_add_right,h,hv,inner_self_eq_norm_sq_to_K,hb]
  have h2 : ‖1 - ⟪b+u,b+v⟫_ℂ‖ ≤ r^2 := by
    rw [h1,sub_add_cancel_left,norm_neg,sq]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hu' hv' (norm_nonneg _)
      ((norm_nonneg _).trans hu'))
  have h3 := (norm_inner_le_norm (𝕜 := ℂ) (b+u) ((b+v) - normalize (b+v))).trans
    (mul_le_mul (show ‖b+u‖ ≤ 2 by linarith [norm_add_le b u])
      (show ‖(b+v)-normalize (b+v)‖ ≤ r^2 by
        rw [norm_sub_rev]
        exact (normalized_error hb hv).trans (pow_le_pow_left₀ (norm_nonneg _) hv' _))
      (norm_nonneg _) (by norm_num))
  have h4 := norm_inner_le_norm (𝕜 := ℂ) ((b+u)-normalize (b+u)) (normalize (b+v))
  rw [normed (tilt_lb hb hv),mul_one,norm_sub_rev (b+u)] at h4
  have h5 := h4.trans ((normalized_error hb hu).trans (pow_le_pow_left₀ (norm_nonneg _) hu' 2))
  rw [inner_sub_right] at h3
  rw [inner_sub_left] at h5
  refine (norm_sub_le_norm_sub_add_norm_sub _ ⟪b+u,b+v⟫_ℂ _).trans ?_
  have h6 := norm_sub_le_norm_sub_add_norm_sub ⟪b+u,b+v⟫_ℂ ⟪b+u,normalize (b+v)⟫_ℂ
    ⟪normalize (b+u),normalize (b+v)⟫_ℂ
  linarith only [h2,h3,h5,h6]

end Trial

end HubbardRegion
