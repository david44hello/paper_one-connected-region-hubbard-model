-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Pieces.MeanWhole

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mean
variable {d : Dim} {U : Set (Space d)} {v q : Space d → ℝ} {dv : Space d → Space d}
  {s r C M : ℝ} {z : Space d}

def approx (n : ℕ) (t : ℝ) := expNegInvGlue (n*t)
def approxDer (n : ℕ) (t : ℝ) := Radial.prof1 (n*t) * n
def primitive (n : ℕ) (t : ℝ) := ∫ x in (0:ℝ)..t, approx n x

variable (n : ℕ)

lemma approx_smooth : ContDiff ℝ ∞ (approx n) :=
  Radial.prof0_smooth.comp (contDiff_const.mul contDiff_id)

lemma approx_der (t : ℝ) : HasDerivAt (approx n) (approxDer n t) t := by
  simpa only [mul_one] using! (Radial.prof0_deriv (n*t)).comp t
    ((hasDerivAt_id' t).const_mul (n:ℝ))

lemma approxDer_cont : Continuous (approxDer n) :=
  (Radial.prof1_smooth.continuous.comp (continuous_const.mul continuous_id)).mul continuous_const

lemma approx_zero {t : ℝ} (h : t ≤ 0) : approx n t = 0 :=
  expNegInvGlue.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)

lemma approxDer_zero {t : ℝ} (h : t ≤ 0) : approxDer n t = 0 := by
  rw [approxDer,Radial.prof1_zero (mul_nonpos_of_nonneg_of_nonpos (by positivity) h),zero_mul]

lemma primitive_der (t : ℝ) : HasDerivAt (primitive n) (approx n t) t := by
  have hc := (approx_smooth n).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

lemma primitive_smooth : ContDiff ℝ ∞ (primitive n) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun t => (primitive_der n t).differentiableAt,?_⟩
  rw [show deriv (primitive n) = approx n from funext fun t => (primitive_der n t).deriv]
  exact approx_smooth n

lemma primitive_zero {t : ℝ} (h : t ≤ 0) : primitive n t = 0 := by
  rw [primitive,intervalIntegral.integral_symm,intervalIntegral.integral_of_le h]
  rw [integral_eq_zero_of_ae,neg_zero]
  exact (ae_restrict_mem measurableSet_Ioc).mono fun _ hx => approx_zero n hx.2

lemma primitive_nonneg (t : ℝ) : 0 ≤ primitive n t := by
  rcases le_total t 0 with ht|ht
  · exact (primitive_zero n ht).ge
  · exact intervalIntegral.integral_nonneg ht (fun _ _ => expNegInvGlue.nonneg _)

end Mean

end HubbardRegion
