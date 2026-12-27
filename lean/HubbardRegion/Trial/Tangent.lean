-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Lines

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder
variable {d : Dim} {s : Sample} {j : ℕ} {t : ℕ → Sample} {k : ℕ → ℝ}

variable {H : Space d → Spinor →L[ℝ] Spinor} {x : Space d} {f : Space d → Spinor}
  {b : Spinor}

lemma constant_derivative (hh : DifferentiableAt ℝ H x) (b : Spinor) :
    HasFDerivAt (fun y => H y b) ((fderiv ℝ H x).flip b) x := by
  simpa using hh.hasFDerivAt.clm_apply (hasFDerivAt_const b x (𝕜 := ℝ))

lemma derivative_smul (hh : DifferentiableAt ℝ H x)
    (hc : ∀ y (z : ℂ) v, H y (z • v) = (z : ℂ) • H y v)
    (a : Fin d.toNat) (z : ℂ) (v : Spinor) :
    fderiv ℝ H x (axis a) (z • v) = z • fderiv ℝ H x (axis a) v := by
  have he := (constant_derivative hh v).const_smul z
  have heq : (z • fun y => H y v) = fun y => H y (z • v) := funext fun y => (hc y z v).symm
  rw [heq] at he
  exact DFunLike.congr_fun ((constant_derivative hh _).unique he) (axis a)

lemma derivative_normal (hh : DifferentiableAt ℝ H x) (hf : DifferentiableAt ℝ f x)
    (he : ∀ᶠ y in 𝓝 x, H y (f y) = f y) (a : Fin d.toNat) :
    fderiv ℝ H x (axis a) (f x) =
      fderiv ℝ f x (axis a) - H x (fderiv ℝ f x (axis a)) := by
  have hd := (hh.hasFDerivAt.clm_apply hf.hasFDerivAt).congr_of_eventuallyEq
    (show f =ᶠ[𝓝 x] fun y => H y (f y) from he.mono fun _ ey => ey.symm)
  apply eq_sub_iff_add_eq.mpr
  rw [add_comm]
  exact DFunLike.congr_fun hd.fderiv.symm (axis a)

lemma derivative_tangent (hh : DifferentiableAt ℝ H x)
    (hi : ∀ᶠ y in 𝓝 x, ∀ u, H y (H y u) = H y u)
    (hu : ‖b‖ = 1) (he : ∀ v, H x v = ⟪b,v⟫_ℂ • b) (a : Fin d.toNat) :
    ⟪b,fderiv ℝ H x (axis a) b⟫_ℂ = 0 := by
  have hb : H x b = b := by simp [he,inner_self_eq_norm_sq_to_K,hu]
  have hd := constant_derivative hh b
  have hv := derivative_normal hh hd.differentiableAt (hi.mono fun _ ht => ht b) a
  rw [hb,hd.fderiv,ContinuousLinearMap.flip_apply] at hv
  have hn := sub_eq_self.mp hv.symm
  rw [he] at hn
  exact (smul_eq_zero.mp hn).resolve_right (norm_ne_zero_iff.mp (by rw [hu]; norm_num))

end Trial

end HubbardRegion
