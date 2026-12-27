-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Closed.Stampacchia
public import HubbardRegion.Contact

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Closure

variable {d : Dim} {j : ℕ} {U : Set (Space d)}
  {F : Field d (Space d) j}

/-- Scalar gradient seen in one fixed real direction in the spin space. -/
def scalarGrad (F : Field d (Space d) j) (i : Fin j) (z : Spinor) (x : Space d) : Space d :=
  WithLp.toLp 2 (fun a => ⟪z, F.grad i a x⟫_ℝ)

lemma scalar_axis (h : InteriorH1 U F) (i : Fin j) (z : Spinor)
    (φ : Space d → ℝ) (hφ : OAI.Bernoulli.Test U φ) (a : Fin d.toNat) :
    (∫ x in U, ⟪z, F.value i x⟫_ℝ * fderiv ℝ φ x (axis (d := d) a)) =
    -(∫ x in U, ⟪scalarGrad F i z x, axis (d := d) a⟫_ℝ * φ x) := by
  have hv : Integrable (fun x => fderiv ℝ φ x (axis (d := d) a) • F.value i x)
      (volume.restrict U) :=
    memLp_one_iff_integrable.mp ((hφ.memLp_directional _).smul (h i).1)
  have hg : Integrable (fun x => φ x • F.grad i a x) (volume.restrict U) :=
    memLp_one_iff_integrable.mp (hφ.memLp.smul (((h i).2 a).1))
  have he := congrArg (fun w => ⟪z, w⟫_ℝ) (((h i).2 a).2 φ hφ)
  simp only [inner_neg_right, ← integral_inner hg, ← integral_inner hv,
    real_inner_smul_right] at he
  simpa [axis, EuclideanSpace.inner_single_right, scalarGrad, mul_comm] using
    (congrArg Neg.neg he).symm

lemma scalar_h1 (h : InteriorH1 U F) (i : Fin j) (z : Spinor) :
    OAI.Bernoulli.H1 U (fun x => ⟪z, F.value i x⟫_ℝ) (scalarGrad F i z) := by
  have hv : MemLp (fun x => ⟪z, F.value i x⟫_ℝ) 2 (volume.restrict U) :=
    (h i).1.const_inner z
  have hg : MemLp (scalarGrad F i z) 2 (volume.restrict U) :=
    memLp_piLp_iff.mpr fun a => ((h i).2 a).1.const_inner z
  refine ⟨hv, hg, fun φ hφ w => ?_⟩
  let e := EuclideanSpace.basisFun (Fin d.toNat) ℝ
  have line (a : Fin d.toNat) :
      (∫ x in U, ⟪z, F.value i x⟫_ℝ * fderiv ℝ φ x (e a)) =
      -(∫ x in U, ⟪scalarGrad F i z x, e a⟫_ℝ * φ x) := by
    simp only [e, EuclideanSpace.basisFun_apply]
    exact scalar_axis h i z φ hφ a
  rw [← e.sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, inner_sum,
    real_inner_smul_right, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [mul_left_comm ⟪z, _⟫_ℝ (e.repr w a), mul_assoc (e.repr w a)]
    rw [integral_const_mul, integral_const_mul, line a, mul_neg]
  · intro a _
    simpa only [mul_assoc] using
      (OAI.Bernoulli.integrable_inner_test hg hφ (e a)).const_mul (e.repr w a)
  · intro a _
    simpa only [mul_left_comm (e.repr w a)] using
      (OAI.Bernoulli.integrable_deriv_product hv hφ (e a)).const_mul (e.repr w a)

lemma interior_zero (hU : IsOpen U) (h : InteriorH1 U F) (i : Fin j) (a : Fin d.toNat) :
    ∀ᵐ x ∂volume.restrict U, F.value i x = 0 → F.grad i a x = 0 := by
  let e := stdOrthonormalBasis ℝ Spinor
  have he := ae_all_iff.mpr (fun b =>
    OAI.Bernoulli.SobolevCalculus.gradient_zero_on_zero_set hU (scalar_h1 h i (e b)))
  filter_upwards [he] with x hx hv
  apply e.repr.injective
  ext b
  rw [map_zero, PiLp.zero_apply, OrthonormalBasis.repr_apply_apply]
  have hz := hx b (by simp [hv])
  exact congrArg (fun y : Space d => y a) hz

end Closure

end HubbardRegion
