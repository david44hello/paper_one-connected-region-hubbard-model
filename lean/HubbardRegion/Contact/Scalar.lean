-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Center

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Growth Variation
variable {R r : ℝ} {U : Set (Space d)} {u : X → ℝ}
  {du : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

def derivative (D : Geometry d X) (du : Fin d.toNat → X → ℝ) (x : Space d) : Space d :=
  WithLp.toLp 2 (fun a => du a (D.cover x))

lemma scalar_axis (hu : RealSobolev D u du)
    (hφ : OAI.Bernoulli.Test U φ) (a : Fin d.toNat) :
    (∫ x in U, u (D.cover x) * fderiv ℝ φ x (axis (d := d) a)) =
      -(∫ x in U, ⟪derivative D du x,axis (d := d) a⟫_ℝ * φ x) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [fderiv_of_notMem_tsupport ℝ (fun h => hx (hφ.2.2 h))]; simp),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        rw [image_eq_zero_of_notMem_tsupport (f := φ) (fun h => hx (hφ.2.2 h)), mul_zero])]
  simpa [axis,EuclideanSpace.inner_single_right,derivative,mul_comm] using
    (congrArg Neg.neg ((hu.2 a).2 φ hφ.1 hφ.2.1)).symm

lemma lifted_h1 (hc : Chart D U) (hu : RealSobolev D u du) :
    OAI.Bernoulli.H1 U (u ∘ D.cover) (derivative D du) := by
  have hv := hu.1.comp_measurePreserving hc.2
  have hg : MemLp (derivative D du) 2 (volume.restrict U) :=
    memLp_piLp_iff.mpr fun a => (hu.2 a).1.comp_measurePreserving hc.2
  refine ⟨hv,hg,fun φ hφ w => ?_⟩
  let e := EuclideanSpace.basisFun (Fin d.toNat) ℝ
  have line (a : Fin d.toNat) :
      (∫ x in U, (u ∘ D.cover) x * fderiv ℝ φ x (e a)) =
      -(∫ x in U, ⟪derivative D du x,e a⟫_ℝ * φ x) := by
    simp only [e, EuclideanSpace.basisFun_apply]
    exact scalar_axis hu hφ a
  rw [← e.sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum, inner_sum,
    real_inner_smul_right, Finset.sum_mul]
  rw [integral_finsetSum, integral_finsetSum, ← Finset.sum_neg_distrib]
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp_rw [mul_left_comm ((u ∘ D.cover) _) (e.repr w a),mul_assoc (e.repr w a)]
    rw [integral_const_mul,integral_const_mul,line a,mul_neg]
  · intro a _
    simpa only [mul_assoc] using
      (OAI.Bernoulli.integrable_inner_test hg hφ (e a)).const_mul (e.repr w a)
  · intro a _
    simpa only [mul_left_comm (e.repr w a)] using
      (OAI.Bernoulli.integrable_deriv_product hv hφ (e a)).const_mul (e.repr w a)

lemma local_interior (hc : Chart D U) (hu : RealSobolev D u du)
    (hs : Metric.ball 0 r ⊆ U) :
    scalarInterior (Metric.ball 0 r) (u ∘ D.cover) (derivative D du) := by
  have h := (lifted_h1 hc hu).mono hs
  refine ⟨h.1,h.2.1,fun φ hφ z => ?_⟩
  simpa only [mul_comm,neg_neg] using (congrArg Neg.neg (h.2.2 φ hφ z)).symm

lemma derivative_inner (D : Geometry d X) (du : Fin d.toNat → X → ℝ)
    (φ : Space d → ℝ) (x : Space d) :
    ⟪derivative D du x,gradient φ x⟫_ℝ =
      ∑ k, fderiv ℝ φ x (axis (d := d) k) * du k (D.cover x) := by
  let e := EuclideanSpace.basisFun (Fin d.toNat) ℝ
  have he := e.sum_inner_mul_inner (gradient φ x) (derivative D du x)
  rw [real_inner_comm,← he]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_gradient_left]
  simp [e,axis,EuclideanSpace.inner_single_left,derivative]

end Contact

end HubbardRegion
