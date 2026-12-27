-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.States

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

variable {d : Dim} {s : Sample}

abbrev Occupation (d : Dim) (s : Sample) := Finset (Sites d s × Fin 2)

open Classical in
def eventOp (d : Dim) (s : Sample) (A : Occupation d s → Prop) : Operators d s where
  toFun ψ := WithLp.toLp 2 fun S => if NoDouble S ∧ A S then ψ S else 0
  map_add' ψ χ := by
    ext S
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> simp
  map_smul' z ψ := by
    ext S
    simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

open Classical in
lemma event_apply (A : Occupation d s → Prop) (ψ : Fock (Sites d s × Fin 2))
    (S : Occupation d s) :
    eventOp d s A ψ S = if NoDouble S ∧ A S then ψ S else 0 := rfl

lemma projected_event (A : Occupation d s → Prop) :
    projectionOp (Sites d s) * eventOp d s A * projectionOp (Sites d s) = eventOp d s A := by
  classical
  apply LinearMap.ext
  intro ψ
  ext S
  by_cases h : NoDouble S <;> simp [Module.End.mul_apply, projectionOp, event_apply, h]

lemma event_contraction (A : Occupation d s → Prop) (ψ : Fock (Sites d s × Fin 2)) :
    ‖eventOp d s A ψ‖ ≤ ‖ψ‖ := by
  classical
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  apply Finset.sum_le_sum
  intro S _
  rw [event_apply]
  split_ifs
  · exact le_rfl
  · simp

open Classical in
lemma event_expectation (A : Occupation d s → Prop) (ρ : Operators d s) :
    stateExpect (eventOp d s A) ρ =
      ∑ S, if NoDouble S ∧ A S then basisProb ρ S else 0 := by
  let b := (EuclideanSpace.basisFun (Occupation d s) ℂ).toBasis
  unfold stateExpect
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro S _
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, Module.End.mul_apply, event_apply, basisProb,
    EuclideanSpace.inner_single_left, map_one, one_mul]
  split_ifs <;> simp

theorem cluster_transfer {ρ σ : Operators d s} {δ : ℝ}
    (h : CloseProjected d s ρ σ δ) (w : ℝ) :
    |clusterProbability d s w ρ - clusterProbability d s w σ| ≤ δ := by
  classical
  let A : Occupation d s → Prop := fun S => Clustered d s w (emptySites S)
  have ho := h (eventOp d s A) (by rw [projected_event]; exact event_contraction A)
  rw [projected_event] at ho
  have he : |stateExpect (eventOp d s A) ρ - stateExpect (eventOp d s A) σ| ≤ δ :=
    (Complex.abs_re_le_norm _).trans ho
  rw [event_expectation, event_expectation] at he
  exact he

end HubbardRegion
