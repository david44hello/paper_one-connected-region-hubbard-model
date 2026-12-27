-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Block
public import HubbardRegion.Observables

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

lemma sum_expect {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (A : α → Module.End ℂ (Fock ι)) (σ : Module.End ℂ (Fock ι)) :
    stateExpect (∑ i, A i) σ = ∑ i, stateExpect (A i) σ := by
  simp [stateExpect,Finset.sum_mul]

lemma scale_expect {ι : Type} [Fintype ι] [DecidableEq ι]
    (r : ℝ) (A σ : Module.End ℂ (Fock ι)) :
    stateExpect ((r:ℂ) • A) σ = r * stateExpect A σ := by
  simp [stateExpect,smul_mul_assoc,Complex.re_ofReal_mul]

lemma project_expect (hρ : Projected d j s ρ) (A : Operators d s) :
    stateExpect (projectionOp (Sites d s) * A) ρ = stateExpect A ρ ∧
      stateExpect (A * projectionOp (Sites d s)) ρ = stateExpect A ρ := by
  obtain ⟨m,p,ψ,_,_,hp,he⟩ := density_spectral_decomp hρ.2.1 hρ.2.2.1 hρ.2.2.2
  have hP (i) : ψ i ∈ projectedSpace (Sites d s) := (hp i).2.1
  rw [he,stateExpect_sum_real_smul,stateExpect_sum_real_smul,stateExpect_sum_real_smul]
  simp only [stateExpect_pureOp,Module.End.mul_apply,fun i => projectionOp_eq_self (hP i)]
  refine ⟨Finset.sum_congr rfl fun i _ => ?_,trivial⟩
  congr 2
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : NoDouble S
  · simp [projectionOp,h]
  simp [hP i S h]

lemma projection_hole (X : Finset (Sites d s)) :
    projectionOp (Sites d s) * holeSetProj X * projectionOp (Sites d s) =
      projectionOp (Sites d s) * holeSetProj X := by
  apply LinearMap.ext
  intro v
  ext S
  simp [Module.End.mul_apply,projectionOp,holeSetProj]
  split_ifs <;> simp_all

lemma position_left (hρ : Projected d j s ρ) (G : C(Points d l j,ℝ)) (A : Operators d s) :
    stateExpect (positionOp s G * A) ρ =
      ∑ X, testValue s G X * stateExpect (holeSetProj X * A) ρ := by
  unfold positionOp
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,projection_hole,
    sum_expect,scale_expect,mul_assoc (projectionOp _) (holeSetProj _) A,
    fun B => (project_expect hρ B).1]

lemma probability (X : Finset (Sites d s)) :
    stateExpect (holeSetProj X) ρ = holeSetProb ρ X := by
  let b := (EuclideanSpace.basisFun (Finset (Sites d s × Fin 2)) ℂ).toBasis
  rw [stateExpect,LinearMap.trace_eq_matrix_trace ℂ b,Matrix.trace,Complex.re_sum,holeSetProb]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,b,OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
    Module.End.mul_apply,holeSetProj,emptySites,basisProb,EuclideanSpace.inner_single_left,map_one,one_mul]
  split <;> rename_i h <;> simp [emptySites,h]

lemma position_exact (hρ : Projected d j s ρ) (G : C(Points d l j,ℝ)) :
    stateExpect (positionOp s G) ρ = ∑ X, testValue s G X * holeSetProb ρ X := by
  simpa only [mul_one,probability] using position_left hρ G 1

end Joint

end HubbardRegion
