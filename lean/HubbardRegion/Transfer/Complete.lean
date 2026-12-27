-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixed
public import HubbardCoexistence.Phys.MixedStates
public import HubbardCoexistence.Phys.Bridge
public import HubbardCoexistence.Phys.Compare.Density

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Block
open HubbardCoexistence.Phys HubbardSurface.CellMeas
open scoped ComplexOrder

variable {V : Type} [Fintype V] [DecidableEq V] {j : ℕ}
  {K : Submodule ℂ (Fock (V × Fin 2))}
  {ψ u : Fock (V × Fin 2)} {A : Module.End ℂ (Fock (V × Fin 2))}

omit [DecidableEq V] in
lemma close_quadratic (T : Module.End ℂ (Fock (V × Fin 2))) (hT : ∀ v, ‖T v‖ ≤ ‖v‖)
    (hu : ‖u‖ ≤ 1) (hψ : ‖ψ‖ ≤ 1) :
    ‖⟪ψ,T ψ⟫_ℂ - ⟪u,T u⟫_ℂ‖ ≤ 2 * ‖ψ - u‖ := by
  rw [show ⟪ψ,T ψ⟫_ℂ - ⟪u,T u⟫_ℂ =
    ⟪ψ - u,T ψ⟫_ℂ + ⟪u,T (ψ - u)⟫_ℂ by rw [map_sub, inner_sub_left, inner_sub_right]; ring]
  refine (norm_add_le _ _).trans ?_
  rw [two_mul]
  apply add_le_add
  · exact (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) ((hT ψ).trans hψ))
  · exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hu).trans (hT _))

lemma proj_contract (v : Fock (V × Fin 2)) : ‖projectionOp V v‖ ≤ ‖v‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun S _ => ?_
  change ‖if NoDouble S then v S else 0‖ ^ 2 ≤ ‖v S‖ ^ 2
  split_ifs <;> simp

lemma proj_pair (v w : Fock (V × Fin 2)) :
    ⟪projectionOp V v,projectionOp V w⟫_ℂ = ⟪v,projectionOp V w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun S _ => ?_
  change ⟪if NoDouble S then v S else 0,if NoDouble S then w S else 0⟫_ℂ =
    ⟪v S, if NoDouble S then w S else 0⟫_ℂ
  split_ifs <;> simp

lemma compressed_pair (O : Module.End ℂ (Fock (V × Fin 2))) (v : Fock (V × Fin 2)) :
    let T := projectionOp V * O * projectionOp V
    ⟪v, T v⟫_ℂ = ⟪projectionOp V v, T (projectionOp V v)⟫_ℂ := by
  have he : projectionOp V v ∈ projectedSpace V := fun S hS => ite_eq_right hS
  dsimp only [Module.End.mul_apply]
  rw [projectionOp_eq_self he, proj_pair]

lemma unit_projected (hj : j ≤ Fintype.card V) :
    ∃ v : Fock (V × Fin 2), v ∈ projectedSpace V ⊓ electronSector _ (Fintype.card V - j) ∧
      ‖v‖ = 1 := by
  obtain ⟨η,hη⟩ := Compare.exists_holes hj
  have hc : (emb η).card = Fintype.card V - j := by have := Compare.card_emb η; omega
  refine ⟨EuclideanSpace.single (emb η) 1, ⟨?_, ?_⟩, by simp⟩
  · intro S hs
    have h : S ≠ emb η := by rintro rfl; exact hs (noDouble_emb η)
    simp [EuclideanSpace.single, h]
  · intro S hs
    have h : S ≠ emb η := by rintro rfl; exact hs hc
    simp [EuclideanSpace.single, h]

omit [DecidableEq V] in
lemma unit_near (h : ∃ v : Fock (V × Fin 2), v ∈ K ∧ ‖v‖ = 1) (A : Module.End ℂ (Fock (V × Fin 2))) :
    ∃ v : Fock (V × Fin 2), v ∈ K ∧ ‖v‖ = 1 ∧ expect A v ≤ groundEnergy A K + 1 := by
  obtain ⟨v,hv,hn⟩ := h
  have he : {x | ∃ w : Fock (V × Fin 2), w ∈ K ∧ ‖w‖ = 1 ∧ x = expect A w}.Nonempty :=
    ⟨_,v,hv,hn,rfl⟩
  obtain ⟨r,⟨w, hw,hw1,rfl⟩,hr⟩ := exists_lt_of_csInf_lt he (lt_add_one _)
  exact ⟨w,hw,hw1,hr.le⟩

/-- Complete the trace with a near-ground vector in the same particle sector.
An energy allowance of one costs only the discarded weight. -/
lemma complete_state (hK : ∃ v : Fock (V × Fin 2), v ∈ K ∧ ‖v‖ = 1)
    (hψ : ‖ψ‖ = 1) (hu : u ∈ K) (h1 : ‖u‖ ≤ 1) {δ : ℝ} (hw : 1 - ‖u‖ ^ 2 ≤ δ)
    (he : expect A u ≤ groundEnergy A K * ‖u‖ ^ 2 + δ) :
    ∃ σ : Module.End ℂ (Fock (V × Fin 2)), σ.IsPositive ∧ LinearMap.trace ℂ _ σ = 1 ∧
      LinearMap.range σ ≤ K ∧ stateExpect A σ ≤ groundEnergy A K + 2 * δ ∧
      ∀ O : Module.End ℂ (Fock (V × Fin 2)), let T := projectionOp V * O * projectionOp V
        (∀ v, ‖T v‖ ≤ ‖v‖) → ‖LinearMap.trace ℂ _ (T * pureOp ψ) - LinearMap.trace ℂ _ (T * σ)‖ ≤
          2 * ‖projectionOp V ψ - u‖ + δ := by
  obtain ⟨w, hwK, hw1, hew⟩ := unit_near hK A
  let b := 1 - ‖u‖ ^ 2
  have hb : 0 ≤ b := by unfold b; nlinarith [norm_nonneg u]
  refine ⟨pureOp u + (b : ℂ) • pureOp w,
    (pureOp_isPositive _).add ((pureOp_isPositive _).smul_of_nonneg
      (Complex.zero_le_real.mpr hb)), ?_, ?_, ?_, ?_⟩
  · have ht := trace_mul_pureOp 1 u
    rw [one_mul, Module.End.one_apply, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal] at ht
    rw [map_add, map_smul, ht, pureOp_trace hw1, smul_eq_mul, mul_one]
    unfold b
    push_cast
    ring
  · rintro _ ⟨v,rfl⟩
    exact K.add_mem (pureOp_range_le hu ⟨v,rfl⟩) (K.smul_mem _ (pureOp_range_le hwK ⟨v,rfl⟩))
  · have hb' := mul_le_mul_of_nonneg_left hew hb
    unfold stateExpect
    rw [mul_add, mul_smul_comm, map_add, map_smul, trace_mul_pureOp, trace_mul_pureOp,
      smul_eq_mul, Complex.add_re, Complex.re_ofReal_mul]
    change expect A u + b * expect A w ≤ _
    unfold b at *
    linarith only [hb', he, hw]
  · intro O T hT
    rw [mul_add, mul_smul_comm, map_add, map_smul, trace_mul_pureOp, trace_mul_pureOp,
      trace_mul_pureOp, smul_eq_mul, ← sub_sub]
    have ht := close_quadratic T hT h1 ((proj_contract ψ).trans hψ.le)
    rw [← compressed_pair O ψ] at ht
    refine (norm_sub_le _ _).trans (add_le_add ht ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
    have hw' : ‖⟪w, T w⟫_ℂ‖ ≤ 1 := by
      apply (norm_inner_le_norm _ _).trans
      rw [hw1, one_mul]
      exact (hT w).trans hw1.le
    exact (mul_le_of_le_one_right hb hw').trans hw

end Block

end HubbardRegion
