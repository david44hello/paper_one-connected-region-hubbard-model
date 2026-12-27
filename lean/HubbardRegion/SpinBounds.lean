-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardFerro.Total.Section3
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardCoexistence.Phys.Bridge
public import Mathlib

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! Single-bond norm estimates from the finite-volume spin calculation,
isolated here for the transfer of the joint law. -/

private lemma jwSign_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) (S : Finset ι) :
    jwSign i S ^ 2 = 1 := by
  rw [sq]
  exact HubbardCoexistence.Phys.jwSign_mul_self i S

private lemma norm_annihilate_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (ψ : Fock ι) : ‖annihilate i ψ‖ ≤ ‖ψ‖ := by
  have hsq : ‖annihilate i ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : ∀ S : Finset ι, ‖(annihilate i ψ) S‖ ^ 2 =
        if i ∈ S then 0 else ‖ψ (insert i S)‖ ^ 2 := by
      intro S
      rw [HubbardCoexistence.Phys.annihilate_apply]
      split_ifs with h
      · simp
      · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, jwSign_sq, one_mul]
    simp_rw [h1]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
    have himg : ∑ T ∈ (Finset.univ.filter fun S : Finset ι => ¬i ∈ S).image (insert i),
        ‖ψ T‖ ^ 2 = ∑ S ∈ Finset.univ.filter fun S : Finset ι => ¬i ∈ S, ‖ψ (insert i S)‖ ^ 2 :=
      Finset.sum_image fun S₁ h₁ S₂ h₂ heq => by
        have h₁' : i ∉ S₁ := (Finset.mem_filter.mp h₁).2
        have h₂' : i ∉ S₂ := (Finset.mem_filter.mp h₂).2
        have := congrArg (fun T => T.erase i) heq
        rwa [Finset.erase_insert h₁', Finset.erase_insert h₂'] at this
    rw [← himg]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  nlinarith [norm_nonneg (annihilate i ψ), norm_nonneg ψ]

private lemma norm_create_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (ψ : Fock ι) : ‖create i ψ‖ ≤ ‖ψ‖ := by
  have hsq : ‖create i ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have h1 : ∀ S : Finset ι, ‖(create i ψ) S‖ ^ 2 =
        if i ∈ S then ‖ψ (S.erase i)‖ ^ 2 else 0 := by
      intro S
      rw [HubbardCoexistence.Phys.create_apply]
      split_ifs with h
      · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, jwSign_sq, one_mul]
      · simp
    simp_rw [h1]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have himg : ∑ T ∈ (Finset.univ.filter fun S : Finset ι => i ∈ S).image (fun S => S.erase i),
        ‖ψ T‖ ^ 2 = ∑ S ∈ Finset.univ.filter fun S : Finset ι => i ∈ S, ‖ψ (S.erase i)‖ ^ 2 :=
      Finset.sum_image fun S₁ h₁ S₂ h₂ heq => by
        have h₁' : i ∈ S₁ := (Finset.mem_filter.mp h₁).2
        have h₂' : i ∈ S₂ := (Finset.mem_filter.mp h₂).2
        have := congrArg (insert i) heq
        rwa [Finset.insert_erase h₁', Finset.insert_erase h₂'] at this
    rw [← himg]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  nlinarith [norm_nonneg (create i ψ), norm_nonneg ψ]

private lemma norm_siteNumber_le {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (ψ : Fock (V × Fin 2)) : ‖siteNumber x ψ‖ ≤ 2 * ‖ψ‖ := by
  unfold siteNumber
  rw [LinearMap.sum_apply]
  calc ‖∑ σ : Fin 2, (create (x, σ) * annihilate (x, σ)) ψ‖
      ≤ ∑ σ : Fin 2, ‖create (x, σ) (annihilate (x, σ) ψ)‖ := norm_sum_le _ _
    _ ≤ ∑ _σ : Fin 2, ‖ψ‖ := Finset.sum_le_sum fun σ _ =>
        (norm_create_le _ _).trans (norm_annihilate_le _ _)
    _ = 2 * ‖ψ‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

private lemma norm_singleOp_le {V : Type*} [Fintype V] [DecidableEq V]
    (x : V) (ψ : Fock (V × Fin 2)) : ‖singleOp x ψ‖ ≤ 8 * ‖ψ‖ := by
  unfold singleOp
  change ‖siteNumber x (((2 : Module.End ℂ (Fock (V × Fin 2))) - siteNumber x) ψ)‖ ≤ 8 * ‖ψ‖
  have hone : (1 : Module.End ℂ (Fock (V × Fin 2))) ψ = ψ := rfl
  have h2 : ((2 : Module.End ℂ (Fock (V × Fin 2))) - siteNumber x) ψ = (ψ + ψ) - siteNumber x ψ := by
    rw [LinearMap.sub_apply, show (2 : Module.End ℂ (Fock (V × Fin 2))) = 1 + 1 by norm_num,
        LinearMap.add_apply, hone]
  rw [h2]
  have hsub : ‖(ψ + ψ) - siteNumber x ψ‖ ≤ 4 * ‖ψ‖ := by
    have h1 := norm_sub_le (ψ + ψ) (siteNumber x ψ)
    have h2' := norm_add_le ψ ψ
    have h3 := norm_siteNumber_le x ψ
    linarith
  exact (norm_siteNumber_le x _).trans (by linarith)

private lemma norm_pauli_le (a : Fin 3) (σ τ : Fin 2) : ‖pauli a σ τ‖ ≤ 1 := by
  fin_cases a <;> fin_cases σ <;> fin_cases τ <;> simp [pauli]

private lemma norm_spinOp_le {V : Type*} [Fintype V] [DecidableEq V]
    (a : Fin 3) (x : V) (ψ : Fock (V × Fin 2)) : ‖spinOp a x ψ‖ ≤ 2 * ‖ψ‖ := by
  unfold spinOp
  rw [LinearMap.sum_apply]
  calc ‖∑ σ : Fin 2, (∑ τ : Fin 2, (pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))) ψ‖
      ≤ ∑ σ : Fin 2, ‖(∑ τ : Fin 2, (pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))) ψ‖ :=
        norm_sum_le _ _
    _ ≤ ∑ σ : Fin 2, ∑ τ : Fin 2, ‖((pauli a σ τ / 2) • (create (x, σ) * annihilate (x, τ))) ψ‖ := by
        refine Finset.sum_le_sum fun σ _ => ?_
        rw [LinearMap.sum_apply]
        exact norm_sum_le _ _
    _ ≤ ∑ _σ : Fin 2, ∑ _τ : Fin 2, (1 / 2 : ℝ) * ‖ψ‖ := by
        refine Finset.sum_le_sum fun σ _ => Finset.sum_le_sum fun τ _ => ?_
        rw [LinearMap.smul_apply, norm_smul, norm_div]
        have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
        rw [h2]
        have hp : ‖pauli a σ τ‖ / 2 ≤ 1 / 2 := by linarith [norm_pauli_le a σ τ]
        have hop : ‖(create (x, σ) * annihilate (x, τ)) ψ‖ ≤ ‖ψ‖ :=
          (norm_create_le _ _).trans (norm_annihilate_le _ _)
        exact mul_le_mul hp hop (norm_nonneg _) (by norm_num)
    _ = 2 * ‖ψ‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        ring

lemma norm_singletOp_le {V : Type*} [Fintype V] [DecidableEq V]
    (x y : V) (ψ : Fock (V × Fin 2)) : ‖singletOp x y ψ‖ ≤ 28 * ‖ψ‖ := by
  unfold singletOp
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  have h1 : ‖(1 / 4 : ℂ) • (singleOp x * singleOp y) ψ‖ ≤ 16 * ‖ψ‖ := by
    rw [norm_smul]
    have hc : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
    rw [hc]
    have hop : ‖(singleOp x * singleOp y) ψ‖ ≤ 64 * ‖ψ‖ := by
      change ‖singleOp x (singleOp y ψ)‖ ≤ 64 * ‖ψ‖
      exact (norm_singleOp_le x _).trans (by linarith [norm_singleOp_le y ψ])
    linarith
  have h2 : ‖∑ a : Fin 3, (spinOp a x * spinOp a y) ψ‖ ≤ 12 * ‖ψ‖ := by
    calc ‖∑ a : Fin 3, (spinOp a x * spinOp a y) ψ‖
        ≤ ∑ a : Fin 3, ‖spinOp a x (spinOp a y ψ)‖ := norm_sum_le _ _
      _ ≤ ∑ _a : Fin 3, 4 * ‖ψ‖ := Finset.sum_le_sum fun a _ =>
          (norm_spinOp_le a x _).trans (by linarith [norm_spinOp_le a y ψ])
      _ = 12 * ‖ψ‖ := by simp; ring
  linarith [norm_sub_le ((1 / 4 : ℂ) • (singleOp x * singleOp y) ψ)
    (∑ a : Fin 3, (spinOp a x * spinOp a y) ψ)]


end HubbardRegion
