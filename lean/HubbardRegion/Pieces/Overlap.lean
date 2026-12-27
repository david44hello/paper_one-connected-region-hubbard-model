-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Pieces

open scoped ComplexConjugate
namespace Overlap
variable {V : Type} [Fintype V]

lemma product_control (u v : V → Spinor) (hu : ∀ z, ‖u z‖ = 1) (hv : ∀ z, ‖v z‖ = 1)
    (I : Finset V) :
    let Z := ∏ z ∈ I, ⟪u z, v z⟫_ℂ
    let t := ∑ z ∈ I, ‖1 - ⟪u z, v z⟫_ℂ‖
    ‖1-Z‖ ≤ t ∧ 2*(1-Z.re) ≤ (∑ z ∈ I, ‖u z - v z‖^2) + t^2 := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert x I hx ih =>
    let z := ⟪u x,v x⟫_ℂ
    let Z := ∏ y ∈ I, ⟪u y,v y⟫_ℂ
    have h : ‖z‖ ≤ 1 := by simpa [hu, hv, z] using norm_inner_le_norm (𝕜 := ℂ) (u x) (v x)
    have ht : ‖1-z*Z‖ ≤ ‖1-z‖ + ‖1-Z‖ := by
      rw [show 1-z*Z = (1-z) + z*(1-Z) by ring]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) h
    have he : 2*(1-z.re) = ‖u x - v x‖^2 := by
      rw [norm_sub_sq (𝕜 := ℂ),hu,hv]
      simp only [z,RCLike.re_to_complex]
      ring
    have hp : 2*(1-(z*Z).re) ≤ 2*(1-z.re) + 2*(1-Z.re) + 2*‖1-z‖*‖1-Z‖ := by
      have h1 := Complex.re_le_norm (-((1-z)*(1-Z)))
      rw [norm_neg,norm_mul,Complex.neg_re,show (1-z)*(1-Z)=1-z-Z+z*Z by ring,
        Complex.add_re,Complex.sub_re,Complex.sub_re,Complex.one_re] at h1
      linarith
    dsimp only
    rw [Finset.prod_insert hx,Finset.sum_insert hx,Finset.sum_insert hx]
    obtain ⟨h1,h2⟩ := ih
    refine ⟨ht.trans (add_le_add le_rfl h1),?_⟩
    linarith only [he,hp,h2,mul_le_mul_of_nonneg_left h1 (norm_nonneg (1-z)),sq_nonneg ‖1-z‖]

lemma main_error (p q : Spinor) (Z : ℂ) (δ : ℝ) (hd : 0 < δ) :
    ‖p‖^2 + ‖q‖^2 - 2 * (⟪q,p⟫_ℂ * Z).re ≤
      (1+δ)*‖q-p‖^2 + ‖p‖^2*(2*(1-Z.re) + δ⁻¹ * ‖1-Z‖^2) := by
  have h1 : ⟪q,p⟫_ℂ = ⟪q-p,p⟫_ℂ + (‖p‖^2:ℝ) := by
    rw [inner_sub_left,inner_self_eq_norm_sq_to_K]
    simp
  have h2 : (⟪q,p⟫_ℂ*(1-Z)).re ≤ ‖q-p‖ * ‖p‖ * ‖1-Z‖ + ‖p‖^2*(1-Z.re) := by
    rw [h1,add_mul,Complex.add_re,Complex.re_ofReal_mul,Complex.sub_re,Complex.one_re]
    refine add_le_add ((Complex.re_le_norm _).trans ?_) le_rfl
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
  rw [mul_sub, mul_one, Complex.sub_re] at h2
  rw [norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex]
  have h3 : 2*‖q-p‖*‖p‖*‖1-Z‖ ≤ δ*‖q-p‖^2 + δ⁻¹*‖p‖^2*‖1-Z‖^2 := by
    apply le_of_mul_le_mul_left _ hd
    rw [mul_add δ,← mul_assoc δ _ (‖1-Z‖^2),← mul_assoc δ δ⁻¹,mul_inv_cancel₀ hd.ne']
    linarith only [sq_nonneg (δ*‖q-p‖-‖p‖*‖1-Z‖)]
  rw [norm_sub_sq (𝕜 := ℂ),RCLike.re_to_complex] at h3
  linarith only [h2,h3]

end Overlap
end Pieces
end HubbardRegion
