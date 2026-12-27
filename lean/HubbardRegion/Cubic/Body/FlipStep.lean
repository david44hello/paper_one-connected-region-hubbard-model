-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardTexture.Body.FlipStep
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardTexture.Body.FlipStep
import all HubbardTexture.Body.FlipStep
public import HubbardRegion.Cubic.Flip.Isolate

/-! The coefficient-dependent estimates of HubbardTexture.Body.FlipStep with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body

variable {L : ℕ} [NeZero L]

private lemma sharp_free_arith {δ X D E : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1 / 8) (hE : 0 ≤ E)
    (h : (1 - δ ^ 2) * X + (1 - δ ^ 2) * sharpK * D ≤ E) : (1 - δ) * X + δ / 4 * E ≤ E - (1 - δ) * sharpK * D := by
  have h1 : (1 + δ) * ((1 - δ) * X + (1 - δ) * sharpK * D) ≤ (1 + δ) * ((1 - δ / 4) * E) := by
    have h2 : E ≤ (1 + δ) * (1 - δ / 4) * E := le_mul_of_one_le_left hE (by nlinarith)
    linarith
  have h3 := le_of_mul_le_mul_left h1 (by linarith)
  linarith

theorem sharp_flip_step : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / 8 → ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → 1 ≤ b → ∃ Cb : ℝ, 0 < Cb ∧
    ∀ (κ : ℝ) (L : ℕ) [NeZero L] (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ),
      8 * b + 4 ≤ L → 1 ≤ l → l ≤ L → (∀ y, Flipped l v ω y → β y = 0) → ∃ M : T3 L → ℂ, NearFlips b l v Y ω β M ∧
      (1 - δ) * freeStarE b l v Y ω M + δ / 4 * freeE l v ω β ≤ freeE l v ω β - (1 - δ) * sharpK * dipE b l v Y ω β ∧
      ∑ x, ‖M x - β x‖ ^ 2 ≤ δ / b * ∑ x, ‖β x‖ ^ 2 + Cb * freeE l v ω β ∧
      ∑ a, ∑ x, potV κ l v Y ω a x * ‖M x‖ ^ 2 ≤ (1 + C * δ) * ∑ a, ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 +
        Cb * κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β := by
  classical
  refine ⟨33, by norm_num, ?_⟩
  intro δ hδ hδ8
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  obtain ⟨b₀, hb₀⟩ := sharp_lemma_4_3 (δ ^ 2) (by positivity) (by linarith)
  refine ⟨b₀, fun b hb hb1 => ?_⟩
  obtain ⟨B, hB, hiso⟩ := hb₀ b hb
  obtain ⟨P, hP, hpot⟩ := potential_cube b hb1
  have hb0 : (0 : ℝ) < b := by exact_mod_cast hb1
  refine ⟨B + 3 * (1 + 1 / δ) * (P * (1 + B)), by positivity, ?_⟩
  intro κ L _ l v Y ω β hL hl hlL hβ
  obtain ⟨M, hM1, hM2, hM3⟩ := hiso L l v Y ω β hL hβ
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hE := freeE_nonneg l v ω β
  have hnear : ∀ x, M x ≠ β x → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near b y x := fun x hx => by
    obtain ⟨y, h1, h2, h3⟩ := hM1 x hx
    exact ⟨y, h1, h2, near_mono' (by omega) h3⟩

  have hEy : ∑ y, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ a, ∑ x, (if Near b y x ∧ Near b y (x + ee a) ∧
      freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0) ≤ freeE l v ω β := by
    have h1 : ∀ y, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ a, ∑ x, (if Near b y x ∧ Near b y (x + ee a) ∧
        freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0) =
        ∑ a, (if Flipped l v ω y ∧ Isolated b l v Y ω y then ∑ x, (if Near b y x ∧ Near b y (x + ee a) then
          (if freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0) else 0) else 0) := by
      intro y
      by_cases h : Flipped l v ω y ∧ Isolated b l v Y ω y
      · simp only [ite_eq_left h, ite_and]
      · simp only [ite_eq_right h, Finset.sum_const_zero]
    rw [Finset.sum_congr rfl fun y _ => h1 y, Finset.sum_comm]
    unfold freeE
    refine Finset.sum_le_sum fun a _ => ?_
    exact cubes_sum_le b l v Y ω (fun x => if freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0)
      (fun x => by split_ifs <;> positivity) (fun y x => Near b y x ∧ Near b y (x + ee a)) fun y x h => h.1
  refine ⟨M, hM1, sharp_free_arith hδ hδ8 hE hM2, ?_, ?_⟩
  · -- the difference `M - β`
    have h1 := cubes_total b l v Y ω (fun x => ‖M x - β x‖ ^ 2) (fun x => ‖β x‖ ^ 2)
      (fun y => ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0)
      (by positivity : 0 ≤ δ ^ 2 / b) hB.le (fun x => sq_nonneg _) (fun x => sq_nonneg _)
      (fun x hx => hnear x fun h => hx (by simp [h])) hM3 hEy
    have h6 : δ ^ 2 / b * ∑ x, ‖β x‖ ^ 2 ≤ δ / b * ∑ x, ‖β x‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hδ2 hb0.le) (by positivity)
    have h7 : B * freeE l v ω β ≤ (B + 3 * (1 + 1 / δ) * (P * (1 + B))) * freeE l v ω β :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hE
    linarith
  · -- the potential
    have hV : ∀ a, ∑ x, potV κ l v Y ω a x * ‖M x - β x‖ ^ 2 ≤ 16 * δ ^ 2 * ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 +
        P * (1 + B) * κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β := by
      intro a
      exact cubes_total b l v Y ω (fun x => potV κ l v Y ω a x * ‖M x - β x‖ ^ 2) (fun x => potV κ l v Y ω a x * ‖β x‖ ^ 2)
        (fun y => ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0)
        (by positivity : 0 ≤ 16 * δ ^ 2) (by positivity : 0 ≤ P * (1 + B) * κ ^ 2 / (l : ℝ) ^ 2)
        (fun x => mul_nonneg (potV_nonneg κ l v Y ω a x) (sq_nonneg _))
        (fun x => mul_nonneg (potV_nonneg κ l v Y ω a x) (sq_nonneg _)) (fun x hx => hnear x fun h => hx (by simp [h]))
        (fun y h1 h2 => hpot δ hδ (by linarith) B κ L l v Y ω β M y hB.le hL hl hlL hβ h1 h2 (hM3 y h1 h2) a) hEy
    have hS : ∀ a, ∑ x, potV κ l v Y ω a x * ‖M x‖ ^ 2 ≤ (1 + 33 * δ) * ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 +
        (1 + 1 / δ) * (P * (1 + B) * κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β) := by
      intro a
      have h1 : ∑ x, potV κ l v Y ω a x * ‖M x‖ ^ 2 ≤ (1 + δ) * ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 +
          (1 + 1 / δ) * ∑ x, potV κ l v Y ω a x * ‖M x - β x‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x _ => ?_
        have := mul_le_mul_of_nonneg_left (sq_split δ hδ (M x) (β x)) (potV_nonneg κ l v Y ω a x)
        linarith
      have h2 := mul_le_mul_of_nonneg_left (hV a) (by positivity : 0 ≤ 1 + 1 / δ)
      have h3 : (1 + 1 / δ) * (16 * δ ^ 2) = 16 * δ ^ 2 + 16 * δ := by field_simp
      have h4 : 0 ≤ ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 :=
        Finset.sum_nonneg fun x _ => mul_nonneg (potV_nonneg κ l v Y ω a x) (sq_nonneg _)
      have h5 : (1 + δ + (1 + 1 / δ) * (16 * δ ^ 2)) * ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 ≤
          (1 + 33 * δ) * ∑ x, potV κ l v Y ω a x * ‖β x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by rw [h3]; linarith) h4
      linarith
    refine (Finset.sum_le_sum fun a _ => hS a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine add_le_add le_rfl ?_
    have h1 : 0 ≤ B * (κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β) := by positivity
    have h2 : (B + 3 * (1 + 1 / δ) * (P * (1 + B))) * κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β =
        B * (κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β) +
          3 * ((1 + 1 / δ) * (P * (1 + B) * κ ^ 2 / (l : ℝ) ^ 2 * freeE l v ω β)) := by ring
    rw [h2]
    push_cast
    linarith

end HubbardTexture
