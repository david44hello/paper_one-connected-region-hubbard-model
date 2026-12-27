-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardPlane.Body.TorForm
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardPlane.Body.TorForm
import all HubbardPlane.Body.TorForm
public import HubbardRegion.Plane.Body.Defs

/-! The coefficient-dependent estimates of HubbardPlane.Body.TorForm with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardPlane

variable [Tuning]

open HubbardDoping.Spin (ip)

open scoped ComplexConjugate Matrix

theorem sharp_formXY_bounds (δ : ℝ) {χ χ' : Fin 2 → ℂ} (h : ip χ χ = 1) (h' : ip χ' χ' = 1) (u : Fin 2 → ℂ) :
    slopeA * sq2 u ≤ sharp_formXY δ (chiP χ) (chiP χ') u ∧ sharp_formXY δ (chiP χ) (chiP χ') u ≤ sq2 u := by
  unfold sharp_formXY
  have hu : 0 ≤ sq2 u := sq2_nonneg u
  have h1 : 0 ≤ sq2 (chiP χ *ᵥ u) := sq2_nonneg _
  have h2 : 0 ≤ sq2 (chiP χ' *ᵥ u) := sq2_nonneg _
  have h3 : sq2 (chiP χ *ᵥ u) ≤ sq2 u := sq2_chiP_le h u
  have h4 : sq2 (chiP χ' *ᵥ u) ≤ sq2 u := sq2_chiP_le h' u
  have h5 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) other_pos
  have h6 := mul_nonneg other_pos (add_nonneg h1 h2)
  have h7 := mul_le_mul_of_nonneg_right slope_one hu
  unfold slopeT at *
  split_ifs <;> constructor <;> linarith

private lemma sharp_formXY_nonneg (δ : ℝ) {χ χ' : Fin 2 → ℂ} (h : ip χ χ = 1) (h' : ip χ' χ' = 1) (u : Fin 2 → ℂ) :
    0 ≤ sharp_formXY δ (chiP χ) (chiP χ') u :=
  (mul_nonneg (slope_pos.le) (sq2_nonneg u)).trans (sharp_formXY_bounds δ h h' u).1

theorem sharp_formXY_parallelogram (δ : ℝ) (P P' : Matrix (Fin 2) (Fin 2) ℂ) (u w : Fin 2 → ℂ) :
    sharp_formXY δ P P' (u + w) + sharp_formXY δ P P' (u - w) = 2 * sharp_formXY δ P P' u + 2 * sharp_formXY δ P P' w := by
  by_cases h : projDist P P' ≤ δ ^ 2
  · simp only [sharp_formXY, ite_eq_left h, Matrix.mulVec_add, Matrix.mulVec_sub]
    linear_combination slopeA * sq2_parallelogram u w +
      slopeT / 2 * (sq2_parallelogram (P *ᵥ u) (P *ᵥ w) + sq2_parallelogram (P' *ᵥ u) (P' *ᵥ w))
  · simp only [sharp_formXY, ite_eq_right h]
    exact sq2_parallelogram u w

theorem sharp_formXY_smul (δ : ℝ) (P P' : Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ) (u : Fin 2 → ℂ) :
    sharp_formXY δ P P' (c • u) = ‖c‖ ^ 2 * sharp_formXY δ P P' u := by
  by_cases h : projDist P P' ≤ δ ^ 2
  · simp only [sharp_formXY, ite_eq_left h, Matrix.mulVec_smul, sq2_smul]
    ring
  · simp only [sharp_formXY, ite_eq_right h, sq2_smul]

theorem sharp_formXY_add_le (δ : ℝ) {χ χ' : Fin 2 → ℂ} (h : ip χ χ = 1) (h' : ip χ' χ' = 1) (u w : Fin 2 → ℂ) {t : ℝ} (ht : 0 < t) :
    sharp_formXY δ (chiP χ) (chiP χ') (u + w) ≤ (1 + t) * sharp_formXY δ (chiP χ) (chiP χ') u + (1 + 1 / t) * sharp_formXY δ (chiP χ) (chiP χ') w := by
  by_cases hc : projDist (chiP χ) (chiP χ') ≤ δ ^ 2
  · simp only [sharp_formXY, ite_eq_left hc, Matrix.mulVec_add]
    have h0 := mul_le_mul_of_nonneg_left (sq2_add_le_t u w ht) (slope_pos.le : 0 ≤ slopeA)
    have h1 := mul_le_mul_of_nonneg_left (sq2_add_le_t (chiP χ *ᵥ u) (chiP χ *ᵥ w) ht) (by have := other_pos; positivity : 0 ≤ slopeT / 2)
    have h2 := mul_le_mul_of_nonneg_left (sq2_add_le_t (chiP χ' *ᵥ u) (chiP χ' *ᵥ w) ht) (by have := other_pos; positivity : 0 ≤ slopeT / 2)
    calc slopeA * sq2 (u + w) + slopeT / 2 * (sq2 (chiP χ *ᵥ u + chiP χ *ᵥ w) + sq2 (chiP χ' *ᵥ u + chiP χ' *ᵥ w))
        ≤ slopeA * ((1 + t) * sq2 u + (1 + 1 / t) * sq2 w) +
          (slopeT / 2 * ((1 + t) * sq2 (chiP χ *ᵥ u) + (1 + 1 / t) * sq2 (chiP χ *ᵥ w)) +
           slopeT / 2 * ((1 + t) * sq2 (chiP χ' *ᵥ u) + (1 + 1 / t) * sq2 (chiP χ' *ᵥ w))) := by
          rw [mul_add]
          exact add_le_add h0 (add_le_add h1 h2)
      _ = (1 + t) * (slopeA * sq2 u + slopeT / 2 * (sq2 (chiP χ *ᵥ u) + sq2 (chiP χ' *ᵥ u))) +
          (1 + 1 / t) * (slopeA * sq2 w + slopeT / 2 * (sq2 (chiP χ *ᵥ w) + sq2 (chiP χ' *ᵥ w))) := by ring
  · simp only [sharp_formXY, ite_eq_right hc]
    exact sq2_add_le_t u w ht

variable {L : ℕ} [NeZero L]

theorem sharp_torQ_nonneg (δ : ℝ) (χ F : T2 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1) (a : Fin 2) (s : ℕ) : 0 ≤ sharp_torQ δ χ F a s :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => sharp_formXY_nonneg δ (hχ x) (hχ _) _)

private lemma sharp_torQ_add_le (δ : ℝ) (χ F R : T2 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1) (a : Fin 2) (s : ℕ)
    {t : ℝ} (ht : 0 < t) :
    sharp_torQ δ χ (fun x => F x + R x) a s ≤
      (1 + t) * sharp_torQ δ χ F a s + (1 + 1 / t) * (4 / (s : ℝ) ^ 2) * ∑ x, sq2 (R x) := by
  unfold sharp_torQ
  generalize (Pi.single a (s : ZMod L) : T2 L) = S
  have h1 : ∀ x, sharp_formXY δ (chiP (χ x)) (chiP (χ (x + S))) (F (x + S) + R (x + S) - (F x + R x)) ≤
      (1 + t) * sharp_formXY δ (chiP (χ x)) (chiP (χ (x + S))) (F (x + S) - F x) +
        (1 + 1 / t) * (2 * sq2 (R (x + S)) + 2 * sq2 (R x)) := by
    intro x
    have e : F (x + S) + R (x + S) - (F x + R x) = (F (x + S) - F x) + (R (x + S) - R x) := by abel
    rw [e]
    refine (sharp_formXY_add_le δ (hχ x) (hχ (x + S)) _ _ ht).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left ((sharp_formXY_bounds δ (hχ x) (hχ (x + S)) _).2.trans (sq2_sub_le _ _)) (by positivity)
  have h2 : ∑ x, sharp_formXY δ (chiP (χ x)) (chiP (χ (x + S))) (F (x + S) + R (x + S) - (F x + R x)) ≤
      (1 + t) * ∑ x, sharp_formXY δ (chiP (χ x)) (chiP (χ (x + S))) (F (x + S) - F x) +
        (1 + 1 / t) * (4 * ∑ x, sq2 (R x)) := by
    have h3 := shift_sum S fun x => sq2 (R x)
    have h4 : (1 + 1 / t) * (4 * ∑ x, sq2 (R x)) = ∑ x, (1 + 1 / t) * (2 * sq2 (R (x + S)) + 2 * sq2 (R x)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3]
      ring
    rw [h4, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => h1 x
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  ring

private lemma sharp_avg_add_le (δ : ℝ) (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (χ F R : T2 L → Fin 2 → ℂ)
    (hχ : ∀ x, ip (χ x) (χ x) = 1) (a : Fin 2) {t : ℝ} (ht : 0 < t) :
    scaleAvg n₀ s₀ (sharp_torQ δ χ (fun x => F x + R x) a) ≤
      (1 + t) * scaleAvg n₀ s₀ (sharp_torQ δ χ F a) + (1 + 1 / t) * (4 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x) := by
  rw [← scaleAvg_affine n₀ s₀ hn hs]
  refine scaleAvg_mono n₀ s₀ fun s h _ => (sharp_torQ_add_le δ χ F R hχ a s ht).trans (add_le_add le_rfl ?_)
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs
  have h1 : (s₀ : ℝ) ≤ s := by exact_mod_cast h
  have h2 : 4 / (s : ℝ) ^ 2 ≤ 4 / (s₀ : ℝ) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hs0.le h1 2)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (Finset.sum_nonneg fun x _ => sq2_nonneg _)

theorem sharp_torQbar_add_le (δ : ℝ) (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (χ F R : T2 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1)
    {t : ℝ} (ht : 0 < t) :
    sharp_torQbar δ n₀ s₀ χ (fun x => F x + R x) ≤
      (1 + t) * sharp_torQbar δ n₀ s₀ χ F + (1 + 1 / t) * (8 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x) := by
  unfold sharp_torQbar
  have h0 := sharp_avg_add_le δ n₀ s₀ hn hs χ F R hχ 0 ht
  have h1 := sharp_avg_add_le δ n₀ s₀ hn hs χ F R hχ 1 ht
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  calc scaleAvg n₀ s₀ (sharp_torQ δ χ (fun x => F x + R x) 0) + scaleAvg n₀ s₀ (sharp_torQ δ χ (fun x => F x + R x) 1)
      ≤ ((1 + t) * scaleAvg n₀ s₀ (sharp_torQ δ χ F 0) + (1 + 1 / t) * (4 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x)) +
        ((1 + t) * scaleAvg n₀ s₀ (sharp_torQ δ χ F 1) + (1 + 1 / t) * (4 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x)) :=
          add_le_add h0 h1
    _ = (1 + t) * (scaleAvg n₀ s₀ (sharp_torQ δ χ F 0) + scaleAvg n₀ s₀ (sharp_torQ δ χ F 1)) +
        (1 + 1 / t) * (8 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x) := by ring

end HubbardPlane
