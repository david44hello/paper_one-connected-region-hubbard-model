-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardTexture.Body.General
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardRegion.Cubic.Body.Bracket
public import HubbardTexture.Body.General
import all HubbardTexture.Body.General

@[expose] public section
noncomputable section
namespace HubbardTexture
open HubbardDoping.Spin HubbardDoping.Body MeasureTheory

lemma scale_aspect (D a η l₀ : ℝ) (hD : 1 ≤ D) (ha : 0 < a) (ht : 0 < η) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ l : ℕ, 1 ≤ l ∧ l₀ ≤ l ∧ D * ε * (l : ℝ) ^ 2 ≤ η ∧ D * ε * l ≤ 1 ∧
      D / (l : ℝ) ^ 5 ≤ η * ε ^ 2 ∧
      ∀ L : ℝ, a / ε ≤ L → D * l ≤ L ∧ l₀ ≤ L := by
  let D' := max D (D/a)
  have h1 : D ≤ D' := le_max_left _ _
  have h2 : D ≤ D'*a := (div_le_iff₀ ha).mp (le_max_right _ _)
  obtain ⟨ε₀,_,he,_,hs⟩ := scale_choice D' η l₀ (by linarith) ht
  refine ⟨ε₀,he,fun ε hε hh => ?_⟩
  obtain ⟨l,hl,hl',h3,h4,h5,_⟩ := hs ε hε hh
  refine ⟨l,hl,hl',le_trans ?_ h3,le_trans ?_ h4,le_trans ?_ h5,?_⟩
  · gcongr
  · gcongr
  · gcongr
  intro L hL
  have h : D * (l : ℝ) ≤ L := by
    refine le_trans ?_ hL
    rw [le_div_iff₀ hε]
    linarith only [mul_le_mul_of_nonneg_right h2 (show 0 ≤ ε * (l : ℝ) by positivity),
      mul_le_mul_of_nonneg_right h4 ha.le]
  exact ⟨h,hl'.trans ((le_mul_of_one_le_left (Nat.cast_nonneg _) hD).trans h)⟩

open Classical in
set_option maxHeartbeats 1000000 in
theorem averaged_sharp
    (hloop : LoopBound 3) (htwo : TwoHoleBound 3) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 / C →
      ∀ (b : ℕ) (Cw : ℝ), 1 ≤ b → 0 < Cw →
      ∀ κ₁ : ℝ, 0 < κ₁ →
      ∃ κ : ℝ, 0 < κ ∧ κ ≤ κ₁ ∧
      ∀ D₂ a : ℝ, 0 < D₂ → 0 < a →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (ε : ℝ) (L : ℕ) [NeZero L]
        (sg : T3 L → T3 L → ℝ)
        (f : Finset (T3 L) → Cfg (T3 L) → ℂ),
        0 < ε → ε ≤ ε₀ → a / ε ≤ L →
        IsSignRule sg → (∀ X, Dummy X (f X)) →
        ∃ (l : ℕ) (v : T3 L) (w β₁ : ℝ),
          D₂ ≤ l ∧ D₂ * l ≤ L ∧
          0 < w ∧ w ≤ 1 ∧ Cw ≤ w * l ∧
          D₂ * ε * l ≤ 1 ∧ D₂ * ε ≤ β₁ ∧
          Integrable (sharp_labelBracket b l v δ κ w β₁ sg f)
            (allMeasure _ _) ∧
          (∫ ξ, sharp_labelBracket b l v δ κ w β₁ sg f ξ
            ∂allMeasure _ _) ≤
              (1 + C * δ) * kinSum sg f +
                C * δ * ε ^ 2 * holeSum sg f := by
  obtain ⟨C, hC, HB⟩ := sharp_bracket_average hloop htwo
  have hC0 : 0 < C := by linarith
  refine ⟨2 * C + 1, by linarith, ?_⟩
  intro δ hδ hδ1 b Cw hb hCw κ₁ hκ₁
  have hδC : δ < 1 / C := hδ1.trans_le (one_div_le_one_div_of_le hC0 (by linarith))
  have hδone : δ ≤ 1 := by
    have h1 : 1 / (2 * C + 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  obtain ⟨κ₀, hκ₀, HB⟩ := HB δ hδ hδC b hb
  have hr : 0 < δ / Cw := by positivity
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = min κ₁ (min κ₀ (min 1 (δ / Cw))) := ⟨_, rfl⟩
  have hκ : 0 < κ := by rw [hκdef]; exact lt_min hκ₁ (lt_min hκ₀ (lt_min one_pos hr))
  have k1 : κ ≤ κ₁ := by rw [hκdef]; exact min_le_left _ _
  have k0 : κ ≤ κ₀ := by rw [hκdef]; exact (min_le_right _ _).trans (min_le_left _ _)
  have k2 : κ ≤ 1 := by
    rw [hκdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k3 : κ ≤ δ / Cw := by
    rw [hκdef]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have k4 : Cw * κ ^ 2 ≤ δ := by
    have h1 : Cw * κ ≤ δ := by
      have h2 := (le_div_iff₀ hCw).mp k3
      linarith
    have h3 : κ ^ 2 ≤ κ := by nlinarith
    exact (mul_le_mul_of_nonneg_left h3 hCw.le).trans h1
  refine ⟨κ, hκ, k1, ?_⟩
  intro D₂ a hD₂ ha
  obtain ⟨l₀, C', hC', HB⟩ := HB κ hκ k0
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max C' 1 := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact le_max_right _ _
  have hAC : C' ≤ A := by rw [hA]; exact le_max_left _ _
  have hA0 : 0 < A := by linarith
  obtain ⟨ε₀, hε₀, HS⟩ := scale_aspect (D₂ * A + D₂ + C + 2 * A) a δ
    (max (max D₂ (l₀ : ℝ)) (max (4 * Cw) (8 * (b : ℝ) + 4))) (by nlinarith) ha hδ
  refine ⟨ε₀, hε₀, ?_⟩
  intro ε L _ sg f hε hεle hL hsg hf
  obtain ⟨l, hl1, hl0, s1, s2, s3, HL⟩ := HS ε hε hεle
  obtain ⟨t1, t2⟩ := HL L hL
  have hl : (1 : ℝ) ≤ l := by exact_mod_cast hl1
  have hlp : (0 : ℝ) < l := by linarith
  have q1 : D₂ ≤ l := (le_max_left _ _).trans ((le_max_left _ _).trans hl0)
  have q2 : (l₀ : ℝ) ≤ l := (le_max_right _ _).trans ((le_max_left _ _).trans hl0)
  have q3 : 4 * Cw ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hl0)
  have q4 : 8 * (b : ℝ) + 4 ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans t2)
  have hDA : 0 ≤ D₂ * A := by positivity
  have p1 : D₂ * l ≤ L := le_trans (mul_le_mul_of_nonneg_right (by linarith) hlp.le) t1
  have p2 : C * l ≤ L := le_trans (mul_le_mul_of_nonneg_right (by linarith) hlp.le) t1
  obtain ⟨v, HV⟩ := HB L l sg f (by exact_mod_cast q2) p2 (by exact_mod_cast q4) hsg hf
  have hw0 : 0 < Cw / l := by positivity
  have hw1 : Cw / l ≤ 1 / 4 := by
    rw [div_le_iff₀ hlp]
    linarith
  have hβ0 : 0 < δ / (A * (l : ℝ) ^ 2) := by positivity
  have hβ1 : δ / (A * (l : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 : 1 ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl
    nlinarith
  obtain ⟨HI, HE⟩ := HV (Cw / l) (δ / (A * (l : ℝ) ^ 2)) hw0.le hw1 hβ0.le
  have hk : 0 ≤ kinSum sg f := kinSum_nonneg_general sg f
  have hh : 0 ≤ holeSum sg f := holeSum_nonneg_general sg f
  refine ⟨l, v, Cw / l, δ / (A * (l : ℝ) ^ 2), q1, p1, hw0, by linarith, ?_, ?_, ?_, HI, HE.trans ?_⟩
  · exact (div_mul_cancel₀ Cw hlp.ne').ge
  · refine le_trans ?_ s2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hε.le) hlp.le
  · rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ s1
    have h1 : 0 ≤ ε * (l : ℝ) ^ 2 := by positivity
    have h2 : D₂ * A ≤ D₂ * A + D₂ + C + 2 * A := by linarith
    calc D₂ * ε * (A * (l : ℝ) ^ 2) = D₂ * A * (ε * (l : ℝ) ^ 2) := by ring
      _ ≤ (D₂ * A + D₂ + C + 2 * A) * (ε * (l : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h2 h1
      _ = (D₂ * A + D₂ + C + 2 * A) * ε * (l : ℝ) ^ 2 := by ring
  · have e1 : C * (Cw / l) * κ ^ 2 * l * kinSum sg f ≤ C * δ * kinSum sg f := by
      have h1 : C * (Cw / l) * κ ^ 2 * l = C * (Cw * κ ^ 2) := by field_simp
      rw [h1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left k4 hC0.le) hk
    have e2 : C' * (δ / (A * (l : ℝ) ^ 2)) * (l : ℝ) ^ 2 * kinSum sg f ≤ δ * kinSum sg f := by
      refine mul_le_mul_of_nonneg_right ?_ hk
      have h1 : C' * (δ / (A * (l : ℝ) ^ 2)) * (l : ℝ) ^ 2 = C' / A * δ := by field_simp
      rw [h1]
      exact mul_le_of_le_one_left hδ.le ((div_le_one hA0).mpr hAC)
    have e3 : C' * (1 / (l : ℝ) ^ 5 + δ / (A * (l : ℝ) ^ 2) / (l : ℝ) ^ 6) ≤ δ * ε ^ 2 := by
      have h5 : 0 < (l : ℝ) ^ 5 := by positivity
      have h1 : δ / (A * (l : ℝ) ^ 2) / (l : ℝ) ^ 6 ≤ 1 / (l : ℝ) ^ 5 := by
        refine div_le_div₀ (by norm_num) hβ1 h5 ?_
        exact pow_le_pow_right₀ hl (by norm_num)
      have h2 : C' * (1 / (l : ℝ) ^ 5 + δ / (A * (l : ℝ) ^ 2) / (l : ℝ) ^ 6) ≤ A * (2 * (1 / (l : ℝ) ^ 5)) := by
        refine mul_le_mul hAC (by linarith) (by positivity) hA0.le
      refine h2.trans (le_trans ?_ s3)
      rw [show A * (2 * (1 / (l : ℝ) ^ 5)) = 2 * A / (l : ℝ) ^ 5 by ring]
      exact div_le_div_of_nonneg_right (by linarith) h5.le
    have e4 := mul_le_mul_of_nonneg_right e3 hh
    have e5 : 0 ≤ C * δ * ε ^ 2 * holeSum sg f := by positivity
    clear * - e1 e2 e4 e5
    linarith [e1, e2, e4, e5]

end HubbardTexture
