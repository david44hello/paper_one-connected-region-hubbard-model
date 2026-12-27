-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardTexture.Body.Bracket
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardTexture.Body.Bracket
import all HubbardTexture.Body.Bracket
public import HubbardRegion.Cubic.Flip.Hops
import all HubbardDoping.Body.Bonds
import all HubbardTexture.Angle.Main

/-! The coefficient-dependent estimates of HubbardTexture.Body.Bracket with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body

open MeasureTheory

open Classical in
def sharp_labelBracket {L : ℕ} [NeZero L] (b l : ℕ) (v : T3 L) (δ κ w β₁ : ℝ) (sg : T3 L → T3 L → ℝ)
    (f : Finset (T3 L) → Cfg (T3 L) → ℂ) (ξ : T3 L → Label (T3 L)) : ℝ :=
  ∑ Y : Finset (T3 L), (freeE l v ξ (amplAt l v Y (amp sg f Y) ξ) -
      (1 - δ) * sharpK * dipE b l v Y ξ (amplAt l v Y (amp sg f Y) ξ) +
    w * (∑ a, ∑ x, if WeakB κ l v Y ξ a x then
      ‖amplAt l v Y (amp sg f Y) ξ (x + ee a) - bondPhase l v ξ a x * amplAt l v Y (amp sg f Y) ξ x‖ ^ 2 else 0) +
    β₁ * (∑ x, if Marked b κ l v Y ξ x then ‖amplAt l v Y (amp sg f Y) ξ x‖ ^ 2 else 0) +
    limitA * ∑ a, ∑ x, potV κ l v Y ξ a x * ‖amplAt l v Y (amp sg f Y) ξ x‖ ^ 2)

private lemma sharp_br_grad_arith {p A k ki F D : ℝ} (hp : 0 ≤ p) (hp' : p ≤ (5/2)) (hF : 0 ≤ F) (hk : 0 ≤ k) (hki : ki ≤ k)
    (h1 : F ≤ ki) (hD : D ≤ 48 * F) (h0 : F - p * D + A ≤ ki) : A ≤ 121 * k := by
  have e1 : p * D ≤ p * (48 * F) := mul_le_mul_of_nonneg_left hD hp
  have e2 : p * F ≤ (5/2) * F := mul_le_mul_of_nonneg_right hp' hF
  linarith

private lemma sharp_br_final_arith {C₇ C₈ C' δ κ w β t q a E A G k ki kw W₁ W₂ M V H H' R : ℝ}
    (hC₇ : 0 < C₇) (hC₈ : 0 < C₈) (hC' : 0 < C') (hδ : 0 < δ) (hw : 0 ≤ w) (hw' : w ≤ 1 / 4) (hβ : 0 ≤ β)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 < t) (hR : 0 < R) (hk : 0 ≤ k) (hki : ki + kw = k) (hkw : 0 ≤ kw)
    (hH : 0 ≤ H) (hH' : 0 ≤ H') (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqδ : q ≤ δ)
    (hA : A = a * G) (hAk : A ≤ 121 * k) (hE : E + (1 - δ) * A ≤ ki) (hW : W₁ ≤ W₂)
    (hW₂ : W₂ ≤ 2 * kw + (C₇ * κ ^ 2 * t * k + q * k + q * H))
    (hM : M ≤ R * (t ^ 2 * k + H')) (hV : V ≤ (1 + C₈ * δ) * G + C₈ * δ * k + C' * H) :
    E + w * W₁ + β * M + a * V ≤
      (1 + (122 * C₈ + C₇ + 130) * δ) * k + (122 * C₈ + C₇ + 130) * w * κ ^ 2 * t * k +
        (R + C' + 1) * β * t ^ 2 * k + (R + C' + 1) * (H + β * H') := by
  have w1 : w * W₁ ≤ w * (2 * kw + (C₇ * κ ^ 2 * t * k + q * k + q * H)) :=
    mul_le_mul_of_nonneg_left (hW.trans hW₂) hw
  have w2 : w * kw ≤ 1 / 4 * kw := mul_le_mul_of_nonneg_right hw' hkw
  have w3 : w * (q * k) ≤ 1 * (δ * k) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hqδ hk) (by positivity) (by norm_num)
  have w4 : w * (q * H) ≤ 1 * (1 * H) :=
    mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hq1 hH) (by positivity) (by norm_num)
  have m1 : β * M ≤ β * (R * (t ^ 2 * k + H')) := mul_le_mul_of_nonneg_left hM hβ
  have v1 : a * V ≤ a * ((1 + C₈ * δ) * G + C₈ * δ * k + C' * H) := mul_le_mul_of_nonneg_left hV ha
  have v2 : a * (C₈ * δ * k) ≤ 1 * (C₈ * δ * k) := mul_le_mul_of_nonneg_right ha' (by positivity)
  have v3 : a * (C' * H) ≤ 1 * (C' * H) := mul_le_mul_of_nonneg_right ha' (by positivity)
  have v4 : (δ + C₈ * δ) * A ≤ (δ + C₈ * δ) * (121 * k) := mul_le_mul_of_nonneg_left hAk (by positivity)
  have p1 : 0 ≤ (122 * C₈ + 130) * (w * κ ^ 2 * t * k) := by positivity
  have p2 : 0 ≤ (C' + 1) * (β * t ^ 2 * k) := by positivity
  have p3 : 0 ≤ (C' + 1) * (β * H') := by positivity
  have p4 : 0 ≤ R * H := by positivity
  have p5 : 0 ≤ (C₇ + 8) * (δ * k) := by positivity
  subst hA
  linarith

section Meas

variable {L : ℕ} [NeZero L]

end Meas

section Sums

variable {L : ℕ} [NeZero L]

open Classical in
private lemma sharp_br_hops (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L)
    (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) (hg : ∀ Y, IsHoleFamily Y (g Y)) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    brF l v g - (1 - δ) * sharpK * brD b l v g + (1 - δ) * limitA * brG b l v g ≤ brKi l v g := by
  have h : ∀ Y : Finset (T3 L),
      ∫ ξ, freeE l v ξ (amplAt l v Y (g Y) ξ) ∂allMeasure (T3 L) (T3 L) -
          (1 - δ) * sharpK * ∫ ξ, dipE b l v Y ξ (amplAt l v Y (g Y) ξ) ∂allMeasure (T3 L) (T3 L) +
        (1 - δ) * limitA * ∫ ξ, gradM b l v Y (g Y) ξ ∂allMeasure (T3 L) (T3 L) ≤
      ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec (g Y) a x) else 0 := by
    intro Y
    obtain ⟨i1, i2, _, i4⟩ := sharp_prop_4_4 b l hb hl hL v Y (g Y) (hg Y) δ hδ hδ1
    rw [integral_sub i1 (i2.const_mul _), integral_const_mul] at i4
    exact i4
  have hs := Finset.sum_le_sum fun Y (_ : Y ∈ (Finset.univ : Finset (Finset (T3 L)))) => h Y
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  exact hs

private lemma sharp_br_dip (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L)
    (g : Finset (T3 L) → T3 L → Cfg (T3 L) → ℂ) (hg : ∀ Y, IsHoleFamily Y (g Y)) :
    brD b l v g ≤ 48 * brF l v g := by
  unfold brD brF
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Y _ => ?_
  obtain ⟨i1, i2, _, _⟩ := sharp_prop_4_4 b l hb hl hL v Y (g Y) (hg Y) 0 le_rfl zero_le_one
  rw [← integral_const_mul]
  exact integral_mono i2 (i1.const_mul _) fun ξ => dipE_le_freeE b l hb hL v Y ξ _

open Classical in
private lemma sharp_br_one (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L) (δ κ w β₁ : ℝ)
    (Y : Finset (T3 L)) (g : T3 L → Cfg (T3 L) → ℂ) (hg : IsHoleFamily Y g) :
    Integrable (fun ξ => freeE l v ξ (amplAt l v Y g ξ) - (1 - δ) * sharpK * dipE b l v Y ξ (amplAt l v Y g ξ) +
      w * (∑ a, ∑ x, if WeakB κ l v Y ξ a x then
        ‖amplAt l v Y g ξ (x + ee a) - bondPhase l v ξ a x * amplAt l v Y g ξ x‖ ^ 2 else 0) +
      β₁ * (∑ x, if Marked b κ l v Y ξ x then ‖amplAt l v Y g ξ x‖ ^ 2 else 0) +
      limitA * ∑ a, ∑ x, potV κ l v Y ξ a x * ‖amplAt l v Y g ξ x‖ ^ 2) (allMeasure (T3 L) (T3 L)) ∧
    ∫ ξ, (freeE l v ξ (amplAt l v Y g ξ) - (1 - δ) * sharpK * dipE b l v Y ξ (amplAt l v Y g ξ) +
      w * (∑ a, ∑ x, if WeakB κ l v Y ξ a x then
        ‖amplAt l v Y g ξ (x + ee a) - bondPhase l v ξ a x * amplAt l v Y g ξ x‖ ^ 2 else 0) +
      β₁ * (∑ x, if Marked b κ l v Y ξ x then ‖amplAt l v Y g ξ x‖ ^ 2 else 0) +
      limitA * ∑ a, ∑ x, potV κ l v Y ξ a x * ‖amplAt l v Y g ξ x‖ ^ 2) ∂allMeasure (T3 L) (T3 L) =
    ∫ ξ, freeE l v ξ (amplAt l v Y g ξ) ∂allMeasure (T3 L) (T3 L) -
      (1 - δ) * sharpK * ∫ ξ, dipE b l v Y ξ (amplAt l v Y g ξ) ∂allMeasure (T3 L) (T3 L) +
      w * (∑ a, ∑ x, ∫ ξ, (if WeakB κ l v Y ξ a x then
        ‖amplAt l v Y g ξ (x + ee a) - bondPhase l v ξ a x * amplAt l v Y g ξ x‖ ^ 2 else 0)
          ∂allMeasure (T3 L) (T3 L)) +
      β₁ * (∑ x, ∫ ξ, (if Marked b κ l v Y ξ x then ‖amplAt l v Y g ξ x‖ ^ 2 else 0) ∂allMeasure (T3 L) (T3 L)) +
      limitA * ∑ a, ∑ x, ∫ ξ, potV κ l v Y ξ a x * ‖amplAt l v Y g ξ x‖ ^ 2 ∂allMeasure (T3 L) (T3 L) := by
  obtain ⟨i1, i2, _, _⟩ := sharp_prop_4_4 b l hb hl hL v Y g hg 0 le_rfl zero_le_one
  have w0 := br_int_weak κ l v Y g hg
  have m0 := br_int_marked b κ l v Y g hg
  have p0 := integrable_potV κ l v Y g hg
  have w1 := fun a => integrable_finsetSum Finset.univ fun x _ => w0 a x
  have w2 := integrable_finsetSum Finset.univ fun a _ => w1 a
  have m1 := integrable_finsetSum Finset.univ fun x _ => m0 x
  have p1 := fun a => integrable_finsetSum Finset.univ fun x _ => p0 a x
  have p2 := integrable_finsetSum Finset.univ fun a _ => p1 a
  have j1 := br_sub i1 (i2.const_mul ((1 - δ) * sharpK))
  have j2 := br_add j1 (w2.const_mul w)
  have j3 := br_add j2 (m1.const_mul β₁)
  have j4 := br_add j3 (p2.const_mul limitA)
  refine ⟨j4, ?_⟩
  have ew := integral_finsetSum Finset.univ fun a _ => w1 a
  have ew' := fun a => integral_finsetSum Finset.univ fun x _ => w0 a x
  have em := integral_finsetSum Finset.univ fun x _ => m0 x
  have ep := integral_finsetSum Finset.univ fun a _ => p1 a
  have ep' := fun a => integral_finsetSum Finset.univ fun x _ => p0 a x
  rw [integral_add j3 (p2.const_mul limitA), integral_add j2 (m1.const_mul β₁), integral_add j1 (w2.const_mul w),
    integral_sub i1 (i2.const_mul ((1 - δ) * sharpK)), integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, ew, em, ep]
  simp only [ew', ep']

private lemma sharp_br_total (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T3 L) (δ κ w β₁ : ℝ)
    (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ) (hf : ∀ X, Dummy X (f X)) :
    Integrable (sharp_labelBracket b l v δ κ w β₁ sg f) (allMeasure (T3 L) (T3 L)) ∧
    ∫ ξ, sharp_labelBracket b l v δ κ w β₁ sg f ξ ∂allMeasure (T3 L) (T3 L) =
      brF l v (amp sg f) - (1 - δ) * sharpK * brD b l v (amp sg f) + w * brW κ l v (amp sg f) +
        β₁ * brM b κ l v (amp sg f) + limitA * brV κ l v (amp sg f) := by
  have h := fun Y : Finset (T3 L) => sharp_br_one b l hb hl hL v δ κ w β₁ Y (amp sg f Y) (amp_hole sg f hf Y)
  constructor
  · exact integrable_finsetSum Finset.univ fun Y _ => (h Y).1
  · refine (integral_finsetSum Finset.univ fun Y _ => (h Y).1).trans ?_
    rw [Finset.sum_congr rfl fun Y _ => (h Y).2, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    rfl

end Sums

theorem sharp_bracket_average (hloop : LoopBound 3) (htwo : TwoHoleBound 3) : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∀ b : ℕ, 1 ≤ b → ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ (l₀ : ℕ) (C' : ℝ), 0 < C' ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (sg : T3 L → T3 L → ℝ) (f : Finset (T3 L) → Cfg (T3 L) → ℂ),
      l₀ ≤ l → C * l ≤ L → 8 * b + 4 ≤ L → IsSignRule sg → (∀ X, Dummy X (f X)) → ∃ v : T3 L,
      ∀ w β₁ : ℝ, 0 ≤ w → w ≤ 1 / 4 → 0 ≤ β₁ →
        Integrable (sharp_labelBracket b l v δ κ w β₁ sg f) (allMeasure _ _) ∧
        ∫ ξ, sharp_labelBracket b l v δ κ w β₁ sg f ξ ∂allMeasure _ _ ≤
          (1 + C * δ) * kinSum sg f + C * w * κ ^ 2 * l * kinSum sg f + C' * β₁ * (l : ℝ) ^ 2 * kinSum sg f +
            C' * (1 / (l : ℝ) ^ 5 + β₁ / (l : ℝ) ^ 6) * holeSum sg f := by
  obtain ⟨C₇, hC₇, h7⟩ := prop_A_1 hloop htwo
  obtain ⟨C₈, hC₈, h8⟩ := prop_A_2 hloop htwo
  have hC1 : 1 ≤ 122 * C₈ + C₇ + 130 := by linarith
  have hC0 : 0 < 122 * C₈ + C₇ + 130 := by linarith
  refine ⟨122 * C₈ + C₇ + 130, hC1, fun δ hδ hδC b hb => ?_⟩
  have hδ8 : δ < 1 / C₈ := hδC.trans_le (one_div_le_one_div_of_le hC₈ (by linarith))
  have hδ1 : δ ≤ 1 := hδC.le.trans ((div_le_one hC0).2 hC1)
  obtain ⟨κ₈, hκ₈, h8⟩ := h8 δ hδ hδ8 b hb
  refine ⟨min κ₈ (min (1 / 8) (1 / (4 * (C₇ + 1)))), by positivity, fun κ hκ hκ₀ => ?_⟩
  have hκa : κ ≤ κ₈ := hκ₀.trans (min_le_left _ _)
  have hκb : κ ≤ 1 / 8 := hκ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκc : κ ≤ 1 / (4 * (C₇ + 1)) := hκ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCκ : C₇ * κ ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (C₇ + 1))).1 hκc
    linarith
  obtain ⟨l₈, C', hC', h8⟩ := h8 κ hκ hκa
  refine ⟨l₈ + 5 + ⌈4 / κ + 4 * C₇ / κ + C₇ + C₇ / δ⌉₊, C₇ / κ ^ 4 + C' + 1, by positivity, ?_⟩
  intro L _ l sg f hl hL hbL hsg hf
  have hl8 : l₈ ≤ l := by omega
  have hl5 : 5 ≤ l := by omega
  have hl1 : 1 ≤ l := by omega
  have hln : ⌈4 / κ + 4 * C₇ / κ + C₇ + C₇ / δ⌉₊ ≤ l := by omega
  have hlr : 4 / κ + 4 * C₇ / κ + C₇ + C₇ / δ ≤ (l : ℝ) := Nat.ceil_le.1 hln
  have ht1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have ht0 : (0 : ℝ) < (l : ℝ) := by linarith
  have x1 : 0 < 4 / κ := by positivity
  have x2 : 0 < 4 * C₇ / κ := by positivity
  have x3 : 0 < C₇ / δ := by positivity
  have hκl : 4 ≤ κ * (l : ℝ) := by
    have h4 : 4 / κ ≤ (l : ℝ) := by linarith
    have := (div_le_iff₀ hκ).1 h4
    linarith
  have hL7 : C₇ * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right (by linarith) ht0.le).trans hL
  have hL8 : C₈ * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right (by linarith) ht0.le).trans hL
  obtain ⟨v, hM, hW⟩ := h7 L l κ sg f hl5 hL7 hκ hκb hsg hf
  have hM' : brM b κ l v (amp sg f) ≤
      C₇ / κ ^ 4 * ((l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 6) := hM b
  have hW' : brW (2 * κ) l v (amp sg f) ≤ 2 * brKw l v (amp sg f) +
      C₇ / l * ((κ ^ 2 + 1 / (l : ℝ) ^ 3) * (l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 6) := hW
  rw [br_scale ht0] at hW'
  have hg : ∀ Y, IsHoleFamily Y (amp sg f Y) := amp_hole sg f hf
  have hk : 0 ≤ kinSum sg f := kinSum_nonneg sg f
  have hh : 0 ≤ holeSum sg f := holeSum_nonneg sg f
  have hkin := br_kin l v sg f
  have hkw := br_kw_nonneg l v (amp sg f)
  have hH5 : 0 ≤ holeSum sg f / (l : ℝ) ^ 5 := by positivity
  have hH6 : 0 ≤ holeSum sg f / (l : ℝ) ^ 6 := by positivity
  obtain ⟨q0, q1, q2, q3⟩ := br_small hC₇ hκ hδ ht1 (by linarith) (by linarith) (by linarith)

  have hweak : brW (2 * κ) l v (amp sg f) ≤ κ * l * kinSum sg f + holeSum sg f / (l : ℝ) ^ 5 :=
    br_weak_arith hκ ht0 hk (by
      have := sharp_br_hops b l hb hl1 hbL v (amp sg f) hg 1 zero_le_one le_rfl
      have hF := br_free_nonneg l v (amp sg f)
      rw [sub_self, zero_mul, zero_mul, zero_mul, zero_mul, sub_zero, add_zero] at this
      linarith) hH5 hκl hCκ q1 q3 hW'
  have hV : brV κ l v (amp sg f) ≤ (1 + C₈ * δ) * brG b l v (amp sg f) + C₈ * δ * kinSum sg f +
      C' / (l : ℝ) ^ 5 * holeSum sg f := h8 L l v sg f hl8 hL8 hsg hf hweak
  have hV' : brV κ l v (amp sg f) ≤ (1 + C₈ * δ) * brG b l v (amp sg f) + C₈ * δ * kinSum sg f +
      C' * (holeSum sg f / (l : ℝ) ^ 5) := by
    refine hV.trans (le_of_eq ?_)
    ring

  have hF := br_free_nonneg l v (amp sg f)
  have hF1 : brF l v (amp sg f) ≤ brKi l v (amp sg f) := by
    have := sharp_br_hops b l hb hl1 hbL v (amp sg f) hg 1 zero_le_one le_rfl
    rw [sub_self, zero_mul, zero_mul, zero_mul, zero_mul, sub_zero, add_zero] at this
    exact this
  have hF0 : brF l v (amp sg f) - sharpK * brD b l v (amp sg f) + limitA * brG b l v (amp sg f) ≤
      brKi l v (amp sg f) := by
    have := sharp_br_hops b l hb hl1 hbL v (amp sg f) hg 0 le_rfl zero_le_one
    rw [sub_zero, one_mul, one_mul] at this
    exact this
  have hD := sharp_br_dip b l hb hl1 hbL v (amp sg f) hg
  have hp0 : 0 ≤ sharpK := sharpK_pos.le
  have hp1 : sharpK ≤ (5/2) := sharpK_le
  have ha0 : 0 ≤ limitA := limitA_pos.le
  have ha1 : limitA ≤ 1 := limitA_le
  have hA : limitA * brG b l v (amp sg f) ≤ 121 * kinSum sg f :=
    sharp_br_grad_arith hp0 hp1 hF hk (by linarith) hF1 hD hF0
  have hE : brF l v (amp sg f) - (1 - δ) * sharpK * brD b l v (amp sg f) +
      (1 - δ) * (limitA * brG b l v (amp sg f)) ≤ brKi l v (amp sg f) := by
    have := sharp_br_hops b l hb hl1 hbL v (amp sg f) hg δ hδ.le hδ1
    rw [mul_assoc (1 - δ) limitA] at this
    exact this
  refine ⟨v, fun w β₁ hw hw' hβ => ?_⟩
  obtain ⟨t1, t2⟩ := sharp_br_total b l hb hl1 hbL v δ κ w β₁ sg f hf
  refine ⟨t1, ?_⟩
  have hfin := sharp_br_final_arith hC₇ hC₈ hC' hδ hw hw' hβ ha0 ha1 ht0 (by positivity : 0 < C₇ / κ ^ 4) hk hkin hkw hH5 hH6
    q0 q1 q2 rfl hA hE (br_weak_mono κ l v (amp sg f) hg) hW' hM' hV'
  rw [t2]
  refine hfin.trans (le_of_eq ?_)
  ring

end HubbardTexture
