-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardPlane.Body.Bracket
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardPlane.Body.Bracket
import all HubbardPlane.Body.Bracket
public import HubbardRegion.Plane.Flip.Hops
public import HubbardRegion.Plane.Tuning
import all HubbardDoping.Body.Bonds
import all HubbardDoping.Body.Reduce

/-! The coefficient-dependent estimates of HubbardPlane.Body.Bracket with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardPlane

variable [Tuning]

open HubbardDoping.Spin HubbardDoping.Body

open MeasureTheory

section Arith

private lemma sharp_br_A_arith {C C₈ C' δ ε l k ki G FD J h : ℝ}
    (hC : 3000 * (C₈ + 1) ≤ C) (hgap : (C₈+1)/(limitA-slopeA) ≤ C) (hC₈ : 0 < C₈) (hC' : 0 < C')
    (hδ : 0 < δ) (hδC : δ < 1 / C) (hε : 0 < ε) (hl : 0 < l)
    (hk : 0 ≤ k) (hki : ki ≤ k) (hG : 0 ≤ G) (hh : 0 ≤ h)
    (hFD : FD + (1 - δ) * limitA * G ≤ ki)
    (hJ : J ≤ (1 + C₈ * δ) * G + C₈ * δ * k + C' / l ^ 5 * h)
    (hC'l : C' / l ^ 5 ≤ δ * ε ^ 2) :
    FD + slopeA * J ≤ (1 + C * δ) * k + C * δ * ε ^ 2 * h := by
  have ha0 : 0 ≤ slopeA := slope_pos.le
  have ha01 : slopeA ≤ 1 := slope_one
  have hC0 : 0 < C := by linarith
  have hGcoef : slopeA * (1 + C₈ * δ) ≤ (1 - δ) * limitA := by
    have hC8δ : 0 ≤ C₈ * δ := by positivity
    have h0 := (div_le_iff₀ slope_gap).mp hgap
    have h1 : δ * C ≤ 1 := ((lt_div_iff₀ hC0).1 hδC).le
    linarith only [mul_le_mul_of_nonneg_left h0 hδ.le,
      mul_le_mul_of_nonneg_right h1 slope_gap.le,
      mul_le_mul_of_nonneg_right slope_one hC8δ,mul_le_mul_of_nonneg_right limitA_le hδ.le]
  have e1 : slopeA * J ≤ slopeA * ((1 + C₈ * δ) * G + C₈ * δ * k + C' / l ^ 5 * h) :=
    mul_le_mul_of_nonneg_left hJ ha0
  have e2 : slopeA * (1 + C₈ * δ) * G ≤ (1 - δ) * limitA * G :=
    mul_le_mul_of_nonneg_right hGcoef hG
  have e3 : slopeA * (C₈ * δ * k) ≤ C * δ * k := by
    have h1 : slopeA * C₈ ≤ C := by linarith [mul_le_mul_of_nonneg_right ha01 hC₈.le]
    have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ δ * k by positivity)
    linarith [show slopeA * (C₈ * δ * k) = slopeA * C₈ * (δ * k) by ring,
              show C * δ * k = C * (δ * k) by ring]
  have e4 : slopeA * (C' / l ^ 5 * h) ≤ C * δ * ε ^ 2 * h := by
    have h1 : C' / l ^ 5 * h ≤ δ * ε ^ 2 * h := mul_le_mul_of_nonneg_right hC'l hh
    have h2 : slopeA * (C' / l ^ 5 * h) ≤ 1 * (δ * ε ^ 2 * h) :=
      mul_le_mul ha01 h1 (by positivity) zero_le_one
    have h3 : 1 ≤ C := by linarith
    have h4 : 1 * (δ * ε ^ 2 * h) ≤ C * (δ * ε ^ 2 * h) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith [show C * δ * ε ^ 2 * h = C * (δ * ε ^ 2 * h) by ring]
  linarith [show slopeA * ((1 + C₈ * δ) * G + C₈ * δ * k + C' / l ^ 5 * h) =
      slopeA * (1 + C₈ * δ) * G + slopeA * (C₈ * δ * k) + slopeA * (C' / l ^ 5 * h) by ring]

end Arith

variable {L : ℕ} [NeZero L]

def sharp_energyA (b l : ℕ) (v : T2 L) (δ κ : ℝ) (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (ξ : T2 L → Label (T2 L)) : ℝ :=
  ∑ Y : Finset (T2 L), (freeE l v ξ (amplAt l v Y (amp sg f Y) ξ) - (1 - δ) * sharpK * dipE b l v Y ξ (amplAt l v Y (amp sg f Y) ξ) +
    slopeA * jumpSum κ l v Y ξ (amplAt l v Y (amp sg f Y) ξ) (nAmp l v Y (amp sg f Y) ξ))

section Meas

end Meas

section Sums

private def sharp_brFD (b l : ℕ) (v : T2 L) (δ : ℝ) (g : Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ) : ℝ :=
  ∑ Y : Finset (T2 L), ∫ ξ, (freeE l v ξ (amplAt l v Y (g Y) ξ) -
    (1 - δ) * sharpK * dipE b l v Y ξ (amplAt l v Y (g Y) ξ)) ∂allMeasure (T2 L) (T2 L)

private lemma sharp_br_hops (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T2 L)
    (g : Finset (T2 L) → T2 L → Cfg (T2 L) → ℂ) (hg : ∀ Y, IsHoleFamily Y (g Y)) (δ : ℝ) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    sharp_brFD b l v δ g + (1 - δ) * limitA * brG b l v g ≤ brKi l v g := by
  have h : ∀ Y : Finset (T2 L),
      ∫ ξ, (freeE l v ξ (amplAt l v Y (g Y) ξ) - (1 - δ) * sharpK * dipE b l v Y ξ (amplAt l v Y (g Y) ξ))
        ∂allMeasure (T2 L) (T2 L) +
      (1 - δ) * limitA * ∫ ξ, gradM b l v Y (g Y) ξ ∂allMeasure (T2 L) (T2 L) ≤
      ∑ a, ∑ x, if cellIdx l v x = cellIdx l v (x + ee a) then sqn (hopVec (g Y) a x) else 0 :=
    fun Y => (sharp_prop_4_3 b l hb hl hL v Y (g Y) (hg Y) δ hδ hδ1).2.2.2
  have hs := Finset.sum_le_sum fun Y (_ : Y ∈ (Finset.univ : Finset (Finset (T2 L)))) => h Y
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  exact hs

private lemma sharp_br_energyA_total (b l : ℕ) (hb : 1 ≤ b) (hl : 1 ≤ l) (hL : 8 * b + 4 ≤ L) (v : T2 L) (δ κ : ℝ)
    (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (hf : ∀ X, Dummy X (f X))
    (hj : ∀ Y a x, Integrable (fun ξ => jumpE κ l v Y (amp sg f Y) ξ a x) (allMeasure (T2 L) (T2 L))) :
    Integrable (sharp_energyA b l v δ κ sg f) (allMeasure (T2 L) (T2 L)) ∧
    ∫ ξ, sharp_energyA b l v δ κ sg f ξ ∂allMeasure (T2 L) (T2 L) =
      sharp_brFD b l v δ (amp sg f) + slopeA * brJ κ l v (amp sg f) := by
  have hg : ∀ Y, IsHoleFamily Y (amp sg f Y) := HubbardDoping.Body.reduction_amp_hole sg f hf
  have hY : ∀ Y : Finset (T2 L),
      Integrable (fun ξ => freeE l v ξ (amplAt l v Y (amp sg f Y) ξ) -
          (1 - δ) * sharpK * dipE b l v Y ξ (amplAt l v Y (amp sg f Y) ξ) +
        slopeA * jumpSum κ l v Y ξ (amplAt l v Y (amp sg f Y) ξ) (nAmp l v Y (amp sg f Y) ξ))
        (allMeasure (T2 L) (T2 L)) ∧
      ∫ ξ, (freeE l v ξ (amplAt l v Y (amp sg f Y) ξ) -
          (1 - δ) * sharpK * dipE b l v Y ξ (amplAt l v Y (amp sg f Y) ξ) +
        slopeA * jumpSum κ l v Y ξ (amplAt l v Y (amp sg f Y) ξ) (nAmp l v Y (amp sg f Y) ξ))
        ∂allMeasure (T2 L) (T2 L) =
      ∫ ξ, (freeE l v ξ (amplAt l v Y (amp sg f Y) ξ) -
          (1 - δ) * sharpK * dipE b l v Y ξ (amplAt l v Y (amp sg f Y) ξ)) ∂allMeasure (T2 L) (T2 L) +
        slopeA * ∑ a, ∑ x, ∫ ξ, jumpE κ l v Y (amp sg f Y) ξ a x ∂allMeasure (T2 L) (T2 L) := by
    intro Y
    obtain ⟨i1, i2, _, _⟩ := sharp_prop_4_3 b l hb hl hL v Y (amp sg f Y) (hg Y) 0 le_rfl zero_le_one
    have hfd := br_sub i1 (i2.const_mul ((1 - δ) * sharpK))
    have hj1 : ∀ a, Integrable (fun ξ => ∑ x, jumpE κ l v Y (amp sg f Y) ξ a x) (allMeasure (T2 L) (T2 L)) :=
      fun a => integrable_finsetSum Finset.univ fun x _ => hj Y a x
    have hj2 : Integrable (fun ξ => ∑ a, ∑ x, jumpE κ l v Y (amp sg f Y) ξ a x) (allMeasure (T2 L) (T2 L)) :=
      integrable_finsetSum Finset.univ fun a _ => hj1 a
    have hjeq : (fun ξ => jumpSum κ l v Y ξ (amplAt l v Y (amp sg f Y) ξ) (nAmp l v Y (amp sg f Y) ξ)) =
        fun ξ => ∑ a, ∑ x, jumpE κ l v Y (amp sg f Y) ξ a x :=
      funext fun ξ => br_jumpSum_eq κ l v Y (amp sg f Y) ξ
    have hj3 : Integrable (fun ξ => jumpSum κ l v Y ξ (amplAt l v Y (amp sg f Y) ξ) (nAmp l v Y (amp sg f Y) ξ))
        (allMeasure (T2 L) (T2 L)) := hjeq ▸ hj2
    refine ⟨br_add hfd (hj3.const_mul slopeA), ?_⟩
    have hjint : ∫ ξ, jumpSum κ l v Y ξ (amplAt l v Y (amp sg f Y) ξ) (nAmp l v Y (amp sg f Y) ξ)
        ∂allMeasure (T2 L) (T2 L) =
        ∑ a, ∑ x, ∫ ξ, jumpE κ l v Y (amp sg f Y) ξ a x ∂allMeasure (T2 L) (T2 L) := by
      simp_rw [br_jumpSum_eq]
      rw [integral_finsetSum Finset.univ fun a _ => hj1 a]
      exact Finset.sum_congr rfl fun a _ => integral_finsetSum Finset.univ fun x _ => hj Y a x
    rw [integral_add hfd (hj3.const_mul slopeA), integral_const_mul, hjint]
  constructor
  · exact integrable_finsetSum Finset.univ fun Y _ => (hY Y).1
  · refine (integral_finsetSum Finset.univ fun Y _ => (hY Y).1).trans ?_
    rw [Finset.sum_congr rfl fun Y _ => (hY Y).2, Finset.sum_add_distrib, ← Finset.mul_sum]
    rfl

end Sums


lemma scale_aspect (D a l₀ : ℝ) (hD : 1 ≤ D) (ha : 0 < a) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ l : ℕ, 1 ≤ l ∧ l₀ ≤ l ∧ D * ε * (l : ℝ) ^ 2 ≤ 1 ∧ D * ε * l ≤ 1 ∧
      D / (l : ℝ) ^ 3 ≤ 1 * ε ∧ D / (l : ℝ) ^ 5 ≤ 1 * ε ^ 2 ∧
      ∀ L : ℝ, a / ε ≤ L → D * l ≤ L ∧ l₀ ≤ L := by
  let D' := max D (D/a)
  have h1 : D ≤ D' := le_max_left _ _
  have h2 : D ≤ D'*a := (div_le_iff₀ ha).mp (le_max_right _ _)
  obtain ⟨ε₀,_,he,_,hs⟩ := scale_choice D' 1 l₀ (by linarith) one_pos
  refine ⟨ε₀,he,fun ε hε hh => ?_⟩
  obtain ⟨l,hl,hl',h3,h4,h5,h6,_⟩ := hs ε hε hh
  refine ⟨l,hl,hl',le_trans ?_ h3,le_trans ?_ h4,le_trans ?_ h5,le_trans ?_ h6,?_⟩
  · gcongr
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

theorem sharp_bracket_average (hloop : LoopBound 2) (htwo : TwoHoleBound 2) : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C →
    ∀ (b : ℕ) (D c a : ℝ), 1 ≤ b → 1 ≤ D → 0 < c → 0 < a → ∃ κ ε₀ : ℝ, 0 < κ ∧ κ ≤ δ ^ 2 ∧ 0 < ε₀ ∧
    ∀ (ε : ℝ) (L : ℕ) [NeZero L] (sg : T2 L → T2 L → ℝ) (f : Finset (T2 L) → Cfg (T2 L) → ℂ) (s₀ : ℕ), 0 < ε → ε ≤ ε₀ → a / ε ≤ L →
      c / ε ≤ s₀ → IsSignRule sg → (∀ X, Dummy X (f X)) →
      ∃ (l : ℕ) (v : T2 L) (w β₁ : ℝ), D ≤ l ∧ D * l ≤ L ∧ (l : ℝ) / δ ^ 4 ≤ s₀ ∧ 1 / δ ^ 3 ≤ w * l ∧ 0 < w ∧ 0 < β₁ ∧ 1 ≤ δ * β₁ * s₀ ∧
        Integrable (sharp_energyA b l v δ κ sg f) (allMeasure _ _) ∧ Integrable (energyB b l v κ w β₁ sg f) (allMeasure _ _) ∧
        Integrable (energyC l s₀ v κ sg f) (allMeasure _ _) ∧
        ∫ ξ, sharp_energyA b l v δ κ sg f ξ ∂allMeasure _ _ ≤ (1 + C * δ) * kinSum sg f + C * δ * ε ^ 2 * holeSum sg f ∧
        δ * ∫ ξ, energyB b l v κ w β₁ sg f ξ ∂allMeasure _ _ ≤ C * δ * (kinSum sg f + ε ^ 2 * holeSum sg f) ∧
        D * ∫ ξ, energyC l s₀ v κ sg f ξ ∂allMeasure _ _ ≤ C * δ * (kinSum sg f + ε ^ 2 * holeSum sg f) := by
  obtain ⟨C₈, hC₈, h8⟩ := prop_A_2 hloop htwo
  obtain ⟨C₆, hC₆, h6⟩ := prop_A_1 hloop htwo
  obtain ⟨C₇, hC₇, h7⟩ := noise_weak hloop htwo
  obtain ⟨C₉, hC₉, h9⟩ := noise_total
  let C : ℝ := max (3000 * (C₈ + 1) * (C₆ + 1)) ((C₈+1)/(limitA-slopeA))
  have hC_base : 3000 * (C₈ + 1) * (C₆ + 1) ≤ C := le_max_left _ _
  have hgap : (C₈+1)/(limitA-slopeA) ≤ C := le_max_right _ _
  have hC1 : 1 ≤ C := by nlinarith
  have hC0 : 0 < C := by linarith
  have hC_A : 3000 * (C₈ + 1) ≤ C := by nlinarith
  have hC_B : C₆ + 3 ≤ C := by nlinarith
  refine ⟨C, hC1, fun δ hδ hδC b D c a hb hD hc ha => ?_⟩
  have hδ8 : δ < 1 / C₈ := hδC.trans_le (one_div_le_one_div_of_le hC₈ (by nlinarith))
  have hδ1 : δ ≤ 1 := hδC.le.trans ((div_le_one hC0).2 hC1)
  obtain ⟨κ₀, hκ₀, h8⟩ := h8 δ hδ hδ8 b hb
  let κ : ℝ := min κ₀ (min (δ ^ 2) (min (1 / 8) (1 / (8 * (C₆ + 1)))))
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hκ_0 : κ ≤ κ₀ := min_le_left _ _
  have hκδ : κ ≤ δ ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hκ8 : κ ≤ 1 / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκ6 : κ ≤ 1 / (8 * (C₆ + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC₆κ : C₆ * κ ≤ 1 / 8 := by
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (C₆ + 1))).1 hκ6
    linarith
  obtain ⟨l₈, C', hC', h8⟩ := h8 κ hκ hκ_0
  have hD0 : 0 < D := by linarith
  have p1 : 0 < 1 / (c * δ ^ 4) := by positivity
  have p2 : 0 < C₆ / (c * δ * κ ^ 4) := by positivity
  have p3 : 0 < 2 * D * C₉ / (c * δ) := by positivity
  have p4 : 0 < C' / δ := by positivity
  have p5 : 0 < C₆ / δ ^ 3 := by positivity
  have p6 : 0 < 2 * D * C₆ * C₇ / δ := by positivity
  have q1 : 0 < 8 / κ := by positivity
  have q2 : 0 < 4 * C₆ / κ := by positivity
  have q3 : 0 < 2 / δ ^ 3 := by positivity
  have q4 : 0 < D * (C₉ + C₆ * C₇) / δ := by positivity
  have q5 : (0 : ℝ) ≤ (8 * b + 4 : ℕ) := Nat.cast_nonneg _
  have q6 : (0 : ℝ) ≤ (l₈ : ℕ) := Nat.cast_nonneg _
  let Dstar : ℝ := D + C₈ + C₆ + C₇ + 4 + 1 / (c * δ ^ 4) + C₆ / (c * δ * κ ^ 4) +
    2 * D * C₉ / (c * δ) + C' / δ + C₆ / δ ^ 3 + 2 * D * C₆ * C₇ / δ
  let l0star : ℝ := D + (8 * b + 4 : ℕ) + (l₈ : ℕ) + 5 + 8 / κ + 4 * C₆ / κ + C₆ +
    2 / δ ^ 3 + C₆ / δ ^ 3 + D * (C₉ + C₆ * C₇) / δ
  have hDstar_eq : Dstar = D + C₈ + C₆ + C₇ + 4 + 1 / (c * δ ^ 4) + C₆ / (c * δ * κ ^ 4) +
    2 * D * C₉ / (c * δ) + C' / δ + C₆ / δ ^ 3 + 2 * D * C₆ * C₇ / δ := rfl
  have hl0star_eq : l0star = D + (8 * b + 4 : ℕ) + (l₈ : ℕ) + 5 + 8 / κ + 4 * C₆ / κ + C₆ +
    2 / δ ^ 3 + C₆ / δ ^ 3 + D * (C₉ + C₆ * C₇) / δ := rfl
  have hDstar_pos : 0 < Dstar := by linarith
  obtain ⟨ε₀,hε₀,hsc⟩ := scale_aspect Dstar a l0star (by linarith) ha
  refine ⟨κ, ε₀, hκ, hκδ, hε₀, fun ε L _ sg f s₀ hε hεle hL hcs₀ hsg hf => ?_⟩
  obtain ⟨l, hl1, hl0, hS3, hS4, hS5, hS6, hSL⟩ := hsc ε hε hεle
  rw [one_mul] at hS5 hS6
  obtain ⟨hDLstar, hl0L⟩ := hSL (L : ℝ) hL
  have ht1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl1
  have ht0 : (0 : ℝ) < (l : ℝ) := by linarith
  have hl5 : 5 ≤ l := Nat.cast_le.1 (by push_cast; linarith : ((5 : ℕ) : ℝ) ≤ (l : ℝ))
  have hl8 : l₈ ≤ l := Nat.cast_le.1 (by linarith : (l₈ : ℝ) ≤ (l : ℝ))
  have hbL : 8 * b + 4 ≤ L := Nat.cast_le.1 (by linarith : ((8 * b + 4 : ℕ) : ℝ) ≤ (L : ℝ))
  have h4L : 4 * l ≤ L := Nat.cast_le.1 (by
    have h4D : (4 : ℝ) ≤ Dstar := by linarith
    have := mul_le_mul_of_nonneg_right h4D ht0.le
    push_cast
    linarith : ((4 * l : ℕ) : ℝ) ≤ (L : ℝ))
  have hDL : D * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right (by linarith : D ≤ Dstar) ht0.le).trans hDLstar
  have hL6 : C₆ * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right (by linarith : C₆ ≤ Dstar) ht0.le).trans hDLstar
  have hL7 : C₇ * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right (by linarith : C₇ ≤ Dstar) ht0.le).trans hDLstar
  have hL8 : C₈ * (l : ℝ) ≤ (L : ℝ) := (mul_le_mul_of_nonneg_right (by linarith : C₈ ≤ Dstar) ht0.le).trans hDLstar
  obtain ⟨h7_int, h7_sum⟩ := h7 L l κ sg f hl5 hL7 hκ hκ8 hsg hf
  obtain ⟨v, hM_all, hW2, hEv⟩ := h6 L l κ sg f (fun v => brRawWeakSum κ l v sg f)
    (C₇ * (kinSum sg f / l + holeSum sg f / (l : ℝ) ^ 5)) hl5 hL6 hκ hκ8 hsg hf
    (fun v => br_rawWeakSum_nonneg κ l v sg f) h7_sum
  have hg : ∀ Y, IsHoleFamily Y (amp sg f Y) := HubbardDoping.Body.reduction_amp_hole sg f hf
  have hk : 0 ≤ kinSum sg f := HubbardDoping.Body.reduction_kin_nonneg sg f
  have hh : 0 ≤ holeSum sg f := HubbardDoping.Body.reduction_hole_nonneg sg f
  have hkin := br_kin l v sg f
  have hki0 := br_ki_nonneg l v (amp sg f)
  have hkw0 := br_kw_nonneg l v (amp sg f)
  have hki_le : brKi l v (amp sg f) ≤ kinSum sg f := by linarith
  have hkw_le : brKw l v (amp sg f) ≤ kinSum sg f := by linarith
  have hM' : brM b κ l v (amp sg f) ≤
      C₆ / κ ^ 4 * ((l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4) := hM_all b
  have hW2' : brW (2 * κ) l v (amp sg f) ≤ 2 * brKw l v (amp sg f) +
      (C₆ * κ ^ 2 * l * kinSum sg f + C₆ / l * kinSum sg f + C₆ / l * (holeSum sg f / (l : ℝ) ^ 4)) := by
    have h0 : brW (2 * κ) l v (amp sg f) ≤ 2 * brKw l v (amp sg f) +
        C₆ / l * ((κ ^ 2 + 1 / (l : ℝ) ^ 2) * (l : ℝ) ^ 2 * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4) := hW2
    rw [br_scale ht0] at h0
    exact h0
  have hweak : brW (2 * κ) l v (amp sg f) ≤ κ * l * kinSum sg f + holeSum sg f / (l : ℝ) ^ 4 :=
    br_weak_arith hC₆ hκ ht1 hk hkw_le hh (by linarith) hC₆κ (by linarith) (by linarith) hW2'
  obtain ⟨h8_int, h8_bound⟩ := h8 L l v sg f hl8 hL8 hsg hf hweak
  obtain ⟨h9_intS, h9_S, h9_intF, h9_F⟩ := h9 L l v sg f hl5 h4L hf
  let w : ℝ := 1 / (δ ^ 3 * (l : ℝ))
  let β₁ : ℝ := κ ^ 4 / (C₆ * (l : ℝ) ^ 2)
  obtain ⟨hA_int, hA_eq⟩ := sharp_br_energyA_total b l hb hl1 hbL v δ κ sg f hf h8_int
  obtain ⟨hB_int, hB_eq⟩ := br_energyB_total b l v κ w β₁ sg f hf
  obtain ⟨hC_int, hC_eq⟩ := br_energyC_total l s₀ v κ sg f h9_intS h9_intF (h7_int v)
  have hA_bound : ∫ ξ, sharp_energyA b l v δ κ sg f ξ ∂allMeasure _ _ ≤
      (1 + C * δ) * kinSum sg f + C * δ * ε ^ 2 * holeSum sg f := by
    rw [hA_eq]
    have hFD := sharp_br_hops b l hb hl1 hbL v (amp sg f) hg δ hδ.le hδ1
    have hG0 := br_G_nonneg b l v (amp sg f)
    have hC'l : C' / (l : ℝ) ^ 5 ≤ δ * ε ^ 2 := by
      have h1 : C' / δ / (l : ℝ) ^ 5 ≤ ε ^ 2 :=
        (div_le_div_of_nonneg_right (by linarith : C' / δ ≤ Dstar) (by positivity)).trans hS6
      have h2 := mul_le_mul_of_nonneg_left h1 hδ.le
      have h3 : δ * (C' / δ / (l : ℝ) ^ 5) = C' / (l : ℝ) ^ 5 := by field_simp
      linarith
    exact sharp_br_A_arith hC_A hgap hC₈ hC' hδ hδC hε ht0 hk hki_le hG0 hh hFD h8_bound hC'l
  have hB_bound : δ * ∫ ξ, energyB b l v κ w β₁ sg f ξ ∂allMeasure _ _ ≤
      C * δ * (kinSum sg f + ε ^ 2 * holeSum sg f) := by
    rw [hB_eq]
    have h1l5 : 1 / (l : ℝ) ^ 5 ≤ ε ^ 2 :=
      (div_le_div_of_nonneg_right (by linarith : (1 : ℝ) ≤ Dstar) (by positivity)).trans hS6
    have hC6l5 : C₆ / δ ^ 3 / (l : ℝ) ^ 5 ≤ ε ^ 2 :=
      (div_le_div_of_nonneg_right (by linarith : C₆ / δ ^ 3 ≤ Dstar) (by positivity)).trans hS6
    exact br_B_arith hC_B hC₆ hδ hδ1 hκ hκδ hε ht1 hk hkw_le hh (by linarith) (by linarith)
      h1l5 hC6l5 (br_weak_mono κ l v (amp sg f) hg) hW2' hM'
  have hC_bound : D * ∫ ξ, energyC l s₀ v κ sg f ξ ∂allMeasure _ _ ≤
      C * δ * (kinSum sg f + ε ^ 2 * holeSum sg f) := by
    rw [hC_eq]
    have hl3 : 2 * D * C₉ / (c * δ) / (l : ℝ) ^ 3 ≤ ε :=
      (div_le_div_of_nonneg_right (by linarith : 2 * D * C₉ / (c * δ) ≤ Dstar) (by positivity)).trans hS5
    have hl5 : 2 * D * C₆ * C₇ / δ / (l : ℝ) ^ 5 ≤ ε ^ 2 :=
      (div_le_div_of_nonneg_right (by linarith : 2 * D * C₆ * C₇ / δ ≤ Dstar) (by positivity)).trans hS6
    exact br_C_arith hC1 hC₆ hC₇ hC₉ hD hc hδ hε ht1 hcs₀ hk hh h9_S h9_F hEv
      (by linarith) hl3 hl5
  refine ⟨l, v, w, β₁, by linarith, hDL, br_s0_ge hc hδ hε ht0 (by linarith) hS4 hcs₀,
    le_of_eq (by dsimp only [w]; field_simp), by dsimp only [w]; positivity,
    by dsimp only [β₁]; positivity, br_beta_s0 hC₆ hc hδ hκ hε ht0 (by linarith) hS3 hcs₀,
    hA_int, hB_int, hC_int, hA_bound, hB_bound, hC_bound⟩

end HubbardPlane
