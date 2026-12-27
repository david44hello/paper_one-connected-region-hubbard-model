-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardPlane.Body.OneBody
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardPlane.Body.OneBody
import all HubbardPlane.Body.OneBody
public import HubbardRegion.Plane.Body.FlipStep
public import HubbardRegion.Plane.Body.Lines
public import HubbardRegion.Plane.Body.TorForm

/-! The coefficient-dependent estimates of HubbardPlane.Body.OneBody with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardPlane

variable [Tuning]

open HubbardDoping.Spin HubbardDoping.Body

theorem sharp_one_body : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → δ < 1 / C → ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ A : ℝ, 1 ≤ A →
    ∃ (b : ℕ) (D : ℝ), 1 ≤ b ∧ 1 ≤ D ∧
    ∀ (ε κ w β₁ : ℝ) (s₀ l L : ℕ) [NeZero L] (v : T2 L) (Y : Finset (T2 L)) (ω : T2 L → Label (T2 L)) (β : T2 L → ℂ)
      (N : T2 L → T2 L → ℂ),
      0 < ε → D * ε ^ 2 ≤ 1 → 1 ≤ s₀ → 1 / (s₀ : ℝ) ^ 2 ≤ A * ε ^ 2 → 2 ^ (n₀ + 3) * s₀ ≤ L → 0 < κ → κ ≤ δ ^ 2 → D ≤ l → D * l ≤ L →
      (l : ℝ) / δ ^ 4 ≤ s₀ → 1 / δ ^ 3 ≤ w * l → 0 < w → 0 < β₁ → 1 ≤ δ * β₁ * s₀ →
      (∀ x, Flipped l v ω x → β x = 0) → (∀ I x, Flipped l v ω x → N I x = 0) →
      δ / 4 * freeE l v ω β ≤ freeE l v ω β - (1 - δ) * sharpK * dipE b l v Y ω β ∧
      sharp_torQbar δ n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * β x) ≤
        (1 + C * δ) * (freeE l v ω β - (1 - δ) * sharpK * dipE b l v Y ω β + slopeA * jumpSum κ l v Y ω β N) +
          C * δ * (w * weakSum κ l v Y ω β + β₁ * markSum b κ l v Y ω β + ε ^ 2 * ∑ x, ‖β x‖ ^ 2) +
          D * (rawSize l v Y ω N / ((s₀ : ℝ) * l) + rawFree l v Y ω N + rawWeak κ l v Y ω N / l) := by
  obtain ⟨c, hc1, h93⟩ := sharp_prop_A_3
  have hc0 : 0 < c := by linarith
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 100 * c := ⟨_, rfl⟩
  have hC1 : 1 ≤ C := by linarith
  refine ⟨C, hC1, ?_⟩
  intro δ hδ hδC
  have hδc : δ < 1 / c := hδC.trans_le (one_div_le_one_div_of_le hc0 (by linarith))
  have hδ100 : δ < 1 / 100 := hδC.trans_le (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hδ8 : δ < 1 / 8 := by linarith
  have hδ2_8 : δ ^ 2 < 1 / 8 := by nlinarith
  have hδ2_half : δ ^ 2 ≤ 1 / 2 := by nlinarith
  obtain ⟨b₀, hb₀⟩ := sharp_lemma_4_2 (δ ^ 2) (by positivity) hδ2_8
  let n₀ : ℕ := max 1 ⌈1 / δ ^ 3⌉₊
  have hn₀ : 1 ≤ n₀ := le_max_left _ _
  have hn₀' : 1 / δ ^ 3 ≤ (n₀ : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _))
  refine ⟨n₀, hn₀, ?_⟩
  intro A hA
  have hA0 : 0 < A := by linarith
  obtain ⟨b, hb₀', hb1, hbA⟩ : ∃ b : ℕ, b₀ ≤ b ∧ 1 ≤ b ∧ 8 * (1 + 1 / δ) * A * δ ≤ (b : ℝ) := by
    refine ⟨max b₀ (max 1 ⌈8 * (1 + 1 / δ) * A * δ⌉₊), le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _), ?_⟩
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (le_max_right 1 ⌈8 * (1 + 1 / δ) * A * δ⌉₊).trans (le_max_right b₀ _)
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
  obtain ⟨Cb, hCb, h52⟩ := hb₀ b hb₀'
  obtain ⟨P, hP, hjump⟩ := jump_step b hb1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 5 + (8 * (b : ℝ) + 4) + 128 * (1 + 1 / δ) * A * Cb / δ ^ 2 +
      16 * (P * (1 + 1 / δ) * (1 + Cb)) / δ ^ 2 + 24 * c / δ ^ 2 +
      (2 * c / δ ^ 2 * (8 * Cb + 4) + 2 * (P * (1 + 1 / δ) * (1 + Cb))) := ⟨_, rfl⟩
  have t1 : (0 : ℝ) < 8 * (b : ℝ) + 4 := by positivity
  have t2 : (0 : ℝ) < 128 * (1 + 1 / δ) * A * Cb / δ ^ 2 := by positivity
  have t3 : (0 : ℝ) < 16 * (P * (1 + 1 / δ) * (1 + Cb)) / δ ^ 2 := by positivity
  have t4 : (0 : ℝ) < 24 * c / δ ^ 2 := by positivity
  have t5 : (0 : ℝ) < 2 * c / δ ^ 2 * (8 * Cb + 4) + 2 * (P * (1 + 1 / δ) * (1 + Cb)) := by positivity
  have hD5 : 5 ≤ D := by linarith
  have hD1 : 1 ≤ D := by linarith
  have hDb : 8 * (b : ℝ) + 4 ≤ D := by linarith
  have hDε : 128 * (1 + 1 / δ) * A * Cb / δ ^ 2 ≤ D := by linarith
  have hDE : 16 * (P * (1 + 1 / δ) * (1 + Cb)) / δ ^ 2 ≤ D := by linarith
  have hDS : 24 * c / δ ^ 2 ≤ D := by linarith
  have hDF : 2 * c / δ ^ 2 * (8 * Cb + 4) + 2 * (P * (1 + 1 / δ) * (1 + Cb)) ≤ D := by linarith
  clear hD t1 t2 t3 t4 t5
  refine ⟨b, D, hb1, hD1, ?_⟩
  intro ε κ w β₁ s₀ l L _ v Y ω β N hε hDε2 hs₀ hsA hL hκ hκδ hDl hDlL hls₀ hwl hw hβ₁ hβs hβ hN
  have hl5_real : (5 : ℝ) ≤ (l : ℝ) := by linarith
  have hl5 : 5 ≤ l := by exact_mod_cast hl5_real
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by linarith
  have h2lL : 2 * l ≤ L := by
    have h1 : ((2 * l : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast
      have : 2 * (l : ℝ) ≤ D * (l : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg l)
      linarith
    exact_mod_cast h1
  have h8bL : 8 * b + 4 ≤ L := by
    have h1 : ((8 * b + 4 : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast
      have : D ≤ D * (l : ℝ) := le_mul_of_one_le_right (by linarith) hl1
      linarith
    exact_mod_cast h1
  have hκ8 : κ ≤ 1 / 8 := by linarith

  obtain ⟨M, hMnear, hMest⟩ := h52 L l v Y ω h8bL
  have hFM : FlipMap (δ ^ 2) b Cb l v Y ω M :=
    by
      refine ⟨hMnear,fun β' hβ' => ?_,fun β' hβ' => (hMest β' hβ').2⟩
      have hn : 0 ≤ dipE b l v Y ω β' := Finset.sum_nonneg fun _ _ => by
        split_ifs
        · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
        exact le_rfl
      have hk : kap0 ≤ sharpK := by
        rw [sharpK,le_div_iff₀ (by linarith [Real.pi_gt_three])]
        unfold kap0
        linarith [Real.pi_lt_d4]
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hk (by linarith)) hn)).trans (hMest β' hβ').1
  let g : T2 L → ℂ := M β
  let N' : T2 L → T2 L → ℂ := fun I => M (N I)
  have hEn := freeE_nonneg l v ω β
  have hfree := sharp_free_arith hδ hδ8 hEn (hMest β hβ).1

  have hdrop : ∀ a x, DropB κ l v Y ω a x → ¬StarB b l v Y ω a x →
      (g x = 0 ∨ Marked b κ l v Y ω x) ∧ (g (x + ee a) = 0 ∨ Marked b κ l v Y ω (x + ee a)) := by
    intro a x hd hns
    have hds : DropS b κ l v Y ω a x :=
      ⟨hd, fun h => hns (Or.inr (Or.inl h)), fun h => hns (Or.inr (Or.inr h))⟩
    constructor
    · by_cases hx0 : g x = 0
      · exact Or.inl hx0
      · exact Or.inr (drop_end b hb1 κ l v Y ω β g hβ (hFM.near β) a x (Or.inl hds) hx0).1
    · by_cases hx1 : g (x + ee a) = 0
      · exact Or.inl hx1
      · have hds' : DropS b κ l v Y ω a (x + ee a - ee a) := by rwa [add_sub_cancel_right]
        exact Or.inr (drop_end b hb1 κ l v Y ω β g hβ (hFM.near β) a (x + ee a) (Or.inr hds') hx1).1
  have hlines := h93 δ hδ hδc L n₀ s₀ b l κ w β₁ v Y ω g N' hb1 hn₀' hl5 hκ hκδ hls₀ hL hwl hw hβ₁ hβs hdrop

  have hQ' : sharp_torQbar δ n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * g x) ≤
      (1 + c * δ) * (freeStarE b l v Y ω g + slopeA * jumpSum κ l v Y ω g N') +
        c * δ * (w * weakSum κ l v Y ω β + β₁ * markSum b κ l v Y ω β) + c / δ ^ 2 * noiseSum b κ l s₀ v Y ω N' := by
    have hweak := weakSum_eq b hb1 κ l v Y ω β g (hFM.near β)
    have hmark := markSum_le b hb1 κ l v Y ω β g hβ (hFM.near β)
    have hRle : w * weakSum κ l v Y ω g + β₁ * markSum b κ l v Y ω g ≤
        w * weakSum κ l v Y ω β + β₁ * markSum b κ l v Y ω β := by
      rw [hweak]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hmark hβ₁.le)
    have hRle' := mul_le_mul_of_nonneg_left hRle (by positivity : 0 ≤ c * δ)
    linarith

  have hJ' : jumpSum κ l v Y ω g N' ≤ (1 + 33 * δ) * jumpSum κ l v Y ω β N +
      δ ^ 2 / 16 * freeE l v ω β + P * (1 + 1 / δ) * (1 + Cb) * rawFree l v Y ω N := by
    have hJstep := hjump δ Cb κ L l v Y ω M β N hδ hδ8.le hCb.le hFM hκ hκ8 hl5 h2lL h8bL hβ hN
    have hl2_ge_l : (l : ℝ) ≤ (l : ℝ) ^ 2 := le_self_pow₀ hl1 two_ne_zero
    have hl2_ge_1 : (1 : ℝ) ≤ (l : ℝ) ^ 2 := one_le_pow₀ hl1
    have hl2_pos : (0 : ℝ) < (l : ℝ) ^ 2 := by positivity
    have hK1_E : P * (1 + 1 / δ) * (1 + Cb) / (l : ℝ) ^ 2 ≤ δ ^ 2 / 16 := by
      rw [div_le_div_iff₀ hl2_pos (by norm_num)]
      have h1 : 16 * (P * (1 + 1 / δ) * (1 + Cb)) / δ ^ 2 ≤ (l : ℝ) ^ 2 := hDE.trans (hDl.trans hl2_ge_l)
      have h2 : 16 * (P * (1 + 1 / δ) * (1 + Cb)) ≤ (l : ℝ) ^ 2 * δ ^ 2 := (div_le_iff₀ (by positivity)).1 h1
      linarith
    have hK1_F : P * (1 + 1 / δ) * (1 + Cb) / (l : ℝ) ^ 2 ≤ P * (1 + 1 / δ) * (1 + Cb) :=
      div_le_self (by positivity) hl2_ge_1
    have hEpart := mul_le_mul_of_nonneg_right hK1_E hEn
    have hFpart := mul_le_mul_of_nonneg_right hK1_F (rawFree_nonneg l v Y ω N)
    linarith
  have hN' : noiseSum b κ l s₀ v Y ω N' ≤
      12 * (rawSize l v Y ω N / ((s₀ : ℝ) * l)) + (8 * Cb + 4) * rawFree l v Y ω N + rawWeak κ l v Y ω N / l := by
    have hNstep := noise_step (δ ^ 2) b Cb κ l s₀ v Y ω M hFM (by positivity) hδ2_half hb1 hCb.le hκ hκ8 hl5 h2lL N hN
    have hs₀1 : (1 : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs₀
    have hsl1 : (1 : ℝ) ≤ (s₀ : ℝ) * (l : ℝ) := one_le_mul_of_one_le_of_one_le hs₀1 hl1
    have hsl_inv : 1 / ((s₀ : ℝ) * (l : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact hsl1
    have h1 : 1 / ((s₀ : ℝ) * (l : ℝ)) * (12 * rawSize l v Y ω N) =
        12 * (rawSize l v Y ω N / ((s₀ : ℝ) * (l : ℝ))) := by ring
    have h2 : 1 / ((s₀ : ℝ) * (l : ℝ)) * (8 * Cb * rawFree l v Y ω N) ≤ 8 * Cb * rawFree l v Y ω N :=
      (mul_le_mul_of_nonneg_right hsl_inv (mul_nonneg (by positivity) (rawFree_nonneg l v Y ω N))).trans (one_mul _).le
    have h3 : 1 / (l : ℝ) * rawWeak κ l v Y ω N = rawWeak κ l v Y ω N / (l : ℝ) := by ring
    linarith

  have hQ : sharp_torQbar δ n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * β x) ≤
      (1 + δ) * sharp_torQbar δ n₀ s₀ (cbar l v ω) (fun x i => cbar l v ω x i * g x) +
        δ * (ε ^ 2 * ∑ x, ‖β x‖ ^ 2) + δ ^ 2 / 16 * freeE l v ω β := by
    let F : T2 L → Fin 2 → ℂ := fun x i => cbar l v ω x i * g x
    let R : T2 L → Fin 2 → ℂ := fun x i => cbar l v ω x i * (β x - g x)
    have hadd := sharp_torQbar_add_le δ n₀ s₀ hn₀ hs₀ (cbar l v ω) F R (cbar_unit l v ω) hδ
    have hFR : (fun x => F x + R x) = (fun x i => cbar l v ω x i * β x) := by
      funext x i
      change cbar l v ω x i * g x + cbar l v ω x i * (β x - g x) = cbar l v ω x i * β x
      ring
    have hsqR : ∑ x, sq2 (R x) = ∑ x, ‖g x - β x‖ ^ 2 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      change sq2 (fun i => cbar l v ω x i * (β x - g x)) = ‖g x - β x‖ ^ 2
      rw [sq2_cbar_mul, norm_sub_rev]
    rw [hFR, hsqR] at hadd
    have hdiff := diff_sum_le (δ ^ 2) (by positivity) b Cb hCb.le l v Y ω M hFM β hβ
    have hBsum : 0 ≤ ∑ x, ‖β x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hGsum : 0 ≤ ∑ x, ‖g x - β x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hcoef1 : (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) ≤ 8 * (1 + 1 / δ) * (A * ε ^ 2) := by
      have ha := mul_le_mul_of_nonneg_left hsA (by positivity : 0 ≤ 8 * (1 + 1 / δ))
      have hr : (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) = 8 * (1 + 1 / δ) * (1 / (s₀ : ℝ) ^ 2) := by ring
      linarith
    have hstep1 : (1 + 1 / δ) * (8 / (s₀ : ℝ) ^ 2) * ∑ x, ‖g x - β x‖ ^ 2 ≤
        (8 * (1 + 1 / δ) * (A * ε ^ 2)) * (δ ^ 2 / (b : ℝ) * ∑ x, ‖β x‖ ^ 2 + Cb * freeE l v ω β) :=
      (mul_le_mul_of_nonneg_right hcoef1 hGsum).trans (mul_le_mul_of_nonneg_left hdiff (by positivity))
    have hb_coeff : 8 * (1 + 1 / δ) * A * (δ ^ 2 / (b : ℝ)) ≤ δ := by
      have hr : 8 * (1 + 1 / δ) * A * (δ ^ 2 / (b : ℝ)) = (8 * (1 + 1 / δ) * A * δ) * δ / (b : ℝ) := by ring
      rw [hr, div_le_iff₀ hb0]
      have ha := mul_le_mul_of_nonneg_right hbA hδ.le
      linarith
    have hε_coeff : 8 * (1 + 1 / δ) * A * Cb * ε ^ 2 ≤ δ ^ 2 / 16 := by
      have h1 : 128 * (1 + 1 / δ) * A * Cb / δ ^ 2 * ε ^ 2 ≤ 1 :=
        (mul_le_mul_of_nonneg_right hDε (sq_nonneg ε)).trans hDε2
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ δ ^ 2 / 16)
      have h3 : δ ^ 2 / 16 * (128 * (1 + 1 / δ) * A * Cb / δ ^ 2 * ε ^ 2) =
          8 * (1 + 1 / δ) * A * Cb * ε ^ 2 := by
        have hδ2ne : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'
        calc
          δ ^ 2 / 16 * (128 * (1 + 1 / δ) * A * Cb / δ ^ 2 * ε ^ 2)
              = (δ ^ 2 / δ ^ 2) * (8 * (1 + 1 / δ) * A * Cb * ε ^ 2) := by ring
          _ = 8 * (1 + 1 / δ) * A * Cb * ε ^ 2 := by rw [div_self hδ2ne, one_mul]
      linarith
    have hterm1 : (8 * (1 + 1 / δ) * A * (δ ^ 2 / (b : ℝ))) * (ε ^ 2 * ∑ x, ‖β x‖ ^ 2) ≤
        δ * (ε ^ 2 * ∑ x, ‖β x‖ ^ 2) :=
      mul_le_mul_of_nonneg_right hb_coeff (mul_nonneg (sq_nonneg ε) hBsum)
    have hterm2 : (8 * (1 + 1 / δ) * A * Cb * ε ^ 2) * freeE l v ω β ≤ δ ^ 2 / 16 * freeE l v ω β :=
      mul_le_mul_of_nonneg_right hε_coeff hEn
    have hring2 : (8 * (1 + 1 / δ) * (A * ε ^ 2)) * (δ ^ 2 / (b : ℝ) * ∑ x, ‖β x‖ ^ 2 + Cb * freeE l v ω β) =
        (8 * (1 + 1 / δ) * A * (δ ^ 2 / (b : ℝ))) * (ε ^ 2 * ∑ x, ‖β x‖ ^ 2) +
          (8 * (1 + 1 / δ) * A * Cb * ε ^ 2) * freeE l v ω β := by ring
    linarith

  have hα0 : (0 : ℝ) ≤ slopeA := slope_pos.le
  have hα1 : slopeA ≤ 1 := slope_one
  exact one_body_arith hc1 hC hδ hδC hα0 hα1 (freeStarE_nonneg b l v Y ω g) hEn
    (jumpSum_nonneg κ l v Y ω β N)
    (add_nonneg (mul_nonneg hw.le (weakSum_nonneg κ l v Y ω β)) (mul_nonneg hβ₁.le (markSum_nonneg b κ l v Y ω β)))
    (mul_nonneg (sq_nonneg ε) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    (div_nonneg (rawSize_nonneg l v Y ω N) (by positivity))
    (rawFree_nonneg l v Y ω N)
    (div_nonneg (rawWeak_nonneg κ l v Y ω N) (Nat.cast_nonneg l))
    (by positivity) (by positivity) hDS hDF hfree hQ' hJ' hN' hQ

end HubbardPlane
