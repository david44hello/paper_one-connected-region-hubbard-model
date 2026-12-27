-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardTexture.Body.TorQ
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardTexture.Body.TorQ
import all HubbardTexture.Body.TorQ
public import HubbardRegion.Cubic.Body.Vec

/-! The coefficient-dependent estimates of HubbardTexture.Body.TorQ with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

variable [Tuning]

open scoped ComplexConjugate

open HubbardDoping.Spin (ip)

variable {L : ℕ} [NeZero L]

def sharp_torQ (χ F : T3 L → Fin 2 → ℂ) (a : Fin 3) (s : ℕ) : ℝ :=
  1 / (2 * (s : ℝ) ^ 2) * ∑ x, (sharp_formA (χ x) (F (x + Pi.single a (s : ZMod L)) - F x) +
    sharp_formA (χ (x + Pi.single a (s : ZMod L))) (F (x + Pi.single a (s : ZMod L)) - F x))

def sharp_torQbar (n₀ s₀ : ℕ) (χ F : T3 L → Fin 2 → ℂ) : ℝ := ∑ a, scaleAvg n₀ s₀ (sharp_torQ χ F a)

theorem sharp_torQ_nonneg (χ F : T3 L → Fin 2 → ℂ) (a : Fin 3) (s : ℕ) : 0 ≤ sharp_torQ χ F a s :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => add_nonneg (sharp_formA_nonneg _ _) (sharp_formA_nonneg _ _))

theorem sharp_torQ_add_le (χ F R : T3 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1) (a : Fin 3) (s : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    sharp_torQ χ (fun x => F x + R x) a s ≤ (1 + δ) * sharp_torQ χ F a s + (1 + 1 / δ) * (4 / (s : ℝ) ^ 2) * ∑ x, sq2 (R x) := by
  unfold sharp_torQ
  generalize (Pi.single a (s : ZMod L) : T3 L) = S
  have h1 : ∀ ψ : Fin 2 → ℂ, ip ψ ψ = 1 → ∀ x, sharp_formA ψ (F (x + S) + R (x + S) - (F x + R x)) ≤
      (1 + δ) * sharp_formA ψ (F (x + S) - F x) + (1 + 1 / δ) * (2 * sq2 (R (x + S)) + 2 * sq2 (R x)) := by
    intro ψ hψ x
    have e : F (x + S) + R (x + S) - (F x + R x) = (F (x + S) - F x) + (R (x + S) - R x) := by abel
    rw [e]
    refine (sharp_formA_add_le ψ _ _ hδ).trans (add_le_add le_rfl ?_)
    exact mul_le_mul_of_nonneg_left ((sharp_formA_le hψ _).trans (sq2_sub_le _ _)) (by positivity)
  have h2 : ∑ x, (sharp_formA (χ x) (F (x + S) + R (x + S) - (F x + R x)) + sharp_formA (χ (x + S)) (F (x + S) + R (x + S) - (F x + R x))) ≤
      (1 + δ) * ∑ x, (sharp_formA (χ x) (F (x + S) - F x) + sharp_formA (χ (x + S)) (F (x + S) - F x)) +
        (1 + 1 / δ) * (8 * ∑ x, sq2 (R x)) := by
    have h3 := shift_sum S fun x => sq2 (R x)
    have h4 : (1 + 1 / δ) * (8 * ∑ x, sq2 (R x)) = ∑ x, (1 + 1 / δ) * (4 * sq2 (R (x + S)) + 4 * sq2 (R x)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h3]
      ring
    rw [h4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    have h5 := h1 _ (hχ x) x
    have h6 := h1 _ (hχ (x + S)) x
    linarith
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
  ring

theorem sharp_torQ_change (χ χ' F : T3 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1) (hχ' : ∀ x, ip (χ' x) (χ' x) = 1) {k : ℝ}
    (hk : 0 ≤ k) (h : ∀ x, sq2 (χ x - χ' x) ≤ k ^ 2) (a : Fin 3) (s : ℕ) : sharp_torQ χ F a s ≤ (1 + 2 * k) * sharp_torQ χ' F a s := by
  unfold sharp_torQ
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_add]
  exact add_le_add (sharp_formA_change (hχ _) (hχ' _) hk (h _) _) (sharp_formA_change (hχ _) (hχ' _) hk (h _) _)

theorem sharp_avg_add_le (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (χ F R : T3 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1)
    (a : Fin 3) {δ : ℝ} (hδ : 0 < δ) :
    scaleAvg n₀ s₀ (sharp_torQ χ (fun x => F x + R x) a) ≤
      (1 + δ) * scaleAvg n₀ s₀ (sharp_torQ χ F a) + (1 + 1 / δ) * (4 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x) := by
  rw [← scaleAvg_affine n₀ s₀ hn hs]
  refine scaleAvg_mono n₀ s₀ fun s h _ => (sharp_torQ_add_le χ F R hχ a s hδ).trans (add_le_add le_rfl ?_)
  have hs0 : (0 : ℝ) < s₀ := by exact_mod_cast hs
  have h1 : (s₀ : ℝ) ≤ s := by exact_mod_cast h
  have h2 : 4 / (s : ℝ) ^ 2 ≤ 4 / (s₀ : ℝ) ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ hs0.le h1 2)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by positivity)) (Finset.sum_nonneg fun x _ => sq2_nonneg _)

theorem sharp_avg_compare (n₀ s₀ : ℕ) (hn : 1 ≤ n₀) (hs : 1 ≤ s₀) (χ χt : T3 L → Fin 2 → ℂ) (hχ : ∀ x, ip (χ x) (χ x) = 1)
    (hχt : ∀ x, ip (χt x) (χt x) = 1) {κ δ : ℝ} (hκ : 0 ≤ κ) (hκδ : κ ≤ δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : ∀ x, sq2 (χ x - χt x) ≤ 4 * κ ^ 2) (a : Fin 3) (β g h' : T3 L → ℂ) :
    scaleAvg n₀ s₀ (sharp_torQ χ (fun x i => χ x i * β x) a) ≤
      (1 + 12 * δ) * scaleAvg n₀ s₀ (sharp_torQ χt (fun x i => χt x i * h' x) a) +
        500 / δ * (1 / (s₀ : ℝ) ^ 2) * (∑ x, ‖g x - h' x‖ ^ 2 + ∑ x, ‖g x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2) := by
  obtain ⟨R, hR⟩ : ∃ R : T3 L → Fin 2 → ℂ, ∀ x, R x = (fun i => χt x i * (β x - h' x)) + fun i => (χ x - χt x) i * β x :=
    ⟨_, fun _ => rfl⟩
  have hF : (fun x i => χ x i * β x) = fun x => (fun i => χt x i * h' x) + R x := by
    funext x i
    rw [hR]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have h1 : scaleAvg n₀ s₀ (sharp_torQ χ (fun x i => χ x i * β x) a) ≤
      (1 + 4 * κ) * scaleAvg n₀ s₀ (sharp_torQ χt (fun x i => χ x i * β x) a) := by
    have h2 := scaleAvg_affine n₀ s₀ hn hs (sharp_torQ χt (fun x i => χ x i * β x) a) (1 + 4 * κ) 0
    rw [add_zero] at h2
    rw [← h2]
    refine scaleAvg_mono n₀ s₀ fun s _ _ => ?_
    have h3 := sharp_torQ_change χ χt (fun x i => χ x i * β x) hχ hχt (by linarith : 0 ≤ 2 * κ)
      (fun x => (h x).trans (le_of_eq (by ring))) a s
    linarith
  have h2 := sharp_avg_add_le n₀ s₀ hn hs χt (fun x i => χt x i * h' x) R hχt a hδ
  rw [← hF] at h2
  have h3 : ∑ x, sq2 (R x) ≤ 8 * (∑ x, ‖g x - h' x‖ ^ 2 + ∑ x, ‖g x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hR]
    refine (sq2_add_le _ _).trans ?_
    rw [sq2_mul, sq2_mul, sq2_of_unit (hχt x), one_mul]
    have h4 := mul_le_mul_of_nonneg_right (h x) (sq_nonneg ‖β x‖)
    have h5 : ‖β x - h' x‖ ≤ ‖g x - h' x‖ + ‖g x - β x‖ := by
      calc ‖β x - h' x‖ = ‖(g x - h' x) - (g x - β x)‖ := by congr 1; ring
        _ ≤ _ := norm_sub_le _ _
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    nlinarith [sq_nonneg (‖g x - h' x‖ - ‖g x - β x‖), sq_nonneg ‖g x - h' x‖, sq_nonneg ‖g x - β x‖]
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ x, ‖g x - h' x‖ ^ 2 + ∑ x, ‖g x - β x‖ ^ 2 + κ ^ 2 * ∑ x, ‖β x‖ ^ 2 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  rw [← hT] at h3 ⊢
  have hU : 0 ≤ scaleAvg n₀ s₀ (sharp_torQ χt (fun x i => χt x i * h' x) a) := scaleAvg_nonneg n₀ s₀ fun s => sharp_torQ_nonneg _ _ _ _
  have h7 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + 4 * κ)
  have h8 : (1 + 4 * κ) * (1 + δ) ≤ 1 + 12 * δ := by nlinarith
  have h9 := mul_le_mul_of_nonneg_right h8 hU
  have hs2 : 0 ≤ 1 / (s₀ : ℝ) ^ 2 := by positivity
  have h10 : (1 + 4 * κ) * (1 + 1 / δ) ≤ 10 / δ := by
    have h11 : 1 + 1 / δ ≤ 2 / δ := by
      rw [show 2 / δ = 1 / δ + 1 / δ by ring]
      have : 1 ≤ 1 / δ := (one_le_div hδ).2 hδ1
      linarith
    have h12 := mul_le_mul (by linarith : 1 + 4 * κ ≤ 5) h11 (by positivity) (by norm_num)
    exact h12.trans (le_of_eq (by ring))
  have h13 : (1 + 4 * κ) * ((1 + 1 / δ) * (4 / (s₀ : ℝ) ^ 2) * ∑ x, sq2 (R x)) ≤ 500 / δ * (1 / (s₀ : ℝ) ^ 2) * T := by
    have h14 : (1 + 4 * κ) * (1 + 1 / δ) * (4 * (1 / (s₀ : ℝ) ^ 2)) * ∑ x, sq2 (R x) ≤ 10 / δ * (4 * (1 / (s₀ : ℝ) ^ 2)) * (8 * T) :=
      mul_le_mul (mul_le_mul_of_nonneg_right h10 (by positivity)) h3 (Finset.sum_nonneg fun x _ => sq2_nonneg _) (by positivity)
    have h15 : 0 ≤ 1 / δ * (1 / (s₀ : ℝ) ^ 2) * T := by positivity
    calc _ = (1 + 4 * κ) * (1 + 1 / δ) * (4 * (1 / (s₀ : ℝ) ^ 2)) * ∑ x, sq2 (R x) := by ring
      _ ≤ _ := h14
      _ = 320 * (1 / δ * (1 / (s₀ : ℝ) ^ 2) * T) := by ring
      _ ≤ 500 * (1 / δ * (1 / (s₀ : ℝ) ^ 2) * T) := by linarith
      _ = _ := by ring
  linarith

end HubbardTexture
