-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Exchange

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ} {l : Period} {t : ℕ → Sample}

lemma tendsto_difference {f g b : ℕ → ℝ}
    (hb : Tendsto b atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |f n - g n| ≤ b n) :
    Tendsto (fun n => f n - g n) atTop (𝓝 0) := by
  have hm := hb.neg
  rw [neg_zero] at hm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hb
    (h.mono fun _ hi => (abs_le.mp hi).1) (h.mono fun _ hi => (abs_le.mp hi).2)

lemma joint_difference {ρ σ : ∀ n, Operators d (t n)} {δ : ℕ → ℝ}
    (ht : Scaling d t (𝓝 l.val)) (hδ : Tendsto δ atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, CloseProjected d (t n) (ρ n) (σ n) (δ n))
    (G : C(Points d l j, ℝ)) (g : C(Torus d l, ℝ)) :
    Tendsto (fun n => stateExpect (jointOp (t n) G g) (ρ n) -
      stateExpect (jointOp (t n) G g) (σ n)) atTop (𝓝 0) := by
  let B := fun n => ‖G‖ * spinBound (t n) g
  have ht' : Tendsto B atTop
      (𝓝 (‖G‖ * (28 * (d.toNat : ℝ) * ‖g‖ * l.val ^ d.toNat))) :=
    ((ht.2.pow d.toNat).const_mul _).const_mul _
  have hb := (ht'.add_const 1).mul hδ
  rw [mul_zero] at hb
  apply tendsto_difference hb
  filter_upwards [hc] with n hn
  have hx : 0 ≤ B n := by
    have hr := (t n).R_pos d
    unfold B spinBound Sample.ratio
    positivity
  refine compressed_difference hn (by linarith) (projected_joint _ _ _) ?_
  intro ψ
  exact (joint_norm _ _ _ ψ).trans (mul_le_mul_of_nonneg_right
    (show B n ≤ B n + 1 by linarith) (norm_nonneg _))

lemma position_difference {ρ σ : ∀ n, Operators d (t n)} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, CloseProjected d (t n) (ρ n) (σ n) (δ n))
    (G : C(Points d l j, ℝ)) :
    Tendsto (fun n => stateExpect (positionOp (t n) G) (ρ n) -
      stateExpect (positionOp (t n) G) (σ n)) atTop (𝓝 0) := by
  have hb := hδ.const_mul (‖G‖ + 1)
  rw [mul_zero] at hb
  apply tendsto_difference hb
  filter_upwards [hc] with n hn
  exact compressed_difference hn (by positivity) (projected_position _ _)
    (fun ψ => (position_norm _ _ ψ).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)))

lemma double_difference {ρ σ : ∀ n, Operators d (t n)} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, CloseProjected d (t n) (ρ n) (σ n) (δ n))
    (hρ : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (hσ : ∀ n, LinearMap.trace ℂ _ (σ n) = 1) :
    Tendsto (fun n => doubleProbability (d := d) (s := t n) (ρ n) -
      doubleProbability (d := d) (s := t n) (σ n)) atTop (𝓝 0) := by
  apply tendsto_difference hδ
  filter_upwards [hc] with n hn
  let P := projectionOp (Sites d (t n))
  have hp : P * P * P = P := by unfold P; rw [projection_sq, projection_sq]
  have h := compressed_difference hn one_pos hp (by simpa using projection_le (Sites d (t n)))
  rw [one_mul] at h
  simp only [doubleProbability, stateExpect, sub_mul, one_mul, map_sub, hρ, hσ, Complex.sub_re]
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact h

/-- The limiting mixture is unchanged under vanishing errors in the
compressed density matrices when the aspect ratio stays finite. -/
theorem transfer_region {ρ σ : ∀ n, Operators d (t n)} {δ : ℕ → ℝ}
    (ht : Scaling d t (𝓝 l.val)) (hδ : Tendsto δ atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, CloseProjected d (t n) (ρ n) (σ n) (δ n))
    (hρ : ∀ n, LinearMap.trace ℂ _ (ρ n) = 1)
    (hσ : ∀ n, LinearMap.trace ℂ _ (σ n) = 1)
    (hs : RegionLimit d j l t σ) : RegionLimit d j l t ρ := by
  obtain ⟨hD, k, m, hk, hm, htest⟩ := hs
  refine ⟨?_, k, m, hk, hm, ?_⟩
  · simpa using (double_difference hδ hc hρ hσ).add hD
  intro G hG
  obtain ⟨hI, hG', hS⟩ := htest G hG
  refine ⟨hI, ?_, ?_⟩
  · simpa [Function.comp_def] using
      ((position_difference hδ hc G).comp hk.tendsto_atTop).add hG'
  intro g
  obtain ⟨hi, hg⟩ := hS g
  exact ⟨hi, by simpa [Function.comp_def] using
    ((joint_difference ht hδ hc G g).comp hk.tendsto_atTop).add hg⟩

end HubbardRegion
