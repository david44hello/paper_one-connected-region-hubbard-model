-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Compare

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Boundary
open Contact
variable {d : Dim} {ν x : Space d} {κ m b C R r A L : ℝ} {f g v : Space d → ℝ}

variable {U : Set (Space d)} {M K c : ℝ} {dv : Space d → Space d}

variable {a t α : ℝ}


variable {δ : ℝ} (h : Setup ν κ m R c C M K U v)
include h

lemma Setup.annulus (ht : 0 < t) (hsmall : 6*t ≤ R)
    (ha : 0 < α) (he : α*t^2 = L) (hl : 3 ≤ α * (a*t)^2)
    (ha' : 0 < a) (hδ : 0 < δ) (hδ' : δ ≤ c/4) (hb : c/2 ≤ b)
    (hu : Bound ν κ m v b (3*t))
    (hgap : ∀ x, ‖x+t • ν‖ ≤ a*t → δ*(6*t) ≤ b*barrier ν κ m x - v x) :
    ∀ x, ‖x+t • ν‖ ≤ 2*t → x ∈ Root ν κ → v x ≤ comparison ν κ m b δ t α L x := by
  let S := Metric.closedBall (-(t • ν)) (2*t) ∩ Root ν κ
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right (root_closed _ _)
  have hh (x) (hx : x ∈ S) : ‖x+t • ν‖ ≤ 2*t := by
    simpa only [Metric.mem_closedBall,dist_eq_norm,sub_neg_eq_add] using hx.1
  have hi : S ⊆ U := by
    intro x hx
    apply h.inside
    rw [Metric.mem_closedBall,dist_zero_right]
    linarith [shifted_small h.ext.unit ht (hh x hx)]
  have hq := comp_smooth ν κ m b δ t α L
  have hf : ∀ x ∈ S, v x ≤ comparison ν κ m b δ t α L x := by
    apply h.upper.compare hs hi hq
    intro x hx hh'
    have hm := hh x hx
    have hx' := shifted_small h.ext.unit ht hm
    have hg : 0 ≤ curve ν κ x := hx.2
    have hp : 0 < v x :=
      (h.small.comp_positive h.ext.unit hb ha hδ hδ' (by linarith : ‖x‖ ≤ R) hx.2 t L).trans_lt hh'
    have hr : ‖x+t • ν‖ < 2*t := by
      apply lt_of_le_of_ne hm
      intro hz
      rw [comp_apply,cutoff_outer he hz,mul_zero,mul_zero,sub_zero] at hh'
      exact hh'.not_ge (hu x hx' hx.2)
    have hfar : a*t < ‖x+t • ν‖ := by
      by_contra! hn
      have hu₁ := mul_le_of_le_one_right hg (cutoff_le ha ν x t L)
      have hu₂ := (h.small.half h.ext.unit (by linarith : ‖x‖ ≤ R) hx.2).2.2
      have hu₃ := mul_le_mul_of_nonneg_left (hu₁.trans (hu₂.trans (by linarith : 2*‖x‖ ≤ 6*t))) hδ.le
      rw [comp_apply] at hh'
      linarith only [hh',hgap x hn,hu₃]
    have hdist := hl.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_pos ha' ht).le hfar.le 2) ha.le)
    refine ⟨h.small.comp_strict h.ext.unit h.forcing hb ht hsmall ha hδ he hdist hm hx.2,?_⟩
    have hmem : x ∈ Metric.ball (-(t • ν)) (2*t) := by
      rwa [Metric.mem_ball,dist_eq_norm,sub_neg_eq_add]
    filter_upwards [Metric.isOpen_ball.eventually_mem hmem,
      h.ext.extend_max h.open_set (hi hx) hp hq.continuous] with z hz hz'
    exact hz'.imp_left fun hroot => ⟨Metric.ball_subset_closedBall hz,hroot⟩
  exact fun x hx hn => hf x ⟨by rwa [Metric.mem_closedBall,dist_eq_norm,sub_neg_eq_add],hn⟩

end Boundary

end HubbardRegion
