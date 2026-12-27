-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Signal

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


lemma inside_root (hν : ‖ν‖ = 1) (hk : 0 < κ) (hx : ‖x + t • ν‖ ≤ t) :
    x ∈ Root ν κ := by
  have hh := (le_abs_self _).trans (abs_real_inner_le_norm (x+t • ν) ν)
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hν] at hh
  change 0 ≤ curve ν κ x
  rw [curve_eq]
  exact sub_nonneg.mpr (le_trans (by linarith : ⟪x,ν⟫_ℝ ≤ 0) (by positivity))

lemma inward {z : Space d} (ha : 0 < a) (ht : 0 < t)
    (hz : ‖z+t • ν‖ ≤ a*t) (hx : x ∈ Metric.closedBall z ((1-2*a)*t)) :
    ‖x+t • ν‖ ≤ t := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hx
  have h := norm_add_le (x-z) (z+t • ν)
  rw [← add_assoc,sub_add_cancel] at h
  linarith only [h,hz,hx,mul_pos ha ht]

lemma contained {z : Space d} (ha : 0 < a) (ht : 0 < t)
    (hz : ‖z+t • ν‖ ≤ a*t) :
    Metric.ball (-(t • ν)) ((1-4*a)*t) ⊆ Metric.ball z ((1-2*a)*t) := by
  intro x hx
  have h := dist_triangle x (-(t • ν)) z
  rw [dist_comm (-(t • ν)),dist_eq_norm z,sub_neg_eq_add] at h
  rw [Metric.mem_ball] at hx ⊢
  linarith only [h,hz,hx,mul_pos ha ht]

variable {δ : ℝ} (h : Setup ν κ m R c C M K U v)
include h

lemma Setup.integral_gap (hv : MemLp v 2 (volume.restrict U))
    (ht : 0 < t) (hs : 6*t ≤ R) (ha : 0 < a) (ha' : a < 1/4) (hδ : 0 < δ)
    (hb : c/2 ≤ b) (hupper : Bound ν κ m v b (3*t))
    {z : Space d} (hz : ‖z+t • ν‖ ≤ a*t) (hgap : b*barrier ν κ m z - v z < δ*(6*t)) :
    (∫ x in Metric.ball (-(t • ν)) ((1-4*a)*t), b*barrier ν κ m x - v x) ≤
      K*t^d.toNat * (δ*(6*t)) := by
  let r := (1-2*a)*t
  have hr : 0 < r := mul_pos (by linarith) ht
  have hx (x) (hm : x ∈ Metric.closedBall z r) : ‖x‖ ≤ 3*t ∧ x ∈ Root ν κ := by
    have he := inward ha ht hz hm
    exact ⟨shifted_small h.ext.unit ht (he.trans (by linarith)),inside_root h.ext.unit h.ext.positive he⟩
  have hi : Metric.closedBall z r ⊆ U := by
    intro x hm
    apply h.inside
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hx x hm).1.trans (by linarith)
  have hq := smooth_scale (barrier_smooth ν κ m) b
  have he := h.upper.mean _ hq z r hr hi (fun x hx' =>
    ⟨hupper x (hx x hx').1 (hx x hx').2,
     (h.small.super h.ext.unit h.forcing ((hx x hx').1.trans (by linarith)) (hx x hx').2 hb).le⟩)
  have hm : MemLp v 2 (volume.restrict (Metric.closedBall z r)) :=
    hv.mono_measure (Measure.restrict_mono hi le_rfl)
  let : IsFiniteMeasure (volume.restrict (Metric.closedBall z r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hint : IntegrableOn (fun x => b*barrier ν κ m x - v x) (Metric.ball z r) volume :=
    ((hq.continuous.continuousOn.integrableOn_compact (isCompact_closedBall z r)).sub
      (hm.integrable (by norm_num))).mono_set Metric.ball_subset_closedBall
  have hn : 0 ≤ᵐ[volume.restrict (Metric.ball z r)] (fun x => b*barrier ν κ m x - v x) := by
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hmem
    obtain ⟨hx',hh⟩ := hx x (Metric.ball_subset_closedBall hmem)
    exact sub_nonneg.mpr (hupper x hx' hh)
  refine (setIntegral_mono_set hint hn (Eventually.of_forall fun _ hh => contained ha ht hz hh)).trans (he.trans ?_)
  have hK := h.constant
  have hrt : r ≤ t := by unfold r; nlinarith
  exact (mul_le_mul_of_nonneg_left hgap.le (by positivity : 0 ≤ K*r^d.toNat)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr.le hrt _) hK.le) (by positivity))

end Boundary

end HubbardRegion
