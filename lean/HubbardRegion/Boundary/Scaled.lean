-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Boundary.Cap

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


variable {β δ ε : ℝ}


lemma scale_mem (hr : 0 < r) (hv : MemLp v 2 (volume.restrict U))
    (ho : IsOpen U) {S : Set (Space d)} (hm : MeasurableSet S)
    (hs : ∀ x ∈ S, r • x ∈ U) :
    MemLp (fun x => v (r • x)) 2 (volume.restrict S) := by
  have hh := (memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr hv
  have ht : MemLp (U.indicator v) 2 (Measure.map (fun x => r • x) volume) := by
    rw [Measure.map_addHaar_smul volume hr.ne']
    exact hh.smul_measure ENNReal.ofReal_ne_top
  have he := ht.comp_of_map (measurable_const_smul r).aemeasurable
  exact (he.restrict S).ae_eq ((ae_restrict_mem hm).mono fun x hx =>
    Set.indicator_of_mem (hs x hx) _)

variable (h : Setup ν κ m R c C M K U v)
include h

lemma Setup.scaled_cap (hr : 0 < r) (hA : 0 < A) (ha : 0 < a)
    (hx : x ∈ cap ν A a) : ‖r • x‖ ≤ 3*(A*r) ∧ r • x ∈ Root ν κ := by
  have hp := mul_pos hA hr
  have hh := cap_shifted hp ha ((cap_scaled hr).mpr hx)
  exact ⟨shifted_small h.ext.unit hp (hh.trans (by linarith)),inside_root h.ext.unit h.ext.positive hh⟩

lemma Setup.defect_bound (hv : MemLp v 2 (volume.restrict U))
    (hr : 0 < r) (hA : 0 < A) (ha : 0 < a) (ha' : a < 1/4)
    (hs : 6*(A*r) ≤ R) (hδ : 0 < δ) (hb : c/2 ≤ b)
    (hu : Bound ν κ m v b (3*(A*r)))
    {z : Space d} (hz : ‖z+(A*r) • ν‖ ≤ a*(A*r))
    (hgap : b*barrier ν κ m z - v z < δ*(6*(A*r))) :
    let g := defect ν κ m b v A a r
    Integrable g volume ∧ (∀ x, 0 ≤ g x) ∧ (∫ x, g x) ≤ δ * (6*K*A^d.toNat*A) := by
  have hm : MeasurableSet (cap ν A a) := Metric.isOpen_ball.measurableSet
  have ht := mul_pos hA hr
  constructor
  · have hx (x) (hx : x ∈ cap ν A a) : r • x ∈ U := by
      apply h.inside
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (h.scaled_cap hr hA ha hx).1.trans (by linarith)
    have hi := scale_mem hr hv h.open_set hm hx
    let : IsFiniteMeasure (volume.restrict (cap ν A a)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    have hc : Continuous (fun x : Space d => b * barrier ν κ m (r • x)) :=
      continuous_const.mul ((barrier_smooth _ _ _).continuous.comp (show Continuous (fun x : Space d => r • x) by fun_prop))
    have hj : IntegrableOn (fun x : Space d => b * barrier ν κ m (r • x)) (cap ν A a) volume :=
      (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
        Metric.ball_subset_closedBall
    exact (integrable_indicator_iff hm).mpr ((hj.sub (hi.integrable (by norm_num))).div_const _)
  constructor
  · exact Set.indicator_nonneg fun x hx => by
      obtain ⟨hn,hh⟩ := h.scaled_cap hr hA ha hx
      exact div_nonneg (sub_nonneg.mpr (hu (r • x) hn hh)) hr.le
  · rw [defect_integral _ _ _ _ _ _ _ hr]
    have hi := h.integral_gap hv ht hs ha ha' hδ hb hu hz hgap
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (r^d.toNat)⁻¹)) hr.le).trans_eq ?_
    rw [mul_pow]
    field_simp

end Boundary

end HubbardRegion
