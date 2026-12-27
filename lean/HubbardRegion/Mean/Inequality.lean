-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mean.Canonical

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mean
open Contact
variable {d : Dim} {U : Set (Space d)} {v q : Space d → ℝ} {dv : Space d → Space d}
  {s r C M : ℝ} {z : Space d}

open Boundary
variable {w : Space d → ℝ}

lemma canonical_mean (ho : IsOpen U) (h : WeakLower U v dv C) (hw : Canonical U (U.indicator v) w)
    (he : v =ᵐ[volume.restrict U] w) (hq : ContDiff ℝ ∞ q) (hr : 0 < r)
    (hb : Metric.closedBall z r ⊆ U) (hd : ∀ x ∈ Metric.closedBall z r, Boundary.lap q x ≤ -C) :
    IntegrableOn (w - q) (Metric.ball z r) volume ∧ w z - q z ≤ avg (w - q) z r := by
  have hu := local_extension ho h
  have hl := hu.sub hq.continuous.locallyIntegrable
  have hs := below_smooth ho h hq hb hd
  have ha : U.indicator v - q =ᵐ[volume.restrict (Metric.ball z r)] w - q := by
    apply ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_closedBall.trans hb)
    filter_upwards [ae_restrict_mem ho.measurableSet,he] with x hx he'
    simp [hx,he']
  refine ⟨(int_ball hl z r).congr ha,?_⟩
  have hz : z ∈ U := hb (Metric.mem_closedBall_self hr.le)
  have ht : Tendsto (avg (U.indicator v - q) z) (𝓝[>] 0) (𝓝 (w z - q z)) := by
    apply ((hw z hz).sub (avg_limit hq.continuous z)).congr
    exact fun _ => (avg_sub hu hq.continuous.locallyIntegrable _ _).symm
  have hh : avg (U.indicator v - q) z r = avg (w - q) z r := by
    rw [avg,avg,setAverage_eq,setAverage_eq,integral_congr_ae ha]
  rw [← hh]
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs'
  exact avg_mono hl hs hs'.1 hs'.2.le Set.Subset.rfl

lemma canonical_integral (ho : IsOpen U) (h : WeakLower U v dv C)
    (hw : Canonical U (U.indicator v) w) (he : v =ᵐ[volume.restrict U] w)
    (hq : ContDiff ℝ ∞ q) (hr : 0 < r)
    (hb : Metric.closedBall z r ⊆ U) (hd : ∀ x ∈ Metric.closedBall z r, Boundary.lap q x ≤ -C) :
    (∫ x in Metric.ball z r, q x - w x) ≤ Radial.unitVol d * r^d.toNat * (q z - w z) := by
  have hh := (canonical_mean ho h hw he hq hr hb hd).2
  have hp := Radial.unitVol_pos d
  rw [avg,setAverage_eq,volume_ball z hr,smul_eq_mul,le_inv_mul_iff₀ (by positivity)] at hh
  have heq (x : Space d) : q x - w x = -(w - q) x := by simp
  simp_rw [heq]
  rw [integral_neg]
  simp only [Pi.sub_apply] at hh ⊢
  linarith

end Mean

end HubbardRegion
