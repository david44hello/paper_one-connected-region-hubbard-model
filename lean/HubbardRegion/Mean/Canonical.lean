-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mean.Representative
public import HubbardRegion.Boundary.Quadratic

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

lemma local_extension (ho : IsOpen U) (h : WeakLower U v dv C) :
    LocallyIntegrable (U.indicator v) volume :=
  ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr
    h.1.1).locallyIntegrable (by norm_num)

lemma rep_exists (ho : IsOpen U) (h : WeakLower U v dv C) (hc : 0 < C)
    (hn : ∀ᵐ x ∂volume.restrict U, 0 ≤ v x) :
    ∃ w, v =ᵐ[volume.restrict U] w ∧ UpperSemicontinuousOn w U ∧
      Canonical U (U.indicator v) w := by
  let q := -C • sqDist (0 : Space d)
  have hq : ContDiff ℝ ∞ q := smooth_scale (sqDist_smooth _) _
  have hd (x) (_ : x ∈ U) : Boundary.lap q x ≤ -C := by
    rw [show q = -C • sqDist (0 : Space d) from rfl,lap_scale (sqDist_smooth _),lap_sqDist]
    have he : (1:ℝ) ≤ d.toNat := by cases d <;> norm_num [Dim.toNat]
    linarith [mul_le_mul_of_nonneg_left he hc.le]
  have hu := local_extension ho h
  have hl := hu.sub hq.continuous.locallyIntegrable
  have hs := below_smooth ho h hq Set.Subset.rfl hd
  have hp : 0 ≤ᵐ[volume] U.indicator v - q := by
    filter_upwards [(ae_restrict_iff' ho.measurableSet).mp hn] with x hx
    have ha : 0 ≤ U.indicator v x := by
      by_cases hm : x ∈ U
      · rw [Set.indicator_of_mem hm]; exact hx hm
      simp [hm]
    exact sub_nonneg.mpr (le_trans
      (show q x ≤ 0 from mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)) ha)
  obtain ⟨hsc,hc',he⟩ := canonical_sub ho hl hs hp
  refine ⟨representative U (U.indicator v - q) + q,?_,hsc.add
    hq.continuous.continuousOn.upperSemicontinuousOn,?_⟩
  · filter_upwards [he,ae_restrict_mem ho.measurableSet] with x hx hx'
    simp only [Pi.add_apply,← hx,Pi.sub_apply,Set.indicator_of_mem hx',sub_add_cancel]
  intro z hz
  have ht := (hc' z hz).add (avg_limit hq.continuous z)
  apply ht.congr
  intro r
  rw [avg_sub hu hq.continuous.locallyIntegrable,sub_add_cancel]

lemma canonical_bound (ho : IsOpen U) (h : WeakLower U v dv C)
    (hm : ∀ᵐ x ∂volume.restrict U, v x ∈ Set.Icc 0 M) (hw : Canonical U (U.indicator v) w)
    (z : Space d) (hz : z ∈ U) : w z ∈ Set.Icc 0 M := by
  have hu := local_extension ho h
  apply isClosed_Icc.mem_of_tendsto (hw z hz)
  filter_upwards [small_balls ho hz] with r hr
  have he : ∀ᵐ x ∂volume.restrict (Metric.ball z r), U.indicator v x ∈ Set.Icc 0 M := by
    apply ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_closedBall.trans hr.2)
    filter_upwards [hm,ae_restrict_mem ho.measurableSet] with x hx hx'
    rwa [Set.indicator_of_mem hx']
  exact ⟨(avg_const z hr.1 0).symm.trans_le
    (avg_le continuous_const.locallyIntegrable hu (he.mono fun _ hx => hx.1)),
    (avg_le hu continuous_const.locallyIntegrable (he.mono fun _ hx => hx.2)).trans_eq
      (avg_const z hr.1 M)⟩

lemma canonical_zero (hw : Canonical U (U.indicator v) w) (he : v =ᵐ[volume.restrict U] w)
    {V : Set (Space d)} (hV : V ⊆ U) (ho : IsOpen V) (hv : ∀ᵐ x ∂volume.restrict V, w x = 0)
    (z : Space d) (hz : z ∈ V) : w z = 0 := by
  apply tendsto_nhds_unique (hw z (hV hz))
  apply tendsto_const_nhds.congr'
  filter_upwards [small_balls ho hz] with r hr
  have hh : U.indicator v =ᵐ[volume.restrict (Metric.ball z r)] 0 := by
    apply ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_closedBall.trans hr.2)
    filter_upwards [hv,ae_restrict_of_ae_restrict_of_subset hV he,ae_restrict_mem ho.measurableSet]
      with x hx hx' hx''
    rw [Set.indicator_of_mem (hV hx''),hx',hx]; rfl
  rw [avg,setAverage_eq,integral_eq_zero_of_ae hh,smul_zero]

end Mean

end HubbardRegion
