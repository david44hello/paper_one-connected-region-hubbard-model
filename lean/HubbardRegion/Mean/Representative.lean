-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mean.Continuous

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mean
open Contact
variable {d : Dim} {U : Set (Space d)} {v q : Space d → ℝ} {dv : Space d → Space d}
  {s r C M : ℝ} {z : Space d}

variable {w : Space d → ℝ}

/-- Infimum over balls contained in the open set. -/
def averages (U : Set (Space d)) (v : Space d → ℝ) (z : Space d) :=
  {x : ℝ | ∃ r : ℝ, 0 < r ∧ Metric.closedBall z r ⊆ U ∧ avg v z r = x}

def representative (U : Set (Space d)) (v : Space d → ℝ) (z : Space d) := sInf (averages U v z)

lemma rep_le (hn : 0 ≤ᵐ[volume] v) (hr : 0 < r) (hb : Metric.closedBall z r ⊆ U) :
    representative U v z ≤ avg v z r := by
  have hd : 0 ∈ lowerBounds (averages U v z) := by
    rintro _ ⟨s,_,_,rfl⟩
    exact average_nonneg_of_ae (ae_restrict_of_ae hn)
  exact csInf_le ⟨_,hd⟩ ⟨r,hr,hb,rfl⟩

lemma rep_limit (ho : IsOpen U) (hl : LocallyIntegrable v volume) (h : Sub U v)
    (hn : 0 ≤ᵐ[volume] v) (hz : z ∈ U) :
    Tendsto (avg v z) (𝓝[>] 0) (𝓝 (representative U v z)) := by
  have hne : (averages U v z).Nonempty := by
    obtain ⟨r,hr,hb⟩ := (small_balls ho hz).exists
    exact ⟨_,r,hr,hb,rfl⟩
  refine tendsto_order.mpr ⟨fun _ hx => ?_,fun _ hx => ?_⟩
  · filter_upwards [small_balls ho hz] with r hr
    exact hx.trans_le (rep_le hn hr.1 hr.2)
  obtain ⟨_,⟨r,hr,hb,rfl⟩,ha⟩ := exists_lt_of_csInf_lt hne hx
  filter_upwards [Ioo_mem_nhdsGT hr] with s hs
  exact (avg_mono hl h hs.1 hs.2.le hb).trans_lt ha

lemma rep_upper (ho : IsOpen U) (hl : LocallyIntegrable v volume) (h : Sub U v)
    (hn : 0 ≤ᵐ[volume] v) :
    UpperSemicontinuousOn (representative U v) U := by
  intro z hz x hx
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hz)
  obtain ⟨r,hr,ha⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Set.Ioo 0 (R/2)
    from Ioo_mem_nhdsGT (half_pos hR)).and ((rep_limit ho hl h hn hz).eventually_lt_const hx)).exists
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [Metric.ball_mem_nhds z (half_pos hR),
    ((avg_continuous hl hr.1).tendsto z).eventually_lt_const ha] with y hy hy'
  refine lt_of_le_of_lt (rep_le hn hr.1 ?_) hy'
  intro p hp
  apply hb
  rw [Metric.mem_ball]
  exact (dist_triangle p y z).trans_lt (by
    linarith [Metric.mem_closedBall.mp hp,Metric.mem_ball.mp hy,hr.2])

def Canonical (U : Set (Space d)) (v w : Space d → ℝ) : Prop :=
  ∀ z ∈ U, Tendsto (avg v z) (𝓝[>] 0) (𝓝 (w z))

lemma canonical_sub (ho : IsOpen U) (hl : LocallyIntegrable v volume) (h : Sub U v)
    (hn : 0 ≤ᵐ[volume] v) :
    UpperSemicontinuousOn (representative U v) U ∧
    Canonical U v (representative U v) ∧ v =ᵐ[volume.restrict U] representative U v := by
  refine ⟨rep_upper ho hl h hn,fun _ => rep_limit ho hl h hn,?_⟩
  filter_upwards [ae_restrict_of_ae (avg_ae hl),ae_restrict_mem ho.measurableSet] with x hx hx'
  exact tendsto_nhds_unique hx (rep_limit ho hl h hn hx')

end Mean

end HubbardRegion
