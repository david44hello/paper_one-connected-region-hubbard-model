-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mean.Sub
public import HubbardRegion.Mean.Limit

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mean
open Contact
variable {d : Dim} {U : Set (Space d)} {v q : Space d → ℝ} {dv : Space d → Space d}
  {s r C M : ℝ} {z : Space d}

def avg (v : Space d → ℝ) (z : Space d) (r : ℝ) := ⨍ x in Metric.ball z r, v x


lemma volume_ball (z : Space d) (hr : 0 < r) :
    volume.real (Metric.ball z r) = r^d.toNat * Radial.unitVol d := by
  rw [measureReal_def,Measure.addHaar_ball_of_pos volume _ hr,finrank_euclideanSpace_fin,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_pos hr _).le]
  rfl

lemma avg_formula (v : Space d → ℝ) (z : Space d) (hr : 0 < r) :
    avg v z r = (Radial.unitVol d)⁻¹ * ((r^d.toNat)⁻¹ * ∫ x in Metric.ball z r, v x) := by
  rw [avg,setAverage_eq,volume_ball _ hr,smul_eq_mul,mul_inv_rev,mul_assoc]

lemma weighted_mono (hl : LocallyIntegrable v volume) (h : Sub U v)
    (hs : 0 < s) (hsr : s ≤ r) (hU : Metric.closedBall z r ⊆ U) (n : ℕ) :
    weighted_mean n v z s ≤ weighted_mean n v z r := by
  have hm : MonotoneOn (weighted_mean n v z) (Set.Icc s r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s r)
      (fun t ht => (mean_deriv n hl z (hs.trans_le ht.1)).continuousAt.continuousWithinAt)
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (mean_deriv n hl z (hs.trans ht.1)).differentiableAt.differentiableWithinAt
    rw [interior_Icc] at ht
    rw [(mean_deriv n hl z (hs.trans ht.1)).deriv]
    exact derivative_nonnegative h n (hs.trans ht.1)
      ((Metric.closedBall_subset_closedBall ht.2.le).trans hU)
  exact hm (Set.left_mem_Icc.mpr hsr) (Set.right_mem_Icc.mpr hsr) hsr

lemma avg_mono (hl : LocallyIntegrable v volume) (h : Sub U v)
    (hs : 0 < s) (hsr : s ≤ r) (hU : Metric.closedBall z r ⊆ U) :
    avg v z s ≤ avg v z r := by
  rw [avg_formula _ _ hs,avg_formula _ _ (hs.trans_le hsr)]
  exact mul_le_mul_of_nonneg_left
    (le_of_tendsto_of_tendsto (mean_limit hl hs z) (mean_limit hl (hs.trans_le hsr) z)
      (Eventually.of_forall (weighted_mono hl h hs hsr hU))) (inv_nonneg.mpr (Radial.unitVol_pos _).le)

end Mean

end HubbardRegion
