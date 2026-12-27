-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Gaps

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Cutoff
open scoped Matrix.Norms.L2Operator
variable {d : Dim} {j : ℕ} {F : Field d (Space d) j}

/-- A bounded competitor fits into a sufficiently large nonnegative box
after a single translation, with no change in the cost. -/
lemma place (hf : Competitor (whole d) F) (hb : Bornology.IsBounded (phase F)) :
    ∃ (M : ℝ) (H : Field d (Space d) j), 1 ≤ M ∧ boxClass d j M H ∧
      energy (whole d) H = energy (whole d) F := by
  obtain ⟨r,hr⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).mp hb
  let R := max r 1
  let t : Space d := WithLp.toLp 2 (fun _ => -R)
  have hv : (whole d).vol (phase (shift F t)) = (whole d).vol (phase F) :=
    measure_preimage_add_right volume t (phase F)
  have ha := shift_admissible hf.1 t
  refine ⟨2 * R, shift F t, by have : 1 ≤ R := le_max_right _ _; linarith,
    ⟨Ortho.competitor_iff.mpr ⟨ha,hv.trans_ne hf.2.1⟩,?_⟩, ?_⟩
  · refine Eventually.of_forall fun x hx a => ?_
    have h : x + t ∈ phase F := hx
    have hn : ‖x+t‖ ≤ r := by simpa [Metric.mem_closedBall] using hr h
    have he : |x a - R| ≤ R := by
      rw [← Real.norm_eq_abs, sub_eq_add_neg]
      exact (PiLp.norm_apply_le (x+t) a).trans (hn.trans (le_max_left _ _))
    exact ⟨by linarith [(abs_le.mp he).1],by linarith [(abs_le.mp he).2]⟩
  · rw [energy, energy, hv, Direct.kinetic_eq Closure.chart_whole ha.1,
      Direct.kinetic_eq Closure.chart_whole hf.1.1]
    exact congrArg (· + _) (integral_add_right_eq_self (μ := volume) (kineticDensity F) t)

open Ortho in
lemma correct_bounded [NeZero j] (hs : SobolevTuple (whole d) F) (hr : RankOne (whole d) F)
    (hb : Bornology.IsBounded (phase F)) (hfin : volume (phase F) ≠ ⊤)
    (hnear : ‖gram (whole d) F - 1‖ ≤ 1/2) :
    ∃ (M : ℝ) (H : Field d (Space d) j), 1 ≤ M ∧ boxClass d j M H ∧
      energy (whole d) H ≤ (1 + 2*‖gram (whole d) F - 1‖) * kinetic (whole d) F +
        exchangeDensity d.toNat * (volume (phase F)).toReal := by
  obtain ⟨A,hA,_,hn⟩ := correction (gram_pos hs) hnear
  have hg := corrected_h1 hs A
  have hsub := corrected_phase A F
  have hv := measure_mono (μ := volume) hsub
  have hc : Competitor (whole d) (corrected A F) :=
    competitor_iff.mpr ⟨⟨hg,(corrected_gram hs A).trans hA,corrected_rank hr A⟩,
      ne_top_of_le_ne_top hfin hv⟩
  obtain ⟨M,H,hm,hh,he⟩ := place hc (hb.subset hsub)
  refine ⟨M,H,hm,hh,he.trans_le ?_⟩
  have ha := (HubbardCoexistence.Phys.exchange_density_tendsto d.toNat (by cases d <;> decide)).2
  exact add_le_add ((kinetic_mix A hs hr).trans (mul_le_mul_of_nonneg_right hn
    (integral_nonneg (kineticDensity_nonneg F))))
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hfin hv) ha.le)

end Cutoff

end HubbardRegion
