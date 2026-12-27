-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Correct
public import HubbardRegion.Smooth.Kinetic
public import HubbardRegion.Smooth.Volume

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Smooth
open Pieces Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

open Growth
open scoped Matrix.Norms.L2Operator

variable [PseudoMetricSpace X] [OpensMeasurableSpace X] [T2Space X]
  [IsLocallyFiniteMeasure D.vol] {R : ℝ}

theorem smooth_approx [NeZero j] (h : Atlas D R) (hd : SmoothDensity D j)
    (hne : ∃ F : Field d X j, Competitor D F) : SmoothApprox D j := by
  intro ξ hξ
  have hdata : {r | ∃ F : Field d X j, Competitor D F ∧ energy D F = r}.Nonempty := by
    obtain ⟨F,hF⟩ := hne
    exact ⟨_,F,hF,rfl⟩
  obtain ⟨_,⟨F,hF,rfl⟩,hgap⟩ := exists_lt_of_csInf_lt hdata
    (show cost D j < cost D j + ξ by linarith)
  obtain ⟨S,b,hb,hs,hfast⟩ := fast_approx hd hF.1.1
  obtain ⟨U,hU,_⟩ := h.around 0
  have hc := hU.chart
  have hg (n) : SobolevTuple D (aligned S n) := classical_h1 h
    (projected_classical h (hs n).1 (step_pos n))
  have hm (n) : MeasurableSet (active S n) :=
    (patch_open h (hs n).1 (step_pos n)).measurableSet
  have hvol := volume_tendsto hF hfast hb hm
  have hen := expense_limit hc hF.1 hfast hb (fun n => (hs n).2) hg hm
  have hgram : Tendsto (fun n => ‖gram D (aligned S n) - 1‖) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero] using ((gram_limit hc hF.1 hfast hb hg).sub_const 1).norm
  have ht := (((hgram.const_mul 2).const_add 1).mul hen).add
    (hvol.const_mul (exchangeDensity d.toNat))
  simp only [mul_zero,add_zero,one_mul] at ht
  obtain ⟨n,hn,hclose⟩ := ((hgram.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).and
    (ht.eventually_lt_const hgap)).exists
  obtain ⟨G,ho,htxt,hle⟩ := correct_trial h (step_pos n) (hs n).1 (texture_ae (hs n).2) hn.le
  exact ⟨_,_,G,ho,htxt,hle.trans hclose.le⟩

end Smooth

/-- Proposition 2.8 reduced to ordinary Sobolev density without any spin,
phase, Gram or energy requirements on the approximating fields. -/
theorem proposition_2_8_of_density (d : Dim) (j : ℕ) (hj : 1 ≤ j)
    (hw : Smooth.SmoothDensity (whole d) j)
    (ht : ∀ l, Smooth.SmoothDensity (periodic d l) j) :
    SmoothApprox (whole d) j ∧ ∀ l, SmoothApprox (periodic d l) j := by
  let : NeZero j := ⟨by omega⟩
  let : IsLocallyFiniteMeasure (whole d).vol := by
    change IsLocallyFiniteMeasure (volume : Measure (Space d))
    infer_instance
  obtain ⟨F,hF⟩ := Direct.box_nonempty d j 1 le_rfl
  refine ⟨Smooth.smooth_approx (Growth.whole_atlas d) hw ⟨F,hF.1⟩, fun l => ?_⟩
  let : IsFiniteMeasure (periodic d l).vol :=
    ⟨by rw [volume_periodic]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top⟩
  exact Smooth.smooth_approx (Growth.torus_atlas d l) (ht l) (Direct.periodic_nonempty d l j)

end HubbardRegion
