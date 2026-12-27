-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Scale

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

open Contact Smooth
variable {ν : Space d} {r : ℝ} {s : ℕ → ℝ} {u w : Fin j → Spinor} {χ : Spinor}

open Variation
variable {i : Fin j} {y : Spinor} {τ b : X → ℝ} {dτ db : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

variable [TopologicalSpace X]
lemma scaled_l2 (hd : Atlas D R) (hr : 0 < r) (hr' : r ≤ R)
    {g : X → Spinor} (hg : MemLp g 2 D.vol) :
    MemLp (fun x => g (D.cover (r • x))) 2 (ballVol d) := by
  obtain ⟨U,hu,hs⟩ := hd.around 0
  have hm := (memLp_indicator_iff_restrict hu.chart.1.measurableSet.nullMeasurableSet).mpr
    (hg.comp_measurePreserving hu.chart.2)
  have hh := scale_l2 hm hr
  apply (hh.restrict (unitBall d)).ae_eq
  filter_upwards [ae_restrict_mem (show MeasurableSet (unitBall d) from Metric.isOpen_ball.measurableSet)]
    with x hx
  exact Set.indicator_of_mem (hs (Metric.ball_subset_ball hr' ((scaled_mem hr x).mpr hx))) _

lemma square_scaled (hd : Atlas D R) (hr : 0 < r) (hr' : r ≤ R)
    (hf : SobolevTuple D F) : Square (ballVol d) (blown D F r) := by
  simp only [blown,blowUp,zero_add]
  exact ⟨fun k => (scaled_l2 hd hr hr' (hf k).1).const_smul r⁻¹,
    fun k a => scaled_l2 hd hr hr' ((hf k).2 a).1⟩

lemma line_scaled (hd : Atlas D R) (hr : 0 < r) (hr' : r ≤ R) (hf : RankOne D F) :
    ∀ᵐ x ∂ballVol d, Line (blown D F r) x := by
  have hz := pull_ae hd (hr.trans_le hr') hf
  have hm := Measure.quasiMeasurePreserving_smul (volume : Measure (Space d)) hr.ne'
  filter_upwards [ae_restrict_of_ae (hm.ae hz)] with x hx
  obtain ⟨z,hz⟩ := hx
  refine ⟨z,fun k => ?_⟩
  have ha : Along z (F.value k (D.cover (r • x))) := hz k
  simpa only [blown,blowUp,zero_add,Along] using ha.smul r⁻¹

lemma Change.kinetic_diff (hd : Atlas D R) (hr : 0 < r) (hr' : r ≤ R) (hf : SobolevTuple D F)
    (h : Change D r F G) :
    kinetic D G - kinetic D F = r^d.toNat *
      ((∫ x, kineticDensity (blown D G r) x ∂ballVol d) -
       (∫ x, kineticDensity (blown D F r) x ∂ballVol d)) := by
  obtain ⟨_,hu,_⟩ := hd.around 0
  have hG := square_scaled hd hr hr' h.sobolev
  have hF := square_scaled hd hr hr' hf
  have hi := (integrable_cost h.sobolev).sub (integrable_cost hf)
  have hz (x) (hx : x ∉ localBall D 0 r) : (kineticDensity G - kineticDensity F) x = 0 :=
    sub_eq_zero.mpr (h.outside x hx).kinetic
  rw [Direct.kinetic_eq hu.chart h.sobolev,Direct.kinetic_eq hu.chart hf,
    ← integral_sub (integrable_cost h.sobolev) (integrable_cost hf),
    ← integral_sub hG.energy hF.energy]
  simpa only [Pi.sub_apply,blow_kinetic hr,smul_eq_mul] using
    local_integral hd hr hr' hi.aestronglyMeasurable hz

end Touch

end HubbardRegion
