-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Maximum
public import HubbardRegion.Existence.Attainment

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Density
open Closure
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] {D : Geometry d X} {F : Field d X j} {U : Set (Space d)}

/-- The scalar decay criterion used when the phase density tends to zero. -/
def Decay : Prop :=
  ∀ {M q : ℝ → ℝ} {c C R : ℝ}, 0 < c → 0 < C → 0 < R →
    (∀ r ∈ Set.Ioc (0 : ℝ) R, c*r ≤ M r) →
    (∀ r ∈ Set.Ioc (0 : ℝ) R, M r ≤ C * q r * M (2*r)) →
    ¬ Tendsto q (𝓝[>] 0) (𝓝 0)

theorem support_null (hd : Domain D U) (hz : DensityZero d) (hdc : Decay)
    {H : Field d X j → Prop} {Λ r₁ : ℝ} (hr : 0 < r₁)
    (hm : SubharmonicEstimate D j H Λ r₁) (hg : LinearGrowth D j H)
    (hf : H F) (hs : SobolevTuple D F) : D.vol (support D F \ phase F) = 0 := by
  obtain ⟨C,hC,hm⟩ := hm
  obtain ⟨u,he,hu,hmean⟩ := (hm F hf).2
  obtain ⟨c,r,hc,h0,hgrow⟩ := hg
  have hp := Ortho.phase_nullMeasurable hs
  have hnull : ∀ᵐ p ∂volume.restrict U, D.cover p ∉ support D F \ phase F := by
    filter_upwards [ratio_zero hd hz hp] with p hx
    rintro ⟨hmem, hnot⟩
    let R := min r r₁
    refine hdc (M := supBall D u p)
      (q := fun t => (D.vol (localBall D p (2*t) ∩ phase F)).toReal / t ^ d.toNat)
      hc.1 hC (show 0 < R from lt_min h0.1 hr) ?_ ?_ (hx hnot)
    · intro t ht
      exact sup_lower hd hmem (fun x => (hu x).2) he ht.1
        (hgrow F hf p t ht.1 (ht.2.trans (min_le_left _ _)))
    · intro t ht
      exact sup_upper hd hs he hC hu ht.1
        (fun y => hmean y t ht.1 (ht.2.trans (min_le_right _ _)))
  have hnm : NullMeasurableSet (support D F \ phase F) D.vol :=
    (show MeasurableSet (support D F) from Measure.isClosed_support.measurableSet
      ).nullMeasurableSet.inter hp.compl
  rw [← hd.chart.2.measure_preimage hnm]
  simpa using! ae_iff.mp hnull

def CompactFromThick (d : Dim) (j : ℕ) : Prop :=
  ∀ G : Field d (Space d) j, volume (phase G) ≠ ⊤ → ∀ c : ℝ, 0 < c →
    Slab.Thick G c → IsCompact (support (whole d) G)

theorem existence_of_regularity (d : Dim) (j : ℕ) (hj : 1 ≤ j)
    (hz : DensityZero d) (hdc : Decay) (hct : CompactFromThick d j)
    (ht : ∀ l, RellichOn (periodic d l) Set.univ) (hr : RegularityEstimates d j) :
    Existence (whole d) j ∧ ∀ l, Existence (periodic d l) j := by
  obtain ⟨δ,hδ,hth⟩ := Slab.thick_of_regularity hr.1.1 hr.1.2
  constructor
  · refine ⟨whole_attained d j hj hr.1.1 hr.1.2, fun G hG => ?_⟩
    exact ⟨hct G hG.1.2.1 δ hδ (hth _ (Or.inl hG)),
      support_null (euclidean d) hz hdc one_pos hr.1.1 hr.1.2 (Or.inl hG) hG.1.1.1⟩
  · intro l
    have hl := l.property
    refine ⟨Direct.torus_minimizer d l j (ht l), fun G hG => ?_⟩
    exact ⟨Measure.isClosed_support.isCompact,
      support_null (flat d l) hz hdc (by positivity : 0 < min 1 (l.val / 4))
        (hr.2 l).1 (hr.2 l).2 hG hG.1.1.1⟩

end Density

end HubbardRegion
