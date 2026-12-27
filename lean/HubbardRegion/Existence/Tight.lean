-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Support

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Density

theorem compact_from_thick (d : Dim) (j : ℕ) : CompactFromThick d j := by
  intro F hf c hc ht
  let μ := (volume : Measure (Space d)).restrict (phase F)
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hf
  obtain ⟨K,hK,hsmall⟩ := exists_isCompact_closure_measure_compl_lt μ
    (ENNReal.ofReal c) (ENNReal.ofReal_pos.mpr hc)
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : Space d)).mp hK.isBounded
  refine (isCompact_closedBall (0 : Space d) (R+2)).of_isClosed_subset Measure.isClosed_support ?_
  intro p hp
  rw [Metric.mem_closedBall]
  by_contra! h
  have hsub : Metric.ball p 2 ⊆ Kᶜ := by
    intro x hx hxK
    have hy := hR (subset_closure hxK)
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball] at hx
    linarith [dist_triangle_left p (0 : Space d) x]
  have hv : ENNReal.ofReal c ≤ μ (Metric.ball p 2) :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr (ht p hp)
  exact hsmall.not_ge (hv.trans (measure_mono hsub))

theorem support_compact (d : Dim) (j : ℕ)
    (hm : SubharmonicEstimate (whole d) j (wholeOrBox d j) (boxCost d j 1) 1)
    (hg : LinearGrowth (whole d) j (wholeOrBox d j))
    (F : Field d (Space d) j) (hf : Minimizes (whole d) F) :
    IsCompact (support (whole d) F) := by
  obtain ⟨δ,hδ,hth⟩ := Slab.thick_of_regularity hm hg
  exact compact_from_thick d j F hf.1.2.1 δ hδ (hth _ (Or.inl hf))

end Density

end HubbardRegion
