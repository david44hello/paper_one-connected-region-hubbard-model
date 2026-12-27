-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Growth.Lemma
public import HubbardRegion.Variation.Periodic

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


open Variation

/-- The remaining scalar inputs to the two regularity estimates
and both existence results. -/
theorem regularity_and_existence (d : Dim) (j : ℕ) (hj : 1 ≤ j)
    (hp : ProductRule (whole d))
    (hm : WeakMean (whole d) j (boxCost d j 1) 1)
    (ht : ∀ l, ProductRule (periodic d l) ∧
      WeakMean (periodic d l) j (cost (periodic d l) j) (min 1 (l.val/4))) :
    RegularityEstimates d j ∧ Existence (whole d) j ∧ ∀ l, Existence (periodic d l) j := by
  obtain ⟨hw,hl⟩ := lemma_2_2_of_calculus d j hj (norm_rule_whole d j) hp hm
    (fun l => ⟨norm_rule_periodic d l j, ht l⟩)
  have hreg := lemma_2_3_of_2_2 d j hj hw hl
  exact ⟨hreg,lemma_2_5_of_regularity d j hj hreg⟩

end HubbardRegion
