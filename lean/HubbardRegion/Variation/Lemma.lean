-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.Subsolution

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


open Variation

/-- Lemma 2.2 for all the minimization problems, conditional on the indicated
Sobolev calculus and the scalar weak mean-value estimate. -/
theorem lemma_2_2_of_calculus (d : Dim) (j : ℕ) (hj : 1 ≤ j)
    (hn : NormRule (whole d) j) (hp : ProductRule (whole d))
    (hm : WeakMean (whole d) j (boxCost d j 1) 1)
    (ht : ∀ l, NormRule (periodic d l) j ∧ ProductRule (periodic d l) ∧
      WeakMean (periodic d l) j (cost (periodic d l) j) (min 1 (l.val/4))) :
    SubharmonicEstimate (whole d) j (wholeOrBox d j) (boxCost d j 1) 1 ∧
    ∀ l, SubharmonicEstimate (periodic d l) j (Minimizes (periodic d l))
      (cost (periodic d l) j) (min 1 (l.val/4)) := by
  let : NeZero j := ⟨by omega⟩
  refine ⟨from_calculus (Density.euclidean d).openMap Function.surjective_id
    hn hp hm (fun _ => inside_whole),fun l => ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := ht l
  exact from_calculus (Density.flat d l).openMap
    (fun x => ⟨_, Pieces.cover_torusSec d l x⟩) h₁ h₂ h₃ (fun _ h => inside_of_min h le_rfl)

end HubbardRegion
