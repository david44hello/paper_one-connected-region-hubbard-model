-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Reduction
public import HubbardRegion.BoxExtension

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- The two energy limits, both binding inequalities and large-volume
clustering use the numbered continuum and projected-state results indicated
in the hypotheses. This deduction does not require a Hubbard transfer of states. -/
theorem energy_binding_cluster {d : Dim}
    (he : ∀ j : ℕ, 1 ≤ j → Attained (whole d) j ∧ ∀ l, Attained (periodic d l) j)
    (hc : ∀ j : ℕ, 1 ≤ j → ConnectedMinimizers (whole d) j)
    (ha : ∀ j : ℕ, 1 ≤ j → SmoothApprox (whole d) j ∧ ∀ l, SmoothApprox (periodic d l) j)
    (hu : ∀ j : ℕ, 1 ≤ j → TrialUpper (whole d) j atTop ∧
      ∀ l : Period, TrialUpper (periodic d l) j (𝓝 l.val))
    (hp : ∀ j : ℕ, 1 ≤ j → BoxStates d j ∧ ∀ l : Period, TorusStates d j l) :
    LimitTheorem d ∧ BindingCorollary d ∧ ∀ j : ℕ, 1 ≤ j → Clustering d j := by
  have hs := strict_binding_of_connected (fun j hj => (he j hj).1) hc
  have hb (j : ℕ) (hj : 1 ≤ j) := Boxes.box_lower hj (hp j hj).1
  have hl := energy_of_steps he ha hu (fun j hj => (hp j hj).2) hb hs
  exact ⟨hl, binding_of_connected_and_limits d hl hc,
    fun j hj => clustering_of_boxes hj hs (hl j hj).1.2 (localization_of_box_lower hj hb)⟩

end HubbardRegion
