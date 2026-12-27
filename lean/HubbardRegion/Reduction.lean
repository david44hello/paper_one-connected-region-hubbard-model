-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Localization
public import HubbardRegion.OneRegion

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! Dependencies of the energy and clustering arguments. -/
variable {d : Dim}

/-- Theorem 1.1 given attainment, smooth approximation, the trial upper
bound, the finite-torus state bound, box lower bounds and strict binding. -/
theorem energy_of_steps
    (he : ∀ j : ℕ, 1 ≤ j → Attained (whole d) j ∧ ∀ l, Attained (periodic d l) j)
    (ha : ∀ j : ℕ, 1 ≤ j → SmoothApprox (whole d) j ∧ ∀ l, SmoothApprox (periodic d l) j)
    (hu : ∀ j : ℕ, 1 ≤ j → TrialUpper (whole d) j atTop ∧
      ∀ l : Period, TrialUpper (periodic d l) j (𝓝 l.val))
    (hp : ∀ j : ℕ, 1 ≤ j → ∀ l : Period, TorusStates d j l)
    (hb : ∀ j : ℕ, 1 ≤ j → BoxLower d j) (hs : StrictBinding d) : LimitTheorem d := by
  refine limit_from_variational_steps he ha hu ?_
  intro j hj
  exact ⟨large_energy_lower hj hs hb, fun l =>
    finite_limit_lower (hp j hj l) (projected_test_state hj)⟩

/-- The binding and clustering consequences use only the whole-space
arguments. They have no finite-aspect-ratio premise. -/
theorem binding_cluster_of_whole_steps
    (he : ∀ j : ℕ, 1 ≤ j → Attained (whole d) j)
    (hc : ∀ j : ℕ, 1 ≤ j → ConnectedMinimizers (whole d) j)
    (ha : ∀ j : ℕ, 1 ≤ j → SmoothApprox (whole d) j)
    (hu : ∀ j : ℕ, 1 ≤ j → TrialUpper (whole d) j atTop)
    (hb : ∀ j : ℕ, 1 ≤ j → BoxLower d j) :
    BindingCorollary d ∧ ∀ j : ℕ, 1 ≤ j → Clustering d j := by
  have hs := strict_binding_of_connected he hc
  have hl (j : ℕ) (hj : 1 ≤ j) :=
    limit_from_bounds one_pos (eventually_ge_atTop 1) hj (ha j hj) (hu j hj)
      (large_energy_lower hj hs hb)
  exact ⟨binding_from_energy_and_strict d hl hs,
    fun j hj => clustering_of_boxes hj hs (hl j hj) (localization_of_box_lower hj hb)⟩

end HubbardRegion
