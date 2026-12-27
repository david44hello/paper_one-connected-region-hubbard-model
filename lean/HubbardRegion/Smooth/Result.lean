-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Smooth.Lemma
public import HubbardRegion.Smooth.Whole
public import HubbardRegion.Smooth.Torus
public import HubbardRegion.Transfer.Consequences
public import HubbardRegion.Consequences

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


/-- Proposition 2.8. The smooth approximation is constructed for an arbitrary
near minimizer. It does not use existence or regularity of a minimizing field. -/
theorem proposition_2_8 (d : Dim) (j : ℕ) (hj : 1 ≤ j) :
    SmoothApprox (whole d) j ∧ ∀ l, SmoothApprox (periodic d l) j :=
  proposition_2_8_of_density d j hj (Smooth.density_whole d j)
    (fun l => Smooth.density_torus d l j)

variable {d : Dim}

/-- The finite-ratio assertions of Theorem 1.1 and Theorem 1.4
now depend only on the two projected-state estimates. -/
theorem torus_conclusions
    (hu : ∀ j : ℕ, 1 ≤ j → ∀ l : Period, TrialUpper (periodic d l) j (𝓝 l.val))
    (hp : ∀ j : ℕ, 1 ≤ j → ∀ l : Period, TorusStates d j l) :
    (∀ j : ℕ, 1 ≤ j → ∀ l : Period, Attained (periodic d l) j ∧
      EnergyLimit d j (𝓝 l.val) (cost (periodic d l) j)) ∧ RegionTheorem d :=
  ⟨fun j hj l => ⟨torus_attained d j l,
    torus_limit_of_steps hj (hp j hj l) ((proposition_2_8 d j hj).2 l) (hu j hj l)⟩,
    region_of_torus_steps (fun j hj => (proposition_2_8 d j hj).2) hu hp⟩

theorem energy_binding_cluster_of_states
    (he : ∀ j : ℕ, 1 ≤ j → Attained (whole d) j)
    (hc : ∀ j : ℕ, 1 ≤ j → ConnectedMinimizers (whole d) j)
    (hu : ∀ j : ℕ, 1 ≤ j → TrialUpper (whole d) j atTop ∧
      ∀ l : Period, TrialUpper (periodic d l) j (𝓝 l.val))
    (hp : ∀ j : ℕ, 1 ≤ j → BoxStates d j ∧ ∀ l : Period, TorusStates d j l) :
    LimitTheorem d ∧ BindingCorollary d ∧ ∀ j : ℕ, 1 ≤ j → Clustering d j :=
  energy_binding_cluster (fun j hj => ⟨he j hj,torus_attained d j⟩) hc (proposition_2_8 d) hu hp

end HubbardRegion
