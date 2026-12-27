-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mean.Maximum
public import HubbardRegion.Boundary.Result

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


/-- Lemma 2.6, including the exterior ball alternative. -/
theorem lemma_2_6 (d : Dim) : HalfSpaceLimit d :=
  Boundary.half_of_mean d (Mean.weak_submean d)

theorem lemma_2_7 (d : Dim) (j : ℕ) (hj : 1 ≤ j) :
    ContactLimit (whole d) j (fun _ => True) ∧
      ∀ l : Period, ContactLimit (periodic d l) j (fun r => r < l.val / 4) :=
  lemma_2_7_of_half_space d j hj (lemma_2_6 d)

theorem section_two (d : Dim) : SectionTwo d :=
  section_two_of_submean d (Mean.weak_submean d)

/-- Theorem 1.2. For each j ≥ 1, every Euclidean or periodic minimizer has compact,
connected essential support equal almost everywhere to its positive set. The binding inequality
on the whole space is strict for every pair of positive hole counts. -/
theorem theorem_1_2 (d : Dim) : ConnectedTheorem d :=
  theorem_1_2_of_half_space d (lemma_2_6 d)

/-- The energy and binding assertions and the cluster consequence
from the lattice trial and state estimates. -/
theorem limits_from_states (d : Dim)
    (hu : ∀ j : ℕ, 1 ≤ j → TrialUpper (whole d) j atTop ∧
      ∀ l : Period, TrialUpper (periodic d l) j (𝓝 l.val))
    (hp : ∀ j : ℕ, 1 ≤ j → BoxStates d j ∧ ∀ l : Period, TorusStates d j l) :
    LimitTheorem d ∧ BindingCorollary d ∧ ∀ j : ℕ, 1 ≤ j → Clustering d j :=
  energy_binding_cluster_of_states (fun j hj => (lemma_2_5 d j hj).1.1)
    (fun j hj => ((theorem_1_2 d).1 j hj).1) hu hp

end HubbardRegion
