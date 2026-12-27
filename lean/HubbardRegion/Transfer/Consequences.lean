-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Transfer.Lemma
public import HubbardRegion.OneRegion
public import HubbardRegion.TransferSize

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


variable {d : Dim}

/-- Theorem 1.4 uses only the finite-ratio variational results once
Lemma 6.2 has been applied. -/
theorem region_of_torus_steps
    (ha : ∀ j : ℕ, 1 ≤ j → ∀ l : Period, SmoothApprox (periodic d l) j)
    (hu : ∀ j : ℕ, 1 ≤ j → ∀ l : Period, TrialUpper (periodic d l) j (𝓝 l.val))
    (hp : ∀ j : ℕ, 1 ≤ j → ∀ l : Period, TorusStates d j l) : RegionTheorem d :=
  region_from_variational_steps ha hu hp (fun j _ => lemma_6_2 d j)

/-- The Hubbard clause of Theorem 1.5 follows from the projected clause
using one common choice of thresholds. -/
theorem size_of_continuum_projected (A : ℝ) (hA : 0 < A) (hc : ContinuumSize d A)
    (hp : ∀ j : ℕ, 1 ≤ j → ∀ ζ : ℝ, 0 < ζ →
      ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ProjectedSize d A j ζ B ε) : SizeTheorem d :=
  size_of_continuum_projected_transfer A hA hc hp (fun j _ => lemma_6_2 d j)

end HubbardRegion
