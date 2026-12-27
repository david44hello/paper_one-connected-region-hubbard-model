-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! The five main statements of version 1. -/

/-- Theorem 1.1. For each positive hole count, attainment in both geometries
and both scaled ground energies in each of the two scaling regimes. -/
def LimitTheorem (d : Dim) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (Attained (whole d) j ∧ EnergyLimit d j atTop (cost (whole d) j)) ∧
    ∀ l : Period, Attained (periodic d l) j ∧ EnergyLimit d j (𝓝 l.val) (cost (periodic d l) j)

/-- Theorem 1.2. Compact connected essential support, agreement with the
positive set almost everywhere, and strict binding in the whole space. -/
def ConnectedTheorem (d : Dim) : Prop :=
  (∀ j : ℕ, 1 ≤ j → ConnectedMinimizers (whole d) j ∧
    ∀ l : Period, ConnectedMinimizers (periodic d l) j) ∧ StrictBinding d

/-- Corollary 1.3. For each positive pair, uniform binding in both models
on even tori for sufficiently large R and L/R. -/
def BindingCorollary (d : Dim) : Prop :=
  ∀ j k : ℕ, 1 ≤ j → 1 ≤ k → BoundHoles d j k

/-- Theorem 1.4. For fixed j ≥ 1, R tending to infinity and L/R tending to ℓ > 0,
the joint limits hold along a subsequence for ground states with N−j electrons. -/
def RegionTheorem (d : Dim) : Prop := ∀ j : ℕ, 1 ≤ j → ∀ l : Period, OneRegion d j l

/-- Theorem 1.5. One dimension-dependent constant for the continuum estimates,
near-minimizing projected states and Hubbard ground states under the volume bound. -/
def SizeTheorem (d : Dim) : Prop := SizeResult d

end HubbardRegion
