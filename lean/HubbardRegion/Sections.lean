-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.GeometryBounds
public import HubbardRegion.Compactness
public import HubbardRegion.States

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! Supporting propositions in their two geometric settings. These statements
are indexed here independently of their proof status. -/

def SectionTwo (d : Dim) : Prop :=
  HalfSpaceLimit d ∧
  ∀ j : ℕ, 1 ≤ j →
    (GramBound (whole d) j ∧ ∀ l, GramBound (periodic d l) j) ∧
    RegularityEstimates d j ∧ closureClaims d j ∧
    (Existence (whole d) j ∧ ∀ l, Existence (periodic d l) j) ∧
    (ContactLimit (whole d) j (fun _ => True) ∧
      ∀ l : Period, ContactLimit (periodic d l) j (fun r => r < l.val / 4)) ∧
    (SmoothApprox (whole d) j ∧ ∀ l, SmoothApprox (periodic d l) j)

def SectionThree (d : Dim) : Prop :=
  (∃ C : ℝ, 0 < C ∧ ContinuumSize d C) ∧
  GeometricEstimates d ∧ SurfaceLower d ∧
  ∀ j : ℕ, 1 ≤ j → CompactModuloTranslation d j

def SectionFour (d : Dim) : Prop :=
  Dipole d ∧ ∀ j : ℕ, 1 ≤ j →
    TrialUpper (whole d) j atTop ∧
    ∀ l : Period, TrialUpper (periodic d l) j (𝓝 l.val)

def SectionFive (d : Dim) : Prop :=
  ∀ j : ℕ, 1 ≤ j → KernelCompactness d j ∧
    (BoxStates d j ∧ ∀ l, TorusStates d j l) ∧ BoxLower d j

def SectionSix (d : Dim) : Prop :=
  ∀ j : ℕ, 1 ≤ j → Clustering d j ∧ Transfer d j

end HubbardRegion
