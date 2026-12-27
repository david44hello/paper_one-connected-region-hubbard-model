-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regions

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

def spanScale (d : Dim) (C : ℝ) (j : ℕ) := C * (j : ℝ) ^ (1 / d.toReal)

def VolumeEstimate (d : Dim) (C : ℝ) (j : ℕ) (v : ℝ≥0∞) : Prop :=
  v ≠ ⊤ ∧ |v.toReal - (rhoStarConst d)⁻¹ * j| ≤ C * (j : ℝ) ^ (1 - 1 / (2 * d.toReal))

def InCube {d : Dim} {l : Period} (A : Set (Torus d l)) (w : ℝ) : Prop :=
  ∃ y : Torus d l, ∀ x ∈ A, ∀ a, dist (x a) (y a) ≤ w / 2

def ContinuumSize (d : Dim) (C : ℝ) : Prop :=
  ∀ j : ℕ, 1 ≤ j →
    (∀ F : Field d (Space d) j, Minimizes (whole d) F →
      (∃ y : Space d, ∀ x ∈ support (whole d) F, ∀ a,
        |x a - y a| ≤ spanScale d C j / 8) ∧
      VolumeEstimate d C j (volume (support (whole d) F))) ∧
    ∀ l : Period, spanScale d C j ≤ l.val →
      cost (periodic d l) j = cost (whole d) j ∧
      ∀ F : Field d (Torus d l) j, Minimizes (periodic d l) F →
        InCube (d := d) (l := l) (support (periodic d l) F) (spanScale d C j / 4) ∧
        VolumeEstimate d C j ((periodic d l).vol (support (periodic d l) F))

/-- A closed lattice cube can wrap around the torus in any coordinate. -/
def Clustered (d : Dim) (s : Sample) (w : ℝ) (X : Finset (Sites d s)) : Prop :=
  ∃ y : Sites d s, ∀ x ∈ X, ∀ a, (((x a - y a).val : ℕ) : ℝ) ≤ w

open Classical in
/-- Joint event of no double occupancy and one cube containing all empty sites. -/
def clusterProbability (d : Dim) (s : Sample) (w : ℝ) (ρ : Operators d s) : ℝ :=
  ∑ S : Finset (Sites d s × Fin 2),
    if NoDouble S ∧ Clustered d s w (emptySites S) then basisProb ρ S else 0

def ProjectedSize (d : Dim) (C : ℝ) (j : ℕ) (ζ R₀ ε : ℝ) : Prop :=
  ∀ s : Sample, R₀ ≤ s.R d → spanScale d C j * s.R d ≤ s.L →
    j ≤ torusSites d s.L → ∀ ρ : Operators d s,
      IsNearTJGround d s.L s.U j (ε / s.R d ^ 2) ρ →
      1 - ζ ≤ clusterProbability d s (spanScale d C j * s.R d / 2) ρ

def HubbardSize (d : Dim) (C : ℝ) (j : ℕ) (ζ R₀ ε : ℝ) : Prop :=
  ∀ s : Sample, R₀ ≤ s.R d → spanScale d C j * s.R d ≤ s.L →
    (torusSites d s.L : ℝ) ≤ ε * s.U ^ 2 / s.R d ^ 2 →
    ∀ ρ : Operators d s, Ground .hubbard d j s ρ →
      1 - ζ ≤ clusterProbability d s (spanScale d C j * s.R d / 2) ρ

def SizeResult (d : Dim) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ContinuumSize d C ∧
    ∀ j : ℕ, 1 ≤ j → ∀ ζ : ℝ, 0 < ζ → ∃ R₀ ε : ℝ, 0 < R₀ ∧ 0 < ε ∧
      ProjectedSize d C j ζ R₀ ε ∧ HubbardSize d C j ζ R₀ ε

end HubbardRegion
