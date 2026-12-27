-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact
public import HubbardRegion.Translate
public import HubbardRegion.Size

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]

def phaseVolume (D : Geometry d X) (F : Field d X j) (p : Space d) (r : ℝ) :=
  (D.vol (phase F ∩ localBall D p r)).toReal

/-- Lemma 3.2 for one minimizing eigensystem. -/
def UniformBounds (D : Geometry d X) (F : Field d X j) (C c₃ : ℝ) : Prop :=
  ∀ eig : Fin j → ℝ, EigenTuple D F eig → Monotone eig →
    (∀ i, eig i ≤ C) ∧ (∀ᵐ x ∂D.vol, magnitude F x ≤ C) ∧
    ∀ p : Space d, D.cover p ∈ support D F → c₃ ≤ phaseVolume D F p (1/2)

def closedCube (D : Geometry d X) (p : Space d) (s : ℝ) : Set X :=
  D.cover '' {x | ∀ a, |x a - p a| ≤ s / 2}

/-- Lemma 3.4, including the thin shells and the room needed for the new cube. -/
def Pieces (D : Geometry d X) (F : Field d X j) (radiusOK : ℝ → Prop)
    (c₃ C₃ C : ℝ) : Prop :=
  ∀ (K : ℕ) (y : Fin K → Space d) (t : Fin K → ℝ),
    (∀ i, 0 ≤ t i ∧ radiusOK (t i + 1)) →
    Pairwise (fun i k => Disjoint (localBall D (y i) (t i + 1)) (localBall D (y k) (t k + 1))) →
    let core := fun i => phaseVolume D F (y i) (t i)
    let total := fun i => phaseVolume D F (y i) (t i + 1)
    let m := ∑ i, total i
    (∀ i, c₃ ≤ core i) →
    (∃ p : Space d, Disjoint (closedCube D p (C₃ * (1 + m) ^ (1 / d.toReal))) (support D F)) →
    (∑ i, core i ^ (1 - 1 / d.toReal)) ≤
      C * (∑ i, (total i - core i)) + C * (1 + m) ^ (1 - 1 / d.toReal)

/-- The strict diameter test uses the Euclidean quotient distance even
when the product type on the torus carries the maximum metric. -/
def DiameterExceeds (D : Geometry d X) (A : Set X) (t : ℝ) : Prop :=
  ∃ x : Space d, D.cover x ∈ A ∧ ∃ y ∈ A, y ∉ D.cover '' Metric.closedBall x t

/-- Lemma 3.5. -/
def LowerDensity (D : Geometry d X) (F : Field d X j) (radiusOK : ℝ → Prop) (δ : ℝ) : Prop :=
  ∀ p : Space d, D.cover p ∈ support D F → ∀ r : ℝ, 1 ≤ r →
    DiameterExceeds D (support D F) (2*r) → radiusOK r →
    δ * r ^ d.toNat ≤ phaseVolume D F p r

/-- Uniform quantifiers shared by Lemmas 3.2, 3.4 and 3.5. -/
def GeometricEstimates (d : Dim) : Prop :=
  ∃ c₀ c₃ C C₃ δ C₄ : ℝ, 0 < c₀ ∧ 0 < c₃ ∧ 0 < C ∧ 0 < C₃ ∧ 0 < δ ∧ 0 < C₄ ∧
    ∀ j : ℕ, 1 ≤ j →
    (∀ F : Field d (Space d) j, Minimizes (whole d) F →
      UniformBounds (whole d) F C c₃ ∧ Pieces (whole d) F (fun _ => True) c₃ C₃ C ∧
      LowerDensity (whole d) F (fun _ => True) δ) ∧
    ∀ (l : Period) (F : Field d (Torus d l) j), Minimizes (periodic d l) F →
      ((j : ℝ) ≤ c₀ * l.val ^ d.toNat →
        UniformBounds (periodic d l) F C c₃ ∧
        Pieces (periodic d l) F (fun r => r ≤ l.val / 4) c₃ C₃ C) ∧
      (C₄ * j ≤ l.val ^ d.toNat →
        LowerDensity (periodic d l) F (fun r => r ≤ l.val / 8) δ)

/-- Lemma 3.6. Only finite-energy terms are relevant after discarding
a finite prefix of a minimizing sequence. -/
def CompactModuloTranslation (d : Dim) (j : ℕ) : Prop :=
  ∀ G : ℕ → Field d (Space d) j, (∀ i, Competitor (whole d) (G i)) →
    Tendsto (fun i => energy (whole d) (G i)) atTop (𝓝 (cost (whole d) j)) →
    ∃ (k : ℕ → ℕ) (p : ℕ → Space d) (F : Field d (Space d) j),
      StrictMono k ∧ Minimizes (whole d) F ∧
      (∀ a, StrongL2 volume (fun i => (shift (G (k i)) (p i)).value a) (F.value a)) ∧
      Tendsto (fun i => volume (symmDiff (phase (shift (G (k i)) (p i))) (phase F))) atTop (𝓝 0)

end HubbardRegion
