-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regularity

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {X : Type} [MeasurableSpace X]

/-- Scalar-orbital Rellich compactness, including the weak limits of
the finitely many partial derivatives. -/
def RellichOn (D : Geometry d X) (B : Set X) : Prop :=
  ∀ (f : ℕ → X → Spinor) (g : ℕ → Fin d.toNat → X → Spinor) (C : ℝ),
    (∀ n, H1 D (f n) (g n)) →
    (∀ n, ∀ᵐ x ∂D.vol, x ∉ B → f n x = 0) →
    (∀ n, (∫ x, ‖f n x‖ ^ 2 ∂D.vol) ≤ C ∧
      ∀ a, (∫ x, ‖g n a x‖ ^ 2 ∂D.vol) ≤ C) →
    ∃ (k : ℕ → ℕ) (u : X → Spinor) (v : Fin d.toNat → X → Spinor),
      StrictMono k ∧ H1 D u v ∧ StrongL2 D.vol (f ∘ k) u ∧
        ∀ a, WeakL2 D.vol (fun n => g (k n) a) (v a)

def euclidCube (d : Dim) (M : ℝ) : Set (Space d) :=
  {x | ∀ a, x a ∈ Set.Icc 0 M}

def RellichTools (d : Dim) : Prop :=
  (∀ M : ℝ, 1 ≤ M → RellichOn (whole d) (euclidCube d M)) ∧
  (∀ l, RellichOn (periodic d l) Set.univ)

end HubbardRegion
