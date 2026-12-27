-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regularity
public import HubbardRegion.Scaling

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

abbrev Direction := EuclideanSpace ℝ (Fin 3)

def pauliProject (n : Direction) (z : Spinor) : Spinor :=
  WithLp.toLp 2 (Matrix.mulVec
    (((1/2 : ℂ)) • (1 + ∑ a, (n a : ℂ) • pauli a)) z.ofLp)

variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] [PseudoMetricSpace X]

def SmoothTexture (D : Geometry d X) (O : Set X) (n : X → Direction) (G : Field d X j) : Prop :=
  IsOpen O ∧ D.vol O ≠ ⊤ ∧ ContDiffOn ℝ ∞ (n ∘ D.cover) (D.cover ⁻¹' O) ∧
    (∀ x ∈ O, ‖n x‖ = 1) ∧ gram D G = 1 ∧
    ∀ i, ContDiff ℝ ∞ (G.value i ∘ D.cover) ∧ HasCompactSupport (G.value i) ∧
      tsupport (G.value i) ⊆ O ∧
      (∀ a x, G.grad i a (D.cover x) =
        fderiv ℝ (G.value i ∘ D.cover) x (axis (d := d) a)) ∧
      ∀ x ∈ O, pauliProject (n x) (G.value i x) = G.value i x

def orbitalEnergy (D : Geometry d X) (O : Set X) (n : X → Direction)
    (G : Field d X j) (i : Fin j) : ℝ :=
  ∫ x in O, ∑ a,
    let v := G.grad i a x
    let w := pauliProject (n x) v
    ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2 ∂D.vol

def trialCost (D : Geometry d X) (O : Set X) (n : X → Direction) (G : Field d X j) : ℝ :=
  (∑ i, orbitalEnergy D O n G i) + exchangeDensity d.toNat * (D.vol O).toReal

/-- Proposition 2.8. Smooth spin direction on a bounded open set, with
orthonormal compactly supported orbitals in the corresponding line. -/
def SmoothApprox (D : Geometry d X) (j : ℕ) : Prop :=
  ∀ ξ : ℝ, 0 < ξ → ∃ (O : Set X) (n : X → Direction) (G : Field d X j),
    Bornology.IsBounded O ∧ SmoothTexture D O n G ∧ trialCost D O n G ≤ cost D j + ξ

/-- Proposition 4.2 in eventual upper-bound form. -/
def TrialUpper (D : Geometry d X) (j : ℕ) (target : Filter ℝ) : Prop :=
  ∀ (O : Set X) (n : X → Direction) (G : Field d X j),
    Bornology.IsBounded O → SmoothTexture D O n G →
    ∀ t : ℕ → Sample, Scaling d t target →
    ∀ c > trialCost D O n G, ∀ᶠ k in atTop, (t k).scaledY d j < c

theorem upper_from_smooth_trials {D : Geometry d X} {target : Filter ℝ}
    (hs : SmoothApprox D j) (ht : TrialUpper D j target)
    {t : ℕ → Sample} (h : Scaling d t target) :
    ∀ c > cost D j, ∀ᶠ k in atTop, (t k).scaledY d j < c := by
  intro c hc
  obtain ⟨O, n, G, hO, hn, he⟩ := hs ((c - cost D j) / 2) (by linarith)
  exact ht O n G hO hn t h c (by linarith)

/-- Lemma 3.3 in a spectral representation of the finite-rank density
operator. Each eigenvalue νᵢ is in [0,1]. -/
def SurfaceLower (d : Dim) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (m : ℕ) (O : Set (Space d)) (n : Space d → Direction)
      (G : Field d (Space d) m) (ν : Fin m → ℝ),
    SmoothTexture (whole d) O n G → (∀ i, ν i ∈ Set.Icc (0 : ℝ) 1) →
    let q := ∑ i, ν i * orbitalEnergy (whole d) O n G i
    let v := (volume O).toReal
    (∀ μ : ℝ, 0 < μ → μ * (∑ i, ν i) - fermiL1 d * μ ^ (1 + d.toReal / 2) * v ≤ q) ∧
    kappaConst d * (∑ i, ν i) + c * min v (v ^ (1 - 1 / d.toReal)) ≤
      q + exchangeDensity d.toNat * v

abbrev Lattice (d : Dim) := Fin d.toNat → ℤ

def dipoleEnergy (d : Dim) (q : Lattice d → ℝ) : ℝ :=
  ∑ a : Fin d.toNat, ∑' z : Lattice d,
    if z = 0 ∨ z + Pi.single a 1 = 0 then 0 else (q z - q (z + Pi.single a 1)) ^ 2

/-- Lemma 4.1. Odd reflection in the first coordinate and even reflection
in all other coordinates. The value at the omitted origin is zero. -/
def Dipole (d : Dim) : Prop :=
  let i : Fin d.toNat := ⟨0, by cases d <;> decide⟩
  let e : Lattice d := Pi.single i 1
  ∀ ξ : ℝ, 0 < ξ → ∃ q : Lattice d → ℝ,
    (Function.support q).Finite ∧ q 0 = 0 ∧
    (∀ (z : Lattice d) (a : Fin d.toNat), q (Function.update z a (-z a)) =
      if a = i then -q z else q z) ∧
    (1 - (q (-e) - q e)) ^ 2 + dipoleEnergy d q ≤ alpha d + ξ

end HubbardRegion
