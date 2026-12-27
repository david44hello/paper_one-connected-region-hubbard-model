-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regularity

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! Interior tests, exterior contact and the two blow-up statements. -/

variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]

def InteriorTest (U : Set (Space d)) (φ : Space d → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

def InteriorH1 (U : Set (Space d)) (F : Field d (Space d) j) : Prop :=
  ∀ i, MemLp (F.value i) 2 (volume.restrict U) ∧
    ∀ a, MemLp (F.grad i a) 2 (volume.restrict U) ∧
    ∀ φ, InteriorTest U φ →
      (∫ x in U, φ x • F.grad i a x) = -(∫ x in U, fderiv ℝ φ x (axis (d := d) a) • F.value i x)

def closureClaims (d : Dim) (j : ℕ) : Prop :=
  Closedness (whole d) j (SobolevTuple (whole d)) ∧
  (∀ l, Closedness (periodic d l) j (SobolevTuple (periodic d l))) ∧
  ∀ (x : Space d) (r : ℝ), 0 < r →
    let U := Metric.ball x r
    Closedness (d := d) ⟨volume.restrict U, id⟩ j (InteriorH1 U)

def EigenTuple (D : Geometry d X) (F : Field d X j) (eigenvalues : Fin j → ℝ) : Prop :=
  ∀ i (g : X → Spinor) (dg : Fin d.toNat → X → Spinor), H1 D g dg →
    (∀ᵐ x ∂D.vol, project F x (g x) = g x) →
    (∫ x in phase F, ∑ a,
      let v := F.grad i a x
      let w := dg a x
      ⟪project F x v, project F x w⟫_ℂ +
        (alpha d : ℂ) * ⟪v - project F x v, w - project F x w⟫_ℂ ∂D.vol) =
      (eigenvalues i : ℂ) * ∫ x, ⟪F.value i x, g x⟫_ℂ ∂D.vol

def negativePart (ν x : Space d) : ℝ := max (-⟪x, ν⟫_ℝ) 0

def scalarInterior (U : Set (Space d)) (v : Space d → ℝ) (dv : Space d → Space d) : Prop :=
  MemLp v 2 (volume.restrict U) ∧ MemLp dv 2 (volume.restrict U) ∧
  ∀ φ, InteriorTest U φ → ∀ z : Space d,
    (∫ x in U, φ x * ⟪dv x,z⟫_ℝ) = -(∫ x in U, fderiv ℝ φ x z * v x)

/-- Lemma 2.6. The lower bound is on the essential supremum in every ball.
Nonnegativity and the distributional Laplacian inequality are local. -/
def HalfSpaceLimit (d : Dim) : Prop :=
  ∀ (ν : Space d) (r₁ c C : ℝ), ‖ν‖ = 1 → 0 < r₁ → 0 < c → 0 < C →
    let U := Metric.ball (0 : Space d) r₁
    ∀ (v : Space d → ℝ) (dv : Space d → Space d), scalarInterior U v dv →
    (∃ M : ℝ, ∀ᵐ x ∂volume.restrict U, v x ∈ Set.Icc 0 M) →
    (∀ φ, InteriorTest U φ → (∀ x, 0 ≤ φ x) →
      (∫ x in U, ⟪dv x, gradient φ x⟫_ℝ) ≤ C * ∫ x in U, φ x) →
    (∀ r : ℝ, 0 < r → r ≤ r₁ → ∀ a < c*r,
      ∃ᵐ x ∂volume.restrict (Metric.ball (0 : Space d) r), a < v x) →
    ((∀ᵐ x ∂volume.restrict U, 0 ≤ ⟪x,ν⟫_ℝ → v x = 0) ∨
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ᵐ x ∂volume.restrict (U ∩ Metric.ball (ρ • ν) ρ), v x = 0) →
    ∃ β : ℝ, 0 < β ∧
      Tendsto (fun r : ℝ => eLpNorm (fun x => v (r • x) / r - β * negativePart ν x)
        2 (volume.restrict (Metric.ball (0 : Space d) 2))) (𝓝[>] 0) (𝓝 0)

def blowUp (D : Geometry d X) (F : Field d X j) (p : Space d) (r : ℝ) :
    Field d (Space d) j where
  value i x := r⁻¹ • F.value i (D.cover (p + r • x))
  grad i a x := F.grad i a (D.cover (p + r • x))

open Classical in
def profile (ν : Space d) (β : ℝ) (g : EuclideanSpace ℂ (Fin j)) (χ : Spinor) :
    Field d (Space d) j where
  value i x := (β * negativePart ν x) • (g i • χ)
  grad i a x := if ⟪x,ν⟫_ℝ < 0 then (-β * ν a) • (g i • χ) else 0

def strongH1Ball (F : ℕ → Field d (Space d) j) (G : Field d (Space d) j) : Prop :=
  let μ := volume.restrict (Metric.ball (0 : Space d) 1)
  ∀ i, StrongL2 μ (fun n => (F n).value i) (G.value i) ∧
    ∀ a, StrongL2 μ (fun n => (F n).grad i a) (G.grad i a)

/-- Lemma 2.7. The slope is chosen before the null sequence. The unit
spinor and vector of coefficients are allowed to depend on the subsequence. -/
def ContactLimit [TopologicalSpace X] (D : Geometry d X) (j : ℕ) (maxRadius : ℝ → Prop) : Prop :=
  ∀ (F : Field d X j) (eigenvalues : Fin j → ℝ), Minimizes D F → EigenTuple D F eigenvalues →
    ∀ (p ν : Space d) (ρ : ℝ), D.cover p ∈ support D F → ‖ν‖ = 1 → 0 < ρ → maxRadius ρ →
    Disjoint (localBall D (p + ρ • ν) ρ) (support D F) →
    ∃ β : ℝ, 0 < β ∧ ∀ r : ℕ → ℝ, Tendsto r atTop (𝓝[>] 0) →
      ∃ (k : ℕ → ℕ) (g : EuclideanSpace ℂ (Fin j)) (χ : Spinor),
        StrictMono k ∧ ‖g‖ = 1 ∧ ‖χ‖ = 1 ∧
        strongH1Ball (fun n => blowUp D F p (r (k n))) (profile ν β g χ) ∧
        Tendsto (fun n => volume {x : Space d | x ∈ Metric.ball 0 1 ∧
          ⟪x,ν⟫_ℝ < 0 ∧ density (blowUp D F p (r (k n))) x = 0}) atTop (𝓝 0)

end HubbardRegion
