-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trials
public import HubbardRegion.Scaling

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open scoped Matrix ComplexOrder

abbrev SpinMatrix := Matrix (Fin 2) (Fin 2) ℂ

/-- A finite set of sites and two matrix-valued functions.
`AdmissibleKernel` imposes the line-projection and zero-extension conditions. -/
structure Kernel (V : Type) where
  sites : Finset V
  P : V → SpinMatrix
  Γ : V → V → SpinMatrix

variable {V : Type} {d : Dim} {X : Type} [MeasurableSpace X]

open Classical in
def AdmissibleKernel (K : Kernel V) : Prop :=
  (∀ x ∈ K.sites, (K.P x).IsHermitian ∧ K.P x * K.P x = K.P x ∧ (K.P x).trace = 1) ∧
  (∀ x ∉ K.sites, K.P x = 0 ∧ ∀ y, K.Γ x y = 0 ∧ K.Γ y x = 0) ∧
  let Γ : Matrix (↥K.sites × Fin 2) (↥K.sites × Fin 2) ℂ :=
    Matrix.of fun x y => K.Γ x.1.val y.1.val x.2 y.2
  let P : Matrix (↥K.sites × Fin 2) (↥K.sites × Fin 2) ℂ :=
    Matrix.of fun x y => if x.1 = y.1 then K.P x.1.val x.2 y.2 else 0
  Γ.PosSemidef ∧ (P - Γ).PosSemidef

def particleCount (K : Kernel V) := ∑ x ∈ K.sites, (K.Γ x x).trace.re

def bondContribution (K : Kernel V) (a : ℝ) (x y : V) : ℝ :=
  let A := (a : ℂ) • (1 : SpinMatrix) + (((1-a)/2 : ℝ) : ℂ) • (K.P x + K.P y)
  (A * (K.Γ x x + K.Γ y y - K.Γ x y - K.Γ y x)).trace.re

/-- Equal mass per dyadic block and uniform counting measure inside each block. -/
def blockAverage (n₀ s₀ : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Finset.range n₀,
    let m := 2 ^ n * s₀
    (∑ s ∈ Finset.Ico m (2*m), f s) / m) / n₀

def differenceForm (d : Dim) [AddCommGroup V] (K : Kernel V) (a : ℝ) (n₀ s₀ : ℕ)
    (step : Fin d.toNat → V) : ℝ :=
  ∑ i, blockAverage n₀ s₀ fun s =>
    (∑' x : V, bondContribution K a x (x + s • step i)) / (s : ℝ) ^ 2

def scaledFunctional (d : Dim) [AddCommGroup V] (K : Kernel V) (a R : ℝ) (n₀ s₀ : ℕ)
    (step : Fin d.toNat → V) : ℝ :=
  R ^ 2 * differenceForm (d := d) K a n₀ s₀ step +
    exchangeDensity d.toNat * K.sites.card / R ^ d.toNat

def CompactConclusion (D : Geometry d X) (j : ℕ) (a b : ℝ)
    (dens : ℕ → X → ℝ) (occupied : ℕ → Set X) : Prop :=
  ∃ (k : ℕ → ℕ) (ρ : X → ℝ) (F : Field d X j), StrictMono k ∧
    Integrable ρ D.vol ∧ (∀ x, 0 ≤ ρ x) ∧
    Tendsto (fun n => eLpNorm (dens (k n) - ρ) 1 D.vol) atTop (𝓝 0) ∧
    (∫ x, ρ x ∂D.vol) = (j : ℝ) ∧
    (∃ du, RealSobolev D (fun x => Real.sqrt (ρ x)) du ∧
      (∫ x, gradientSq d du x ∂D.vol) ≤ b / a) ∧
    let A := {x | 0 < ρ x}
    Competitor D F ∧ phase F ⊆ A ∧ D.vol A ≠ ⊤ ∧
    a / alpha d * energy D F + exchangeDensity d.toNat * (D.vol (A \ phase F)).toReal ≤ b ∧
    a / alpha d * cost D j ≤ b ∧
    (a = alpha d → b = cost D j →
      Minimizes D F ∧ A =ᵐ[D.vol] phase F ∧
      Tendsto (fun n => D.vol (symmDiff (occupied (k n)) (phase F))) atTop (𝓝 0))

/-- The hypotheses common to the whole lattice and periodic cases.
For the periodic case the physical mesh is ℓ/L. -/
def CompactSequence (D : Geometry d X) (j : ℕ) (groups : ℕ → Type)
    [∀ i, AddCommGroup (groups i)] (step : ∀ i, Fin d.toNat → groups i)
    (locate : ∀ i, X → groups i) (R : ℕ → ℝ) (K : ∀ i, Kernel (groups i)) : Prop :=
  ∀ (a : ℕ → ℝ) (s₀ n₀ : ℕ → ℕ) (a₀ b : ℝ),
    (∀ i, AdmissibleKernel (K i) ∧ a i ∈ Set.Ioo 0 (alpha d) ∧ 1 ≤ s₀ i ∧ 1 ≤ n₀ i) →
    a₀ ∈ Set.Ioc 0 (alpha d) → Tendsto a atTop (𝓝 a₀) →
    Tendsto s₀ atTop atTop →
    Tendsto (fun i => (2 : ℝ) ^ n₀ i * s₀ i / R i) atTop (𝓝 0) →
    Tendsto (fun i => particleCount (K i)) atTop (𝓝 (j : ℝ)) →
    Tendsto (fun i => scaledFunctional d (K i) (a i) (R i) (n₀ i) (s₀ i) (step i))
      atTop (𝓝 b) →
    CompactConclusion D j a₀ b
      (fun i x => R i ^ d.toNat * ((K i).Γ (locate i x) (locate i x)).trace.re)
      (fun i => {x | locate i x ∈ (K i).sites})

/-- Lemma 5.1. After translation the finite lattice sets fit in [0,MR]^d.
On the torus the inverse mesh equals L/ℓ exactly. -/
def KernelCompactness (d : Dim) (j : ℕ) : Prop :=
  (∀ (M : ℝ) (R : ℕ → ℝ) (K : ℕ → Kernel (Lattice d)), 1 ≤ M →
    (∀ i, 0 < R i) → Tendsto R atTop atTop →
    (∀ i, ∀ x ∈ (K i).sites, ∀ a, (x a : ℝ) ∈ Set.Icc 0 (M * R i)) →
    CompactSequence (whole d) j (fun _ => Lattice d) (fun _ a => Pi.single a 1)
      (fun i x a => ⌊R i * x a⌋) R K) ∧
  ∀ (l : Period) (t : ℕ → Sample), Scaling d t (𝓝 l.val) →
    let R := fun i => ((t i).L : ℝ) / l.val
    ∀ K : ∀ i, Kernel (Site d.toNat (t i).L),
    CompactSequence (periodic d l) j (fun i => Site d.toNat (t i).L)
      (fun _ a => Pi.single a 1)
      (fun i x a => (⌊R i * ((AddCircle.equivIco l.val 0) (x a)).val⌋ : ZMod (t i).L)) R K

end HubbardRegion
