-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! The variational statements in Section 2. Compact tests on the cover avoid
choosing representatives on the seams of a fundamental domain. -/
open scoped Matrix.Norms.L2Operator

variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]

def SobolevTuple (D : Geometry d X) (G : Field d X j) : Prop :=
  ∀ i, H1 D (G.value i) (G.grad i)

/-- Lemma 2.1 for finite phase volume. With infinite phase volume the
right hand side of the extended-real inequality is infinite. -/
def GramBound (D : Geometry d X) (j : ℕ) : Prop :=
  ∀ G : Field d X j, SobolevTuple D G → RankOne D G →
    D.vol (phase G) ≠ ⊤ → ‖gram D G - 1‖ ≤ 1 / 2 →
    cost D j ≤ (1 + 2 * ‖gram D G - 1‖) * kinetic D G +
      exchangeDensity d.toNat * (D.vol (phase G)).toReal

def boxClass (d : Dim) (j : ℕ) (M : ℝ) (F : Field d (Space d) j) : Prop :=
  Competitor (whole d) F ∧ ∀ᵐ x ∂volume, x ∈ phase F → ∀ a, x a ∈ Set.Icc 0 M

def boxCost (d : Dim) (j : ℕ) (M : ℝ) : ℝ :=
  sInf {r | ∃ F, boxClass d j M F ∧ energy (whole d) F = r}

def wholeOrBox (d : Dim) (j : ℕ) (F : Field d (Space d) j) : Prop :=
  Minimizes (whole d) F ∨
  ∃ M : ℝ, 1 ≤ M ∧ boxClass d j M F ∧ energy (whole d) F = boxCost d j M

def localBall (D : Geometry d X) (y : Space d) (r : ℝ) : Set X :=
  D.cover '' Metric.ball y r

def magnitude (F : Field d X j) (x : X) := Real.sqrt (density F x)

def RealSobolev (D : Geometry d X) (u : X → ℝ) (du : Fin d.toNat → X → ℝ) : Prop :=
  MemLp u 2 D.vol ∧ ∀ a, MemLp (du a) 2 D.vol ∧
    ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x * du a (D.cover x)) =
        -(∫ x, (fderiv ℝ φ x (axis (d := d) a)) * u (D.cover x))

def gradientSq (d : Dim) (du : Fin d.toNat → X → ℝ) (x : X) :=
  ∑ a, du a x ^ 2

def subInequality [TopologicalSpace X] (D : Geometry d X) (F : Field d X j) (Λ : ℝ)
    (du : Fin d.toNat → X → ℝ) : Prop :=
  ∀ (φ : X → ℝ) (dφ : Fin d.toNat → X → ℝ), RealSobolev D φ dφ → HasCompactSupport φ →
    (∀ x, 0 ≤ φ x) → (∃ K, LipschitzWith K (φ ∘ D.cover)) →
    let u := magnitude F
    let b := fun x => φ x * (kineticDensity F x - gradientSq (d := d) du x) / u x
    IntegrableOn b (phase F) D.vol ∧
    (∫ x in phase F, b x ∂D.vol) ≤
      -(∫ x, ∑ a, dφ a x * du a x ∂D.vol) + Λ * ∫ x, φ x * u x ∂D.vol

/-- Lemma 2.2 with a single choice of representative for every small ball. -/
def SubharmonicEstimate [TopologicalSpace X] (D : Geometry d X) (j : ℕ)
    (family : Field d X j → Prop) (Λ r₁ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ F, family F →
    (∃ du, RealSobolev D (magnitude F) du ∧
      subInequality D F Λ du) ∧
    ∃ u : X → ℝ, u =ᵐ[D.vol] magnitude F ∧ (∀ x, 0 ≤ u x ∧ u x ≤ C) ∧
      ∀ (y : Space d) (r : ℝ), 0 < r → r ≤ r₁ →
      u (D.cover y) ≤ C / r ^ d.toNat * ∫ x in localBall D y r, u x ∂D.vol

/-- Lemma 2.3 in the essential-bound form. Constants are uniform in box size. -/
def LinearGrowth (D : Geometry d X) (j : ℕ) (family : Field d X j → Prop) : Prop :=
  ∃ c r₀ : ℝ, c ∈ Set.Ioo (0 : ℝ) 1 ∧ r₀ ∈ Set.Ioo (0 : ℝ) 1 ∧
    ∀ F, family F → ∀ y : Space d, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      (∀ᵐ x ∂D.vol.restrict (localBall D y r), magnitude F x ≤ c*r) →
      ∀ᵐ x ∂D.vol.restrict (localBall D y (r/2)), magnitude F x = 0

def RegularityEstimates (d : Dim) (j : ℕ) : Prop :=
  (SubharmonicEstimate (whole d) j (wholeOrBox d j) (boxCost d j 1) 1 ∧
   LinearGrowth (whole d) j (wholeOrBox d j)) ∧
  ∀ l : Period, SubharmonicEstimate (periodic d l) j (Minimizes (periodic d l))
      (cost (periodic d l) j) (min 1 (l.val / 4)) ∧
    LinearGrowth (periodic d l) j (Minimizes (periodic d l))

/-- Lemma 2.5, including the null-set assertion at every minimizer. -/
def Existence (D : Geometry d X) [TopologicalSpace X] (j : ℕ) : Prop :=
  Attained D j ∧ ∀ F : Field d X j, Minimizes D F →
    IsCompact (support D F) ∧ D.vol (support D F \ phase F) = 0

def WeakL2 (μ : Measure X) (f : ℕ → X → Spinor) (u : X → Spinor) : Prop :=
  ∀ g : X → Spinor, MemLp g 2 μ →
    Tendsto (fun n => ∫ x, ⟪g x, f n x⟫_ℂ ∂μ) atTop (𝓝 (∫ x, ⟪g x, u x⟫_ℂ ∂μ))

def StrongL2 (μ : Measure X) (f : ℕ → X → Spinor) (u : X → Spinor) : Prop :=
  Tendsto (fun n => eLpNorm (f n - u) 2 μ) atTop (𝓝 0)

def weakSequence (μ : Measure X) (F : ℕ → Field d X j) (G : Field d X j) : Prop :=
  ∀ i, StrongL2 μ (fun n => (F n).value i) (G.value i) ∧
    ∀ a, WeakL2 μ (fun n => (F n).grad i a) (G.grad i a)

def localKinetic (μ : Measure X) (B : Set X) (G : Field d X j) :=
  ∫ x in B ∩ phase G, kineticDensity G x ∂μ

/-- Lemma 2.4. The local kinetic lower bound is stated with every strict
lower test, avoiding real liminf defaults for unbounded sequences. -/
def Closedness (D : Geometry d X) (j : ℕ) (H : Field d X j → Prop) : Prop :=
  ∀ (F : ℕ → Field d X j) (G : Field d X j),
    (∀ n, H (F n) ∧ RankOne D (F n)) → H G → weakSequence D.vol F G →
    RankOne D G ∧ ∀ B, MeasurableSet B →
      (∀ a < localKinetic D.vol B G, ∀ᶠ n in atTop, a < localKinetic D.vol B (F n)) ∧
      D.vol (B ∩ phase G) ≤ liminf (fun n => D.vol (B ∩ phase (F n))) atTop ∧
      (Tendsto (fun n => localKinetic D.vol B (F n)) atTop (𝓝 (localKinetic D.vol B G)) →
        ∀ i a, StrongL2 (D.vol.restrict (B ∩ phase G)) (fun n => (F n).grad i a) (G.grad i a))

end HubbardRegion
