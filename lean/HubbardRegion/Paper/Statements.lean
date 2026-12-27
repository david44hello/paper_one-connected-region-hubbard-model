-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion

/-! The five statements in this namespace use the same definitions and names as the independent
comparison file. For each of the two dimensions, Lean checks by definitional equality that the
corresponding theorem in the library proves the statement. -/

@[expose] public section
noncomputable section

namespace HubbardRegion.Paper

open HubbardCoexistence HubbardFerro HubbardSurface MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

local instance two_lower : Nat.AtLeastTwo (1 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 1
local instance four_lower : Nat.AtLeastTwo (3 + 1 : ℕ) := Nat.instAtLeastTwoHAddOfNat 3

def whole (d : Dim) : Geometry d (Space d) := ⟨volume, id⟩

def periodic (d : Dim) (l : Period) : Geometry d (Torus d l) where
  vol := Measure.pi (fun _ : Fin d.toNat => (volume : Measure (AddCircle l.val)))
  cover x i := (x i : AddCircle l.val)

/-- Difference of Green values at zero and at twice the first unit vector.
In dimension three the denominator is the discrete Laplacian symbol. -/
def gamma (d : Dim) : ℝ :=
  Dim.casesOn (motive := fun _ => ℝ) d (1 - 2 / Real.pi) (
    ∫ t : UnitAddTorus (Fin 3),
      2 * (UnitAddTorus.mFourier (Pi.single 0 (1 : ℤ)) t : ℂ).im ^ 2 /
        ∑ i : Fin 3, ‖(UnitAddTorus.mFourier (Pi.single i (1 : ℤ)) t : ℂ) - 1‖ ^ 2)

def alpha (d : Dim) := (1 - gamma d) / (1 + gamma d)

variable {d : Dim} {X : Type} [MeasurableSpace X] {j : ℕ}

/-- A weak derivative on the cover, tested against every smooth compactly
supported scalar function. We require local integrability here and impose L² on the base in H1. -/
def WeakPartial (v : Space d) (f g : Space d → Spinor) : Prop :=
  LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
  ∀ φ : Space d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, φ x • g x) = -(∫ x, (fderiv ℝ φ x v) • f x)

def H1 (D : Geometry d X) (f : X → Spinor) (g : Fin d.toNat → X → Spinor) : Prop :=
  MemLp f 2 D.vol ∧ ∀ a, MemLp (g a) 2 D.vol ∧
    WeakPartial (axis (d := d) a) (f ∘ D.cover) (g a ∘ D.cover)

def kineticDensity (F : Field d X j) (x : X) : ℝ :=
  ∑ i, ∑ a,
    let v := F.grad i a x
    let w := project F x v
    ‖w‖ ^ 2 + alpha d * ‖v - w‖ ^ 2

def kinetic (D : Geometry d X) (F : Field d X j) : ℝ :=
  ∫ x in phase F, kineticDensity F x ∂D.vol

def Admissible (D : Geometry d X) (F : Field d X j) : Prop :=
  (∀ i, H1 D (F.value i) (F.grad i)) ∧ gram D F = 1 ∧ RankOne D F

/-- Restrict the real-valued infimum to finite-energy competitors. -/
def Competitor (D : Geometry d X) (F : Field d X j) : Prop :=
  Admissible D F ∧ D.vol (phase F) ≠ ⊤ ∧ IntegrableOn (kineticDensity F) (phase F) D.vol

def energy (D : Geometry d X) (F : Field d X j) : ℝ :=
  kinetic D F + exchangeDensity d.toNat * (D.vol (phase F)).toReal

def cost (D : Geometry d X) (j : ℕ) : ℝ :=
  sInf {r | ∃ F : Field d X j, Competitor D F ∧ energy D F = r}

def Minimizes (D : Geometry d X) (F : Field d X j) : Prop :=
  Competitor D F ∧ energy D F = cost D j

def Attained (D : Geometry d X) (j : ℕ) : Prop :=
  ∃ F : Field d X j, Minimizes D F

def ConnectedMinimizers [TopologicalSpace X] (D : Geometry d X) (j : ℕ) : Prop :=
  ∀ F : Field d X j, Minimizes D F →
    IsCompact (support D F) ∧ IsConnected (support D F) ∧ support D F =ᵐ[D.vol] phase F

def StrictBinding (d : Dim) : Prop :=
  ∀ j k : ℕ, 1 ≤ j → 1 ≤ k →
    cost (whole d) (j+k) < cost (whole d) j + cost (whole d) k

section Observables
variable {l : Period} {s : Sample}

def positionOp (s : Sample) (G : C(Points d l j, ℝ)) : Operators d s :=
  let proj := projectionOp (Sites d s)
  proj * (∑ X : Finset (Sites d s), (testValue s G X : ℂ) • holeSetProj X) * proj

/-- Each bond occurs in both orders. The sum of the endpoint test values
has coefficient 1/(4 R^d) for each order. -/
def exchangeTest (s : Sample) (g : C(Torus d l, ℝ)) : Operators d s :=
  ∑ x : Sites d s, ∑ y : Sites d s, if (torusGraph d.toNat s.L).Adj x y then
    (( (g (embed (d := d) (s := s) l x) + g (embed (d := d) (s := s) l y)) /
      (4 * s.R d ^ d.toNat) : ℝ) : ℂ) • singletOp x y
    else 0

/-- Both sides of the joint test are restricted to the no-double-occupation sector. -/
def jointOp (s : Sample) (G : C(Points d l j, ℝ)) (g : C(Torus d l, ℝ)) : Operators d s :=
  positionOp s G * exchangeTest s g * projectionOp (Sites d s)

def Component (p : Law d l j) : Prop :=
  symmetricLaw p ∧ IsConnected (region p) ∧
  (∀ᵐ x ∂(p : Measure (Points d l j)), ∀ i, x i ∈ region p) ∧
  (∃ ρ : Torus d l → ℝ, Integrable ρ (periodic d l).vol ∧
    (∀ᵐ x ∂(periodic d l).vol, 0 ≤ ρ x) ∧
    (∫ x, ρ x ∂(periodic d l).vol) = (j : ℝ) ∧
    intensity p = (periodic d l).vol.withDensity (fun x => ENNReal.ofReal (ρ x)) ∧
    (∀ᵐ x ∂(periodic d l).vol.restrict (region p), 0 < ρ x)) ∧
  ∃ F : Field d (Torus d l) j, Minimizes (periodic d l) F ∧
    support (periodic d l) F = region p

def spinMean (G : C(Points d l j, ℝ)) (g : C(Torus d l, ℝ)) (p : Law d l j) : ℝ :=
  testMean G p * (exchangeDensity d.toNat * ∫ x in (region p)ᶜ, g x ∂(periodic d l).vol)

/-- The same subsequence and mixture work for every continuous test pair
with symmetric position test. -/
def RegionLimit (d : Dim) (j : ℕ) (l : Period) (t : ℕ → Sample)
    (ρ : ∀ n, Operators d (t n)) : Prop :=
  Tendsto (fun n => doubleProbability (d := d) (s := t n) (ρ n)) atTop (𝓝 0) ∧
  ∃ (k : ℕ → ℕ) (m : ProbabilityMeasure (Law d l j)), StrictMono k ∧
    (∀ᵐ p ∂(m : Measure (Law d l j)), Component p) ∧
    ∀ G : C(Points d l j, ℝ), symmetricTest G →
    Integrable (testMean G) (m : Measure (Law d l j)) ∧
    Tendsto (fun n => stateExpect (positionOp (t (k n)) G) (ρ (k n))) atTop
      (𝓝 (∫ p, testMean G p ∂(m : Measure (Law d l j)))) ∧
    ∀ g : C(Torus d l, ℝ), Integrable (spinMean G g) (m : Measure (Law d l j)) ∧
    Tendsto (fun n => stateExpect (jointOp (t (k n)) G g)
      (ρ (k n))) atTop (𝓝 (∫ p, spinMean G g p ∂(m : Measure (Law d l j))))

def OneRegion (d : Dim) (j : ℕ) (l : Period) : Prop :=
  ∀ (m : Model) (t : ℕ → Sample), Scaling d t (𝓝 l.val) →
    ∀ ρ : ∀ n, Operators d (t n), (∀ n, Ground m d j (t n) (ρ n)) →
      RegionLimit d j l t ρ

end Observables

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

/-- Theorem 1.4. In dimension 2 or 3, take U > 0, even L ≥ 4, fixed j ≥ 1 and j ≤ N.
As R tends to infinity and L/R tends to ℓ > 0, the joint limits hold along a subsequence
for ground states with N−j electrons. -/
def RegionTheorem (d : Dim) : Prop := ∀ j : ℕ, 1 ≤ j → ∀ l : Period, OneRegion d j l

/-- Theorem 1.5. One dimension-dependent constant for the continuum estimates,
near-minimizing projected states and Hubbard ground states under the volume bound. -/
def SizeTheorem (d : Dim) : Prop := SizeResult d

/-- Theorem 1.1. In dimension 2 or 3, for fixed j ≥ 1, the infima are attained on Euclidean
space and on every torus of side ℓ > 0. The H¹ spinors are orthonormal in L², with rank at most
one almost everywhere, finite phase volume and integrable kinetic density. On even
lattices L ≥ 4 with U > 0 as R tends to infinity, the two
scaled energies converge to the corresponding infimum when L/R tends to infinity or to ℓ > 0. -/
theorem theorem_1_1 (d : Dim) : LimitTheorem d := by
  cases d <;> exact HubbardRegion.theorem_1_1 _

/-- Theorem 1.2. In dimension 2 or 3 and for each j ≥ 1, every minimizing tuple in Euclidean
space or on a torus of positive side has compact connected essential support equal almost
everywhere to its phase. The Euclidean costs bind strictly for every pair of positive counts. -/
theorem theorem_1_2 (d : Dim) : ConnectedTheorem d := by
  cases d <;> exact HubbardRegion.theorem_1_2 _

/-- Corollary 1.3. For dimension 2 or 3, U > 0 and fixed j,k ≥ 1, both models have a common positive
gap coefficient g and threshold R₀. For R ≥ R₀ and even L ≥ 4 with L ≥ R₀ R the energy
difference at counts j,k versus j+k,0 is at least g/R². -/
theorem corollary_1_3 (d : Dim) : BindingCorollary d := by
  cases d <;> exact HubbardRegion.corollary_1_3 _

/-- Theorem 1.4. In dimension 2 or 3, fix j ≥ 1 and ℓ > 0. On even tori L ≥ 4 with U > 0 and j ≤ N take
pure or mixed ground states with N−j electrons in either model. As R tends to infinity and L/R
tends to ℓ, double occupation vanishes in probability. One subsequence and one mixture give the
position and joint exchange limits for all real-valued continuous test pairs with symmetric
position test.
Almost every component has one connected region. -/
theorem theorem_1_4 (d : Dim) : RegionTheorem d := by
  cases d <;> exact HubbardRegion.theorem_1_4 _

/-- Theorem 1.5. For dimension 2 or 3, one C > 0 works for all j ≥ 1. Put D = C j^(1/d). The
continuum bounds hold on Euclidean space and on tori with ℓ ≥ D. For each j ≥ 1 and ζ > 0 there
are R₀, ε > 0. Take U > 0, R ≥ R₀, even L ≥ 4, L ≥ D R and j ≤ N. Cubes are closed and parallel
to the axes, with wraparound allowed on a torus. For projected states with j holes and
energy at most F_j + ε/R², with probability at least 1−ζ there exists a cube of side D R/2
containing all j holes. For Hubbard ground states with N−j electrons require also L^d ≤ ε U²/R².
Then no double occupation and such containment hold jointly with probability at least 1−ζ. -/
theorem theorem_1_5 (d : Dim) : SizeTheorem d := by
  cases d <;> exact HubbardRegion.theorem_1_5 _

end HubbardRegion.Paper
