-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum
public import HubbardRegion.Scaling

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

abbrev Sites (d : Dim) (s : Sample) := Site d.toNat s.L
abbrev Operators (d : Dim) (s : Sample) := Module.End ℂ (Fock (Sites d s × Fin 2))
abbrev Points (d : Dim) (l : Period) (j : ℕ) := Fin j → Torus d l
abbrev Law (d : Dim) (l : Period) (j : ℕ) := ProbabilityMeasure (Points d l j)

/-- Both the Hubbard and the projected state are allowed to be mixed. -/
def Ground (m : Model) (d : Dim) (j : ℕ) (s : Sample) (ρ : Operators d s) : Prop :=
  j ≤ torusSites d s.L ∧
  match m with
  | .hubbard => IsGroundState (hubbardOp (torusGraph d.toNat s.L) s.U)
      (electronSector (Sites d s × Fin 2) (torusSites d s.L - j)) ρ
  | .tJ => IsTJGround d s.L s.U j ρ

variable {d : Dim} {l : Period} {j : ℕ} {s : Sample}

/-- The torus point at a lattice site uses the exact length ratio ℓ/L. -/
def embed (l : Period) (x : Sites d s) : Torus d l :=
  fun a => ((l.val * ((x a).val : ℝ) / s.L : ℝ) : AddCircle l.val)

def symmetricTest (G : C(Points d l j, ℝ)) : Prop :=
  ∀ x (σ : Equiv.Perm (Fin j)), G (x ∘ σ) = G x

def symmetricLaw (p : Law d l j) : Prop :=
  ∀ σ : Equiv.Perm (Fin j),
    (p : Measure (Points d l j)).map (fun x => x ∘ σ) = (p : Measure (Points d l j))

def intensity (p : Law d l j) : Measure (Torus d l) :=
  ∑ i, (p : Measure (Points d l j)).map (fun x => x i)

def region (p : Law d l j) : Set (Torus d l) := (intensity p).support

/-- The order used here is immaterial for a symmetric test. Configurations
of the wrong cardinality have zero weight in the projected j-hole sector. -/
def testValue (s : Sample) (G : C(Points d l j, ℝ)) (X : Finset (Sites d s)) : ℝ :=
  if h : X.card = j then
    G (fun i => embed (s := s) (d := d) l ((X.equivFinOfCardEq h).symm i).val)
  else 0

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

def doubleProbability (ρ : Operators d s) : ℝ :=
  stateExpect (1 - projectionOp (Sites d s)) ρ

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

def testMean (G : C(Points d l j, ℝ)) (p : Law d l j) : ℝ :=
  ∫ x, G x ∂(p : Measure (Points d l j))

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

end HubbardRegion
