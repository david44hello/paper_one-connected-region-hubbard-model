-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size
public import HubbardSurface.Defs

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

def Projected (d : Dim) (j : ℕ) (s : Sample) (ρ : Operators d s) : Prop :=
  j ≤ torusSites d s.L ∧ ρ.IsPositive ∧ LinearMap.trace ℂ _ ρ = 1 ∧
    LinearMap.range ρ ≤ projectedSpace (Sites d s) ⊓
      electronSector (Sites d s × Fin 2) (torusSites d s.L - j)

def scaledState (d : Dim) (j : ℕ) (s : Sample) (ρ : Operators d s) : ℝ :=
  s.R d ^ 2 * stateDopingY d s.L s.U j ρ

def boxSides (d : Dim) (Q : Box d.toNat) (M R : ℝ) : Prop :=
  ∀ i, ⌈M * R⌉₊ ≤ Q.side i ∧ Q.side i ≤ 2 * ⌈M * R⌉₊

def InBox (d : Dim) (s : Sample) (ρ : Operators d s) (Q : Box d.toNat) : Prop :=
  ∀ S : Finset (Sites d s × Fin 2), 0 < basisProb ρ S →
    emptySites S ⊆ Q.sites.image (fun z a => (z a : ZMod s.L))

/-- Proposition 5.2(a), arbitrary projected states with all holes in one box. -/
def BoxStates (d : Dim) (j : ℕ) : Prop :=
  ∀ (M : ℝ) (t : ℕ → Sample) (ρ : ∀ i, Operators d (t i)) (e : ℝ),
    1 ≤ M → Tendsto (fun i => (t i).R d) atTop atTop →
    (∀ i, Projected d j (t i) (ρ i) ∧
      ((t i).L : ℝ) ∈ Set.Icc (4 * M * (t i).R d) (4 * M * (t i).R d + 2) ∧
      ∃ Q, boxSides d Q M ((t i).R d) ∧ InBox d (t i) (ρ i) Q) →
    Tendsto (fun i => scaledState d j (t i) (ρ i)) atTop (𝓝 e) → cost (whole d) j ≤ e

/-- Proposition 5.2(b), including the equality case. -/
def TorusStates (d : Dim) (j : ℕ) (l : Period) : Prop :=
  ∀ (t : ℕ → Sample) (ρ : ∀ i, Operators d (t i)) (e : ℝ),
    Scaling d t (𝓝 l.val) → (∀ i, Projected d j (t i) (ρ i)) →
    Tendsto (fun i => scaledState d j (t i) (ρ i)) atTop (𝓝 e) →
    cost (periodic d l) j ≤ e ∧ (e = cost (periodic d l) j → RegionLimit d j l t ρ)

/-- Corollary 5.3, uniform over open boxes at a fixed scale. -/
def BoxLower (d : Dim) (j : ℕ) : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∀ c < cost (whole d) j, ∃ R₀ : ℝ, 0 < R₀ ∧
    ∀ U : ℝ, 0 < U → R₀ ≤ polaronR d U → ∀ Q, boxSides d Q M (polaronR d U) →
      j ≤ Q.sites.card →
      c ≤ polaronR d U ^ 2 * (boxEnergy Q (exchangeJ U) j +
        exchangeDensity d.toNat * exchangeJ U * Q.sites.card)

/-- Lemma 6.1 for fixed j and error probability ζ. -/
def Clustering (d : Dim) (j : ℕ) : Prop :=
  ∀ ζ : ℝ, 0 < ζ → ∃ M R₀ ε : ℝ, 0 < M ∧ 0 < R₀ ∧ 0 < ε ∧
    ∀ s : Sample, R₀ ≤ s.R d → R₀ * s.R d ≤ s.L → j ≤ torusSites d s.L →
    ∀ ρ : Operators d s, IsNearTJGround d s.L s.U j (ε / s.R d ^ 2) ρ →
      1 - ζ ≤ clusterProbability d s (M * s.R d) ρ

/-- All contractions on the projected subspace, written as compressions.
The trace difference is complex, with a bound on its norm. -/
def CloseProjected (d : Dim) (s : Sample) (ρ σ : Operators d s) (δ : ℝ) : Prop :=
  let P := projectionOp (Sites d s)
  ∀ O : Operators d s, (∀ v, ‖(P * O * P) v‖ ≤ ‖v‖) →
    ‖LinearMap.trace ℂ _ (P * O * P * ρ) - LinearMap.trace ℂ _ (P * O * P * σ)‖ ≤ δ

/-- Lemma 6.2. The same projected density works for all test operators. -/
def Transfer (d : Dim) (j : ℕ) : Prop :=
  ∃ U₀ C : ℝ, 0 < U₀ ∧ 0 < C ∧
    ∀ s : Sample, U₀ ≤ s.U → (torusSites d s.L : ℝ) ≤ s.U ^ 2 →
      ∀ ρ : Operators d s, Ground .hubbard d j s ρ →
        ∃ σ : Operators d s,
          IsNearTJGround d s.L s.U j (C * ((torusSites d s.L : ℝ) / s.U ^ 2 + 1 / s.U)) σ ∧
          CloseProjected d s ρ σ (C * Real.sqrt (torusSites d s.L) / s.U)

/-- In the projected model the energy limit immediately triggers the equality
case of Proposition 5.2(b). -/
theorem projected_region {d : Dim} {j : ℕ} {l : Period}
    (hlim : EnergyLimit d j (𝓝 l.val) (cost (periodic d l) j)) (hp : TorusStates d j l)
    (t : ℕ → Sample) (h : Scaling d t (𝓝 l.val)) (ρ : ∀ i, Operators d (t i))
    (hg : ∀ i, Ground .tJ d j (t i) (ρ i)) : RegionLimit d j l t ρ := by
  have hstate (i : ℕ) : Projected d j (t i) (ρ i) := by
    obtain ⟨hj, hpos, htr, hr, _⟩ := hg i
    exact ⟨hj, hpos, htr, hr⟩
  have he (i : ℕ) : scaledState d j (t i) (ρ i) = (t i).scaledY d j := by
    have heq : stateExpect (tJOp (torusGraph d.toNat (t i).L) (exchangeJ (t i).U)) (ρ i) =
        torusF d (t i).L (t i).U j := (hg i).2.2.2.2
    unfold scaledState stateDopingY Sample.scaledY torusY excessY
    rw [heq]
    ring
  exact (hp t ρ (cost (periodic d l) j) h hstate ((hlim t h).2.congr fun i => (he i).symm)).2 rfl

end HubbardRegion
