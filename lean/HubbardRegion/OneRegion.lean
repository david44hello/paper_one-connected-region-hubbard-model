-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Errors
public import HubbardRegion.Passage
public import HubbardRegion.TorusLimit
public import HubbardRegion.Mixed
public import HubbardRegion.Statements

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

variable {d : Dim} {l : Period} {j : ℕ} {t : ℕ → Sample}

lemma region_of_tail {ρ : ∀ i, Operators d (t i)} (N : ℕ)
    (h : RegionLimit d j l (fun i => t (i+N)) (fun i => ρ (i+N))) :
    RegionLimit d j l t ρ := by
  obtain ⟨h₀, k, m, hk, hm, htests⟩ := h
  refine ⟨(tendsto_add_atTop_iff_nat N).mp h₀, fun i => k i + N, m, ?_, hm, htests⟩
  exact fun i r h => Nat.add_lt_add_right (hk h) N

theorem hubbard_region_large {ρ : ∀ i, Operators d (t i)}
    (ht : Scaling d t (𝓝 l.val))
    (hρ : ∀ i, Ground .hubbard d j (t i) (ρ i))
    (hl : EnergyLimit d j (𝓝 l.val) (cost (periodic d l) j)) (hp : TorusStates d j l)
    (C : ℝ) (hclose : ∀ i, ∃ σ : Operators d (t i),
      IsNearTJGround d (t i).L (t i).U j (C * (volumeRatio d (t i) + 1 / (t i).U)) σ ∧
      CloseProjected d (t i) (ρ i) σ (C * Real.sqrt (torusSites d (t i).L) / (t i).U)) :
    RegionLimit d j l t ρ := by
  choose σ hσ hC using hclose
  have hσ' (i : ℕ) : Projected d j (t i) (σ i) :=
    ⟨(hρ i).1, (hσ i).1, (hσ i).2.1, (hσ i).2.2.1⟩
  have hY := (hl t ht).2
  have hub := hY.add (energy_error ht C)
  rw [add_zero] at hub
  have hlim : Tendsto (fun n => scaledState d j (t n) (σ n)) atTop
      (𝓝 (cost (periodic d l) j)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hY hub
      (fun n => (near_energy_sandwich (d := d) (s := t n) (hσ n)).1)
      (fun n => (near_energy_sandwich (d := d) (s := t n) (hσ n)).2)
  exact transfer_region ht (trace_error ht C) (Eventually.of_forall hC)
    (fun i => (hρ i).2.2.1) (fun i => (hσ i).2.1) ((hp t σ _ ht hσ' hlim).2 rfl)

/-- Theorem 1.4 follows from the finite-aspect-ratio energy limit, the
equality case in Proposition 5.2(b), and the comparison of Lemma 6.2. -/
theorem region_of_energy_states_transfer (hl : EnergyLimit d j (𝓝 l.val) (cost (periodic d l) j))
    (hp : TorusStates d j l) (hx : Transfer d j) : OneRegion d j l := by
  intro m t ht ρ hρ
  cases m with
  | tJ => exact projected_region hl hp t ht ρ hρ
  | hubbard =>
    obtain ⟨U₀, C, _, _, hs⟩ := hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 (transfer_applicable ht U₀)
    have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop :=
      tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id
    apply region_of_tail N
    refine hubbard_region_large ⟨ht.1.comp hshift, ht.2.comp hshift⟩
      (fun n => hρ (n+N)) hl hp C ?_
    intro n
    obtain ⟨hu, hn⟩ := hN (n+N) (Nat.le_add_left _ _)
    exact hs _ hu hn _ (hρ (n+N))

theorem region_from_variational_steps
    (ha : ∀ j : ℕ, 1 ≤ j → ∀ l : Period, SmoothApprox (periodic d l) j)
    (hu : ∀ j : ℕ, 1 ≤ j → ∀ l : Period, TrialUpper (periodic d l) j (𝓝 l.val))
    (hp : ∀ j : ℕ, 1 ≤ j → ∀ l : Period, TorusStates d j l)
    (hx : ∀ j : ℕ, 1 ≤ j → Transfer d j) : RegionTheorem d := by
  intro j hj l
  exact region_of_energy_states_transfer
    (torus_limit_of_steps hj (hp j hj l) (ha j hj l) (hu j hj l)) (hp j hj l) (hx j hj)

end HubbardRegion
