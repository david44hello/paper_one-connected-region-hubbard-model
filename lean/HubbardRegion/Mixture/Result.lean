-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.FromSamples

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Mixture
open Discrete HubbardSurface
attribute [local instance] points_borel law_borel
variable {d : Dim} {j : ℕ} {l : Period} {t : ℕ → Sample} {ρ : ∀ n, Operators d (t n)}
  {b M C : ℝ}

lemma choose_increasing (P : ℕ → ℕ → Prop) (h : ∀ k, ∀ᶠ n in atTop, P k n) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ k, P k (f k) := by
  choose N hN using fun k => eventually_atTop.mp (h k)
  let f : ℕ → ℕ := Nat.rec (N 0) (fun k m => max (m+1) (N (k+1)))
  have hf (k) : f (k+1) = max (f k + 1) (N (k+1)) := rfl
  refine ⟨f,strictMono_nat_of_lt_succ fun k => by rw [hf]; omega,fun k => hN k _ ?_⟩
  cases k with
  | zero => exact le_rfl
  | succ k => rw [hf]; exact le_max_right _ _

/-- Finite-volume state estimates at accuracy 1/(k+1). -/
def PeriodicReduction (d : Dim) (j : ℕ) (l : Period) : Prop :=
  ∀ M : ℝ, 1 ≤ M → ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∃ R₀ δ : ℝ, 0 < δ ∧
    ∀ (s : Sample) (σ : Operators d s), R₀ ≤ s.R d → |s.ratio d - l.val| < δ →
      Projected d j s σ → scaledState d j s σ ≤ M → Nonempty (PeriodicSlice d j l s σ C k)

def BoxReduction (d : Dim) (j : ℕ) : Prop :=
  ∀ M E : ℝ, 1 ≤ M → 1 ≤ E → ∀ k : ℕ, ∃ R₀ : ℝ,
    ∀ (s : Sample) (σ : Operators d s), R₀ ≤ s.R d →
      (s.L:ℝ) ∈ Set.Icc (4*M*s.R d) (4*M*s.R d + 2) →
      (∃ Q, boxSides d Q M (s.R d) ∧ InBox d s σ Q) →
      Projected d j s σ → scaledState d j s σ ≤ E → Nonempty (BoxSlice d j M s σ k)

theorem box_states (h : BoxReduction d j) : BoxStates d j := by
  intro M t ρ b hM hr hρ hb
  obtain ⟨E,hE⟩ := hb.bddAbove_range
  have hh (k : ℕ) : ∀ᶠ n in atTop, Nonempty (BoxSlice d j M (t n) (ρ n) k) := by
    obtain ⟨R₀,hk⟩ := h M (max 1 E) hM (le_max_left _ _) k
    filter_upwards [hr.eventually (eventually_ge_atTop R₀)] with n hn
    exact hk _ _ hn (hρ n).2.1 (hρ n).2.2 (hρ n).1 ((hE ⟨n,rfl⟩).trans (le_max_right _ _))
  obtain ⟨f,hf,ha⟩ := choose_increasing _ hh
  exact sampled_box (t := t ∘ f) (ρ := fun n => ρ (f n)) hM
    (hr.comp hf.tendsto_atTop) (hb.comp hf.tendsto_atTop) (fun n => Classical.choice (ha n))

theorem periodic_states (hj : 1 ≤ j) (h : PeriodicReduction d j l) : TorusStates d j l := by
  intro t ρ b ht hρ hb
  obtain ⟨M,hM⟩ := hb.bddAbove_range
  obtain ⟨C,hC,hc⟩ := h (max 1 M) (le_max_left _ _)
  have hh (k : ℕ) : ∀ᶠ n in atTop, Nonempty (PeriodicSlice d j l (t n) (ρ n) C k) := by
    obtain ⟨R₀,δ,hδ,hk⟩ := hc k
    filter_upwards [ht.1.eventually (eventually_ge_atTop R₀),
      Metric.tendsto_nhds.mp ht.2 _ hδ] with n hn he
    exact hk _ _ hn (by rwa [← Real.dist_eq]) (hρ n) ((hM ⟨n,rfl⟩).trans (le_max_right _ _))
  obtain ⟨f,hf,ha⟩ := choose_increasing _ hh
  have hs : Scaling d (t ∘ f) (𝓝 l.val) :=
    ⟨ht.1.comp hf.tendsto_atTop,ht.2.comp hf.tendsto_atTop⟩
  obtain ⟨h₁,h₂⟩ := sampled_torus (ρ := fun n => ρ (f n)) hj hs (fun n => hρ _)
    (hb.comp hf.tendsto_atTop) hC (fun n => Classical.choice (ha n))
  refine ⟨h₁,fun he => ?_⟩
  obtain ⟨_,k,m,hk,hm,hh⟩ := h₂ he
  refine ⟨?_,f ∘ k,m,hf.comp hk,hm,hh⟩
  simp only [fun n => prob_zero (hρ n)]
  exact tendsto_const_nhds

end Mixture

open Mixture

/-- Proposition 5.2 given the finite-volume kernel and measurement estimates. -/
theorem proposition_5_2_of_finite (d : Dim) (j : ℕ) (hj : 1 ≤ j)
    (hB : BoxReduction d j) (hT : ∀ l, PeriodicReduction d j l) :
    BoxStates d j ∧ ∀ l, TorusStates d j l :=
  ⟨box_states hB,fun l => periodic_states hj (hT l)⟩

end HubbardRegion
