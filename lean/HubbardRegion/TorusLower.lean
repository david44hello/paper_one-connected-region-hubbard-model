-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Assembly

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! Turning a lower bound at every finite subsequential limit of state energies
into the lower energy estimate, without assuming existence of a ground-state vector. -/

variable {d : Dim} {j : ℕ} {l : Period}

lemma side_eventually_large {t : ℕ → Sample} (h : Scaling d t (𝓝 l.val)) (M : ℕ) :
    ∀ᶠ n in atTop, M ≤ (t n).L := by
  have hpos := l.property
  have hb : 0 < l.val/2 := by positivity
  have hl : ∀ᶠ x in 𝓝 l.val, l.val/2 ≤ x :=
    (eventually_gt_nhds (show l.val/2 < l.val by linarith)).mono fun _ h => h.le
  filter_upwards [h.1.eventually (eventually_ge_atTop ((M : ℝ) / (l.val/2))),
    h.2.eventually hl] with n hR hL
  have h₁ := (div_le_iff₀ hb).mp hR
  have h₂ := (le_div_iff₀ ((t n).R_pos d)).mp hL
  rw [mul_comm] at h₁
  exact_mod_cast h₁.trans h₂

theorem finite_limit_lower
    (hp : TorusStates d j l)
    (hs : ∀ s : Sample, 100 ≤ s.L → j ≤ torusSites d s.L →
      ∀ c : ℝ, s.scaledY d j < c → ∃ ρ : Operators d s,
        Projected d j s ρ ∧ 0 ≤ scaledState d j s ρ ∧ scaledState d j s ρ ≤ c) :
    ProjectedLower (periodic d l) j (𝓝 l.val) := by
  intro t h c hc
  obtain ⟨b, hcb, hbe⟩ := exists_between hc
  have hl := side_eventually_large (l := l) h (max j 100)
  by_contra hfail
  have hbad : ∃ᶠ n in atTop, (t n).scaledY d j ≤ c := by
    intro hgood
    apply hfail
    filter_upwards [hgood] with n hn
    exact lt_of_not_ge hn
  have hex (n : ℕ) : ∃ m, n ≤ m ∧ ∃ ρ : Operators d (t m),
      Projected d j (t m) ρ ∧ scaledState d j (t m) ρ ∈ Set.Icc (0 : ℝ) b := by
    obtain ⟨m, hm, hmL, hmn⟩ :=
      (hbad.and_eventually (hl.and (eventually_ge_atTop n))).exists
    obtain ⟨hj, h100⟩ := max_le_iff.mp hmL
    exact ⟨m, hmn, hs (t m) h100 (hj.trans ((t m).side_le_sites d)) b (hm.trans_lt hcb)⟩
  choose k hk using hex
  have hk' : Tendsto k atTop atTop := tendsto_atTop_mono (fun n => (hk n).1) tendsto_id
  choose ρ hρ using fun n => (hk n).2
  let y := fun n => scaledState d j (t (k n)) (ρ n)
  obtain ⟨e, he, f, hf, hconv⟩ := isCompact_Icc.tendsto_subseq
    (x := y) (fun n => (hρ n).2)
  have h' := hk'.comp hf.tendsto_atTop
  have hmin := (hp (fun n => t (k (f n))) (fun n => ρ (f n)) e
    ⟨h.1.comp h', h.2.comp h'⟩ (fun n => (hρ (f n)).1) hconv).1
  exact hbe.not_ge (hmin.trans he.2)

theorem limit_bounded_tori
    (hj : 1 ≤ j) (hp : TorusStates d j l)
    (hs : ∀ s : Sample, 100 ≤ s.L → j ≤ torusSites d s.L →
      ∀ c : ℝ, s.scaledY d j < c → ∃ ρ : Operators d s,
        Projected d j s ρ ∧ 0 ≤ scaledState d j s ρ ∧ scaledState d j s ρ ≤ c)
    (ha : SmoothApprox (periodic d l) j)
    (ht : TrialUpper (periodic d l) j (𝓝 l.val)) :
    EnergyLimit d j (𝓝 l.val) (cost (periodic d l) j) := by
  have hpos := l.property
  have hl : ∀ᶠ x in 𝓝 l.val, l.val/2 ≤ x :=
    (eventually_gt_nhds (show l.val/2 < l.val by linarith)).mono fun _ h => h.le
  exact limit_from_bounds (half_pos hpos) hl hj ha ht (finite_limit_lower hp hs)

end HubbardRegion
