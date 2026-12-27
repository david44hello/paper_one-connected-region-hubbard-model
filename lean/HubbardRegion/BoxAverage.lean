-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.ClusterEvent
public import HubbardRegion.Penalty
public import HubbardRegion.Assembly

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

variable {d : Dim} {j : ℕ}

def WeightedBoxes (d : Dim) (j : ℕ) (δ M : ℝ) (s : Sample) (ρ : Operators d s) : Prop :=
  ∃ (r m : ℕ) (p : Fin m → ℝ) (n : Fin m → Fin r → ℕ) (q : ℕ),
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a = 1) ∧ (∀ a, ∑ i, n a i ≤ j) ∧
    (q : ℝ) ≤ M * s.R d ∧
    (∑ a, p a * shortfall j (n a)) ≤ δ ∧
    expectedIsolatedHoles q j ρ ≤ ∑ a, p a * dispersed j (n a) ∧
    (∑ a, p a * ∑ i, cost (whole d) (n a i)) ≤ scaledState d j s ρ + δ

def LocalizationEstimate (d : Dim) (j : ℕ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ M B : ℝ, 0 < M ∧ 0 < B ∧
    ∀ s : Sample, B ≤ s.R d → B * s.R d ≤ s.L →
      ∀ ρ : Operators d s, Projected d j s ρ → WeightedBoxes d j δ M s ρ

lemma cluster_mono {s : Sample} {ρ : Operators d s} (hp : ρ.IsPositive)
    {v w : ℝ} (h : v ≤ w) : clusterProbability d s v ρ ≤ clusterProbability d s w ρ := by
  classical
  apply Finset.sum_le_sum
  intro S _
  have hi : Clustered d s v (emptySites S) → Clustered d s w (emptySites S) := by
    rintro ⟨x, hx⟩
    exact ⟨x, fun y hy a => (hx y hy a).trans h⟩
  split_ifs with h₁ h₂ h₃
  · exact le_rfl
  · exact False.elim (h₂ ⟨h₁.1, hi h₁.2⟩)
  · exact basisProb_nonneg hp _
  · exact le_rfl

/-- Average the pointwise penalty from strict binding. The lower energy
bound is obtained by dropping the nonnegative probability term. -/
theorem averaged_penalty (h : StrictBinding d) (hj : 1 ≤ j) (he : 0 ≤ cost (whole d) 1) :
    ∃ g : ℝ, 0 < g ∧ ∀ (δ M : ℝ) (s : Sample) (ρ : Operators d s),
      Projected d j s ρ → WeightedBoxes d j δ M s ρ →
      g * (1 - clusterProbability d s (2 * M * s.R d) ρ) + cost (whole d) j ≤
        scaledState d j s ρ + (1 + cost (whole d) 1 + g) * δ := by
  obtain ⟨g, hg, hpen⟩ := penalty h j hj
  refine ⟨g, hg, ?_⟩
  rintro δ M s ρ hρ ⟨r, m, p, n, q, hp, hsum, hn, hq, hlost, hdisp, hcost⟩
  have hmass := cluster_probability_bound hρ q
  have himp := cluster_mono (d := d) (s := s) hρ.2.1
    (show 2 * (q : ℝ) ≤ 2 * M * s.R d by linarith)
  have hbound : (j : ℝ) * (1 - clusterProbability d s (2 * M * s.R d) ρ) ≤
      ∑ a, p a * dispersed j (n a) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left himp _) (Nat.cast_nonneg _)).trans
      (hmass.trans hdisp)
  have hadd : ∀ a, p a * (g / j * dispersed j (n a) + cost (whole d) j) ≤
      p a * ((∑ i, cost (whole d) (n a i)) + (cost (whole d) 1 + g) * shortfall j (n a)) :=
    fun a => mul_le_mul_of_nonneg_left (hpen _ _ (hn a)) (hp a)
  have hav := Finset.sum_le_sum (s := Finset.univ) fun a _ => hadd a
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul] at hav
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hforce := mul_le_mul_of_nonneg_left hbound (show 0 ≤ g / (j:ℝ) by positivity)
  rw [← mul_assoc, div_mul_cancel₀ _ hj'.ne'] at hforce
  have hlose := mul_le_mul_of_nonneg_left hlost (show 0 ≤ cost (whole d) 1 + g by positivity)
  rw [Finset.mul_sum] at hforce hlose
  simp_rw [mul_left_comm (g / (j:ℝ))] at hforce
  simp_rw [mul_left_comm (cost (whole d) 1 + g)] at hlose
  linarith

end HubbardRegion
