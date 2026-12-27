-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum
public import HubbardRegion.Scaling
public import HubbardCoexistence.Phys.ExchangeDensity
public import HubbardCoexistence.Phys.TheoremThree
public import HubbardTexture.Flip.Gamma

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- Exact agreement with the cubic-lattice Green function used for the resistor bound. -/
theorem gamma_three : gamma .d3 = HubbardTexture.gam := rfl

theorem gamma_nonneg (d : Dim) : 0 ≤ gamma d := by
  cases d with
  | d2 =>
    have h := Real.pi_gt_three
    rw [gamma, sub_nonneg, div_le_iff₀ Real.pi_pos]
    linarith
  | d3 =>
    unfold gamma
    apply integral_nonneg
    intro
    positivity

theorem gamma_lt_one (d : Dim) : gamma d < 1 := by
  cases d with
  | d2 => simp only [gamma, sub_lt_self_iff]; positivity
  | d3 => exact lt_trans HubbardTexture.gamma_lt (by norm_num)

theorem alpha_pos (d : Dim) : 0 < alpha d :=
  div_pos (sub_pos.mpr (gamma_lt_one d)) (add_pos_of_pos_of_nonneg one_pos (gamma_nonneg d))

theorem alpha_le_one (d : Dim) : alpha d ≤ 1 := by
  have h := gamma_nonneg d
  exact (div_le_one (by linarith : 0 < 1 + gamma d)).mpr (by linarith)

variable {d : Dim} {j : ℕ} {s : ℕ → Sample} {target : Filter ℝ}

/-- Uniform comparison at a fixed positive hole count. This also works on
sequences with no limiting aspect ratio, provided the holes eventually fit. -/
theorem scaled_difference (hj : 1 ≤ j) (hR : Tendsto (fun n => (s n).R d) atTop atTop)
    (hN : ∀ᶠ n in atTop, j ≤ torusSites d (s n).L) :
    Tendsto (fun n => (s n).scaledX d j - (s n).scaledY d j) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hj' : 0 < (j : ℝ) := by exact_mod_cast hj
  obtain ⟨B, _, hB⟩ := HubbardCoexistence.Phys.compare_small d (ε / 2 / j) (by positivity)
  filter_upwards [hR.eventually (eventually_ge_atTop B), hN] with n hn hnj
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (hB (s n).L (s n).U j (s n).valid (s n).positive hn hj hnj) ?_
  rw [div_mul_cancel₀ _ hj'.ne']
  linarith

theorem energyLimit_of_projected {e b : ℝ} (hj : 1 ≤ j)
    (hb : 0 < b) (hl : ∀ᶠ x in target, b ≤ x)
    (hY : ∀ t : ℕ → Sample, Scaling d t target →
      Tendsto (fun n => (t n).scaledY d j) atTop (𝓝 e)) :
    EnergyLimit d j target e := by
  intro t ht
  have hy := hY t ht
  have hdiff := scaled_difference hj ht.1 (enough_sites ht hb hl j)
  exact ⟨by simpa using hdiff.add hy, hy⟩

variable {X : Type}

theorem density_nonneg (F : Field d X j) (x : X) : 0 ≤ density F x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem kineticDensity_nonneg (F : Field d X j) (x : X) : 0 ≤ kineticDensity F x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    add_nonneg (sq_nonneg _) (mul_nonneg (alpha_pos d).le (sq_nonneg _))

variable [MeasurableSpace X]

theorem energy_nonneg (D : Geometry d X) (F : Field d X j) : 0 ≤ energy D F := by
  have h := (HubbardCoexistence.Phys.exchange_density_tendsto d.toNat
    (by cases d <;> decide)).2
  exact add_nonneg (integral_nonneg (kineticDensity_nonneg F))
    (mul_nonneg h.le ENNReal.toReal_nonneg)

theorem energies_bounded (D : Geometry d X) (j : ℕ) :
    BddBelow {r | ∃ F : Field d X j, Competitor D F ∧ energy D F = r} := by
  refine ⟨0, ?_⟩
  rintro r ⟨F, _, rfl⟩
  exact energy_nonneg D F

theorem cost_le {D : Geometry d X} {F : Field d X j} (hf : Competitor D F) :
    cost D j ≤ energy D F :=
  csInf_le (energies_bounded D j) ⟨F, hf, rfl⟩

theorem minimizes_iff {D : Geometry d X} {F : Field d X j} :
    Minimizes D F ↔ Competitor D F ∧
      ∀ G : Field d X j, Competitor D G → energy D F ≤ energy D G := by
  constructor
  · rintro ⟨hf, he⟩
    exact ⟨hf, fun _ hg => he.trans_le (cost_le hg)⟩
  · rintro ⟨hf, hm⟩
    refine ⟨hf, le_antisymm ?_ (cost_le hf)⟩
    apply le_csInf
    · exact ⟨_, F, hf, rfl⟩
    · rintro r ⟨G, hg, rfl⟩
      exact hm G hg

end HubbardRegion
