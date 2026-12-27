-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.TorusLimit
public import HubbardRegion.BoxScales
public import HubbardSurface.Sec4Boxes

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

namespace Boxes

variable {d : Dim} {j : ℕ}

lemma projected_nonneg (hj : 1 ≤ j) (s : Sample) (hL : 100 ≤ s.L)
    {ρ : Operators d s} (h : Projected d j s ρ) : 0 ≤ scaledState d j s ρ := by
  have ha := Sec1.exchangeDensity_pos d
  obtain ⟨_, _, hK⟩ := CellMeas.tJ_doping_lower_of_cell_meas d
  obtain ⟨hN, hpos, htr, hsub⟩ := h
  have hz := (hK s.L 1 1 j s.U (exchangeDensity d.toNat / 2) ρ s.valid s.positive
    le_rfl (by simpa using hL) le_rfl hj hN (half_pos ha) (half_lt_self ha) hpos htr hsub).1
  have hY := CellMeas.stateExpect_torusKOp_le_stateDopingY d s.L j s.U s.valid s.positive
    ρ hpos htr (hsub.trans inf_le_left)
  exact mul_nonneg (sq_nonneg _) (hz.trans hY)

def TorusAt (d : Dim) (M : ℝ) (s : Sample) :=
  (s.L : ℝ) ∈ Set.Icc (4*M*s.R d) (4*M*s.R d + 2)

/-- Replace the subsequential conclusion of Proposition 5.2(a) by a
uniform lower test for all states supported in the given box. -/
lemma uniform_state {M c : ℝ} (hj : 1 ≤ j) (hM : 1 ≤ M) (hc : c < cost (whole d) j)
    (hp : BoxStates d j) :
    ∃ B : ℝ, 0 < B ∧ ∀ s : Sample, B ≤ s.R d → TorusAt d M s →
      ∀ ρ : Operators d s, Projected d j s ρ →
      ∀ Q, boxSides d Q M (s.R d) → InBox d s ρ Q → c ≤ scaledState d j s ρ := by
  by_contra! hf
  have h (k : ℕ) := hf ((k : ℝ) + 100) (by positivity)
  choose t ht using h
  choose ρ hρ using fun k => (ht k).2.2
  have ht' : Tendsto (fun k => (t k).R d) atTop atTop :=
    tendsto_atTop_mono (fun k => le_trans (by simp : (k : ℝ) ≤ k + 100) (ht k).1)
      tendsto_natCast_atTop_atTop
  have hy (k : ℕ) : scaledState d j (t k) (ρ k) ∈ Set.Icc (0:ℝ) c := by
    obtain ⟨_, _, _, he⟩ := (hρ k).2
    have hsize := (ht k).2.1.1
    have hlarge : 100 ≤ (t k).L := by
      have hμ := mul_le_mul_of_nonneg_right hM ((t k).R_pos d).le
      have h100 : (100:ℝ) ≤ (t k).L := by linarith [(ht k).1, Nat.cast_nonneg (α := ℝ) k]
      exact_mod_cast h100
    exact ⟨projected_nonneg hj _ hlarge (hρ k).1, he.le⟩
  obtain ⟨e, he, k, hk, hlim⟩ := isCompact_Icc.tendsto_subseq hy
  have hlow := hp M (fun i => t (k i)) (fun i => ρ (k i)) e hM (ht'.comp hk.tendsto_atTop)
    (fun i => by
      obtain ⟨Q, hs, hQ, _⟩ := (hρ (k i)).2
      exact ⟨(hρ (k i)).1, (ht (k i)).2.1, Q, hs, hQ⟩) hlim
  exact hc.not_ge (hlow.trans he.2)

lemma torus_choice (d : Dim) {U M : ℝ} (hu : 0 < U) (hm : 1 ≤ M)
    (hr : 2 ≤ polaronR d U) :
    ∃ s : Sample, s.U = U ∧ TorusAt d M s ∧ 2 * ⌈M * s.R d⌉₊ < s.L := by
  let R := polaronR d U
  let k := ⌈2 * M * R⌉₊
  have hmr : 2 ≤ M * R := hr.trans (le_mul_of_one_le_left (by linarith) hm)
  have h₁ : 2 * M * R ≤ k := Nat.le_ceil _
  have h₂ : (k : ℝ) < 2 * M * R + 1 := Nat.ceil_lt_add_one (by linarith)
  have h₃ : (⌈M*R⌉₊ : ℝ) < M*R+1 := Nat.ceil_lt_add_one (by linarith)
  have hk : 2 ≤ k := by exact_mod_cast (by linarith : (2:ℝ) ≤ k)
  let s : Sample := ⟨2*k, U, ⟨by omega, k, by ring⟩, hu⟩
  refine ⟨s, rfl, ?_, ?_⟩
  · change ((2*k:ℕ):ℝ) ∈ Set.Icc (4*M*R) (4*M*R+2)
    push_cast
    constructor <;> linarith
  · change 2 * ⌈M*R⌉₊ < 2*k
    have : ⌈M*R⌉₊ < k := by exact_mod_cast (by linarith : (⌈M*R⌉₊ : ℝ) < k)
    omega

end Boxes

end HubbardRegion
