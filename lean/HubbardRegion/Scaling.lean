-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardSurface.Model
public import Mathlib

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-- Physical parameters at finite volume. The torus is always even and has side at least four. -/
structure Sample where
  L : ℕ
  U : ℝ
  valid : IsEvenTorusSize L
  positive : 0 < U

instance (s : Sample) : NeZero s.L := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 4) s.valid.1)⟩

namespace Sample

def R (s : Sample) (d : Dim) := polaronR d s.U
def ratio (s : Sample) (d : Dim) := (s.L : ℝ) / s.R d
def E (s : Sample) (d : Dim) (j : ℕ) := torusE d s.L s.U j
def F (s : Sample) (d : Dim) (j : ℕ) := torusF d s.L s.U j
def scaledX (s : Sample) (d : Dim) (j : ℕ) := s.R d ^ 2 * torusX d s.L s.U j
def scaledY (s : Sample) (d : Dim) (j : ℕ) := s.R d ^ 2 * torusY d s.L s.U j

theorem R_pos (s : Sample) (d : Dim) : 0 < s.R d :=
  HubbardSurface.polaronR_pos d s.positive

theorem side_le_sites (s : Sample) (d : Dim) : s.L ≤ torusSites d s.L := by
  have h : 1 ≤ s.L := by have := s.valid.1; omega
  unfold torusSites
  simpa using Nat.pow_le_pow_right h (show 1 ≤ d.toNat by cases d <;> decide)

theorem scaledX_sub (s : Sample) (d : Dim) (j k : ℕ) :
    s.scaledX d j + s.scaledX d k - s.scaledX d (j+k) =
      s.R d ^ 2 * (s.E d j + s.E d k - s.E d (j+k) - s.E d 0) := by
  simp only [scaledX, E, torusX, excessX, Nat.cast_add]
  ring

theorem scaledY_sub (s : Sample) (d : Dim) (j k : ℕ) :
    s.scaledY d j + s.scaledY d k - s.scaledY d (j+k) =
      s.R d ^ 2 * (s.F d j + s.F d k - s.F d (j+k) - s.F d 0) := by
  simp only [scaledY, F, torusY, excessY, Nat.cast_add]
  ring

end Sample

def Scaling (d : Dim) (s : ℕ → Sample) (target : Filter ℝ) : Prop :=
  Tendsto (fun n => (s n).R d) atTop atTop ∧
  Tendsto (fun n => (s n).ratio d) atTop target

def EnergyLimit (d : Dim) (j : ℕ) (target : Filter ℝ) (e : ℝ) : Prop :=
  ∀ s : ℕ → Sample, Scaling d s target →
    Tendsto (fun n => (s n).scaledX d j) atTop (𝓝 e) ∧
    Tendsto (fun n => (s n).scaledY d j) atTop (𝓝 e)

/-- Both energy gaps, using one strictly positive constant for both Hamiltonians. -/
def BoundHoles (d : Dim) (j k : ℕ) : Prop :=
  ∃ g R₀ : ℝ, 0 < g ∧ 0 < R₀ ∧ ∀ s : Sample, R₀ ≤ s.R d →
    R₀ * s.R d ≤ (s.L : ℝ) →
    j + k ≤ torusSites d s.L ∧
    g / s.R d ^ 2 ≤ s.E d j + s.E d k - s.E d (j+k) - s.E d 0 ∧
    g / s.R d ^ 2 ≤ s.F d j + s.F d k - s.F d (j+k) - s.F d 0

/-- Uniformity over large tori follows by taking a bad torus at each integer threshold. -/
theorem uniform_large (d : Dim) (P : Sample → Prop)
    (h : ∀ s : ℕ → Sample, Scaling d s atTop → ∀ᶠ n in atTop, P (s n)) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : Sample, B ≤ t.R d → B * t.R d ≤ (t.L : ℝ) → P t := by
  by_contra! hbad
  have hex (n : ℕ) := hbad ((n : ℝ) + 1) (by positivity)
  choose t ht using hex
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun n => (t n).R d) atTop atTop :=
    tendsto_atTop_mono (fun n => le_trans (by simp : (n : ℝ) ≤ n + 1) (ht n).1) hnat
  have hL : Tendsto (fun n => (t n).ratio d) atTop atTop := by
    refine tendsto_atTop_mono ?_ hnat
    intro n
    exact le_trans (by simp : (n : ℝ) ≤ n + 1) ((le_div_iff₀ ((t n).R_pos d)).mpr (ht n).2.1)
  obtain ⟨n, hn⟩ := (h t ⟨hR, hL⟩).exists
  exact (ht n).2.2 hn

theorem enough_sites {d : Dim} {s : ℕ → Sample} {target : Filter ℝ}
    (h : Scaling d s target) {b : ℝ} (hb : 0 < b)
    (hl : ∀ᶠ x in target, b ≤ x) (j : ℕ) :
    ∀ᶠ n in atTop, j ≤ torusSites d (s n).L := by
  filter_upwards [h.1.eventually (eventually_ge_atTop ((j : ℝ) / b)), h.2.eventually hl]
    with n hR hL
  apply le_trans _ ((s n).side_le_sites d)
  have h₁ := (div_le_iff₀ hb).mp hR
  have h₂ := (le_div_iff₀ ((s n).R_pos d)).mp hL
  rw [mul_comm] at h₁
  exact_mod_cast h₁.trans h₂

theorem binding_of_limits (d : Dim) (j k : ℕ) {a b c : ℝ}
    (hj : EnergyLimit d j atTop a) (hk : EnergyLimit d k atTop b)
    (hjk : EnergyLimit d (j+k) atTop c) (hgap : c < a + b) :
    BoundHoles d j k := by
  let g := (a + b - c) / 2
  have hg : 0 < g := by unfold g; linarith
  have hg' : g < a + b - c := by unfold g; linarith
  refine ⟨g, ?_⟩
  suffices H : ∃ B : ℝ, 0 < B ∧ ∀ s : Sample, B ≤ s.R d → B * s.R d ≤ (s.L : ℝ) →
      j + k ≤ torusSites d s.L ∧
      g / s.R d ^ 2 ≤ s.E d j + s.E d k - s.E d (j+k) - s.E d 0 ∧
      g / s.R d ^ 2 ≤ s.F d j + s.F d k - s.F d (j+k) - s.F d 0 by
    obtain ⟨B, hB, h⟩ := H
    exact ⟨B, hg, hB, h⟩
  apply uniform_large d
  intro s hs
  have hX := ((hj s hs).1.add (hk s hs).1).sub (hjk s hs).1
  have hY := ((hj s hs).2.add (hk s hs).2).sub (hjk s hs).2
  filter_upwards [enough_sites hs one_pos (eventually_ge_atTop 1) (j+k),
    hX.eventually (lt_mem_nhds hg'), hY.eventually (lt_mem_nhds hg')] with n hn hx hy
  have hR := pow_pos ((s n).R_pos d) 2
  refine ⟨hn, (div_le_iff₀ hR).mpr ?_, (div_le_iff₀ hR).mpr ?_⟩
  · rw [mul_comm, ← Sample.scaledX_sub]
    exact le_of_lt hx
  · rw [mul_comm, ← Sample.scaledY_sub]
    exact le_of_lt hy

end HubbardRegion
