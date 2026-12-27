-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Events
public import HubbardRegion.Energy

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

/-! The volume restriction for the Hubbard model controls both the
energy error of the projected state and the probability of the bad event. -/

lemma sample_U_eq (d : Dim) (s : Sample) :
    s.U = 4 * s.R d ^ (d.toNat + 2) := by
  have h := HubbardCoexistence.Phys.exchangeJ_eq_inv_pow d s.positive
  have hr := s.R_pos d
  change 4 / s.U = ((s.R d) ^ (d.toNat + 2))⁻¹ at h
  have hu := s.positive
  field_simp at h
  linarith

lemma sample_U_large {d : Dim} {s : Sample} (hr : 1 ≤ s.R d) :
    s.R d ^ 3 ≤ s.U := by
  have hn : 3 ≤ d.toNat + 2 := by cases d <;> decide
  have h := pow_le_pow_right₀ hr hn
  calc
    _ ≤ s.R d ^ (d.toNat + 2) := h
    _ ≤ 4 * s.R d ^ (d.toNat + 2) := by
      have := s.R_pos d
      linarith [pow_pos this (d.toNat + 2)]
    _ = _ := (sample_U_eq d s).symm

lemma transfer_bounds {C U R N ε δ ζ : ℝ} (hc : 0 < C) (hu : 0 < U)
    (hr : 1 ≤ R) (hur : R ^ 3 ≤ U) (hn : 0 ≤ N)
    (he : 0 < ε) (hz : 0 < ζ) (hd : δ ≤ 1) (hde : δ ≤ ε / (2*C))
    (hre : 2*C / ε ≤ R) (hrz : 2*C / ζ ≤ R)
    (hvol : N ≤ δ * U^2 / R^2) :
    N ≤ U^2 ∧ C * (N / U^2 + 1/U) ≤ ε / R^2 ∧
      C * Real.sqrt N / U ≤ ζ/2 := by
  have hr0 : 0 < R := by linarith
  have hN : N * R^2 ≤ δ * U^2 := (le_div_iff₀ (by positivity)).mp hvol
  have hN' : N * R^2 ≤ U^2 := hN.trans (mul_le_of_le_one_left (sq_nonneg U) hd)
  have hN₀ : N ≤ U^2 := by
    exact (le_mul_of_one_le_right hn (one_le_pow₀ hr)).trans hN'
  have h₁ : C * (N / U^2) ≤ (ε/2) / R^2 := by
    have h₃ : C * δ ≤ ε/2 := by
      linarith [(le_div_iff₀ (by positivity)).mp hde]
    have h₄ := mul_le_mul_of_nonneg_left hN hc.le
    have h₅ := mul_le_mul_of_nonneg_right h₃ (sq_nonneg U)
    field_simp
    linarith
  have h₂ : C * (1 / U) ≤ (ε/2) / R^2 := by
    have h₃ := mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hre) (sq_nonneg R)
    have h₄ := mul_le_mul_of_nonneg_right hur he.le
    field_simp
    linarith
  refine ⟨hN₀, ?_, ?_⟩
  · rw [mul_add, ← add_halves ε, add_div]
    exact add_le_add h₁ h₂
  · have hroot : Real.sqrt N * R ≤ U := by
      rw [← sq_le_sq₀ (by positivity) hu.le, mul_pow, Real.sq_sqrt hn]
      exact hN'
    have h₃ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hz).mp hrz) (Real.sqrt_nonneg N)
    have h₄ := mul_le_mul_of_nonneg_right hroot hz.le
    field_simp
    linarith

/-- Part (iii) uses the same thresholds as (ii) after decreasing the energy
allowance and increasing the minimum scale for both conclusions. -/
theorem size_hubbard_of_projected {d : Dim} {j : ℕ} {A : ℝ} (ht : Transfer d j)
    (hp : ∀ ζ : ℝ, 0 < ζ → ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ProjectedSize d A j ζ B ε)
    (ζ : ℝ) (hz : 0 < ζ) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ProjectedSize d A j ζ B δ ∧ HubbardSize d A j ζ B δ := by
  obtain ⟨U₀, C, _, hC, ht'⟩ := ht
  obtain ⟨B, ε, hB, he, hp'⟩ := hp (ζ/2) (by positivity)
  let δ := min ε (min 1 (ε / (2*C)))
  let B' := max B (max 1 (max U₀ (max (2*C/ε) (2*C/ζ))))
  have hδ : 0 < δ := by unfold δ; positivity
  have hBB : B ≤ B' := le_max_left _ _
  refine ⟨B', δ, hB.trans_le hBB, hδ, ?_, ?_⟩
  · intro s hr hl hj ρ hρ
    have hη : δ / (s.R d)^2 ≤ ε / (s.R d)^2 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h' : IsNearTJGround d s.L s.U j (ε / s.R d ^ 2) ρ :=
      ⟨hρ.1, hρ.2.1, hρ.2.2.1, hρ.2.2.2.trans (by gcongr)⟩
    exact le_trans (by linarith : 1-ζ ≤ 1-ζ/2) (hp' s (hBB.trans hr) hl hj ρ h')
  · intro s hr hl hn ρ hρ
    have hs : 1 ≤ s.R d := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
    have hu := sample_U_large hs
    have hrest := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
    have hU₀ : U₀ ≤ s.U :=
      ((le_max_left _ _).trans hrest).trans
        ((le_self_pow₀ hs (by decide : (3:ℕ) ≠ 0)).trans hu)
    have hcut := (le_max_right _ _).trans hrest
    have hd : δ ≤ min 1 (ε / (2*C)) := min_le_right _ _
    obtain ⟨hN, hη, hprob⟩ := transfer_bounds hC s.positive hs hu
      (Nat.cast_nonneg (torusSites d s.L)) he hz (hd.trans (min_le_left _ _))
      (hd.trans (min_le_right _ _)) ((le_max_left _ _).trans hcut)
      ((le_max_right _ _).trans hcut) hn
    obtain ⟨σ, hσ, hclose⟩ := ht' s hU₀ hN ρ hρ
    have h' : IsNearTJGround d s.L s.U j (ε / s.R d ^ 2) σ :=
      ⟨hσ.1, hσ.2.1, hσ.2.2.1, hσ.2.2.2.trans (by gcongr)⟩
    have hgood := hp' s (hBB.trans hr) hl hρ.1 σ h'
    have hdiff := abs_le.mp ((cluster_transfer hclose (spanScale d A j * s.R d / 2)).trans hprob)
    linarith [hdiff.1]

theorem size_of_continuum_projected_transfer {d : Dim} (A : ℝ) (hA : 0 < A)
    (hc : ContinuumSize d A)
    (hp : ∀ j : ℕ, 1 ≤ j → ∀ ζ : ℝ, 0 < ζ →
      ∃ B ε : ℝ, 0 < B ∧ 0 < ε ∧ ProjectedSize d A j ζ B ε)
    (ht : ∀ j : ℕ, 1 ≤ j → Transfer d j) : SizeResult d :=
  ⟨A, hA, hc, fun j hj => size_hubbard_of_projected (ht j hj) (hp j hj)⟩

end HubbardRegion
