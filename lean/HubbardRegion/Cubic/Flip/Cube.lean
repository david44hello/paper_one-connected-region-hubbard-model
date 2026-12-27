-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardTexture.Flip.Cube
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardTexture.Flip.Cube
import all HubbardTexture.Flip.Cube
public import HubbardRegion.Cubic.Exact

/-! The coefficient-dependent estimates of HubbardTexture.Flip.Cube with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

open MeasureTheory

private lemma sharp_cube_dipole_bound (b : ℕ) (u : Z3 → ℂ)
    (hu : ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → u x = 0) :
    sharpK * ∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2 ≤ boxE' b u := by
  classical
  calc
    sharpK * ∑ a, ‖u (ez a) - u (-ez a)‖ ^ 2 ≤
        ∑' x, ∑ a, if x ≠ 0 ∧ x + ez a ≠ 0 then
          ‖u (x + ez a) - u x‖ ^ 2 else 0 :=
      sharp_dipole u (cube_support_finite b u hu)
    _ = boxE' b u := cube_energy_eq_tsum b u hu

private lemma sharp_cube_dipole_compare (b : ℕ) (β M g : Z3 → ℂ)
    (hg : ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → g x = 0)
    (hrel : ∀ x, x ≠ 0 → g x = β x - M x)
    (ε : ℝ) (hε : 0 < ε) :
    sharpK * ∑ a, ‖β (ez a) - β (-ez a)‖ ^ 2 ≤
      (1 + ε) * boxE' b g +
        (1 + 1 / ε) * (sharpK * ∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2) := by
  classical
  have hrel' (a : Fin 3) :
      β (ez a) - β (-ez a) =
        (g (ez a) - g (-ez a)) + (M (ez a) - M (-ez a)) := by
    rw [hrel (ez a) (cube_ez_ne_zero a),
      hrel (-ez a) (by simpa using cube_ez_ne_zero a)]
    ring
  have hsum :
      (∑ a, ‖β (ez a) - β (-ez a)‖ ^ 2) ≤
        (1 + ε) * (∑ a, ‖g (ez a) - g (-ez a)‖ ^ 2) +
          (1 + 1 / ε) * (∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2) := by
    calc
      _ ≤ ∑ a, ((1 + ε) * ‖g (ez a) - g (-ez a)‖ ^ 2 +
          (1 + 1 / ε) * ‖M (ez a) - M (-ez a)‖ ^ 2) := by
        refine Finset.sum_le_sum ?_
        intro a ha
        rw [hrel' a]
        exact cube_norm_add_sq _ _ ε hε
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hk : 0 ≤ sharpK := sharpK_pos.le
  calc
    sharpK * ∑ a, ‖β (ez a) - β (-ez a)‖ ^ 2 ≤
        sharpK * ((1 + ε) * (∑ a, ‖g (ez a) - g (-ez a)‖ ^ 2) +
          (1 + 1 / ε) * (∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left hsum hk
    _ = (1 + ε) * (sharpK * ∑ a, ‖g (ez a) - g (-ez a)‖ ^ 2) +
        (1 + 1 / ε) * (sharpK * ∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2) := by
      ring
    _ ≤ (1 + ε) * boxE' b g +
        (1 + 1 / ε) * (sharpK * ∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (sharp_cube_dipole_bound b g hg) (by linarith))
        le_rfl

private lemma sharp_cube_harmonic_estimates :
    ∃ A : ℝ, 0 < A ∧ ∀ b : ℕ, 3 ≤ b →
      ∀ β : Z3 → ℂ, β 0 = 0 →
      ∃ M g : Z3 → ℂ,
        (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → M x = β x) ∧
        (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → g x = 0) ∧
        g 0 = 0 ∧
        (∀ x, x ≠ 0 → g x = β x - M x) ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          boxE b M + (1 - ε) * boxE' b g ≤
            boxE' b β +
              A / (ε * (b : ℝ) * Real.sqrt (b : ℝ)) * boxE b M) ∧
        (sharpK * ∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2 ≤
          A / (2 * ((b : ℝ) * Real.sqrt (b : ℝ))) * boxE b M) ∧
        (∑ x ∈ box b, ‖M x - β x‖ ^ 2 ≤
          A * (b : ℝ) ^ 2 * boxE' b g +
            A / ((b : ℝ) * Real.sqrt (b : ℝ)) *
              ((∑ x ∈ box b, ‖β x‖ ^ 2) +
                ∑ x ∈ box b, ‖M x - β x‖ ^ 2)) := by
  classical
  obtain ⟨H, hH, hprojection⟩ := cube_harmonic_projection
  obtain ⟨C, hC, hneighbour⟩ := cube_neighbour_bound
  have hk : 0 ≤ sharpK := sharpK_pos.le
  let N : ℝ := 3 * C
  have hN : 0 < N := by dsimp [N]; positivity
  let A : ℝ := H * (1 + N) + (4 * sharpK + 2) * H
  have hHK : 0 ≤ H * (1 + N) := by positivity
  have hAK : H * (1 + N) ≤ A := by
    dsimp [A]
    have hh : 0 ≤ (4 * sharpK + 2) * H := by positivity
    linarith
  have hA2 : 2 * H ≤ A := by
    dsimp [A]
    nlinarith only [hHK, mul_nonneg hk hH.le]
  have hA4 : 4 * sharpK * H ≤ A := by
    dsimp [A]
    nlinarith only [hHK, hH]
  have hA : 0 < A := lt_of_lt_of_le (by positivity : 0 < 2 * H) hA2
  refine ⟨A, hA, ?_⟩
  intro b hb β hβ
  have hb1 : 1 ≤ b := by omega
  have hbpos : 0 < (b : ℝ) := by
    exact_mod_cast (show 0 < b by omega)
  let t : ℝ := (b : ℝ) * Real.sqrt (b : ℝ)
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨hpoincare, hM⟩ := hprojection b hb
  obtain ⟨M, hMb, horth, hgrad, hmean⟩ := hM β
  let g : Z3 → ℂ := fun x => if x = 0 then 0 else β x - M x
  have hg0 : g 0 = 0 := by simp [g]
  have hgrel : ∀ x, x ≠ 0 → g x = β x - M x := by
    intro x hx
    simp [g, hx]
  have hgb : ∀ x, (∃ j, (b : ℤ) ≤ |x j|) → g x = 0 := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [g, hx0]
    · simp [g, hx0, hMb x hx]
  have hpunct : boxE' b β = boxE' b (fun x => M x + g x) := by
    apply cube_boxE'_congr
    intro x hx
    rw [hgrel x hx]
    ring
  have hpyth := horth g hgb
  rw [cube_boxE_split b hb1 (fun x => M x + g x),
    cube_boxE_split b hb1 g, ← hpunct] at hpyth
  have htG : cube_originE g ≤ N * boxE' b g := by
    calc
      cube_originE g =
          ∑ a : Fin 3, (‖g (ez a)‖ ^ 2 + ‖g (-ez a)‖ ^ 2) := by
        simp [cube_originE, hg0]
      _ ≤ ∑ _a : Fin 3, C * boxE' b g := by
        exact Finset.sum_le_sum fun a ha => hneighbour b g hgb a
      _ = N * boxE' b g := by
        simp [N, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hgrad' : cube_originE M ≤ (H / t) * boxE b M := hgrad
  have hmean' :
      ‖M 0‖ ^ 2 ≤ (H / t) * (∑ x ∈ box b, ‖M x‖ ^ 2) := hmean
  refine ⟨M, g, hMb, hgb, hg0, hgrel, ?_, ?_, ?_⟩
  · intro ε hε hε1
    let η : ℝ := ε / N
    have hη : 0 < η := div_pos hε hN
    have hηN : η * N = ε := by
      dsimp [η]
      field_simp [ne_of_gt hN]
    have hηG : η * cube_originE g ≤ ε * boxE' b g := by
      calc
        η * cube_originE g ≤ η * (N * boxE' b g) :=
          mul_le_mul_of_nonneg_left htG hη.le
        _ = ε * boxE' b g := by rw [← mul_assoc, hηN]
    have hcoeff : (1 + 1 / η) * (H / t) ≤ A / (ε * t) := by
      calc
        (1 + 1 / η) * (H / t) = (H * (ε + N)) / (ε * t) := by
          dsimp [η]
          field_simp [ne_of_gt hε, ne_of_gt hN, ne_of_gt ht] <;> ring
        _ ≤ A / (ε * t) := by
          apply div_le_div_of_nonneg_right _ (mul_pos hε ht).le
          calc
            H * (ε + N) ≤ H * (1 + N) :=
              mul_le_mul_of_nonneg_left (by linarith) hH.le
            _ ≤ A := hAK
    have hterm :
        (1 + 1 / η) * cube_originE M ≤
          (A / (ε * t)) * boxE b M := by
      calc
        _ ≤ (1 + 1 / η) * ((H / t) * boxE b M) :=
          mul_le_mul_of_nonneg_left hgrad' (by positivity)
        _ = ((1 + 1 / η) * (H / t)) * boxE b M := by ring
        _ ≤ (A / (ε * t)) * boxE b M :=
          mul_le_mul_of_nonneg_right hcoeff (cube_boxE_nonneg b M)
    have hadd := cube_originE_add M g η hη
    have hest :
        boxE b M + (1 - ε) * boxE' b g ≤
          boxE' b β + A / (ε * t) * boxE b M := by
      nlinarith only [hpyth, hadd, hηG, hterm]
    simpa only [t, mul_assoc] using hest
  · have hcoeff : (2 * sharpK) * (H / t) ≤ A / (2 * t) := by
      calc
        (2 * sharpK) * (H / t) = (4 * sharpK * H) / (2 * t) := by
          field_simp [ne_of_gt ht] <;> ring
        _ ≤ A / (2 * t) :=
          div_le_div_of_nonneg_right hA4 (by positivity)
    calc
      sharpK * ∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2 ≤
          sharpK * (2 * cube_originE M) :=
        mul_le_mul_of_nonneg_left (cube_dipole_origin M) hk
      _ = (2 * sharpK) * cube_originE M := by ring
      _ ≤ (2 * sharpK) * ((H / t) * boxE b M) :=
        mul_le_mul_of_nonneg_left hgrad' (by positivity)
      _ = ((2 * sharpK) * (H / t)) * boxE b M := by ring
      _ ≤ (A / (2 * t)) * boxE b M :=
        mul_le_mul_of_nonneg_right hcoeff (cube_boxE_nonneg b M)
  · have hEg : boxE b g ≤ (1 + N) * boxE' b g := by
      rw [cube_boxE_split b hb1 g]
      nlinarith only [htG]
    have hPG :
        (∑ x ∈ box b, ‖g x‖ ^ 2) ≤
          A * (b : ℝ) ^ 2 * boxE' b g := by
      calc
        _ ≤ H * (b : ℝ) ^ 2 * boxE b g := hpoincare g hgb
        _ ≤ H * (b : ℝ) ^ 2 * ((1 + N) * boxE' b g) :=
          mul_le_mul_of_nonneg_left hEg (by positivity)
        _ = (H * (1 + N)) * ((b : ℝ) ^ 2 * boxE' b g) := by ring
        _ ≤ A * ((b : ℝ) ^ 2 * boxE' b g) :=
          mul_le_mul_of_nonneg_right hAK
            (mul_nonneg (sq_nonneg _) (cube_boxE'_nonneg b g))
        _ = A * (b : ℝ) ^ 2 * boxE' b g := by ring
    have hVU :
        0 ≤ (∑ x ∈ box b, ‖β x‖ ^ 2) +
          ∑ x ∈ box b, ‖M x - β x‖ ^ 2 :=
      add_nonneg (Finset.sum_nonneg fun x hx => sq_nonneg _)
        (Finset.sum_nonneg fun x hx => sq_nonneg _)
    have hmeanA :
        ‖M 0‖ ^ 2 ≤
          (A / t) * ((∑ x ∈ box b, ‖β x‖ ^ 2) +
            ∑ x ∈ box b, ‖M x - β x‖ ^ 2) := by
      calc
        _ ≤ (H / t) * (∑ x ∈ box b, ‖M x‖ ^ 2) := hmean'
        _ ≤ (H / t) *
            (2 * ((∑ x ∈ box b, ‖β x‖ ^ 2) +
              ∑ x ∈ box b, ‖M x - β x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (cube_L2_triangle b β M) (by positivity)
        _ = ((2 * H) / t) *
            ((∑ x ∈ box b, ‖β x‖ ^ 2) +
              ∑ x ∈ box b, ‖M x - β x‖ ^ 2) := by ring
        _ ≤ (A / t) *
            ((∑ x ∈ box b, ‖β x‖ ^ 2) +
              ∑ x ∈ box b, ‖M x - β x‖ ^ 2) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right hA2 ht.le) hVU
    calc
      (∑ x ∈ box b, ‖M x - β x‖ ^ 2) =
          (∑ x ∈ box b, ‖g x‖ ^ 2) + ‖M 0‖ ^ 2 :=
        cube_L2_difference b β M g hβ hg0 hgrel
      _ ≤ A * (b : ℝ) ^ 2 * boxE' b g +
          (A / t) * ((∑ x ∈ box b, ‖β x‖ ^ 2) +
            ∑ x ∈ box b, ‖M x - β x‖ ^ 2) :=
        add_le_add hPG hmeanA

theorem sharp_cube_lemma (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) : ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ Cb : ℝ, 0 < Cb ∧
    ∀ β : Z3 → ℂ, β 0 = 0 → ∃ M : Z3 → ℂ, (∀ x, (∃ j, (b : ℤ) ≤ |x j|) → M x = β x) ∧
      (1 - δ) * boxE b M + (1 - δ) * sharpK * ∑ a, ‖β (ez a) - β (-ez a)‖ ^ 2 ≤ boxE' b β ∧
      ∑ x ∈ box b, ‖M x - β x‖ ^ 2 ≤ δ / b * ∑ x ∈ box b, ‖β x‖ ^ 2 + Cb * boxE' b β := by
  classical
  obtain ⟨A, hA, happrox⟩ := sharp_cube_harmonic_estimates
  obtain ⟨b₀, hb₀3, hlarge⟩ := cube_large_radius A δ hA hδ hδ1
  refine ⟨b₀, ?_⟩
  intro b hb
  have hb3 : 3 ≤ b := le_trans hb₀3 hb
  have hb3r : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
  have hbpos : 0 < (b : ℝ) := by linarith
  have hsqrtpos : 0 < Real.sqrt (b : ℝ) := by positivity
  have hCb : 0 < 4 * A * (b : ℝ) ^ 2 := by positivity
  refine ⟨4 * A * (b : ℝ) ^ 2, hCb, ?_⟩
  intro β hβ
  obtain ⟨M, g, hMb, hgb, _hg0, hgrel, henergy, hMD, hL2⟩ :=
    happrox b hb3 β hβ
  let ε : ℝ := δ / 8
  let q : ℝ := A / (ε * (b : ℝ) * Real.sqrt (b : ℝ))
  let s : ℝ := A / ((b : ℝ) * Real.sqrt (b : ℝ))
  let E : ℝ := boxE b M
  let G : ℝ := boxE' b g
  let B : ℝ := boxE' b β
  let D : ℝ := sharpK * ∑ a, ‖β (ez a) - β (-ez a)‖ ^ 2
  let DM : ℝ := sharpK * ∑ a, ‖M (ez a) - M (-ez a)‖ ^ 2
  let U : ℝ := ∑ x ∈ box b, ‖M x - β x‖ ^ 2
  let V : ℝ := ∑ x ∈ box b, ‖β x‖ ^ 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε1 : ε ≤ 1 := by dsimp [ε]; linarith
  have hεhalf : ε ≤ (1 : ℝ) / 2 := by dsimp [ε]; linarith
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hqbound : q ≤ δ / 16 := by
    simpa only [q, ε] using (hlarge b hb).1
  have hsSmall : s ≤ (δ / (b : ℝ)) / 2 := (hlarge b hb).2
  have hq1 : q ≤ 1 := by linarith
  have hE0 : 0 ≤ E := cube_boxE_nonneg b M
  have hG0 : 0 ≤ G := cube_boxE'_nonneg b g
  have hU0 : 0 ≤ U := by
    exact Finset.sum_nonneg fun x hx => sq_nonneg _
  have hV0 : 0 ≤ V := by
    exact Finset.sum_nonneg fun x hx => sq_nonneg _
  have he : E + (1 - ε) * G ≤ B + q * E :=
    henergy ε hε hε1
  have heclean : (1 - q) * E + (1 - ε) * G ≤ B := by
    nlinarith only [he]
  have hdm : DM ≤
      A / (2 * ((b : ℝ) * Real.sqrt (b : ℝ))) * E := hMD
  have hsplit : D ≤ (1 + ε) * G + (1 + 1 / ε) * DM :=
    sharp_cube_dipole_compare b β M g hgb hgrel ε hε
  have hfac : 1 + 1 / ε ≤ 2 / ε := by
    apply (le_div_iff₀ hε).2
    have hinv : (1 / ε) * ε = 1 := by
      field_simp [ne_of_gt hε]
    nlinarith only [hε1, hinv]
  have hcoeff :
      (1 + 1 / ε) *
        (A / (2 * ((b : ℝ) * Real.sqrt (b : ℝ)))) ≤ q := by
    calc
      _ ≤ (2 / ε) *
          (A / (2 * ((b : ℝ) * Real.sqrt (b : ℝ)))) :=
        mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = q := by
        dsimp [q]
        field_simp [ne_of_gt hε, ne_of_gt hbpos, ne_of_gt hsqrtpos] <;> ring
  have hd : D ≤ (1 + ε) * G + q * E := by
    calc
      D ≤ (1 + ε) * G + (1 + 1 / ε) * DM := hsplit
      _ ≤ (1 + ε) * G + (1 + 1 / ε) *
          (A / (2 * ((b : ℝ) * Real.sqrt (b : ℝ))) * E) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hdm (by positivity))
      _ = (1 + ε) * G +
          ((1 + 1 / ε) *
            (A / (2 * ((b : ℝ) * Real.sqrt (b : ℝ))))) * E := by
        ring
      _ ≤ (1 + ε) * G + q * E :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff hE0)
  have hcoeffE : (1 - δ) * (1 + q) ≤ 1 - q := by
    nlinarith only [hqbound, hδ, mul_nonneg hδ.le hq0]
  have hcoeffG : (1 - δ) * (1 + ε) ≤ 1 - ε := by
    dsimp [ε]
    nlinarith only [hδ, sq_nonneg δ]
  have hmain : (1 - δ) * E + (1 - δ) * D ≤ B := by
    calc
      _ ≤ (1 - δ) * E + (1 - δ) * ((1 + ε) * G + q * E) :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ 1 - δ))
      _ = (1 - δ) * (1 + q) * E +
          (1 - δ) * (1 + ε) * G := by ring
      _ ≤ (1 - q) * E + (1 - ε) * G :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeffE hE0)
          (mul_le_mul_of_nonneg_right hcoeffG hG0)
      _ ≤ B := heclean
  have hGbound : G ≤ 2 * B := by
    have hh : (1 / 2 : ℝ) * G ≤ B := by
      calc
        _ ≤ (1 - ε) * G :=
          mul_le_mul_of_nonneg_right (by linarith) hG0
        _ ≤ (1 - q) * E + (1 - ε) * G :=
          le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr hq1) hE0)
        _ ≤ B := heclean
    linarith
  have hsHalf : s ≤ (1 : ℝ) / 2 := by
    have hh : δ / (b : ℝ) ≤ 1 :=
      (div_le_iff₀ hbpos).2 (by linarith)
    linarith
  have hl : U ≤ A * (b : ℝ) ^ 2 * G + s * (V + U) := hL2
  have htG :
      A * (b : ℝ) ^ 2 * G ≤ A * (b : ℝ) ^ 2 * (2 * B) :=
    mul_le_mul_of_nonneg_left hGbound (by positivity)
  have htV : s * V ≤ ((δ / (b : ℝ)) / 2) * V :=
    mul_le_mul_of_nonneg_right hsSmall hV0
  have htU : s * U ≤ (1 / 2 : ℝ) * U :=
    mul_le_mul_of_nonneg_right hsHalf hU0
  have hnorm :
      U ≤ δ / (b : ℝ) * V + (4 * A * (b : ℝ) ^ 2) * B := by
    nlinarith only [hl, htG, htV, htU]
  refine ⟨M, hMb, ?_, ?_⟩
  · simpa only [E, D, B, mul_assoc] using hmain
  · exact hnorm

end HubbardTexture
