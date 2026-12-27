-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Variation.RadialTest
public import HubbardRegion.Variation.Fatou

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Variation
open Ortho
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder Matrix
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j}

variable {du dφ : Fin d.toNat → X → ℝ} {φ : X → ℝ} {x : X} {Λ : ℝ}

omit [MeasurableSpace X] in
lemma mixed_lim (hx : x ∈ phase F) (hr : ∃ w, LineAt F x w)
    (hd : Chain F du x) (φ : X → ℝ) (dφ : Fin d.toNat → X → ℝ) :
    Tendsto (fun n : ℕ => mixedK F (regTest F du φ dφ (1 / ((n:ℝ)+1))) x) atTop
      (𝓝 (φ x * (kineticDensity F x - gradientSq (d := d) du x) / magnitude F x +
        gradPair d dφ du x)) := by
  have hu : 0 < magnitude F x := Real.sqrt_pos.mpr hx
  have ht : Tendsto (fun n : ℕ => magnitude F x + 1 / ((n:ℝ)+1)) atTop
      (𝓝 (magnitude F x)) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.const_add (magnitude F x)
  simp_rw [mixed_test hx hr hd]
  have h := (((tendsto_const_nhds (x := φ x)).div ht hu.ne').mul_const (kineticDensity F x)).add
    ((((tendsto_const_nhds (x := gradPair d dφ du x)).div ht hu.ne').sub
      ((tendsto_const_nhds (x := φ x * gradientSq (d := d) du x)).div (ht.pow 2) (pow_ne_zero 2 hu.ne'))).const_mul
      (magnitude F x))
  convert h using 2
  field_simp
  ring

lemma mixed_le [NeZero j] (hf : MinimalInside D F Λ)
    (hu : RealSobolev D (magnitude F) du) (hφ : RealSobolev D φ dφ)
    (hn : ∀ x, 0 ≤ φ x) (hb : ∃ M, ∀ x, φ x ≤ M)
    {ε : ℝ} (hε : 0 < ε) (hh : SobolevTuple D (regTest F du φ dφ ε)) :
    (∫ x in phase F, mixedK F (regTest F du φ dφ ε) x ∂D.vol) ≤
      Λ * ∫ x, φ x * magnitude F x ∂D.vol := by
  obtain ⟨M,hM⟩ := hb
  apply first_variation hf hh
  refine contract (b := fun x => φ x / (magnitude F x + ε)) (M := M/ε)
    hf.1.1.1 hh (fun _ _ => rfl)
    (hφ.1.aemeasurable.div (hu.1.aemeasurable.add aemeasurable_const)) ?_
    (hφ.1.integrable_mul hu.1) ?_
  · intro x
    have hx : 0 ≤ magnitude F x := Real.sqrt_nonneg _
    exact ⟨div_nonneg (hn x) (by positivity),
      (div_le_div_of_nonneg_left (hn x) hε (le_add_of_nonneg_left hx)).trans
        (div_le_div_of_nonneg_right (hM x) hε.le)⟩
  · intro x
    have hx : 0 ≤ magnitude F x := Real.sqrt_nonneg _
    rw [← sq_magnitude]
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg (hn x) hx) hε.le]

lemma limit_pair (hf : SobolevTuple D F) (hφ : RealSobolev D φ dφ)
    (hu : RealSobolev D (magnitude F) du)
    (hz : ∀ᵐ x ∂D.vol, x ∉ phase F → ∀ a, du a x = 0) :
    Integrable (gradPair d dφ du) D.vol ∧
    (∫ x in phase F, gradPair d dφ du x ∂D.vol) = ∫ x, gradPair d dφ du x ∂D.vol := by
  have hi : Integrable (gradPair d dφ du) D.vol :=
    integrable_finsetSum _ fun a _ => (hφ.2 a).1.integrable_mul (hu.2 a).1
  refine ⟨hi,?_⟩
  have hm := phase_nullMeasurable hf
  have he : (∫ x in (phase F)ᶜ, gradPair d dφ du x ∂D.vol) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem₀ hm.compl, ae_restrict_of_ae hz] with x hx hx'
    simp [gradPair,hx' hx]
  simpa only [he,add_zero] using integral_add_compl₀ hm hi

theorem radial_limit [NeZero j] (hf : MinimalInside D F Λ)
    (hu : RealSobolev D (magnitude F) du)
    (hc : ∀ᵐ x ∂D.vol, Chain F du x)
    (hz : ∀ᵐ x ∂D.vol, x ∉ phase F → ∀ a, du a x = 0)
    (hφ : RealSobolev D φ dφ) (hn : ∀ x, 0 ≤ φ x) (hb : ∃ M, ∀ x, φ x ≤ M)
    (hh : ∀ ε : ℝ, 0 < ε → SobolevTuple D (regTest F du φ dφ ε)) :
    let b := fun x => φ x * (kineticDensity F x - gradientSq (d := d) du x) / magnitude F x
    IntegrableOn b (phase F) D.vol ∧
    (∫ x in phase F, b x ∂D.vol) ≤
      -(∫ x, gradPair d dφ du x ∂D.vol) + Λ * ∫ x, φ x * magnitude F x ∂D.vol := by
  obtain ⟨hi,he⟩ := limit_pair hf.1.1.1 hφ hu hz
  rw [← he]
  have hm := phase_nullMeasurable hf.1.1.1
  have hr := hf.1.1.2.2
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  refine fatou_mixed (f := fun n => mixedK F (regTest F du φ dφ (ε n)))
    (fun n => (mixedK_integrable hf.1.1.1 (hh _ (hε n))).integrableOn)
    hi.integrableOn ?_ ?_ (fun n => mixed_le hf hu hφ hn hb (hε n) (hh _ (hε n)))
  · intro n
    filter_upwards [ae_restrict_mem₀ hm,ae_restrict_of_ae hr,ae_restrict_of_ae hc] with x hx hr' hc'
    exact mixed_lower hx hr' hc' (hn x) dφ (hε n)
  · filter_upwards [ae_restrict_mem₀ hm,ae_restrict_of_ae hr,ae_restrict_of_ae hc] with x hx hr' hc'
    exact mixed_lim hx hr' hc' φ dφ

end Variation

end HubbardRegion
