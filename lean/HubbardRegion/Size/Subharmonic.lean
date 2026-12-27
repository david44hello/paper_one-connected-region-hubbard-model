-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Charge

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Ortho Variation HubbardSurface.Sec1
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
variable {d : Dim} {j m : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {p : Fin j → ℝ} {i : Fin j}

namespace Stable

theorem first_variation {H : Field d X j} {Λ m : ℝ}
    (hf : Stable D F Λ) (hh : SobolevTuple D H)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ G, Deforms D F H G t ∧
      (∫ x, density F x - density G x ∂D.vol) ≤ 2*t*m) :
    (∫ x in phase F, mixedK F H x ∂D.vol) ≤ Λ * m := by
  let q := ∫ x in phase F, fixedK F H x ∂D.vol
  let p := ∫ x in phase F, mixedK F H x ∂D.vol
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * p ≤ 2 * Λ * m + t * q := by
    filter_upwards [h,self_mem_nhdsWithin] with t ht ht0
    obtain ⟨G,hg,hm⟩ := ht
    have hle := hf.decrease hg.1 hg.2.1 hm
    rw [kinetic_expansion hf.valid.1.1 hh hg] at hle
    apply (mul_le_mul_iff_right₀ (show 0 < t from ht0)).mp
    unfold p q
    linarith only [hle]
  have hle := ge_of_tendsto ((hid.mul_const q).const_add (2*Λ*m)) hb
  change p ≤ _
  linarith only [hle]

variable {du dφ : Fin d.toNat → X → ℝ} {φ : X → ℝ} {Λ : ℝ}

lemma mixed_le (hf : Stable D F Λ)
    (hu : RealSobolev D (magnitude F) du) (hφ : RealSobolev D φ dφ)
    (hn : ∀ x, 0 ≤ φ x) (hb : ∃ M, ∀ x, φ x ≤ M)
    {ε : ℝ} (hε : 0 < ε) (hh : SobolevTuple D (regTest F du φ dφ ε)) :
    (∫ x in phase F, mixedK F (regTest F du φ dφ ε) x ∂D.vol) ≤
      Λ * ∫ x, φ x * magnitude F x ∂D.vol := by
  obtain ⟨M,hM⟩ := hb
  apply first_variation hf hh
  refine contract (b := fun x => φ x / (magnitude F x + ε)) (M := M/ε)
    hf.valid.1.1 hh (fun _ _ => rfl)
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

theorem radial_limit (hf : Stable D F Λ)
    (hu : RealSobolev D (magnitude F) du)
    (hc : ∀ᵐ x ∂D.vol, Chain F du x)
    (hz : ∀ᵐ x ∂D.vol, x ∉ phase F → ∀ a, du a x = 0)
    (hφ : RealSobolev D φ dφ) (hn : ∀ x, 0 ≤ φ x) (hb : ∃ M, ∀ x, φ x ≤ M)
    (hh : ∀ ε : ℝ, 0 < ε → SobolevTuple D (regTest F du φ dφ ε)) :
    let b := fun x => φ x * (kineticDensity F x - gradientSq (d := d) du x) / magnitude F x
    IntegrableOn b (phase F) D.vol ∧
    (∫ x in phase F, b x ∂D.vol) ≤
      -(∫ x, gradPair d dφ du x ∂D.vol) + Λ * ∫ x, φ x * magnitude F x ∂D.vol := by
  obtain ⟨hi,he⟩ := limit_pair hf.valid.1.1 hφ hu hz
  rw [← he]
  have hm := phase_nullMeasurable hf.valid.1.1
  have hr := hf.valid.1.2.2
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  refine fatou_mixed (f := fun n => mixedK F (regTest F du φ dφ (ε n)))
    (fun n => (mixedK_integrable hf.valid.1.1 (hh _ (hε n))).integrableOn)
    hi.integrableOn ?_ ?_ (fun n => mixed_le hf hu hφ hn hb (hε n) (hh _ (hε n)))
  · intro n
    filter_upwards [ae_restrict_mem₀ hm,ae_restrict_of_ae hr,ae_restrict_of_ae hc] with x hx hr' hc'
    exact mixed_lower hx hr' hc' (hn x) dφ (hε n)
  · filter_upwards [ae_restrict_mem₀ hm,ae_restrict_of_ae hr,ae_restrict_of_ae hc] with x hx hr' hc'
    exact mixed_lim hx hr' hc' φ dφ

variable [TopologicalSpace X]

lemma subsolution {Λ : ℝ} {du : Fin d.toNat → X → ℝ}
    (hop : IsOpenMap D.cover) (hs : Function.Surjective D.cover)
    (hp : ProductRule D) (hf : Stable D F Λ)
    (hu : RealSobolev D (magnitude F) du) (hc : ∀ᵐ x ∂D.vol, Chain F du x)
    (hz : ∀ᵐ x ∂D.vol, x ∉ phase F → ∀ a, du a x = 0) :
    subInequality D F Λ du := by
  intro φ dφ hφ ht hn hl
  have hb := bounded_test hop hs ht hl
  refine radial_limit hf hu hc hz hφ hn ?_ (fun ε hε i =>
    hp _ _ _ _ _ _ (hf.valid.1.1 i) hu hφ (fun x => component_le F x i) hb ε hε)
  obtain ⟨M,hM⟩ := hb
  exact ⟨M,fun x => (le_abs_self _).trans (hM x)⟩

end Stable

end Size

end HubbardRegion
