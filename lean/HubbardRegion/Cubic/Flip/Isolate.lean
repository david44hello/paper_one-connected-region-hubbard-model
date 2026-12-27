-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
-- Adapted for the fixed-count problem from HubbardTexture.Flip.Isolate
-- by Dave Goel, revision 595efa3b (Apache-2.0). See NOTICE.

public import HubbardTexture.Flip.Isolate
import all HubbardTexture.Flip.Isolate
public import HubbardRegion.Cubic.Flip.Cube

/-! The coefficient-dependent estimates of HubbardTexture.Flip.Isolate with the sharp dipole constant. -/

@[expose] public section
noncomputable section

namespace HubbardTexture

open HubbardDoping.Spin HubbardDoping.Body

variable {L : ℕ} [NeZero L]

open Classical

open Classical in
theorem sharp_lemma_4_3 (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1 / 8) : ∃ b₀ : ℕ, ∀ b : ℕ, b₀ ≤ b → ∃ Cb : ℝ, 0 < Cb ∧
    ∀ (L : ℕ) [NeZero L] (l : ℕ) (v : T3 L) (Y : Finset (T3 L)) (ω : T3 L → Label (T3 L)) (β : T3 L → ℂ),
      8 * b + 4 ≤ L → (∀ y, Flipped l v ω y → β y = 0) → ∃ M : T3 L → ℂ,
      (∀ x, M x ≠ β x → ∃ y, Flipped l v ω y ∧ Isolated b l v Y ω y ∧ Near (b - 1) y x) ∧
      (1 - δ) * freeStarE b l v Y ω M + (1 - δ) * sharpK * dipE b l v Y ω β ≤ freeE l v ω β ∧
      ∀ y, Flipped l v ω y → Isolated b l v Y ω y →
        ∑ x, (if Near b y x then ‖M x - β x‖ ^ 2 else 0) ≤ δ / b * ∑ x, (if Near b y x then ‖β x‖ ^ 2 else 0) +
          Cb * ∑ a, ∑ x, if Near b y x ∧ Near b y (x + ee a) ∧ freeBond l v ω a x then ‖β (x + ee a) - β x‖ ^ 2 else 0 := by
  obtain ⟨b₁, hb₁⟩ := sharp_cube_lemma δ hδ hδ1
  refine ⟨max b₁ 2, ?_⟩
  intro b hb
  have hb2 : 2 ≤ b := (le_max_right b₁ 2).trans hb
  obtain ⟨Cb, hCb, hcube⟩ :=
    hb₁ b ((le_max_left b₁ 2).trans hb)
  refine ⟨Cb, hCb, ?_⟩
  intro L hL₀ l v Y ω β hL hβ
  letI : NeZero L := hL₀
  have hloc (y : isolateSites b l v Y ω) :
      ∃ F : Z3 → ℂ,
        (∀ u, (∃ j, (b : ℤ) ≤ |u j|) →
          F u = isolatePullback β y.val u) ∧
        (1 - δ) * boxE b F +
            (1 - δ) * sharpK * ∑ a,
              ‖isolatePullback β y.val (ez a) -
                isolatePullback β y.val (-ez a)‖ ^ 2 ≤
          boxE' b (isolatePullback β y.val) ∧
        ∑ u ∈ box b, ‖F u - isolatePullback β y.val u‖ ^ 2 ≤
          δ / b * ∑ u ∈ box b, ‖isolatePullback β y.val u‖ ^ 2 +
            Cb * boxE' b (isolatePullback β y.val) := by
    apply hcube (isolatePullback β y.val)
    simpa only [isolatePullback, isolate_cast_zero, add_zero] using
      hβ y.val y.property.1
  choose F hF using hloc
  rcases isolate_energy_ledger b l v Y ω β F hb2 hL
      (fun y u hu => (hF y).1 u hu) with
    ⟨hstar, hfree, htranslate⟩
  refine ⟨isolatePatch b l v Y ω β F, ?_, ?_, ?_⟩
  · exact isolate_patch_support b l v Y ω β F
  · have hsum :
        (1 - δ) *
            (∑ y : isolateSites b l v Y ω, boxE b (F y)) +
          (1 - δ) * sharpK *
            (∑ y : isolateSites b l v Y ω, ∑ a,
              ‖isolatePullback β y.val (ez a) -
                isolatePullback β y.val (-ez a)‖ ^ 2) ≤
          ∑ y : isolateSites b l v Y ω,
            boxE' b (isolatePullback β y.val) := by
      calc
        _ = ∑ y : isolateSites b l v Y ω,
            ((1 - δ) * boxE b (F y) +
              (1 - δ) * sharpK * ∑ a,
                ‖isolatePullback β y.val (ez a) -
                  isolatePullback β y.val (-ez a)‖ ^ 2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ _ := Finset.sum_le_sum fun y _ => (hF y).2.1
    have hR := isolate_residual_nonneg b l v Y ω β
    rw [hstar, hfree, isolate_dip_eq b l v Y ω β]
    nlinarith only [hsum, mul_nonneg (le_of_lt hδ) hR]
  · intro y hy hi
    let s : isolateSites b l v Y ω := ⟨y, hy, hi⟩
    rcases htranslate s with ⟨hdiff, hmass, hbond⟩
    rw [hdiff, hmass, hbond]
    exact (hF s).2.2

end HubbardTexture
