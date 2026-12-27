-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.SlabTest

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Slab

variable {d : Dim} {j : ℕ} {i : Fin d.toNat} {b : ℝ}
variable {F : Field d (Space d) j}


def compress (i : Fin d.toNat) (b : ℝ) (F : Field d (Space d) j) : Field d (Space d) j where
  value k x := F.value k (close i b x)
  grad k a x := F.grad k a (close i b x)

def Gap (F : Field d (Space d) j) (i : Fin d.toNat) (b : ℝ) : Prop :=
  ∀ᵐ x ∂volume, x i ∈ Set.Icc b (b+1) → x ∉ phase F

lemma gap_zero (hf : SobolevTuple (whole d) F) (h : Gap F i b) :
    ∀ᵐ x ∂volume, x i ∈ Set.Icc b (b+1) → ZeroAt F x := by
  have hc := Closure.chart_whole (d := d)
  have hv : Closure.Vanish (whole d).vol F := Closure.vanish_of_components (D := whole d)
    (fun k a => Closure.chart_zero hc (hf k).1 ((hf k).2 a).1
      (Closure.interior_zero hc.1 (Closure.lift_interior hc hf) k a))
  filter_upwards [h, hv] with x hx hx' hm
  exact ⟨zero_off_phase F (hx hm), hx' (hx hm)⟩

lemma compress_volume (h : Gap F i b) :
    volume (phase (compress i b F)) = volume (phase F) := by
  let L := {x : Space d | x i < b}
  let e := axis (d := d) i
  have hL : MeasurableSet L := left_meas _ _
  have h1 : phase (compress i b F) ∩ L = phase F ∩ L := by
    ext x
    change (close i b x ∈ phase F ∧ x ∈ L) ↔ (x ∈ phase F ∧ x ∈ L)
    by_cases hx : x i < b <;> simp [L, close, hx]
  have h2 : phase (compress i b F) \ L =ᵐ[volume]
      (fun x => x+e) ⁻¹' (phase F \ L) := by
    filter_upwards [(measurePreserving_add_right (volume : Measure (Space d)) e
      ).quasiMeasurePreserving.ae h] with x hx
    have he : (x+e) i = x i + 1 := shifted_at x i
    apply propext
    change (close i b x ∈ phase F ∧ ¬x i < b) ↔ (x + e ∈ phase F ∧ ¬ (x+e) i < b)
    constructor
    · rintro ⟨hy,hl⟩
      rw [close, ite_eq_right hl] at hy
      exact ⟨hy,by linarith⟩
    · rintro ⟨hy,hr⟩
      have hl : ¬ x i < b := fun h' => hx ⟨by linarith,by linarith⟩ hy
      rw [close, ite_eq_right hl]
      exact ⟨hy,hl⟩
  rw [← measure_inter_add_sdiff (phase (compress i b F)) hL, h1, measure_congr h2,
    measure_preimage_add_right, measure_inter_add_sdiff _ hL]

theorem compress_energy (hf : Competitor (whole d) F) (h : Gap F i b) :
    Competitor (whole d) (compress i b F) ∧ energy (whole d) (compress i b F) =
      energy (whole d) F := by
  have hz := gap_zero hf.1.1 h
  have hh : SobolevTuple (whole d) (compress i b F) := fun k =>
    moved_h1 (hf.1.1 k) (hz.mono fun x hx hm => (hx hm).1 k)
      (fun a => hz.mono fun x hx hm => (hx hm).2 k a)
  have hv : (whole d).vol (phase (compress i b F)) = (whole d).vol (phase F) := compress_volume h
  have hr : RankOne (whole d) (compress i b F) := move_ae (p := fun x =>
    ∃ χ : Spinor, ∀ k, ∃ z : ℂ, F.value k x = z • χ) hf.1.2.2 i b
  refine ⟨Ortho.competitor_iff.mpr ⟨⟨hh, ?_, hr⟩, hv.trans_ne hf.2.1⟩, ?_⟩
  · rw [← hf.1.2.1]
    ext k m
    exact integral_close (i := i) (b := b) (Ortho.pairing (hf.1.1 k).1 (hf.1.1 m).1)
      (hz.mono fun x hx hm => by simp [(hx hm).1 k])
  · rw [energy, energy, hv, Direct.kinetic_eq Closure.chart_whole hh,
      Direct.kinetic_eq Closure.chart_whole hf.1.1]
    apply congrArg (· + _)
    exact integral_close (i := i) (b := b) (Ortho.integrable_cost hf.1.1)
      (hz.mono fun x hx hm => by simp [kineticDensity, (hx hm).2, project])

end Slab

end HubbardRegion
