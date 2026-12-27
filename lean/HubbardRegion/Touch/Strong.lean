-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Rotate
public import HubbardRegion.Smooth.Density

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

variable {μ : Measure X} {f g : ℕ → X → Spinor} {u w : X → Spinor}

lemma strong_plus (hf : StrongL2 μ f u) (hg : StrongL2 μ g w) :
    StrongL2 μ (fun n x => f n x + g n x) (fun x => u x + w x) := by
  have hh := hf.add hg
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => zero_le) fun n => ?_
  change eLpNorm (f n + g n - (u+w)) 2 μ ≤ _
  rw [add_sub_add_comm]
  exact eLpNorm_add_le (by norm_num)

lemma strong_map (L : Spinor →L[ℂ] Spinor) (hf : StrongL2 μ f u) :
    StrongL2 μ (fun n => L ∘ f n) (L ∘ u) := by
  have ht := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖L‖) hf (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hf.eventually_lt_const ENNReal.zero_lt_top] with n hn
  have hm : MemLp (f n - u) 2 μ := hn
  have he : L ∘ f n - L ∘ u = L ∘ (f n - u) := by ext x; simp
  rw [he]
  exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul (L.comp_memLp' hm).aestronglyMeasurable
    (Eventually.of_forall fun _ => L.le_opNorm _) _

lemma strong_weight {b : X → ℝ} (hb : MemLp b ∞ μ) (hf : StrongL2 μ f u) :
    StrongL2 μ (fun n x => b x • f n x) (fun x => b x • u x) := by
  have ht := ENNReal.Tendsto.const_mul (a := eLpNorm b ∞ μ) hf (Or.inr hb.eLpNorm_ne_top)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => zero_le) fun n => ?_
  change eLpNorm (b • f n - b • u) 2 μ ≤ _
  rw [← smul_sub]
  exact eLpNorm_smul_le_mul_eLpNorm_of_pos (by norm_num : (0 : ℝ≥0∞) < 2)

lemma strong_sq (hf : StrongL2 μ f u) (hm : ∀ n, MemLp (f n) 2 μ) (hu : MemLp u 2 μ) :
    Tendsto (fun n => ∫ x, ‖f n x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖u x‖ ^ 2 ∂μ)) := by
  have hs {v : X → Spinor} (hv : MemLp v 2 μ) :
      ‖hv.toLp v‖^2 = ∫ x, ‖v x‖^2 ∂μ := by
    have hi : 0 ≤ ∫ x, ‖v x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    rw [Lp.norm_toLp, hv.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
    rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt hi]
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hm _ hu).mpr hf
  simpa only [hs] using ht.norm.pow 2

lemma strong_weak (hf : StrongL2 μ f u) (hm : ∀ n, MemLp (f n) 2 μ) (hu : MemLp u 2 μ) :
    WeakL2 μ f u := by
  intro v hv
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ hm _ hu).mpr hf
  simpa only [Direct.gram_pair] using
    (tendsto_const_nhds (x := hv.toLp v)).inner (𝕜 := ℂ) ht

open Smooth
variable {S W : ℕ → Field d X j}

lemma strong_field_plus (hs : StrongField μ S F) (hw : StrongField μ W G) :
    StrongField μ (fun n => plus (S n) (W n)) (plus F G) :=
  fun i => ⟨strong_plus (hs i).1 (hw i).1,fun a => strong_plus ((hs i).2 a) ((hw i).2 a)⟩

lemma strong_field_map (L : Spinor →L[ℂ] Spinor) (hs : StrongField μ S F) :
    StrongField μ (fun n => transform L (S n)) (transform L F) :=
  fun i => ⟨strong_map L (hs i).1,fun a => strong_map L ((hs i).2 a)⟩

lemma strong_field_weak (hs : StrongField μ S F) (hm : ∀ n, Square μ (S n)) (hf : Square μ F) :
    weakSequence μ S F := fun i => ⟨(hs i).1,fun a =>
      strong_weak ((hs i).2 a) (fun n => (hm n).grad i a) (hf.grad i a)⟩

end Touch

end HubbardRegion
