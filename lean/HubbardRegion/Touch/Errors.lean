-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Touch.Difference

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Touch
open Growth Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X]
  {D : Geometry d X} {F G : Field d X j} {A B : Set X} {p v : Space d} {R : ℝ}

open Contact Smooth
variable {ν : Space d} {r : ℝ} {s : ℕ → ℝ} {u w : Fin j → Spinor} {χ : Spinor}

open Variation
variable {i : Fin j} {y : Spinor} {τ b : X → ℝ} {dτ db : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

open scoped Matrix.Norms.L2Operator
variable {H K : Field d (Space d) j} {S W : ℕ → Field d (Space d) j}

def gap (H K : Field d (Space d) j) :=
  ‖gram (localGeometry d) K - gram (localGeometry d) H‖

def vacant (H : Field d (Space d) j) :=
  (ballVol d).real Set.univ - (ballVol d).real (phase H)

lemma vacant_limit (hs : weakSequence (ballVol d) S H)
    (h : ∀ᵐ x ∂ballVol d, x ∈ phase H) :
    Tendsto (fun n => vacant (S n)) atTop (𝓝 0) := by
  have he : ballVol d (phase H) = ballVol d Set.univ :=
    measure_congr (h.mono fun _ hx => propext (iff_of_true hx (Set.mem_univ _)))
  have hl : ballVol d Set.univ ≤ liminf (fun n => ballVol d (phase (S n))) atTop := by
    simpa only [Set.univ_inter,localGeometry,he] using
      phase_volume_limit (D := localGeometry d) hs Set.univ
  have ht : Tendsto (fun n => ballVol d (phase (S n))) atTop (𝓝 (ballVol d Set.univ)) := by
    refine tendsto_order.mpr ⟨fun x hx => eventually_lt_of_lt_liminf (hx.trans_le hl),
      fun x hx => Eventually.of_forall fun n => ?_⟩
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) hx
  have hh := (ENNReal.tendsto_toReal (measure_ne_top (ballVol d) Set.univ)).comp ht
  simpa only [Function.comp_def,vacant,measureReal_def,sub_self] using
    hh.const_sub (ballVol d Set.univ).toReal

lemma gap_limit (hs : StrongField (ballVol d) S H) (ht : StrongField (ballVol d) W K)
    (hm : ∀ n, Square (ballVol d) (S n)) (hn : ∀ n, Square (ballVol d) (W n))
    (hh : Square (ballVol d) H) (hk : Square (ballVol d) K) :
    Tendsto (fun n => gap (S n) (W n)) atTop (𝓝 (gap H K)) :=
  ((field_gram_limit (D := localGeometry d) hk hn ht).sub
    (field_gram_limit (D := localGeometry d) hh hm hs)).norm

end Touch

end HubbardRegion
