-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Zoom
public import HubbardRegion.Contact.BlowUp

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Contact
open Closure Ortho
variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : Field d X j}

open Growth Variation
variable {R r : ℝ} {U : Set (Space d)} {u : X → ℝ}
  {du : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

lemma identify_modulus {ν : Space d} {β : ℝ} {s : ℕ → ℝ}
    {G : Field d (Space d) j} (hφ : InteriorTest (Metric.ball 0 2) φ) (hn : ∀ x, 0 ≤ φ x)
    (hs : Tendsto s atTop (𝓝[>] 0)) (hpos : ∀ n, 0 < s n)
    (hprof : ScalarProfile D F 0 ν β)
    (hw : weakSequence volume (fun n => focus D F φ (s n)) G) :
    ramp φ ν β =ᵐ[volume] magnitude G := by
  let Y := fun n => focus D F φ (s n)
  obtain ⟨k,hk,hv⟩ := values_subseq (D := whole d) (F := Y) (G := G) (fun i => (hw i).1)
  have ht : TendstoInMeasure (volume.restrict (Metric.ball 0 2))
      (fun n => height D F (s (k n))) atTop (fun x => β * negativePart ν x) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num)
    unfold ScalarProfile at hprof
    refine (hprof.comp (hs.comp hk.tendsto_atTop)).congr fun n => ?_
    simp only [Function.comp_apply,zero_add]
    rfl
  obtain ⟨a,ha,he⟩ := ht.exists_seq_tendsto_ae
  have hv' : ∀ᵐ x ∂volume, ∀ i, Tendsto (fun n => (Y (k n)).value i x) atTop
      (𝓝 (G.value i x)) := hv
  filter_upwards [hv',(ae_restrict_iff' Metric.isOpen_ball.measurableSet).mp he] with x hx hlim
  have hq : Tendsto (fun n => magnitude (Y (k (a n))) x) atTop (𝓝 (magnitude G x)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp
      (tendsto_finsetSum _ fun i _ => ((hx i).comp ha.tendsto_atTop).norm.pow 2)
  refine tendsto_nhds_unique ?_ hq
  by_cases hb : x ∈ Metric.ball (0 : Space d) 2
  · refine ((hlim hb).const_mul (φ x)).congr (fun n => ?_)
    exact (focus_magnitude (D := D) (F := F) (hpos _) hn x).symm
  · have hz : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hb (hφ.2.2 h))
    apply tendsto_const_nhds.congr
    intro n
    unfold Y
    rw [focus_magnitude (hpos _) hn, ramp,hz,zero_mul,zero_mul]

end Contact

end HubbardRegion
