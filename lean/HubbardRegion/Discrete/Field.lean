-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Modify
public import HubbardRegion.Discrete.Select

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open Closure
variable {d : Dim} {j : ℕ} {X : Type} [AddCommGroup X] [MeasurableSpace X]
  {D : Geometry d X} {B : Set X} {p v q b : ℝ}
variable [TopologicalSpace X] [OpensMeasurableSpace X] [MeasurableAdd₂ X]
  [D.vol.IsAddRightInvariant] [SFinite D.vol] [SecondCountableTopology (Lp Spinor 2 D.vol)]
  {w : ℕ → Datum X}

variable {u : X → Spinor} {U : ℕ → Fin j → X → Spinor} {s : ℕ → ℝ} {H : ℝ}

theorem field_limit (hd : Setting D B) (hw : Sequence D B j w p v q)
    (h : DensityLimit D j w p q u) (ho : Selected D B j w p q u U s H) :
    ∃ F : Field d X j, Competitor D F ∧ phase F ⊆ positive u ∧
      kinetic D F ≤ alpha d * (q/p) := by
  obtain ⟨z,hz,hb⟩ := ho.upper
  obtain ⟨M,hM⟩ := (hz.div_const (alpha d/2)).bddAbove_range
  have hf (n i) := (ho.frames n).values i
  have hi (n i a) : increment D (U n i) (s n) a ≤ max 1 M := by
    have hle := (total_controls (ho.frames n).sq i a).trans
      (div_le_div_of_nonneg_right (hb n) (half_pos (alpha_pos d)).le)
    exact hle.trans ((hM ⟨n,rfl⟩).trans (le_max_right _ _))
  have ht (i) : SmallShifts D.vol (fun n => U n i) :=
    hd.shifts hw.radius fun n => hf n i
  obtain ⟨k,G,hk,hg,hs⟩ := extract hd.add hd.tests (U := U)
    (fun n i => (hf n i).mem) (fun n i => (hf n i).meas)
    (fun n i => ((ho.frames n).unit i).trans_le (le_max_left _ _))
    hd.meas hd.finite (fun n i => (hf n i).off) ht
    (squeeze_length hw.radius (fun n => (ho.frames n).size)) (fun n => (ho.frames n).nonzero) hi
  have hsq (n) := (ho.frames (k n)).sq
  have he := zero_of_outside hsq hg hs (A := (positive u)ᶜ) (ho.out.comp hk.tendsto_atTop)
  obtain ⟨F,hf',hs',hsub⟩ := cut_values hd.tests hg hs h.meas he
  have hfvol : D.vol (phase F) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((measure_mono hsub).trans (volume_lower hw h))
  have hgram := gram_equal hsq hf' hs' fun n => (ho.frames (k n)).orthogonal
  have hrank := rank_one_limit hs' fun n => (ho.frames (k n)).aligned
  obtain ⟨_,_,ha⟩ := hd.atlas
  obtain ⟨_,hu,_⟩ := ha.around 0
  exact ⟨F,Ortho.competitor_iff.mpr ⟨⟨hf',hgram,hrank⟩,hfvol⟩,hsub,
    total_lower hu.chart hsq hf' hs' (hz.comp hk.tendsto_atTop) (fun n => hb _)⟩

end Discrete

end HubbardRegion
