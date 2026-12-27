-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Lower

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Direct

variable {d : Dim} {j : ℕ} {X : Type} [MeasurableSpace X] {D : Geometry d X}
  {F : ℕ → Field d X j} {G : Field d X j} {e : ℝ}

/-- The direct method for both open-space competitors and those confined
to a box. The compactness argument is separate from attainment. -/
theorem least_energy (P : Field d X j → Prop) (hp : ∀ U, P U → Competitor D U)
    (hne : ∃ U, P U) (hcl : Closedness D j (SobolevTuple D))
    (compactness : ∀ S : ℕ → Field d X j, (∀ n, P (S n)) →
       Antitone (fun n => energy D (S n)) →
       ∃ (k : ℕ → ℕ) (U : Field d X j), StrictMono k ∧ SobolevTuple D U ∧
         weakSequence D.vol (S ∘ k) U ∧ (Competitor D U → P U)) :
    ∃ U, P U ∧ energy D U = sInf {r | ∃ V, P V ∧ energy D V = r} := by
  let E : Set ℝ := {r | ∃ V, P V ∧ energy D V = r}
  obtain ⟨W,hW⟩ := hne
  have hb : BddBelow E := by
    refine ⟨0, ?_⟩
    rintro x ⟨V, _, rfl⟩
    exact energy_nonneg D V
  obtain ⟨u,hu,ht,hm⟩ := exists_seq_tendsto_sInf (S := E) ⟨_,W,hW,rfl⟩ hb
  choose S hS he using (show ∀ n, ∃ V, P V ∧ energy D V = u n from hm)
  obtain ⟨k,U,hk,hU,hs,hP⟩ := compactness S hS (by simp_rw [he]; exact hu)
  have ht' : Tendsto (fun n => energy D ((S ∘ k) n)) atTop (𝓝 (sInf E)) := by
    simpa only [Function.comp_def, he] using ht.comp hk.tendsto_atTop
  obtain ⟨hc,hle⟩ := limit_lower hcl (fun n => hp _ (hS (k n))) hU hs ht'
  exact ⟨U,hP hc,le_antisymm hle (csInf_le hb ⟨U,hP hc,rfl⟩)⟩

lemma confined_limit {M : ℝ} {S : ℕ → Field d (Space d) j} {U : Field d (Space d) j}
    (hS : ∀ n, boxClass d j M (S n)) (hs : weakSequence volume S U)
    (hu : Competitor (whole d) U) : boxClass d j M U := by
  obtain ⟨k,_,h⟩ := values_subseq (D := whole d) (F := S) (G := U) (fun i => (hs i).1)
  refine ⟨hu, ?_⟩
  change ∀ᵐ x ∂volume, _ at h
  filter_upwards [h, ae_all_iff.mpr (fun n => (hS n).2)] with x hx hall hphase
  have ht : Tendsto (fun n => density (S (k n)) x) atTop (𝓝 (density U x)) :=
    tendsto_finsetSum _ fun i _ => (hx i).norm.pow 2
  obtain ⟨n,hn⟩ := (ht.eventually_const_lt (show 0 < density U x from hphase)).exists
  exact hall (k n) hn

end Direct

end HubbardRegion
