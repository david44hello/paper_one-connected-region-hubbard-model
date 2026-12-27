-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Contact.Test
public import HubbardRegion.Contact.Multiply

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

abbrev trim (D : Geometry d X) (F : Field d X j) (φ : Space d → ℝ) :=
  Cutoff.trim φ (lift D F)

lemma mem_cut {g : Space d → Spinor} (hg : MemLp g 2 (volume.restrict U)) (hu : IsOpen U)
    (hp : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    MemLp (fun x => φ x • g x) 2 volume := by
  have hm := (memLp_indicator_iff_restrict hu.measurableSet.nullMeasurableSet).mpr hg
  have hφ : MemLp φ ∞ volume := hp.memLp_top_of_hasCompactSupport hc _
  apply (hφ.smul hm).ae_eq
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ U
  · simp [Set.indicator_of_mem hx]
  have hz : x ∉ tsupport φ := fun h => hx (hs h)
  simp [image_eq_zero_of_notMem_tsupport hz]

lemma cut_H1 (hc : Chart D U) (hf : SobolevTuple D F) (hφ : InteriorTest U φ) :
    SobolevTuple (whole d) (trim D F φ) := by
  intro i
  have hl := lift_interior hc hf i
  refine ⟨mem_cut hl.1 hc.1 hφ.1.continuous hφ.2.1 hφ.2.2,fun a =>
    ⟨(mem_cut (hl.2 a).1 hc.1 hφ.1.continuous hφ.2.1 hφ.2.2).add ?_,
      weak_product ((hf i).2 a).2 hφ.1⟩⟩
  let v := axis (d := d) a
  exact mem_cut hl.1 hc.1 ((hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const)
    (hφ.2.1.fderiv_apply ℝ v)
    ((Pieces.tsupport_fderiv_dir_subset d φ v).trans hφ.2.2)

lemma cut_zero (D : Geometry d X) (F : Field d X j) {x : Space d}
    (hx : x ∉ tsupport φ) :
    (∀ i, (trim D F φ).value i x = 0) ∧ (∀ i k, (trim D F φ).grad i k x = 0) ∧
      density (trim D F φ) x = 0 ∧ kineticDensity (trim D F φ) x = 0 := by
  simp [trim,Cutoff.trim,kineticDensity,project,density,
    image_eq_zero_of_notMem_tsupport hx,fderiv_of_notMem_tsupport ℝ hx]

lemma cut_rank (hc : Chart D U) (hf : RankOne D F) (hs : tsupport φ ⊆ U) :
    RankOne (whole d) (trim D F φ) := by
  have hr := (ae_restrict_iff' hc.1.measurableSet).mp (hc.2.quasiMeasurePreserving.ae hf)
  filter_upwards [hr] with x hx
  by_cases hm : x ∈ U
  · obtain ⟨w,hw⟩ := hx hm
    refine ⟨w,fun i => ?_⟩
    obtain ⟨z,hz⟩ := hw i
    refine ⟨(φ x:ℂ) * z,?_⟩
    change φ x • F.value i (D.cover x) = _
    rw [hz,RCLike.real_smul_eq_coe_smul (K := ℂ),smul_smul]
    rfl
  · have hz := (cut_zero D F (x := x) (φ := φ) (fun h => hm (hs h))).1
    exact ⟨0,fun i => ⟨0,by rw [hz,zero_smul]⟩⟩

variable [TopologicalSpace X] [T2Space X]

lemma multiplier_chart (h : Atlas D R) (hd : Density.Domain D U) (hr : r ≤ R)
    (hs : Metric.ball 0 r ⊆ U) (hφ : InteriorTest (Metric.ball 0 r) φ) :
    ∃ ψ dψ, Multiplier D ψ dψ ∧
      ∀ x ∈ U, ψ (D.cover x) = φ x ∧ ∀ k, dψ k (D.cover x) = partialχ φ k x := by
  obtain ⟨σ,hσ,hm,hc,he⟩ := h.descend hr hφ.1 hφ.2.1 hφ.2.2
  let ψ := φ ∘ σ
  let dψ := fun k y => fderiv ℝ φ (σ y) (axis (d := d) k)
  have hcomp : HasCompactSupport ψ := by
    apply HasCompactSupport.intro (hφ.2.1.isCompact.image h.cont)
    exact fun x hx => image_eq_zero_of_notMem_tsupport (f := φ) (x := σ x)
      (fun hz => hx ⟨_,hz,hσ _⟩)
  have hder (k x) : dψ k (D.cover x) = fderiv ℝ (ψ ∘ D.cover) x (axis (d := d) k) :=
    congrArg (fun A : Space d →L[ℝ] ℝ => A (axis (d := d) k)) (he x).symm
  refine ⟨ψ,dψ,⟨hc,hder,hcomp⟩,fun x hx => ?_⟩
  by_cases hmem : D.cover x ∈ localBall D 0 r
  · have hi := hd.inj (hs (hm _ hmem)) hx (hσ _)
    simp [ψ,dψ,hi,partialχ]
  have h₁ : x ∉ tsupport φ := fun hz => hmem ⟨x,hφ.2.2 hz,rfl⟩
  have h₂ : σ (D.cover x) ∉ tsupport φ := fun hz => hmem ⟨_,hφ.2.2 hz,hσ _⟩
  simp [ψ,dψ,partialχ,image_eq_zero_of_notMem_tsupport h₁,image_eq_zero_of_notMem_tsupport h₂,
    fderiv_of_notMem_tsupport ℝ h₁,fderiv_of_notMem_tsupport ℝ h₂]

end Contact

end HubbardRegion
