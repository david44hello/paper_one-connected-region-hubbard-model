-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Pieces.RellichTorus

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces
variable {d : Dim} {l : Period}

lemma section_measure (d : Dim) (l : Period) :
    MeasurePreserving (torusSec d l) (periodic d l).vol (volume.restrict (halfCell d l 0)) := by
  have hp := measurePreserving_halfCell d l 0
  refine ⟨measurable_torusSec d l,?_⟩
  rw [← hp.map_eq,Measure.map_map (measurable_torusSec d l) hp.measurable]
  exact (Measure.map_congr (g := id) ((ae_restrict_mem (measurableSet_halfCell d l 0)).mono
    fun x hx => torusSec_cover d l hx)).trans Measure.map_id

lemma fold_integral {u : Space d → Spinor} {φ : Space d → ℝ} {N : ℕ}
    (hu : MemLp (u ∘ torusSec d l) 2 (periodic d l).vol)
    (hz : ∀ᵐ x ∂volume, x ∉ halfCell d l 0 → u x = 0)
    (hφ : Continuous φ) (hc : HasCompactSupport φ)
    (hN : tsupport φ ⊆ ⋃ k ∈ boxIdx d N, halfCell d l k) :
    (∫ x, φ x • (u ∘ torusSec d l) ((periodic d l).cover x)) =
      ∑ k ∈ boxIdx d N, ∫ x, φ (x + latticeShift d l k) • u x := by
  have hi := (locallyIntegrable_comp_cover d l hu).integrable_smul_left_of_hasCompactSupport hφ hc
  change Integrable (fun x => φ x • (u ∘ torusSec d l) ((periodic d l).cover x)) volume at hi
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => smul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport φ from fun h => hx (hN h))) _)]
  rw [integral_biUnion_finset (boxIdx d N) (fun k _ => measurableSet_halfCell d l k)
    (fun _ _ _ _ hne => pairwise_disjoint_halfCell d l hne) (fun _ _ => hi.integrableOn)]
  refine Finset.sum_congr rfl fun k _ => ?_
  let z := latticeShift d l k
  have mp : MeasurePreserving (fun x => x + z) (volume.restrict (halfCell d l 0))
      (volume.restrict (halfCell d l k)) := by
    rw [← preimage_add_latticeShift_halfCell d l k]
    exact (measurePreserving_add_right volume z).restrict_preimage (measurableSet_halfCell d l k)
  rw [← mp.integral_comp (Homeomorph.addRight z).measurableEmbedding
    (fun x => φ x • (u ∘ torusSec d l) ((periodic d l).cover x))]
  refine Eq.trans ?_ (setIntegral_eq_integral_of_ae_compl_eq_zero (s := halfCell d l 0)
    (hz.mono fun x hx hn => by rw [hx hn,smul_zero]))
  refine setIntegral_congr_fun (measurableSet_halfCell d l 0) fun x hx => ?_
  simp only [Function.comp_apply,z,cover_add_latticeShift,torusSec_cover d l hx]

theorem fold_h1 (u : Space d → Spinor) (du : Fin d.toNat → Space d → Spinor)
    (h : H1 (whole d) u du)
    (h₀ : ∀ᵐ x ∂volume, x ∉ halfCell d l 0 → u x = 0 ∧ ∀ a, du a x = 0) :
    H1 (periodic d l) (u ∘ torusSec d l) (fun a => du a ∘ torusSec d l) := by
  have mp := section_measure d l
  have hv : MemLp (u ∘ torusSec d l) 2 (periodic d l).vol :=
    (h.1.restrict _).comp_measurePreserving mp
  refine ⟨hv,fun a => ?_⟩
  have hg : MemLp (du a ∘ torusSec d l) 2 (periodic d l).vol :=
    ((h.2 a).1.restrict _).comp_measurePreserving mp
  refine ⟨hg,locallyIntegrable_comp_cover d l hv,locallyIntegrable_comp_cover d l hg,?_⟩
  intro φ hφ hc
  let η := fun x => fderiv ℝ φ x (axis (d := d) a)
  have hd : Continuous η := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc : HasCompactSupport η := hc.fderiv_apply ℝ _
  obtain ⟨N,hN⟩ := exists_boxIdx_of_isCompact d l (hc.isCompact.union hdc.isCompact)
  change (∫ x, φ x • (du a ∘ torusSec d l) ((periodic d l).cover x)) =
    -(∫ x, η x • (u ∘ torusSec d l) ((periodic d l).cover x))
  rw [fold_integral hg (h₀.mono fun _ hx hn => (hx hn).2 a) hφ.continuous hc
      (Set.subset_union_left.trans hN),
    fold_integral hv (h₀.mono fun _ hx hn => (hx hn).1) hd hdc (Set.subset_union_right.trans hN),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  let z := latticeShift d l k
  have hc' : HasCompactSupport (fun x => φ (x+z)) := hc.comp_homeomorph (Homeomorph.addRight z)
  have he := ((h.2 a).2).2.2 (fun x => φ (x+z)) (hφ.comp (contDiff_id.add contDiff_const)) hc'
  simpa only [z,η,whole,id_eq,Function.comp_def,fderiv_comp_add_right] using he

end Pieces

end HubbardRegion
