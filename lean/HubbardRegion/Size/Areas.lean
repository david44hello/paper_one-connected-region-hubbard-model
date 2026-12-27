-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Bundle

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open Growth
variable {d : Dim} {j N : ℕ} {X : Type} [MeasurableSpace X] [TopologicalSpace X]
  [OpensMeasurableSpace X] [T2Space X] {D : Geometry d X} {G : Field d X j}
  {A : Set X} {R r s t : ℝ} {p : Space d}

open Variation Ortho Contact Radial HubbardSurface.Sec1
variable {Λ K V C c : ℝ} {u : X → ℝ}

open Closure
variable {U : Set (Space d)} {χ : X → ℝ} {dχ : Fin d.toNat → X → ℝ} {φ : Space d → ℝ}

open HubbardSurface
open scoped ComplexOrder
variable {c' C' μ : ℝ}

variable {η : X → ℝ} {dη : Fin d.toNat → X → ℝ}

variable {y : Fin N → Space d} {t₀ : Fin N → ℝ}

namespace Bundle
variable (B : Bundle D y t₀ K)

lemma local_mono (p : Space d) (r : ℝ) :
    localBall D p r ⊆ localBall D p (r+1) := Set.image_mono (Metric.ball_subset_ball (by linarith))

lemma piece_volume (ha : Atlas D R) (hg : Competitor D G) (i : Fin N) :
    phaseVolume D G (y i) (t₀ i) ≤ D.vol.real (phase (B.piece G i)) ∧
    D.vol.real (phase (B.piece G i)) ≤ phaseVolume D G (y i) (t₀ i+1) := by
  have h := (B.pair i).left
  have hp : phase (B.piece G i) ⊆ phase G ∩ localBall D (y i) (t₀ i+1) :=
    Set.subset_inter (weighted_subset _ _ _) (h.inside _)
  have ht := measure_ne_top_of_subset (Set.inter_subset_left (t := localBall D (y i) (t₀ i+1))) hg.2.1
  refine ⟨measureReal_mono ?_ (measure_ne_top_of_subset hp ht),measureReal_mono hp ht⟩
  rintro x ⟨hx,hy⟩
  change 0 < density (B.piece G i) x
  simpa only [piece,weighted,density,h.inner x hy,one_smul] using! (show 0 < density G x from hx)

lemma residual_volume (ha : Atlas D R) (hg : Competitor D G) :
    D.vol.real (phase (B.rest G)) + ∑ i, phaseVolume D G (y i) (t₀ i) ≤ D.vol.real (phase G) := by
  let A := fun i => localBall D (y i) (t₀ i)
  let S := ⋃ i ∈ (Finset.univ : Finset (Fin N)), A i
  have hs : MeasurableSet S := MeasurableSet.biUnion (Finset.univ : Finset (Fin N)).countable_toSet
    (fun i _ => ball_meas ha _ _)
  have hsub : phase (B.rest G) ⊆ phase G \ S := by
    intro x hx
    refine ⟨weighted_subset _ _ _ hx,?_⟩
    intro h
    obtain ⟨i,_,hi⟩ := Set.mem_iUnion₂.mp h
    have he := (B.at_piece (local_mono _ _ hi)).1
    rw [(B.pair i).right.inner x hi,sub_self] at he
    simp [phase,density,rest,weighted,he] at hx
  have hu := measureReal_mono hsub (measure_ne_top_of_subset Set.sdiff_subset hg.2.1)
  have hd : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) A := by
    intro i _ k _ hik
    exact (B.separate hik).mono (local_mono _ _) (local_mono _ _)
  have he : D.vol.real (phase G ∩ S) = ∑ i, phaseVolume D G (y i) (t₀ i) := by
    let ν := D.vol.restrict (phase G)
    letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hg.2.1
    have hh : ν.real S = ∑ i, ν.real (A i) :=
      measureReal_biUnion_finset hd (fun i _ => ball_meas ha _ _)
    simp_rw [mass_restrict ha]
    rw [measureReal_def,← show ν.real S = (D.vol (phase G ∩ S)).toReal by
      rw [measureReal_def,show ν = D.vol.restrict (phase G) from rfl,Measure.restrict_apply hs,
        Set.inter_comm]]
    exact hh
  rw [← he,← measureReal_sdiff_add_inter hs hg.2.1]
  exact add_le_add hu le_rfl

end Bundle

end Size

end HubbardRegion
