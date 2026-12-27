-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Spheres
public import HubbardRegion.Size.Shell
public import HubbardRegion.Pieces.BandChoice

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

lemma mass_mono (hf : Competitor D G) {q : Space d}
    (hu : localBall D p s ⊆ localBall D q t) :
    phaseVolume D G p s ≤ phaseVolume D G q t :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top hf.2.1 (measure_mono Set.inter_subset_left))
    (measure_mono (Set.inter_subset_inter (Set.Subset.refl _) hu))

lemma mass_le (hf : Competitor D G) (p : Space d) (hst : s ≤ t) :
    phaseVolume D G p s ≤ phaseVolume D G p t :=
  mass_mono hf (Set.image_mono (Metric.ball_subset_ball hst))

lemma ball_meas (h : Atlas D R) (p : Space d) (r : ℝ) :
    MeasurableSet (localBall D p r) := by
  obtain ⟨_,hu,_⟩ := h.around p
  exact (hu.openMap _ Metric.isOpen_ball).measurableSet

lemma mass_restrict (h : Atlas D R) (G : Field d X j) (p : Space d) (r : ℝ) :
    phaseVolume D G p r = ((D.vol.restrict (phase G)) (localBall D p r)).toReal := by
  rw [Measure.restrict_apply (ball_meas h _ _), Set.inter_comm,phaseVolume]

lemma mass_sum (h : Atlas D R) (hf : Competitor D G) {y : Fin N → Space d}
    (hu : ∀ i, localBall D (y i) s ⊆ localBall D p r)
    (hd : Pairwise (fun i k => Disjoint (localBall D (y i) s) (localBall D (y k) s)))
    (ht : t ≤ s) :
    (∑ i, phaseVolume D G (y i) t) ≤ phaseVolume D G p r := by
  refine le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => mass_le hf (y i) ht)) ?_
  let μ := D.vol.restrict (phase G)
  have hfin (B : Set X) : μ B ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono (Set.subset_univ _))
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact hf.2.1
  have hdis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N)))
      (fun i => localBall D (y i) s) := fun _ _ _ _ hne => hd hne
  simp_rw [mass_restrict h]
  rw [← ENNReal.toReal_sum (fun i _ => hfin _),
    ← measure_biUnion_finset hdis (fun i _ => ball_meas h _ _)]
  exact ENNReal.toReal_mono (hfin _) (measure_mono (Set.iUnion₂_subset fun i _ => hu i))

lemma subsum {K : ℕ} (f : Fin K ↪ Fin N) {u : Fin N → ℝ} (hu : ∀ i, 0 ≤ u i) :
    (∑ i, u (f i)) ≤ ∑ i, u i := by
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hu i)

lemma smaller {u : ℝ} (he : DiameterExceeds D A (2*r)) (hu : u ≤ r) :
    DiameterExceeds D A (2*u) := by
  obtain ⟨x,hx,y,hy,hn⟩ := he
  exact ⟨x,hx,y,hy,fun hy' => hn (Set.image_mono
    (Metric.closedBall_subset_closedBall (by linarith : 2*u ≤ 2*r)) hy')⟩

end Size

end HubbardRegion
