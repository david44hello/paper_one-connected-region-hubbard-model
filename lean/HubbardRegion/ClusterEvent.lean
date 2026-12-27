-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Events

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

open HubbardSurface

lemma in_interval {L r : ℕ} [NeZero L] (z : ZMod L)
    (h : min z.val (L - z.val) ≤ r) : ((r : ZMod L) - z).val ≤ 2*r := by
  rcases min_le_iff.mp h with h|h
  · have he : (r : ZMod L) - z = ((r - z.val : ℕ) : ZMod L) := by
      rw [Nat.cast_sub h, ZMod.natCast_zmod_val]
    rw [he, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  · rw [sub_eq_add_neg]
    apply (ZMod.val_add_le _ _).trans
    rw [ZMod.val_natCast]
    have hv := Nat.mod_le r L
    by_cases hz : z = 0
    · rw [hz, neg_zero, ZMod.val_zero]
      omega
    · let : NeZero z := ⟨hz⟩
      rw [ZMod.val_neg_of_ne_zero]
      omega

variable {d : Dim} {s : Sample} {j r : ℕ}

lemma cube_of_nearby {S : Occupation d s} (x : Sites d s)
    (hS : (emptySites S).card = j) (hx : j ≤ nearbyHoleCount r S x) :
    Clustered d s (2 * (r : ℝ)) (emptySites S) := by
  let p := fun y : Sites d s => (torusMaxDist x y : ℝ) ≤ r
  have he : (emptySites S).filter p = emptySites S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (hS.le.trans hx)
  refine ⟨fun a => x a - (r : ZMod s.L), ?_⟩
  intro y hy a
  have hy' : y ∈ (emptySites S).filter p := he.symm ▸ hy
  have hdist : torusMaxDist x y ≤ r := by
    exact_mod_cast (show (torusMaxDist x y : ℝ) ≤ r from (Finset.mem_filter.mp hy').2)
  have ha := (Finset.sup_le_iff.mp hdist) a (Finset.mem_univ a)
  rw [show y a - (x a - r) = r - (x a - y a) by abel]
  exact_mod_cast in_interval (r := r) (x a - y a) ha

lemma isolated_if_bad {S : Occupation d s} (hs : (emptySites S).card = j)
    (hb : ¬Clustered d s (2 * (r : ℝ)) (emptySites S)) :
    isolatedHoleCount r j S = j := by
  unfold isolatedHoleCount
  rw [Finset.filter_eq_self.mpr, hs]
  intro x _
  have hn := lt_of_not_ge (fun h => hb (cube_of_nearby x hs h))
  exact_mod_cast hn

/-- Missing the cluster event costs j isolated holes, since otherwise a
single hole sees the entire configuration within the prescribed radius. -/
theorem cluster_probability_bound {ρ : Operators d s} (h : Projected d j s ρ)
    (r : ℕ) :
    j * (1 - clusterProbability d s (2 * (r : ℝ)) ρ) ≤
      expectedIsolatedHoles r j ρ := by
  classical
  obtain ⟨hn, hp, htr, hsub⟩ := h
  have hcard : Fintype.card (Sites d s) = torusSites d s.L := by
    simp [Sites, Site, torusSites]
  have hs : LinearMap.range ρ ≤ projectedSpace (Sites d s) ⊓
      electronSector (Sites d s × Fin 2) (Fintype.card (Sites d s) - j) := by rwa [hcard]
  unfold clusterProbability expectedIsolatedHoles
  rw [← sum_basisProb_eq_one htr, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hz : basisProb ρ S = 0
  · simp [hz]
  have hv : NoDouble S ∧ S.card = Fintype.card (Sites d s) - j := by
    by_contra! hbad
    exact hz (basisProb_eq_zero_of_not_mem_range hs
      (by by_cases hnd : NoDouble S
          · exact Or.inr (hbad hnd)
          · exact Or.inl hnd))
  have he : (emptySites S).card = j := by
    have hc := card_emptySites_of_noDouble hv.1
    have := hv.2
    omega
  split
  · rw [sub_self, mul_zero]
    exact mul_nonneg (basisProb_nonneg hp _) (Nat.cast_nonneg _)
  · rename_i hbad
    have hbad' := fun hgood => hbad ⟨hv.1, hgood⟩
    rw [isolated_if_bad he hbad', sub_zero, mul_comm]

end HubbardRegion
