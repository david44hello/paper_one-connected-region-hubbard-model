-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Density

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Slab

variable {d : Dim} {j : ℕ} {i : Fin d.toNat} {b : ℝ}
variable {F : Field d (Space d) j}


lemma box_cost_le {M : ℝ} (hf : boxClass d j M F) :
    boxCost d j M ≤ energy (whole d) F := by
  refine csInf_le ⟨0, ?_⟩ ⟨F,hf,rfl⟩
  rintro _ ⟨G,_,rfl⟩
  exact energy_nonneg _ _

lemma box_mono {M N : ℝ} (h : M ≤ N) (hf : boxClass d j M F) : boxClass d j N F := by
  refine ⟨hf.1, ?_⟩
  filter_upwards [hf.2] with x hx hp a
  exact ⟨(hx hp a).1,(hx hp a).2.trans h⟩

def strip (i : Fin d.toNat) (k : ℕ) : Set (Space d) :=
  {x | x i ∈ Set.Ioo (6 * (k : ℝ)) (6 * k + 5)}

lemma strip_disjoint (i : Fin d.toNat) :
    Pairwise (fun k m => Disjoint (strip i k) (strip i m)) := by
  intro k m hkm
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  obtain ⟨hk,hk'⟩ := hx
  obtain ⟨hm,hm'⟩ := hy
  rcases lt_or_gt_of_ne hkm with h|h
  · have : (k : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith
  · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith

lemma strip_cost {δ : ℝ} (hf : Competitor (whole d) F) (ht : Thick F δ)
    (i : Fin d.toNat) (k : ℕ) (hn : ¬Gap F i (6*k + 2)) :
    δ ≤ ((volume.restrict (phase F)) (strip i k)).toReal := by
  unfold Gap at hn
  have hx := ((not_eventually.mp hn).and_eventually (supported_phase F)).exists
  obtain ⟨x,hx,hx'⟩ := hx
  push Not at hx
  have hp : x ∈ support (whole d) F := hx' hx.2
  refine (ht x hp).trans (ENNReal.toReal_mono ?_ (measure_mono ?_))
  · exact ne_top_of_le_ne_top (show (volume.restrict (phase F)) Set.univ ≠ ⊤ from
      by rw [Measure.restrict_apply_univ]; exact hf.2.1) (measure_mono (Set.subset_univ _))
  intro y hy
  have he := (PiLp.norm_apply_le (y-x) i).trans_lt (show ‖y-x‖ < 2 by
    rwa [← dist_eq_norm])
  rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at he
  have h := hx.1
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem gaps (d : Dim) (j : ℕ)
    (hr : SubharmonicEstimate (whole d) j (wholeOrBox d j) (boxCost d j 1) 1)
    (hg : LinearGrowth (whole d) j (wholeOrBox d j)) :
    ∃ L : ℝ, 2 ≤ L ∧ GapSupply d j L := by
  obtain ⟨δ,hδ,hthick⟩ := thick_of_regularity hr hg
  obtain ⟨W,hW⟩ := Direct.box_nonempty d j 1 le_rfl
  have ha := (HubbardCoexistence.Phys.exchange_density_tendsto d.toNat (by cases d <;> decide)).2
  obtain ⟨N,hN⟩ := exists_nat_gt (energy (whole d) W / (exchangeDensity d.toNat * δ))
  refine ⟨6 * N + 4, by linarith [Nat.cast_nonneg (α := ℝ) N], ?_⟩
  intro M hM G hf he i
  have hm : 1 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have ht := hthick G (Or.inr ⟨M,hm,hf,he⟩)
  by_contra! hn
  let μ := (volume : Measure (Space d)).restrict (phase G)
  have hfin : μ Set.univ ≠ ⊤ := by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact hf.1.2.1
  have hb : (N : ℝ) * δ ≤ (μ Set.univ).toReal := by
    have hd : Set.PairwiseDisjoint (↑(Finset.range N)) (strip i) :=
      fun _ _ _ _ h => strip_disjoint i h
    have hmeas (k : ℕ) : MeasurableSet (strip i k) :=
      (PiLp.continuous_apply 2 _ i).measurable measurableSet_Ioo
    calc
      _ = ∑ _k ∈ Finset.range N, δ := by simp
      _ ≤ ∑ k ∈ Finset.range N, (μ (strip i k)).toReal := by
        refine Finset.sum_le_sum fun k hk => strip_cost hf.1 ht i k (hn _ (by positivity) ?_)
        have h : (k : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hk
        linarith
      _ ≤ (μ Set.univ).toReal := by
        rw [← ENNReal.toReal_sum (fun k _ => ne_top_of_le_ne_top hfin
          (measure_mono (Set.subset_univ (strip i k))))]
        rw [← measure_biUnion_finset hd (fun k _ => hmeas k)]
        exact ENNReal.toReal_mono hfin (measure_mono (Set.subset_univ _))
  have hcost := he.trans_le (box_cost_le (box_mono hm hW))
  have hk : 0 ≤ kinetic (whole d) G := integral_nonneg (kineticDensity_nonneg G)
  have hupper : energy (whole d) W < (N : ℝ) * (exchangeDensity d.toNat * δ) :=
    (div_lt_iff₀ (by positivity)).mp hN
  unfold μ at hb
  rw [Measure.restrict_apply_univ] at hb
  change kinetic (whole d) G + exchangeDensity d.toNat * (volume (phase G)).toReal ≤
    energy (whole d) W at hcost
  linarith only [mul_le_mul_of_nonneg_left hb ha.le, hk, hcost, hupper]

end Slab

end HubbardRegion
