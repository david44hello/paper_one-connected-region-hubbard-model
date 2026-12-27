-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Existence.Approximation
public import HubbardRegion.Existence.Place

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Cutoff
open scoped Matrix.Norms.L2Operator
variable {d : Dim} {j : ℕ} {F : Field d (Space d) j}

theorem approximate_by_box [NeZero j] (hf : Competitor (whole d) F) {c : ℝ}
    (hc : energy (whole d) F < c) :
    ∃ (M : ℝ) (H : Field d (Space d) j), 1 ≤ M ∧ boxClass d j M H ∧ energy (whole d) H < c := by
  have hg := gram_tendsto hf.1.1
  rw [hf.1.2.1] at hg
  have he := (hg.sub_const 1).norm
  rw [sub_self,norm_zero] at he
  have hk := ((tendsto_const_nhds (x := (1:ℝ))).add (he.const_mul 2)).mul
    (kinetic_tendsto hf.1.1)
  have ht := hk.add_const (exchangeDensity d.toNat * (volume (phase F)).toReal)
  rw [mul_zero, add_zero, one_mul] at ht
  obtain ⟨n, hn, hn'⟩ := ((he.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2)).and
    (ht.eventually_lt_const hc)).exists
  have hs : phase (approx F n) ⊆ phase F := (trim_phase _).trans Set.inter_subset_left
  have hb : Bornology.IsBounded (phase (approx F n)) :=
    (cutoff_compact d n).isCompact.isBounded.subset
      ((trim_phase _).trans (Set.inter_subset_right.trans (subset_tsupport _)))
  have hv := measure_mono (μ := volume) hs
  obtain ⟨M,H,hm,hh,hE⟩ := correct_bounded (approx_h1 hf.1.1 n) (trim_rank _ hf.1.2.2)
    hb (ne_top_of_le_ne_top hf.2.1 hv) hn.le
  have ha := (HubbardCoexistence.Phys.exchange_density_tendsto d.toNat (by cases d <;> decide)).2
  refine ⟨M,H,hm,hh,hE.trans_lt (lt_of_le_of_lt ?_ hn')⟩
  exact add_le_add_right (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hf.2.1 hv) ha.le) _

end Cutoff

namespace Direct
open Slab

variable {d : Dim} {j : ℕ}

def CubeRellich (d : Dim) : Prop := ∀ M : ℝ, 1 ≤ M → RellichOn (whole d) (euclidCube d M)

lemma stable (hr : CubeRellich d) {L : ℝ} (hL : 2 ≤ L) (hs : GapSupply d j L)
    (n : ℕ) : boxCost d j L ≤ boxCost d j (L+n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : L ≤ L + (↑(n+1 : ℕ) : ℝ) := le_add_of_nonneg_right (by positivity)
    obtain ⟨F,hf,he⟩ := box_minimizer d j _ (by linarith : (1:ℝ) ≤ L + ↑(n+1 : ℕ))
      (hr _ (by linarith))
    obtain ⟨G,hg,hg'⟩ := reduce_box hs hm hf he
    rw [Nat.cast_succ,show L + ((n:ℝ) + 1) - 1 = L + n by ring] at hg
    exact ih.trans ((box_cost_le hg).trans_eq hg')

theorem whole_minimizer (hj : 1 ≤ j) (hr : CubeRellich d)
    (hm : SubharmonicEstimate (whole d) j (wholeOrBox d j) (boxCost d j 1) 1)
    (hg : LinearGrowth (whole d) j (wholeOrBox d j)) :
    Attained (whole d) j := by
  have : NeZero j := ⟨by omega⟩
  obtain ⟨L,hL,hs⟩ := gaps d j hm hg
  obtain ⟨F,hf,he⟩ := box_minimizer d j L (by linarith) (hr _ (by linarith))
  refine ⟨F,minimizes_iff.mpr ⟨hf.1, fun G hG => ?_⟩⟩
  by_contra! h
  obtain ⟨M,H,_,hh,hh'⟩ := Cutoff.approximate_by_box hG h
  obtain ⟨n,hn⟩ := exists_nat_gt M
  have hle : M ≤ L + n := by linarith
  exact hh'.not_ge (he.trans_le ((stable hr hL hs n).trans (box_cost_le (box_mono hle hh))))

end Direct

end HubbardRegion
