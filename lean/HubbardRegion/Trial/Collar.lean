-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Exterior

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Resistor Discrete
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder
variable {d : Dim} {s : Sample} {j : ℕ} {t : ℕ → Sample} {k : ℕ → ℝ}

variable {X : Type} [MeasurableSpace X] {D : Geometry d X} {O K : Set X}

namespace Grid
open Classical

variable (g : Grid D O K t k)

def region (m : ℕ) : Finset (Sites d (t m)) :=
  Finset.univ.filter fun z => g.point m z ∈ K

def full (m : ℕ) : Finset (Sites d (t m)) :=
  Finset.univ.filter fun z => (D.vol.restrict O) {x | g.loc m x = z} =
    ENNReal.ofReal (((k m)^d.toNat)⁻¹)

lemma full_card (hV : D.vol O ≠ ⊤) (m : ℕ) :
    (g.full m).card / (k m)^d.toNat ≤ (D.vol O).toReal := by
  have hd : Set.PairwiseDisjoint (↑(g.full m) : Set (Sites d (t m)))
      (fun z => {x | g.loc m x = z}) :=
    fun _ _ _ _ h => Set.disjoint_left.mpr fun _ ha hb => h (Eq.trans (Eq.symm ha) hb)
  have h := measure_mono (μ := D.vol.restrict O)
    (Set.subset_univ (⋃ z ∈ g.full m, {x | g.loc m x = z}))
  have he (z) (hz : z ∈ g.full m) : (D.vol.restrict O) {x | g.loc m x = z} =
      ENNReal.ofReal (((k m)^d.toNat)⁻¹) := (Finset.mem_filter.mp hz).2
  rw [measure_biUnion_finset hd (fun z _ => g.meas m z),Measure.restrict_apply_univ,
    Finset.sum_congr rfl he,Finset.sum_const,
    nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)] at h
  have hp := g.pos m
  simpa only [div_eq_mul_inv,ENNReal.toReal_ofReal (by positivity :
    0 ≤ ((g.full m).card:ℝ) * ((k m)^d.toNat)⁻¹)] using ENNReal.toReal_mono hV h

lemma neighbors : ∀ᶠ m in atTop, g.region m ⊆ g.full m ∧
    ∀ x y, (torusGraph d.toNat (t m).L).Adj x y → y ∈ g.region m → x ∈ g.full m := by
  filter_upwards [g.inside,eventually_all.mpr (fun a => g.cell (ez a)),
    eventually_all.mpr (fun a => g.cell (-ez a))] with m h0 h1 h2
  constructor
  · exact fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h0 z (Finset.mem_filter.mp hz).2⟩
  rintro x y ⟨_,a,h|h⟩ hy
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1 a x ?_⟩
    simpa only [step,wrap_step,← h] using (Finset.mem_filter.mp hy).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,h2 a x ?_⟩
  simpa only [step,map_neg,wrap_step,h,add_neg_cancel_right] using (Finset.mem_filter.mp hy).2

lemma exterior_limit (hV : D.vol O ≠ ⊤) :
    ∀ c > exchangeDensity d.toNat * (D.vol O).toReal,
      ∀ᶠ m in atTop, exterior d (t m) (g.region m) < c := by
  intro c hc
  have hr : Tendsto (fun m => k m / (t m).R d) atTop (𝓝 1) := by
    simpa [inv_div] using g.ratio.inv₀ one_ne_zero
  have ht := (density_limit d g.side).mul ((hr.pow d.toNat).mul_const (D.vol O).toReal)
  rw [one_pow,one_mul] at ht
  filter_upwards [ht.eventually_lt_const hc,g.neighbors] with m hm hn
  refine lt_of_le_of_lt ((exterior_le _ _ hn.1 hn.2).trans ?_) hm
  have hpos : 0 ≤ densityFinite d (t m) :=
    div_nonneg (HubbardCoexistence.Phys.ExDensity.exMax_nonneg _) (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ hpos
  have hk := g.pos m
  have hr' := (t m).R_pos d
  have he := mul_le_mul_of_nonneg_left (g.full_card hV m)
    (by positivity : 0 ≤ (k m / (t m).R d)^d.toNat)
  refine le_trans (le_of_eq ?_) he
  rw [div_pow]
  field_simp

end Grid

end Trial

end HubbardRegion
