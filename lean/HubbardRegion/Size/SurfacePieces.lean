-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.ShellCost
public import HubbardRegion.Size.Replace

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

def gain (d : Dim) (c v : ℝ) := surfaceFactor d c * min 1 (v^(1/d.toReal))

lemma gain_pos (d : Dim) (hc : 0 < c) (hv : 0 < V) : 0 < gain d c V :=
  mul_pos (surfaceFactor_pos d hc) (lt_min one_pos (Real.rpow_pos_of_pos hv _))

lemma gain_le (hc : 0 < c) {v m : ℝ} (hv : 0 < v) (hm : v ≤ m) (h : m ≤ V) :
    gain d c v * m ^ exponent d ≤ surfaceFactor d c * min V (V ^ exponent d) := by
  have hn := hv.trans_le hm
  have hd := dim_toReal_pos d
  rw [gain,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (surfaceFactor_pos d hc).le
  refine le_min ?_ ?_
  · have hu := Real.rpow_le_rpow hv.le hm (by positivity : 0 ≤ 1/d.toReal)
    refine (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans hu) (Real.rpow_nonneg hn.le _)).trans ?_
    rwa [← Real.rpow_add hn,show 1/d.toReal + exponent d = 1 by unfold exponent; ring,Real.rpow_one]
  exact (mul_le_of_le_one_left (Real.rpow_nonneg hn.le _) (min_le_left _ _)).trans
    (Real.rpow_le_rpow hn.le h (exponent_pos d).le)

namespace Bundle
variable (B : Bundle D y t₀ K)

lemma piece_surface [NeZero j] (hb : Bounds d c C) (ha : Atlas D R)
    (hg : Competitor D G) (i : Fin N) (hc : 0 < c')
    (hi : c' ≤ phaseVolume D G (y i) (t₀ i)) :
    kappaConst d * (∫ x, density (B.piece G i) x ∂D.vol) +
      gain d c c' * phaseVolume D G (y i) (t₀ i)^exponent d ≤
      kinetic D (B.piece G i) + exchangeDensity d.toNat * phaseVolume D G (y i) (t₀ i+1) := by
  have h := (B.pair i).left
  obtain ⟨H,hs,hr,hg',hk,hv⟩ := h.copy G hg.1
  have h₁ := B.piece_h1 ha hg.1.1 i
  have ht := gram_difference hg.1.1 h₁ (h.shrinks ha G)
  change gram (whole d) H = gram D (B.piece G i) at hg'
  change volume (phase H) = D.vol (phase (B.piece G i)) at hv
  rw [hg.1.2.1,← hg'] at ht
  have hf := measure_ne_top_of_subset (weighted_subset G (B.inner i) (B.di i)) hg.2.1
  have he := localized_surface hb hs hr (hv.trans_ne hf) ht
  dsimp only [energy] at he
  rw [hg',trace_gram h₁,hk] at he
  dsimp only [whole] at he
  rw [hv] at he
  obtain ⟨hl,hu⟩ := B.piece_volume ha hg i
  exact (add_le_add le_rfl (gain_le hb.pos hc hi hl)).trans (he.trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (exchangeDensity_pos d).le)))

lemma removed_mass (ha : Atlas D R) (hg : Admissible D G) :
    (∫ x, density G x - density (B.rest G) x ∂D.vol) =
      ∑ i, ∫ x, density (B.piece G i) x ∂D.vol := by
  simp_rw [B.split_density]
  rw [integral_finsetSum _ (fun i _ => density_integrable (B.piece_h1 ha hg.1 i))]

lemma sum_surface [NeZero j] (hb : Bounds d c C) (ha : Atlas D R)
    (hg : Competitor D G) (hc : 0 < c') (hi : ∀ i, c' ≤ phaseVolume D G (y i) (t₀ i)) :
    kappaConst d * (∫ x, density G x - density (B.rest G) x ∂D.vol) +
      gain d c c' * (∑ i, phaseVolume D G (y i) (t₀ i)^exponent d) ≤
      (∑ i, kinetic D (B.piece G i)) +
      exchangeDensity d.toNat * ∑ i, phaseVolume D G (y i) (t₀ i+1) := by
  rw [B.removed_mass ha hg.1,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => B.piece_surface hb ha hg i hc (hi i)

lemma refill_cost [NeZero j] (hb : Bounds d c C) (ha : Atlas D R)
    (hi : Refill D j) (hg : Minimizes D G) (hv : ∀ᵐ x ∂D.vol, magnitude G x ≤ V) :
    energy D G ≤ energy D (B.rest G) +
      kappaConst d * (∫ x, density G x - density (B.rest G) x ∂D.vol) +
      C*(1+V^2)*(1+∑ i, phaseVolume D G (y i) (t₀ i+1))^exponent d := by
  have hn : 0 ≤ ∑ i, phaseVolume D G (y i) (t₀ i+1) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine replace_energy hb hi hg (B.rest_h1 ha hg.1.1.1) (B.shrinks ha _) (by positivity) ?_
  rw [B.removed_mass ha hg.1.1,mul_add,Finset.mul_sum]
  exact (Finset.sum_le_sum fun i _ => B.piece_mass ha hg.1 hv i).trans
    (le_add_of_nonneg_left (by positivity))

end Bundle

end Size

end HubbardRegion
