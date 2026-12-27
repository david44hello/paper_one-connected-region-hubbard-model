-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Size.Partition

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

structure Bundle (D : Geometry d X) (y : Fin N → Space d) (t₀ : Fin N → ℝ) (K : ℝ) where
  inner : Fin N → X → ℝ
  di : Fin N → Fin d.toNat → X → ℝ
  outer : Fin N → X → ℝ
  dout : Fin N → Fin d.toNat → X → ℝ
  pair : ∀ i, PairCut D (y i) (t₀ i+1) (t₀ i) K (inner i) (di i) (outer i) (dout i)
  separate : Pairwise (fun i k => Disjoint (localBall D (y i) (t₀ i+1))
    (localBall D (y k) (t₀ k+1)))

namespace Bundle
variable (B : Bundle D y t₀ K)

def weight (x : X) := 1 - ∑ i, B.outer i x
def diff (k : Fin d.toNat) (x : X) := -(∑ i, B.dout i k x)
def rest (G : Field d X j) := weighted G B.weight B.diff
def piece (G : Field d X j) (i : Fin N) := weighted G (B.inner i) (B.di i)

lemma at_piece {i : Fin N} {x : X} (hx : x ∈ localBall D (y i) (t₀ i+1)) :
    B.weight x = 1 - B.outer i x ∧ ∀ a, B.diff a x = -B.dout i a x := by
  have hf (k) (hk : k ≠ i) := (B.pair k).right.outer x
    (Set.disjoint_left.mp (B.separate (Ne.symm hk)) hx)
  constructor
  · unfold weight
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ hk => (hf k hk).1)]
  intro a
  unfold diff
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun k _ hk => (hf k hk).2 a)]

lemma outside {x : X} (hx : ∀ i, x ∉ localBall D (y i) (t₀ i+1)) :
    B.weight x = 1 ∧ ∀ a, B.diff a x = 0 := by
  simp [weight,diff,fun i => ((B.pair i).right.outer x (hx i)).1,
    fun i => ((B.pair i).right.outer x (hx i)).2]

lemma range (x : X) : B.weight x ∈ Set.Icc (0:ℝ) 1 := by
  by_cases h : ∃ i, x ∈ localBall D (y i) (t₀ i+1)
  · obtain ⟨i,hi⟩ := h
    rw [(B.at_piece hi).1]
    exact ⟨sub_nonneg.mpr ((B.pair i).right.range _).2,
      sub_le_self _ ((B.pair i).right.range _).1⟩
  rw [(B.outside (not_exists.mp h)).1]
  exact ⟨zero_le_one,le_rfl⟩

lemma smooth : ContDiff ℝ ∞ (B.weight ∘ D.cover) :=
  contDiff_const.sub (ContDiff.sum fun i _ => (B.pair i).right.smooth.smooth)

lemma derivative (a : Fin d.toNat) (x : Space d) :
    B.diff a (D.cover x) = fderiv ℝ (B.weight ∘ D.cover) x (axis (d := d) a) := by
  let f := fun i => B.outer i ∘ D.cover
  have hf (i) : DifferentiableAt ℝ (f i) x := (B.pair i).right.smooth.smooth.differentiable (by simp) x
  change -(∑ i, B.dout i a (D.cover x)) =
    fderiv ℝ (fun z => 1 - ∑ i, f i z) x (axis (d := d) a)
  rw [fderiv_const_sub,fderiv_fun_sum (fun i _ => hf i),neg_apply,ContinuousLinearMap.sum_apply]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => (B.pair i).right.smooth.derivative _ _)

lemma shrinks (ha : Atlas D R) (G : Field d X j) : Shrinks D G (B.rest G) :=
  ⟨B.weight,(ha.down_cont B.smooth.continuous).aemeasurable,
    Eventually.of_forall fun x => ⟨B.range x,fun _ => rfl⟩⟩

lemma rest_h1 (ha : Atlas D R) (hg : SobolevTuple D G) : SobolevTuple D (B.rest G) := by
  refine smooth_weight hg ?_ ?_ B.smooth B.derivative
  · refine memLp_top_of_bound (ha.down_cont B.smooth.continuous).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (B.range x).1]
      exact (B.range x).2
  intro k
  have hd (i) : MemLp (B.dout i k) ∞ D.vol :=
    ((B.pair i).right.smooth.grad_cont ha k).memLp_top_of_hasCompactSupport
      ((B.pair i).right.smooth.grad_compact ha k) _
  exact (memLp_finsetSum _ (fun i _ => hd i)).neg

lemma piece_h1 (ha : Atlas D R) (hg : SobolevTuple D G) (i : Fin N) :
    SobolevTuple D (B.piece G i) := (B.pair i).left.smooth.mul ha hg

end Bundle

end Size

end HubbardRegion
