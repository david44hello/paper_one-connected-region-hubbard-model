-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.Result

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Size
open HubbardSurface HubbardSurface.Sec1
variable {d : Dim} {j : ℕ} {O : Set (Space d)} {n : Space d → Direction}
  {F : Field d (Space d) j} {r μ : ℝ}

variable {l : Period} {s : Sample} {ρ : Operators d s} {C W : ℝ}

def spread (W : ℝ) : C(Points d l j,ℝ) where
  toFun x := ∑ i, ∑ k, ∑ a, max (dist (x i a) (x k a) - W/4) 0
  continuous_toFun := by fun_prop

lemma symmetric_spread (W : ℝ) : symmetricTest (spread (d := d) (l := l) (j := j) W) := by
  intro x e
  let f := fun i k => ∑ a, max (dist (x i a) (x k a) - W/4) 0
  change (∑ i, ∑ k, f (e i) (e k)) = ∑ i, ∑ k, f i k
  simp_rw [fun i => Equiv.sum_comp e (f (e i))]
  exact Equiv.sum_comp e (fun i => ∑ k, f i k)

lemma spread_nonneg (W : ℝ) (x : Points d l j) : 0 ≤ spread W x := by
  change 0 ≤ ∑ i, ∑ k, ∑ a, max (dist (x i a) (x k a) - W/4) 0
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => le_max_right _ _

lemma near_spread {x : Points d l j} (h : spread W x < W/4) (i k : Fin j) (a : Fin d.toNat) :
    dist (x i a) (x k a) < W/2 := by
  let f := fun i k a => max (dist (x i a) (x k a) - W/4) 0
  have hp (i k a) : 0 ≤ f i k a := le_max_right _ _
  have ht : f i k a ≤ spread W x :=
    (Finset.single_le_sum (f := f i k) (fun b _ => hp _ _ b) (Finset.mem_univ a)).trans
      ((Finset.single_le_sum (f := fun u => ∑ v, f i u v)
        (fun _ _ => Finset.sum_nonneg fun _ _ => hp _ _ _) (Finset.mem_univ k)).trans
        (Finset.single_le_sum (f := fun u => ∑ v, ∑ b, f u v b)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hp _ _ _)
          (Finset.mem_univ i)))
  have he : dist (x i a) (x k a) - W/4 < W/4 := lt_of_le_of_lt (le_max_left _ 0) (ht.trans_lt h)
  linarith

lemma support_spread {p : Law d l j} (hp : Component p)
    (hc : InCube (d := d) (l := l) (region p) (W/4)) : testMean (spread W) p = 0 := by
  obtain ⟨y,hy⟩ := hc
  have hz : ∀ᵐ x ∂(p : Measure (Points d l j)), spread W x = 0 := by
    filter_upwards [hp.2.2.1] with x hx
    change (∑ i, ∑ k, ∑ a, max (dist (x i a) (x k a) - W/4) 0) = 0
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => ?_
    have h1 := hy _ (hx i) a
    have h2 := hy _ (hx k) a
    exact max_eq_right (by linarith [dist_triangle_right (x i a) (x k a) (y a)])
  exact integral_eq_zero_of_ae hz

lemma span_pos (hc : 0 < C) (hj : 1 ≤ j) : 0 < spanScale d C j := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  unfold spanScale
  positivity

end Size

end HubbardRegion
