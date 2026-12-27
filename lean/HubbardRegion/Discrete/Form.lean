-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Block
public import HubbardRegion.Discrete.Density

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
open scoped Matrix ComplexConjugate ComplexOrder
variable {V : Type} {K : Kernel V} {d : Dim} {m j : ℕ} {p : Fin m → ℝ}
  {u : Fin m → V → Spinor} {a : ℝ}

variable [AddCommGroup V]

def costStep (K : Kernel V) (a : ℝ) (f : V → Spinor) (z : V) :=
  ∑' x, edge (K.P x) (K.P (x+z)) a (f (x+z) - f x)

def costOrbital (K : Kernel V) (a : ℝ) (f : V → Spinor) (N S : ℕ)
    (e : Fin d.toNat → V) :=
  ∑ k, blockAverage N S fun s => costStep K a f (s • e k) / (s:ℝ)^2

lemma Resolution.cost_summable (h : Resolution K p u) (a : ℝ) (z : V) (i : Fin m) :
    Summable (fun x => edge (K.P x) (K.P (x+z)) a (u i (x+z) - u i x)) := by
  classical
  refine summable_of_ne_finset_zero (s := K.sites ∪ K.sites.image (fun y => y-z)) ?_
  intro x hx
  have hh : x ∉ K.sites := fun h => hx (Finset.mem_union_left _ h)
  have h' : x+z ∉ K.sites :=
    fun h => hx (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x+z,h,add_sub_cancel_right _ _⟩))
  simp [h.off i _ hh,h.off i _ h',edge,endpoint,act]

lemma Resolution.hop (h : Resolution K p u) (hk : AdmissibleKernel K) (a : ℝ) (z : V) :
    (∑' x : V, bondContribution K a x (x+z)) = ∑ i, p i * costStep K a (u i) z := by
  simp_rw [h.bond hk]
  rw [Summable.tsum_finsetSum (fun i _ => (h.cost_summable a z i).mul_left (p i))]
  simp only [tsum_mul_left,costStep]

lemma Resolution.form (h : Resolution K p u) (hk : AdmissibleKernel K) (a : ℝ)
    (N S : ℕ) (e : Fin d.toNat → V) :
    differenceForm d K a N S e = ∑ i, p i * costOrbital (d := d) K a (u i) N S e := by
  simp only [differenceForm,h.hop hk,costOrbital,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have he := block_sum N S p (fun i s => costStep K a (u i) (s • e k) / (s:ℝ)^2)
  simpa only [Finset.sum_div,mul_div_assoc] using he

lemma costStep_nonneg (K : Kernel V) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (f : V → Spinor) (z : V) : 0 ≤ costStep K a f z :=
  tsum_nonneg fun _ => (mul_nonneg ha.1 (sq_nonneg _)).trans (edge_lb _ _ _ ha.2)

lemma costOrbital_nonneg (K : Kernel V) (ha : a ∈ Set.Icc (0:ℝ) 1) (f : V → Spinor)
    (N S : ℕ) (e : Fin d.toNat → V) : 0 ≤ costOrbital (d := d) K a f N S e :=
  Finset.sum_nonneg fun _ _ => block_nonneg fun _ _ =>
    div_nonneg (costStep_nonneg K ha f _) (sq_nonneg _)

end Discrete

end HubbardRegion
