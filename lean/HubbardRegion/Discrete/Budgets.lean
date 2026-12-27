-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Transport
public import HubbardRegion.Witness

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Discrete
variable {d : Dim} {j : ℕ} {V X : Type} [AddCommGroup V] [AddCommGroup X]
  [MeasurableSpace X] {D : Geometry d X} {R : ℝ} {loc : X → V}
  {e : Fin d.toNat → V} {K : Kernel V}
variable {T : Finset V} {g : V → Spinor} {a : ℝ} {N S : ℕ}

def rootSpin (K : Kernel V) (z : V) := root K z • spinUp

omit [AddCommGroup V] in
lemma root_off (hk : AdmissibleKernel K) : Off K.sites (rootSpin K) := by
  intro z hz
  simp [rootSpin,root,(hk.2.1 z hz).2 z |>.1]

lemma root_density (h : Mesh D R loc e) (hk : AdmissibleKernel K) (x : X) :
    ‖scaled d R loc (rootSpin K) x‖^2 = dens d K R loc x := by
  obtain ⟨_,_,_,hu⟩ := resolve hk
  rw [scaled_norm h]
  simp [dens,rootSpin,norm_smul,spinUp_norm,sq_abs,hu.root_sq]

lemma root_averaged (h : Mesh D R loc e) (hk : AdmissibleKernel K)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (N S : ℕ) :
    a * averaged D R N S (scaled d R loc (rootSpin K)) ≤ R^2 * differenceForm d K a N S e := by
  obtain ⟨_,_,_,hu⟩ := resolve hk
  refine averaged_le h (root_off hk) (c := bondContribution K a) ?_ ?_ N S
  · intro x y
    simpa [rootSpin,← sub_smul,norm_smul,spinUp_norm,sq_abs] using hu.density_cost hk ha x y
  intro z
  refine summable_of_ne_finset_zero (s := pairSupport K.sites z) ?_
  intro x hx
  rw [hu.bond hk]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨h0,h1⟩ := off_pair (hu.off i) z x hx
  simp [h0,h1,edge,endpoint,act]

lemma quad_edge (K : Kernel V) (a : ℝ) (z : V) :
    Quadratic (fun x => edge (K.P x) (K.P (x+z)) a) := by
  intro x t v
  simp only [edge,endpoint_smul]
  ring

lemma orbital_averaged (h : Mesh D R loc e) (hg : Off K.sites g)
    (ha : a ≤ 1) (N S : ℕ) :
    a * averaged D R N S (scaled d R loc g) ≤ R^2 * costOrbital (d := d) K a g N S e := by
  refine averaged_le h hg (c := fun x y => edge (K.P x) (K.P y) a (g y - g x))
    (fun x y => edge_lb _ _ _ ha) (fun z => ?_) N S
  exact summable_of_ne_finset_zero ((quad_edge K a z).off hg z)

lemma family_averaged (h : Mesh D R loc e) {f : Fin j → V → Spinor} (hf : Family K f)
    (ha : a ∈ Set.Icc (0:ℝ) 1) (N S : ℕ) (i : Fin j) :
    a * averaged D R N S (scaled d R loc (f i)) ≤ orbitSum (d := d) K a f R N S e := by
  refine (orbital_averaged h (hf.off i) ha.2 N S).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  exact Finset.single_le_sum (f := fun k => costOrbital (d := d) K a (f k) N S e)
    (fun _ _ => costOrbital_nonneg K ha _ N S e) (Finset.mem_univ i)

lemma family_unit (h : Mesh D R loc e) {f : Fin j → V → Spinor} (hf : Family K f) (i : Fin j) :
    (∫ x, ‖scaled d R loc (f i) x‖^2 ∂D.vol) = 1 := by
  have he := congrArg Complex.re (scaled_gram h hf i i)
  have hi := scaled_mem h (hf.off i)
  have hr := integral_re (Closure.intInner hi hi)
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow,RCLike.re_to_complex,Complex.ofReal_re] at hr he
  rw [hr,he]
  simp

lemma select_increment (D : Geometry d X) (u : X → Spinor) (R : ℝ)
    (hN : 1 ≤ N) (hS : 1 ≤ S) :
    ∃ s, Valid N S s ∧
    (∑ k, increment D u ((s:ℝ)/R) k) ≤ averaged D R N S u := by
  obtain ⟨s,hs,hh⟩ := choose_step hN hS (fun s => ∑ k, increment D u ((s:ℝ)/R) k)
  rw [block_sums N S (fun k s => increment D u ((s:ℝ)/R) k)] at hh
  exact ⟨s,hs,hh⟩

end Discrete

end HubbardRegion
