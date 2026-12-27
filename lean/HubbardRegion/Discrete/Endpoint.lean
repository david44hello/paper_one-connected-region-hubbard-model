-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Extract
public import HubbardRegion.Discrete.Budgets
public import HubbardRegion.Contact.Strong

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
open Closure
variable [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant]
  {f : Fin j → V → Spinor}

def array (D : Geometry d X) (R : ℝ) (loc : X → V) (f : Fin j → V → Spinor) (t : ℝ) :=
  stencil D (fun i => scaled d R loc (f i)) t

lemma array_square (h : Mesh D R loc e) (hf : Family K f) (t : ℝ) :
    Square D.vol (array D R loc f t) :=
  ⟨fun i => scaled_mem h (hf.off i),fun i k => delta_mem (scaled_mem h (hf.off i)) t k⟩

omit [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant] [AddCommGroup V] in
lemma array_aligned (hf : Family K f) (x : X) (t : ℝ) (i : Fin j) :
    act (K.P (loc x)) ((array D R loc f t).value i x) = (array D R loc f t).value i x := by
  simp only [array,stencil,scaled,act_smul]
  rw [act,hf.aligned,WithLp.toLp_ofLp]

omit [AddCommGroup V] in
lemma projection_trace (hk : AdmissibleKernel K) (z : V) :
    (K.P z).trace = 1 ∨ K.P z = 0 := by
  by_cases hz : z ∈ K.sites
  · exact Or.inl (hk.1 z hz).2.2
  exact Or.inr (hk.2.1 z hz).1

omit [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant] [AddCommGroup V] in
lemma array_lines (hk : AdmissibleKernel K) (hf : Family K f) (t : ℝ) :
    RankOne D (array D R loc f t) :=
  Eventually.of_forall fun x => (aligned_lines (projection_at hk _) (projection_trace hk _)
    (array_aligned (D := D) (R := R) (loc := loc) hf x t)).1

omit [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant] in
lemma delta_reverse (h : Touch.Additive D) (u : X → Spinor)
    (t : ℝ) (k : Fin d.toNat) (x : X) :
    delta D u (-t) k (x + D.cover (t • axis k)) = delta D u t k x := by
  have he : D.cover (-t • axis k) = -D.cover (t • axis k) := by
    rw [neg_smul,← zero_sub,h.sub,h.zero,zero_sub]
  rw [delta,he,add_neg_cancel_right,inv_neg,neg_smul,← smul_neg,neg_sub,delta]

omit [MeasurableAdd₂ X] [D.vol.IsAddRightInvariant] in
lemma integrable_transport (h : Mesh D R loc e) (hg : Off T g)
    (k : Fin d.toNat) (s : ℕ) {q : V → Spinor → ℝ} (hq : Quadratic q) :
    Integrable (fun x => q (loc x) (delta D (scaled d R loc g) ((s:ℝ)/R) k x)) D.vol := by
  have hf := hq.off hg (s • e k)
  have hh : ∀ x (t : ℝ) v, q x (t • v) = t^2 * q x v := hq
  simp only [delta,scaled,h.step,← smul_sub,hh]
  exact ((memLp_one_iff_integrable.mp (h.mem hf 1)).const_mul _).const_mul _

def term (D : Geometry d X) (F : Field d X j) (i : Fin j) (k : Fin d.toNat) :=
  ∫ x, Q F x (F.grad i k x) ∂D.vol

theorem pair_cost (h : Mesh D R loc e) (hk : AdmissibleKernel K) (hf : Family K f)
    (ha : a ≤ alpha d) (s : ℕ) (i : Fin j) (k : Fin d.toNat) :
    let t := (s:ℝ) / R
    a / alpha d * (term D (array D R loc f t) i k + term D (array D R loc f (-t)) i k) ≤
      2 * (R^2 * (costStep K a (f i) (s • e k) / (s:ℝ)^2)) := by
  intro t
  let z := D.cover (t • axis k)
  let H := fun r => array D R loc f r
  let J := fun r x => Q (H r) x ((H r).grad i k x)
  have hi (r) : Integrable (J r) D.vol :=
    (array_square h hf r).integrableQ ((array_square h hf r).grad i k)
  have hy : Integrable (fun x => J (-t) (x+z)) D.vol :=
    memLp_one_iff_integrable.mp ((memLp_one_iff_integrable.mpr (hi (-t))).comp_measurePreserving
      (measurePreserving_add_right D.vol z))
  have he := transport h (hf.off i) k s (quad_edge K a (s • e k))
  have hu := integrable_transport h (hf.off i) k s (quad_edge K a (s • e k))
  change a / alpha d * ((∫ x, J t x ∂D.vol) + ∫ x, J (-t) x ∂D.vol) ≤ _
  rw [← integral_add_right_eq_self (J (-t)) z,← integral_add (hi t) hy,← integral_const_mul,
      costStep,← he,← integral_const_mul]
  refine integral_mono (((hi t).add hy).const_mul _) (hu.const_mul _) fun x => ?_
  have hl (r x) : a/alpha d * J r x ≤ endpoint (K.P (loc x)) a ((H r).grad i k x) :=
    endpoint_dom _ (projection_at hk _) (projection_trace hk _) (array_aligned hf x r) ha
  have hr := hl (-t) (x+z)
  have hx : loc (x+z) = loc x + s • e k := h.step k s x
  have hy' : (H (-t)).grad i k (x+z) = (H t).grad i k x := delta_reverse h.add _ _ _ _
  rw [hx,hy'] at hr
  change a/alpha d * (J t x + J (-t) (x+z)) ≤ 2 * edge _ _ a ((H t).grad i k x)
  unfold edge
  linarith only [hl t x,hr]


def total (D : Geometry d X) (F : Field d X j) := ∫ x, kineticDensity F x ∂D.vol

lemma both_cost (h : Mesh D R loc e) (hk : AdmissibleKernel K) (hf : Family K f)
    (ha : a ≤ alpha d) (s : ℕ) :
    let t := (s:ℝ) / R
    a / alpha d * (total D (array D R loc f t) + total D (array D R loc f (-t))) ≤
      2 * (R^2 * stepCost (d := d) K a f e s) := by
  intro t
  rw [total,total,Contact.split_total (array_square h hf t),
      Contact.split_total (array_square h hf (-t)),stepCost,← Finset.sum_add_distrib]
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => pair_cost h hk hf ha s i k

theorem signed_step (h : Mesh D R loc e) (hk : AdmissibleKernel K) (hf : Family K f)
    (ha : a ≤ alpha d) (hN : 1 ≤ N) (hS : 1 ≤ S) :
    ∃ t : ℝ, t ≠ 0 ∧ |t| ≤ 2^N*S/R ∧
      a / alpha d * total D (array D R loc f t) ≤ orbitSum (d := d) K a f R N S e := by
  obtain ⟨s,hs,hb⟩ := pick_shift (d := d) K R a f e hN hS
  have hp : 0 < (s:ℝ) := Nat.cast_pos.mpr (hS.trans hs.1)
  have ht := div_pos hp h.pos
  have hu := div_le_div_of_nonneg_right
    (show (s:ℝ) ≤ 2^N*S by exact_mod_cast hs.2.le) h.pos.le
  have hh := (both_cost h hk hf ha s).trans (mul_le_mul_of_nonneg_left hb (by norm_num))
  by_cases hn : a / alpha d * total D (array D R loc f ((s:ℝ)/R)) ≤ orbitSum (d := d) K a f R N S e
  · exact ⟨_,ht.ne',by rwa [abs_of_pos ht],hn⟩
  exact ⟨_,(neg_neg_of_pos ht).ne,by rwa [abs_neg,abs_of_pos ht],by linarith only [hh,hn]⟩

end Discrete

end HubbardRegion
