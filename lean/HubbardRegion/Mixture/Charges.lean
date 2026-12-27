-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Mixture.Concentration

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Mixture
variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {p E y : ∀ n, ι n → ℝ} {b c : ℝ}

variable {Q m L : ∀ n, ι n → ℝ}

/-- The two averaged estimates pair a nonnegative kinetic and volume cost
with the unused exchange energy and the omitted particle count. -/
structure Brackets (p Q m L : ∀ n, ι n → ℝ) (b : ℝ) : Prop where
  weights : ∀ n, Weights (p n)
  cost : ∀ n i, 0 ≤ Q n i
  miss : ∀ n i, 0 ≤ m n i
  loss : ∀ n i, 0 ≤ L n i
  upper : ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 b) ∧
    ∀ n, mean (p n) (Q n) + mean (p n) (L n) ≤ u n
  small : Tendsto (fun n => mean (p n) (m n)) atTop (𝓝 0)

structure Charge (E Q m L : ∀ n, ι n → ℝ) : Prop where
  cost : ∀ n i, Q n i ≤ E n i
  loss : ∀ n i, L n i ≤ E n i - Q n i
  trace : ∀ (k : ℕ → ℕ) (i : ∀ n, ι (k n)) (c : ℝ), StrictMono k →
    Tendsto (fun n => E (k n) (i n)) atTop (𝓝 c) →
    Tendsto (fun n => m (k n) (i n)) atTop (𝓝 0)

theorem charge (h : Brackets p Q m L b) :
    ∃ E : ∀ n, ι n → ℝ, Budget p E b ∧ Charge E Q m L := by
  have hn (n) : 0 ≤ mean (p n) (m n) := (h.weights n).le_mean (h.miss n)
  obtain ⟨T,hT,ht,hsmall⟩ := Discrete.gentle_rate hn h.small
  let E := fun n i => Q n i + L n i + T n * m n i
  have hp (n i) := mul_nonneg (hT n).le (h.miss n i)
  have hq (n i) : Q n i + L n i ≤ E n i := le_add_of_nonneg_right (hp n i)
  have he (n i) : Q n i ≤ E n i := (le_add_of_nonneg_right (h.loss n i)).trans (hq n i)
  obtain ⟨u,hu,hb⟩ := h.upper
  refine ⟨E,⟨h.weights,fun n i => (h.cost n i).trans (he n i),?_
    ⟩,⟨he,fun n i => le_sub_iff_add_le'.mpr (hq n i),?_⟩⟩
  · have hh := hu.add hsmall
    rw [add_zero] at hh
    refine ⟨_,hh,fun n => ?_⟩
    simp only [E,mean_add,mean_scale]
    exact add_le_add_left (hb _) _
  intro k i c hk hc
  have hh := (ht.comp hk.tendsto_atTop).mul hc
  rw [zero_mul] at hh
  refine squeeze_zero (fun n => h.miss _ _) (fun n => ?_) hh
  exact (le_inv_mul_iff₀ (hT _)).mpr (le_add_of_nonneg_left (add_nonneg (h.cost _ _) (h.loss _ _)))

def CostFloor {ι : ℕ → Type} (Q m : ∀ n, ι n → ℝ) (b : ℝ) :=
  ∀ (k : ℕ → ℕ) (i : ∀ n, ι (k n)) (c : ℝ), StrictMono k →
    Tendsto (fun n => m (k n) (i n)) atTop (𝓝 0) →
    Tendsto (fun n => Q (k n) (i n)) atTop (𝓝 c) → b ≤ c

omit [∀ n, Fintype (ι n)] in
lemma Charge.lower (h : Charge E Q m L) (hq : ∀ n i, 0 ≤ Q n i)
    (hf : CostFloor Q m c) : Lower E c := by
  intro k i a hk ha
  obtain ⟨M,hM⟩ := ha.bddAbove_range
  have ht := h.trace k i a hk ha
  obtain ⟨r,_,l,hl,hr⟩ := isCompact_Icc.tendsto_subseq (x := fun n => Q (k n) (i n))
    (fun n => ⟨hq _ _,(h.cost _ _).trans (hM ⟨n,rfl⟩)⟩)
  exact (hf _ (fun n => i (l n)) r (hk.comp hl) (ht.comp hl.tendsto_atTop) hr).trans
    (le_of_tendsto_of_tendsto hr (ha.comp hl.tendsto_atTop)
      (Eventually.of_forall fun n => h.cost _ _))

theorem Brackets.lower (h : Brackets p Q m L b) (hf : CostFloor Q m c) : c ≤ b := by
  obtain ⟨_,hb,hc⟩ := charge h
  exact hb.lower (hc.lower h.cost hf)


omit [∀ n, Fintype (ι n)] in
lemma Charge.equal (h : Charge E Q m L) (hq : ∀ n i, 0 ≤ Q n i)
    (hl : ∀ n i, 0 ≤ L n i) (hf : CostFloor Q m c)
    {k : ℕ → ℕ} (i : ∀ n, ι (k n)) (hk : StrictMono k)
    (hc : Tendsto (fun n => E (k n) (i n)) atTop (𝓝 c)) :
    Tendsto (fun n => Q (k n) (i n)) atTop (𝓝 c) ∧
    Tendsto (fun n => L (k n) (i n)) atTop (𝓝 0) := by
  have ht := h.trace k i c hk hc
  obtain ⟨M,hM⟩ := hc.bddAbove_range
  have hu : Tendsto (fun n => Q (k n) (i n)) atTop (𝓝 c) := by
    apply tendsto_of_subseq_tendsto
    intro f hsub
    obtain ⟨r,_,hr⟩ := strictMono_subseq_of_tendsto_atTop hsub
    obtain ⟨a,_,l,hl',ha⟩ := isCompact_Icc.tendsto_subseq
      (x := fun n => Q (k (f (r n))) (i (f (r n))))
      (fun n => ⟨hq _ _,(h.cost _ _).trans (hM ⟨_,rfl⟩)⟩)
    have hx := (hr.comp hl').tendsto_atTop
    have he := hf _ (fun n => i (f (r (l n)))) a (hk.comp (hr.comp hl')) (ht.comp hx) ha
    have hy := le_of_tendsto_of_tendsto ha (hc.comp hx) (Eventually.of_forall fun n => h.cost _ _)
    exact ⟨r ∘ l,(le_antisymm hy he) ▸ ha⟩
  have hd := hc.sub hu
  rw [sub_self] at hd
  exact ⟨hu,squeeze_zero (fun _ => hl _ _) (fun _ => h.loss _ _) hd⟩

end Mixture

end HubbardRegion
