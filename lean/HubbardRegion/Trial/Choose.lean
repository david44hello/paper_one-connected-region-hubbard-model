-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Trial.Data

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Resistor Discrete
open scoped Matrix.Norms.L2Operator Matrix ComplexOrder
variable {d : Dim} {s : Sample} {j : ℕ} {t : ℕ → Sample} {k : ℕ → ℝ}

variable {A B : Fin j → ℝ} {V c : ℝ} {b : Data d j t k}

lemma improve {f : ℝ → ℝ} (hf : Continuous f) (hc : f 0 < c) :
    ∃ e > 0, f e < c := by
  exact (eventually_mem_nhdsWithin.and
    (((hf.tendsto 0).mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _)).eventually_lt_const hc)).exists

lemma choose_turn (hB : ∀ i, 0 ≤ B i) (hc : (∑ i, (A i + alpha d*B i)) < c) :
    ∃ (p : Profile d) (δ : ℝ), 0 < δ ∧
      (∑ i, ((1+δ)^2*(A i + (1-p.v)^2*B i) + (1+δ)*(p.S*B i))) < c := by
  obtain ⟨e,he,he'⟩ := improve (f := fun e => ∑ i, (A i + (alpha d+e)*B i))
    (by fun_prop) (by simpa using hc)
  obtain ⟨p,hp⟩ := choose_profile d he
  refine ⟨p,improve (f := fun δ => ∑ i, ((1+δ)^2*(A i + (1-p.v)^2*B i) +
    (1+δ)*(p.S*B i))) (by fun_prop) (lt_of_le_of_lt (Finset.sum_le_sum fun i _ => ?_) he')⟩
  linarith only [mul_le_mul_of_nonneg_right hp (hB i)]

theorem Data.Converges.upper (h : b.Converges A B V) (hj : 1 ≤ j)
    (hc : (∑ i, (A i + alpha d*B i)) + V < c) :
    ∀ᶠ n in atTop, (t n).scaledY d j < c := by
  have hB (i : Fin j) : 0 ≤ B i := ge_of_tendsto (h.perp i)
    (Eventually.of_forall fun n => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)
  obtain ⟨p,δ,hd,hlt⟩ := choose_turn hB (lt_sub_iff_add_lt.mpr hc)
  obtain ⟨r,hr,hr'⟩ := exists_between hlt
  filter_upwards [h.estimate hj p hd,(h.limit p δ).eventually_lt_const hr,
    h.excise (c-r) (by linarith)] with n hn hb he
  exact hn.trans_lt (by linarith only [hb,he])

end Trial

end HubbardRegion
