-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Discrete.Finish

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Readout
variable {d : Dim} {t R C A E ε : ℝ} {L j : ℕ}

def readingError (d : Dim) (j : ℕ) (A E C t : ℝ) :=
  (2 * Real.sqrt E * t + t^2) +
    (t + C * (t^2 + t^2))*A^d.toNat + 2*C*t*(E+j)

lemma small_parameter (d : Dim) (j : ℕ) (A E C : ℝ) {a : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < exchangeDensity d.toNat ∧ 100*t ≤ a ∧ readingError d j A E C t ≤ ε := by
  have hc : Continuous (readingError d j A E C) := by unfold readingError; fun_prop
  have h0 : readingError d j A E C 0 = 0 := by simp [readingError]
  have h := hc.continuousAt (x := 0) |>.tendsto
  rw [h0] at h
  have he := (h.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _)).eventually_lt_const hε
  have hu := eventually_lt_nhds (Discrete.exchange_pos d)
  have ha' := eventually_lt_nhds (show (0:ℝ) < a/100 by positivity)
  obtain ⟨t,ht,he',hu',ha''⟩ := ((eventually_mem_nhdsWithin).and
    (he.and ((hu.and ha').filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨t,ht,hu',by linarith,he'.le⟩

structure Parameters (d : Dim) (L j : ℕ) (R C t : ℝ) where
  l : ℕ
  q : ℕ
  positive : 1 ≤ l
  fit : 100*l ≤ L
  read : 1 ≤ q
  fraction : (l:ℝ) ≤ t*R
  cell : 1 / (l:ℝ) ≤ t^2
  precision : 1 / (q:ℝ) ≤ t^2
  kinetic : R * (C * q / (l:ℝ)^d.toNat * Real.sqrt j) ≤ t

lemma choose_params (d : Dim) (j : ℕ) (ht : 0 < t) (hc : 0 < C) :
    ∃ R₀ : ℝ, ∀ (R : ℝ) (L : ℕ), R₀ ≤ R → 100*t*R ≤ L →
      Nonempty (Parameters d L j R C t) := by
  obtain ⟨q,hq⟩ := exists_nat_gt (1 / t^2)
  have hqp : 0 < (q:ℝ) := lt_trans (by positivity) hq
  have hq1 : 1 ≤ q := Nat.cast_pos.mp hqp
  let B := C * q * Real.sqrt j
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨max (2*q/t) (4*B/t^3),fun R L hr hl => ?_⟩
  obtain ⟨hR,hR'⟩ := max_le_iff.mp hr
  have hpos : 0 < R := lt_of_lt_of_le (by positivity) hR
  rw [div_le_iff₀ ht] at hR
  rw [div_le_iff₀ (by positivity)] at hR'
  let l := ⌈t*R/2⌉₊
  have hf : t*R/2 ≤ (l:ℝ) := Nat.le_ceil _
  have hql : q ≤ l := by exact_mod_cast (show (q:ℝ) ≤ l by linarith)
  have hl1 := hq1.trans hql
  have hl1' : (1:ℝ) ≤ l := by exact_mod_cast hl1
  have hq1' : (1:ℝ) ≤ q := by exact_mod_cast hq1
  have hs : (l:ℝ) ≤ t*R := by
    have hu : (l:ℝ) < t*R/2 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hqt : 1 / (q:ℝ) ≤ t^2 := (div_le_iff₀ hqp).mpr (by
    rw [mul_comm]; exact (div_le_iff₀ (by positivity)).mp hq.le)
  refine ⟨⟨l,q,hl1,?_,hq1,hs,?_,hqt,?_⟩⟩
  · exact_mod_cast (show 100*(l:ℝ) ≤ L by linarith)
  · exact (one_div_le_one_div_of_le hqp (by exact_mod_cast hql)).trans hqt
  have hd : 2 ≤ d.toNat := by cases d <;> decide
  have hsq := (pow_le_pow_left₀ (by positivity) hf 2).trans (pow_le_pow_right₀ hl1' hd)
  rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
  change R * B ≤ _
  linarith only [mul_le_mul_of_nonneg_left hsq ht.le,mul_le_mul_of_nonneg_left hR' hpos.le]

end Readout

end HubbardRegion
