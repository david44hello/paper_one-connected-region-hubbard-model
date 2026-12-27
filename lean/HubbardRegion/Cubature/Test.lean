-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Cubature.Records
public import HubbardRegion.Cubature.Homogeneous

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Cubature
open Mixture Readout Orbital Discrete HubbardDoping.Body
variable {d : Dim} {s : Sample} {j k : ℕ}
  {sg : Sites d s → Sites d s → ℝ} {f : Finset (Sites d s) → ℂ} {χ : Sites d s → Spinor}

variable {c : Cut d (s.R d) k} {g : Finset (Sites d s) → ℝ} {p v : ℝ}

lemma scale_record (c : Cut d (s.R d) k) (sg : Sites d s → Sites d s → ℝ)
    (u : Data d s) (t : ℝ) :
    record c sg (t • u.1,u.2) = t^2 • record (s := s) c sg u := by
  ext X
  · simp [record,mul_pow,sq_abs]
  exact raw_smul c t sg u.1 u.2

lemma test_raw (hf : ∀ X : Finset (Sites d s), X.card ≠ j → f X = 0)
    (hχ : ∀ x, ‖χ x‖ = 1)
    (h : ∀ z ∈ record (s := s) c sg '' classSet d s j, v ≤ evaluation g p z) :
    v * (∑ X, ‖f X‖^2) ≤ evaluation g p (record (s := s) c sg (f,χ)) := by
  let m := ∑ X, ‖f X‖^2
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hm.eq_or_lt with he|ht
  · have hf0 : f = 0 := by
      funext X
      have hh := (Finset.single_le_sum (f := fun Y => ‖f Y‖^2)
        (fun Y _ => sq_nonneg _) (Finset.mem_univ X)).trans_eq he.symm
      exact norm_eq_zero.mp (by nlinarith only [hh])
    have hz := scale_record c sg (f,χ) 0
    rw [zero_smul,zero_pow two_ne_zero,zero_smul] at hz
    change v * m ≤ _
    rw [← he,hf0,hz]
    simp [evaluation]
  let t := (Real.sqrt m)⁻¹
  have he : t^2 * m = 1 := by rw [show t = (Real.sqrt m)⁻¹ by rfl,inv_pow,Real.sq_sqrt hm,inv_mul_cancel₀ ht.ne']
  have hu : (t • f,χ) ∈ classSet d s j := by
    refine ⟨fun X hx => by simp [hf X hx],?_,hχ⟩
    simp only [Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← Finset.mul_sum]
    exact he
  have hv := h _ ⟨_,hu,rfl⟩
  rw [scale_record c sg (f,χ)] at hv
  have hm' := mul_le_mul_of_nonneg_right hv hm
  refine hm'.trans_eq ?_
  have hs (z : Vector (Finset (Sites d s))) :
      evaluation g p (t^2 • z) * m = evaluation g p z := by
    simp only [evaluation,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      add_mul,Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by linear_combination g i * z.1 i * he
    linear_combination p * z.2 * he
  exact hs _

end Cubature

end HubbardRegion
