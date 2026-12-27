-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Joint.CellSum
public import HubbardRegion.Joint.BondTest

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys Mixture Readout
variable {d : Dim} {s : Sample} {j : ℕ} {l : Period} {ρ : Operators d s}

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq I] (c : V → I)
  (B : V → V → ℝ) (f p : V → ℝ) {M δ r : ℝ}

variable {c B f p} {A e : ℝ}

lemma test_side (hb : ∀ x y, 0 ≤ B x y) (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (hf : ∀ x, |f x| ≤ M) (ho : ∀ x y, c x = c y → |f x - f y| ≤ δ)
    (hp : ∀ z, withinCell c B (c z) ≤ (p z + e) * (fiber c (c z)).card)
    (hc : (∑ x, ∑ y, B x y) ≤ (∑ i, withinCell c B i) + r)
    (he : 0 ≤ e) (ht : (∑ z, (p z + e)) ≤ A) :
    weigh B (pairWeight f) - (∑ z, f z * p z) ≤ M *
      ((∑ z, p z) - (∑ x, ∑ y, B x y) + 2*(Fintype.card V)*e + 2*r) + δ*A := by
  let F := fun x => M + f x + δ
  let W := fun x y => M + pairWeight f x y
  have hW (x y z) (hx : c x = c z) (hy : c y = c z) : W x y ≤ F z := by
    unfold W pairWeight F
    linarith only [le_of_abs_le (ho _ _ hx),le_of_abs_le (ho _ _ hy)]
  have hF (x) : 0 ≤ F x := by unfold F; linarith only [hd,(abs_le.mp (hf x)).1]
  have hu (x y) : W x y ≤ 2*M := by
    unfold W pairWeight
    linarith only [le_of_abs_le (hf x),le_of_abs_le (hf y)]
  have h := test_upper hb hW hF hu (by positivity) hp hc
  have hl : weigh B W = M*(∑ x, ∑ y, B x y) + weigh B (pairWeight f) := by
    simp only [W,weigh,add_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  have hv : (∑ z, F z * (p z+e)) ≤ M*(∑ z, p z) + (∑ z, f z * p z) +
      2*M*Fintype.card V*e + δ*A := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun z _ =>
      (show F z * (p z+e) ≤ M * p z + f z * p z + 2*M*e + δ*(p z+e) by
        unfold F
        linarith only [mul_le_mul_of_nonneg_right (le_of_abs_le (hf z)) he])
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Finset.mul_sum] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left ht hd]
  rw [hl] at h
  linarith only [h,hv]

lemma test_abs (hb : ∀ x y, 0 ≤ B x y) (hm : 0 ≤ M) (hd : 0 ≤ δ)
    (hf : ∀ x, |f x| ≤ M) (ho : ∀ x y, c x = c y → |f x - f y| ≤ δ)
    (hp : ∀ z, withinCell c B (c z) ≤ (p z + e) * (fiber c (c z)).card)
    (hc : (∑ x, ∑ y, B x y) ≤ (∑ i, withinCell c B i) + r)
    (he : 0 ≤ e) (ht : (∑ z, (p z + e)) ≤ A) :
    |weigh B (pairWeight f) - (∑ z, f z * p z)| ≤ M *
      ((∑ z, p z) - (∑ x, ∑ y, B x y) + 2*(Fintype.card V)*e + 2*r) + δ*A := by
  refine abs_le.mpr ⟨?_,test_side hb hm hd hf ho hp hc he ht⟩
  have h := test_side (f := fun x => -f x) hb hm hd (fun x => by simpa using hf x)
    (fun x y he => by simpa only [neg_sub_neg] using ho y x he.symm) hp hc he ht
  have hneg (x y) : pairWeight (fun x => -f x) x y = -pairWeight f x y := by
    unfold pairWeight; ring
  simp only [weigh,hneg,neg_mul,Finset.sum_neg_distrib] at h
  unfold weigh
  linarith only [h]

end Joint

end HubbardRegion
