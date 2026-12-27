-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Continuum

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

private lemma mv_floor_iff (R : ℝ) (hR : 0 < R) (z : ℤ) (t : ℝ) :
    ⌊R * t⌋ = z ↔ t ∈ Set.Ico ((z : ℝ) / R) (((z : ℝ) + 1) / R) := by
  rw [Int.floor_eq_iff, Set.mem_Ico, div_le_iff₀ hR, lt_div_iff₀ hR, mul_comm R t]

private lemma mv_volume_cell (R : ℝ) (z : ℤ) :
    volume (Set.Ico ((z : ℝ) / R) (((z : ℝ) + 1) / R)) = ENNReal.ofReal R⁻¹ := by
  have h : ((z : ℝ) + 1) / R - (z : ℝ) / R = R⁻¹ := by
    rw [← sub_div, add_sub_cancel_left, one_div]
  rw [Real.volume_Ico, h]

private lemma mv_prod (n : ℕ) (R : ℝ) (hR : 0 < R) :
    ∏ _a : Fin n, ENNReal.ofReal R⁻¹ = ENNReal.ofReal ((R ^ n)⁻¹) := by
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (inv_nonneg.mpr hR.le), inv_pow]

private lemma mv_floor_zmod_iff (l : ℝ) (hl : 0 < l) (L : ℕ) [NeZero L] (z : ZMod L)
    (t : ℝ) (h0 : 0 ≤ t) (h1 : t < l) :
    ((⌊(L : ℝ) / l * t⌋ : ZMod L) = z) ↔ ⌊(L : ℝ) / l * t⌋ = (z.val : ℤ) := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hR : 0 < (L : ℝ) / l := div_pos hL hl
  have hn0 : 0 ≤ ⌊(L : ℝ) / l * t⌋ := Int.floor_nonneg.mpr (mul_nonneg hR.le h0)
  have hn1 : ⌊(L : ℝ) / l * t⌋ < (L : ℤ) := by
    rw [Int.floor_lt]
    have h2 : (L : ℝ) / l * t < (L : ℝ) / l * l := mul_lt_mul_of_pos_left h1 hR
    rw [div_mul_cancel₀ _ hl.ne'] at h2
    rw [Int.cast_natCast]
    exact h2
  have hz0 : (0 : ℤ) ≤ (z.val : ℤ) := Int.natCast_nonneg _
  have hz1 : (z.val : ℤ) < (L : ℤ) := Int.ofNat_lt.mpr (ZMod.val_lt z)
  have hz : (((z.val : ℤ)) : ZMod L) = z := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  constructor
  · intro h
    have h3 := (ZMod.intCast_eq_intCast_iff' ⌊(L : ℝ) / l * t⌋ (z.val : ℤ) L).1 (h.trans hz.symm)
    rwa [Int.emod_eq_of_lt hn0 hn1, Int.emod_eq_of_lt hz0 hz1] at h3
  · intro h
    rw [h]
    exact hz

private lemma mv_cell_subset (l : ℝ) (hl : 0 < l) (L : ℕ) [NeZero L] (z : ZMod L) (t : ℝ)
    (ht : t ∈ Set.Ico (((z.val : ℤ) : ℝ) / ((L : ℝ) / l))
      ((((z.val : ℤ) : ℝ) + 1) / ((L : ℝ) / l))) : 0 ≤ t ∧ t < l := by
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hR : 0 < (L : ℝ) / l := div_pos hL hl
  have hz0 : (0 : ℝ) ≤ ((z.val : ℤ) : ℝ) := by
    rw [Int.cast_natCast]
    exact Nat.cast_nonneg _
  have hz1 : ((z.val : ℤ) : ℝ) + 1 ≤ (L : ℝ) := by
    rw [Int.cast_natCast]
    exact_mod_cast ZMod.val_lt z
  refine ⟨le_trans (div_nonneg hz0 hR.le) ht.1, lt_of_lt_of_le ht.2 ?_⟩
  rw [div_le_iff₀ hR, mul_comm, div_mul_cancel₀ _ hl.ne']
  exact hz1

private lemma mv_circle_cell (l : Period) (L : ℕ) [NeZero L] (z : ZMod L) :
    (volume : Measure (AddCircle l.val))
      {y : AddCircle l.val |
        (⌊(L : ℝ) / l.val * ((AddCircle.equivIco l.val 0) y).val⌋ : ZMod L) = z} =
      ENNReal.ofReal ((L : ℝ) / l.val)⁻¹ := by
  have hl : 0 < l.val := l.property
  have hL : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hR : 0 < (L : ℝ) / l.val := div_pos hL hl
  have hf : Measurable (fun y : AddCircle l.val => ((AddCircle.equivIco l.val 0) y).val) := by
    have h0 : Measurable (fun y : AddCircle l.val => (AddCircle.equivIco l.val 0) y) :=
      (AddCircle.measurableEquivIco l.val 0).measurable
    exact measurable_subtype_coe.comp h0
  have hS : {y : AddCircle l.val |
      (⌊(L : ℝ) / l.val * ((AddCircle.equivIco l.val 0) y).val⌋ : ZMod L) = z} =
      (fun y : AddCircle l.val => ((AddCircle.equivIco l.val 0) y).val) ⁻¹'
        Set.Ico (((z.val : ℤ) : ℝ) / ((L : ℝ) / l.val))
          ((((z.val : ℤ) : ℝ) + 1) / ((L : ℝ) / l.val)) := by
    ext y
    have hy := ((AddCircle.equivIco l.val 0) y).property
    exact (mv_floor_zmod_iff l.val hl L z _ hy.1 (hy.2.trans_eq (zero_add _))).trans
      (mv_floor_iff _ hR _ _)
  rw [hS]
  have hmeas : MeasurableSet ((fun y : AddCircle l.val => ((AddCircle.equivIco l.val 0) y).val) ⁻¹'
        Set.Ico (((z.val : ℤ) : ℝ) / ((L : ℝ) / l.val))
          ((((z.val : ℤ) : ℝ) + 1) / ((L : ℝ) / l.val))) := hf measurableSet_Ico
  have hmp := AddCircle.measurePreserving_mk l.val 0
  have hr : (volume : Measure ℝ).restrict (Set.Ico 0 (0 + l.val)) =
      (volume : Measure ℝ).restrict (Set.Ioc 0 (0 + l.val)) :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc
  rw [← hr] at hmp
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet,
    Measure.restrict_apply (hmp.measurable hmeas)]
  have hE : ((fun t : ℝ => (t : AddCircle l.val)) ⁻¹'
      ((fun y : AddCircle l.val => ((AddCircle.equivIco l.val 0) y).val) ⁻¹'
        Set.Ico (((z.val : ℤ) : ℝ) / ((L : ℝ) / l.val))
          ((((z.val : ℤ) : ℝ) + 1) / ((L : ℝ) / l.val)))) ∩ Set.Ico 0 (0 + l.val) =
      Set.Ico (((z.val : ℤ) : ℝ) / ((L : ℝ) / l.val))
          ((((z.val : ℤ) : ℝ) + 1) / ((L : ℝ) / l.val)) := by
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      have he : ((AddCircle.equivIco l.val 0) (t : AddCircle l.val)).val = t :=
        AddCircle.equivIco_coe_of_mem h2
      have h3 : ((AddCircle.equivIco l.val 0) (t : AddCircle l.val)).val ∈
        Set.Ico (((z.val : ℤ) : ℝ) / ((L : ℝ) / l.val))
          ((((z.val : ℤ) : ℝ) + 1) / ((L : ℝ) / l.val)) := h1
      rw [he] at h3
      exact h3
    · intro h
      have h1 := mv_cell_subset l.val hl L z t h
      have h2 : t ∈ Set.Ico 0 (0 + l.val) := ⟨h1.1, h1.2.trans_eq (zero_add _).symm⟩
      have he : ((AddCircle.equivIco l.val 0) (t : AddCircle l.val)).val = t :=
        AddCircle.equivIco_coe_of_mem h2
      refine ⟨?_, h2⟩
      show ((AddCircle.equivIco l.val 0) (t : AddCircle l.val)).val ∈
        Set.Ico (((z.val : ℤ) : ℝ) / ((L : ℝ) / l.val))
          ((((z.val : ℤ) : ℝ) + 1) / ((L : ℝ) / l.val))
      rw [he]
      exact h
  exact (congrArg (fun s : Set ℝ => (volume : Measure ℝ) s) hE).trans (mv_volume_cell _ _)

theorem euclidean_fibre (d : Dim) (R : ℝ) (hr : 0 < R) (z : Fin d.toNat → ℤ) :
    volume {x : Space d | (fun a => ⌊R * x a⌋) = z} = ENNReal.ofReal ((R^d.toNat)⁻¹) := by
  have hset : {x : Space d | (fun a => ⌊R * x a⌋) = z} =
      (@WithLp.ofLp 2 (Fin d.toNat → ℝ)) ⁻¹' (Set.pi Set.univ fun a : Fin d.toNat =>
        Set.Ico ((z a : ℝ) / R) (((z a : ℝ) + 1) / R)) := by
    ext x
    constructor
    · intro h a _
      have h' : (fun a => ⌊R * x a⌋) = z := h
      exact (mv_floor_iff R hr (z a) (x a)).1 (congrFun h' a)
    · intro h
      show (fun a => ⌊R * x a⌋) = z
      funext a
      exact (mv_floor_iff R hr (z a) (x a)).2 (h a (Set.mem_univ a))
  have hm : MeasurableSet (Set.pi Set.univ fun a : Fin d.toNat =>
      Set.Ico ((z a : ℝ) / R) (((z a : ℝ) + 1) / R)) :=
    MeasurableSet.univ_pi fun a => measurableSet_Ico
  have h1 : volume {x : Space d | (fun a => ⌊R * x a⌋) = z} =
      volume (Set.pi Set.univ fun a : Fin d.toNat =>
        Set.Ico ((z a : ℝ) / R) (((z a : ℝ) + 1) / R)) := by
    rw [hset]
    exact (PiLp.volume_preserving_ofLp (Fin d.toNat)).measure_preimage hm.nullMeasurableSet
  have h2 : volume (Set.pi Set.univ fun a : Fin d.toNat =>
        Set.Ico ((z a : ℝ) / R) (((z a : ℝ) + 1) / R)) =
      ∏ _a : Fin d.toNat, ENNReal.ofReal R⁻¹ :=
    (volume_pi_pi _).trans (Finset.prod_congr rfl fun a _ => mv_volume_cell R (z a))
  exact h1.trans (h2.trans (mv_prod d.toNat R hr))

theorem periodic_fibre (d : Dim) (l : Period) (L : ℕ) [NeZero L] (z : Fin d.toNat → ZMod L) :
    let R := (L : ℝ)/l.val
    (periodic d l).vol {x | (fun a =>
      (⌊R * ((AddCircle.equivIco l.val 0) (x a)).val⌋ : ZMod L)) = z} =
      ENNReal.ofReal ((R^d.toNat)⁻¹) := by
  intro R
  have hR : 0 < (L : ℝ) / l.val := div_pos (Nat.cast_pos.mpr (NeZero.pos L)) l.property
  have hset : {x : Torus d l | (fun a =>
      (⌊R * ((AddCircle.equivIco l.val 0) (x a)).val⌋ : ZMod L)) = z} =
      Set.pi Set.univ fun a : Fin d.toNat => {y : AddCircle l.val |
        (⌊(L : ℝ) / l.val * ((AddCircle.equivIco l.val 0) y).val⌋ : ZMod L) = z a} := by
    ext x
    constructor
    · intro h a _
      have h' : (fun a =>
        (⌊R * ((AddCircle.equivIco l.val 0) (x a)).val⌋ : ZMod L)) = z := h
      exact congrFun h' a
    · intro h
      show (fun a =>
        (⌊R * ((AddCircle.equivIco l.val 0) (x a)).val⌋ : ZMod L)) = z
      funext a
      exact h a (Set.mem_univ a)
  have hpi := Measure.pi_pi (fun _ : Fin d.toNat => (volume : Measure (AddCircle l.val)))
    (fun a : Fin d.toNat => {y : AddCircle l.val |
      (⌊(L : ℝ) / l.val * ((AddCircle.equivIco l.val 0) y).val⌋ : ZMod L) = z a})
  have hprod := Finset.prod_congr (rfl : (Finset.univ : Finset (Fin d.toNat)) = Finset.univ)
    fun a _ => mv_circle_cell l L (z a)
  exact (congrArg (fun s : Set (Torus d l) => (periodic d l).vol s) hset).trans
    (hpi.trans (hprod.trans (mv_prod d.toNat _ hR)))

end Pieces
end HubbardRegion
