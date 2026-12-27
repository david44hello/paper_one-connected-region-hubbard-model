-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Regions

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Pieces

lemma anchor_close (l : Period) (s : Sample) (x : AddCircle l.val) :
    let z := (⌊(s.L:ℝ)/l.val * ((AddCircle.equivIco l.val 0) x).val⌋ : ZMod s.L)
    dist ((l.val * z.val / s.L : ℝ) : AddCircle l.val) x ≤ l.val / s.L := by
  intro z
  let y := ((AddCircle.equivIco l.val 0) x).val
  let R := (s.L:ℝ)/l.val
  have hy : y ∈ Set.Ico (0:ℝ) l.val := by
    simpa only [zero_add] using ((AddCircle.equivIco l.val 0) x).property
  have hl := l.property
  have hh : (2:ℝ) ≤ (s.L:ℝ) := by exact_mod_cast (show 2 ≤ s.L by have := s.valid.1; omega)
  have hL : 0 < (s.L:ℝ) := by linarith
  have hr : 0 < R := div_pos hL hl
  have h₀ : 0 ≤ ⌊R*y⌋ := Int.floor_nonneg.mpr (mul_nonneg hr.le hy.1)
  have h₁ : ⌊R*y⌋ < (s.L:ℤ) := by
    rw [Int.floor_lt,Int.cast_natCast]
    exact (mul_lt_mul_of_pos_left hy.2 hr).trans_eq (div_mul_cancel₀ _ hl.ne')
  have he : (z.val:ℝ) = (⌊R*y⌋ : ℝ) := by
    have hz : (z.val:ℤ) = ⌊R*y⌋ := (ZMod.val_intCast _).trans (Int.emod_eq_of_lt h₀ h₁)
    exact_mod_cast hz
  have anchor : l.val * z.val / s.L = (⌊R*y⌋:ℝ) / R := by
    rw [he]
    dsimp only [R]
    field_simp
  have hb : |l.val * z.val / s.L - y| ≤ l.val / s.L := by
    rw [anchor,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      ((div_le_iff₀ hr).mpr (by rw [mul_comm]; exact Int.floor_le _)))]
    rw [show l.val / s.L = 1/R by simp [R],sub_le_iff_le_add,← add_div,le_div_iff₀ hr]
    linarith only [Int.lt_floor_add_one (R*y)]
  have hp : (y : AddCircle l.val) = x := AddCircle.coe_equivIco
  rw [dist_eq_norm,← hp,← AddCircle.coe_sub]
  rw [(AddCircle.norm_coe_eq_abs_iff l.val hl.ne').mpr (hb.trans ?_)]
  · exact hb
  rw [abs_of_pos hl]
  exact div_le_div_of_nonneg_left hl.le (by norm_num) hh


theorem mesh_approx {d : Dim} {l : Period} (t : ℕ → Sample)
    (h : Tendsto (fun n => (t n).L) atTop atTop) (g : C(Torus d l, ℝ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x : Torus d l,
      let R := ((t n).L:ℝ)/l.val
      let z : Sites d (t n) := fun a => (⌊R * ((AddCircle.equivIco l.val 0) (x a)).val⌋ : ZMod (t n).L)
      |g (embed (s := t n) (d := d) l z) - g x| ≤ ε := by
  obtain ⟨δ,hδ,hg⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) ε hε
  have hs : Tendsto (fun n => l.val / (t n).L) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp h)
  filter_upwards [hs.eventually_lt_const hδ] with n hn
  intro x R z
  rw [← Real.dist_eq]
  apply le_of_lt
  apply hg
  exact (dist_pi_lt_iff hδ).mpr fun i => (anchor_close l (t n) (x i)).trans_lt hn
end Pieces

end HubbardRegion
