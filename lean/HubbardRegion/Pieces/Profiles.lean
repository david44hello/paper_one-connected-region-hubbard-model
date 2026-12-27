-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Dipole.Sharp

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Pieces

namespace Turn
variable {d : Dim}

def turnDiff (q : Fin d.toNat → Lattice d → ℝ) (z : Lattice d)
    (c a : Fin d.toNat) := if z = 0 ∨ z = Pi.single c 1 then 0 else
      q a (z - Pi.single c 1) - q a z


open Resistor

def swapSite (i a : Fin d.toNat) : Equiv.Perm (Lattice d) :=
  Equiv.arrowCongr (Equiv.swap i a) (Equiv.refl _)

lemma swap_apply (i a : Fin d.toNat) (x : Lattice d) (b : Fin d.toNat) :
    swapSite (d := d) i a x b = x (Equiv.swap i a b) := by simp [swapSite]

lemma swap_e (i a c : Fin d.toNat) :
    swapSite (d := d) i a (ez c) = ez (Equiv.swap i a c) := by
  ext b
  rw [swap_apply]
  simp [ez,Pi.single_apply,Equiv.swap_apply_eq_iff]

lemma swap_neg (i a : Fin d.toNat) (x : Lattice d) :
    swapSite (d := d) i a (-x) = -swapSite (d := d) i a x := by
  ext b
  simp [swap_apply]

lemma swap_flip (i a c : Fin d.toNat) (x : Lattice d) :
    swapSite (d := d) i a (Resistor.flip c x) =
      Resistor.flip (Equiv.swap i a c) (swapSite (d := d) i a x) := by
  ext b
  by_cases h : b = Equiv.swap i a c
  · subst b
    simp [Resistor.flip,swap_apply]
  have hn : Equiv.swap i a b ≠ c := by
    intro he
    apply h
    rw [← he,Equiv.swap_apply_self]
  simp [swap_apply,Resistor.flip,Function.update_of_ne,h,hn]

def onPair (q : Lattice d → ℝ) (x y : Lattice d) := if x = 0 ∨ y = 0 then 0 else q x - q y

lemma on_pair (q : Fin d.toNat → Lattice d → ℝ) (x : Lattice d) (c a : Fin d.toNat) :
    turnDiff q x c a = onPair (d := d) (q a) (x-ez c) x := by
  simp [turnDiff,onPair,ez,sub_eq_zero,or_comm]

lemma on_reverse (q : Lattice d → ℝ) (x y : Lattice d) :
    onPair (d := d) q y x = -onPair (d := d) q x y := by
  unfold onPair
  simp only [or_comm]
  split <;> ring

lemma zero_flip (a : Fin d.toNat) (x : Lattice d) :
    Resistor.flip a x = 0 ↔ x = 0 := by
  have h : Resistor.flip a 0 = 0 := by ext i; simp [Resistor.flip,Function.update_apply]
  constructor
  · intro he
    rw [← flip_twice a x,he,h]
  exact fun he => he ▸ h

def OddAxis (q : Fin d.toNat → Lattice d → ℝ) :=
  ∀ a c x, q a (Resistor.flip c x) = if c = a then -q a x else q a x

lemma cross_zero {q : Fin d.toNat → Lattice d → ℝ} (hq : OddAxis q)
    {a b : Fin d.toNat} (hab : a ≠ b) (c : Fin d.toNat) :
    (∑' z : Lattice d, turnDiff q z c a * turnDiff q z c b) = 0 := by
  unfold OddAxis at hq
  let f := fun z : Lattice d => turnDiff q z c a * turnDiff q z c b
  let φ := (show Function.Involutive (Resistor.flip a) from flip_twice a).toPerm
  have hp (x y : Lattice d) :
      onPair (d := d) (q a) (φ x) (φ y) * onPair (d := d) (q b) (φ x) (φ y) =
        -(onPair (d := d) (q a) x y * onPair (d := d) (q b) x y) := by
    have hφ (z) : φ z = Resistor.flip a z := rfl
    simp only [onPair,hφ,zero_flip (d := d),hq,hab,ite_false,ite_true]
    split <;> ring
  have hh : ∃ e : Equiv.Perm (Lattice d), ∀ z, f (e z) = -f z := by
    by_cases hc : a = c
    · subst c
      refine ⟨φ.trans (Equiv.addRight (ez a)),fun z => ?_⟩
      have he : φ (z-ez a) = φ z + ez a := by
        change Resistor.flip a _ = Resistor.flip a z + _
        rw [sub_eq_add_neg,flip_add,flip_neg,flip_ez,ite_eq_left rfl,neg_neg]
      change f (φ z + ez a) = _
      simp only [f,on_pair,add_sub_cancel_right]
      rw [← he,hp,on_reverse (q a),on_reverse (q b)]
      ring
    refine ⟨φ,fun z => ?_⟩
    have he : φ (z-ez c) = φ z - ez c := by
      change Resistor.flip a _ = Resistor.flip a z - _
      rw [sub_eq_add_neg,flip_add,flip_neg,flip_ez,ite_eq_right hc,sub_eq_add_neg]
    simp only [f,on_pair,← he,hp]
  obtain ⟨e,he⟩ := hh
  have h := e.tsum_eq f
  simp only [he,tsum_neg] at h
  change (∑' i, f i) = 0
  linarith


lemma diag_sum (i a : Fin d.toNat) (p : Lattice d → ℝ) :
    (∑ c, ∑' z : Lattice d, (turnDiff (d := d)
      (fun b => p ∘ swapSite (d := d) i b) z c a)^2) = dipoleEnergy d p := by
  let e := swapSite (d := d) i a
  let σ := Equiv.swap i a
  have he0 : e 0 = 0 := by ext j; simp [e,swap_apply]
  have he (z : Lattice d) : e z = 0 ↔ z = 0 := by
    exact ⟨fun h => e.injective (h.trans he0.symm),fun h => by rw [h,he0]⟩
  have hstep (z : Lattice d) (c) : e (z+ez c) = e z + ez (σ c) := by
    unfold σ
    rw [← swap_e (d := d) i a c]
    ext j
    simp [e,swap_apply]
  let g := fun c : Fin d.toNat => fun z : Lattice d => if z = 0 ∨ z + ez c = 0
    then (0:ℝ) else (p z - p (z+ez c))^2
  refine Eq.trans ?_ (Equiv.sum_comp σ fun c => ∑' z, g c z)
  refine Finset.sum_congr rfl fun c _ => ?_
  refine Eq.trans ((Equiv.addRight (ez c)).tsum_eq _).symm ((Eq.trans ?_ (e.tsum_eq (g (σ c)))))
  apply tsum_congr
  intro z
  change (turnDiff (d := d) (fun b => p ∘ swapSite (d := d) i b) (z+ez c) c a)^2 =
    g (σ c) (e z)
  simp only [on_pair,add_sub_cancel_right,onPair,Function.comp_apply,g,← hstep,he]
  split <;> simp [e]

theorem orthogonal_profiles (d : Dim) (hq : Dipole d) (ε : ℝ) (he : 0 < ε) :
    ∃ (q : Fin d.toNat → Lattice d → ℝ) (v S : ℝ), (1-v)^2 + S ≤ alpha d + ε ∧
      (∀ a, (Function.support (q a)).Finite ∧ q a 0 = 0) ∧
      (∀ a c, q a (-Pi.single c 1) - q a (Pi.single c 1) = if a = c then v else 0) ∧
      ∀ a b, (∑ c, ∑' z : Lattice d, turnDiff q z c a * turnDiff q z c b) =
        if a = b then S else 0 := by
  let i := first d
  obtain ⟨p,hp,hzero,hpar,he'⟩ := hq ε he
  let q := fun a => p ∘ swapSite (d := d) i a
  have hp' (x : Lattice d) (c) :
      p (Resistor.flip c x) = if c = i then -p x else p x := hpar x c
  have ho : OddAxis (d := d) q := by
    intro a b x
    have hb : Equiv.swap i a b = i ↔ b = a := by
      rw [Equiv.swap_apply_eq_iff,Equiv.swap_apply_left]
    simp only [q,Function.comp_apply,swap_flip,hp',hb]
  refine ⟨q,p (-ez i)-p (ez i),dipoleEnergy d p,he',?_,?_,?_⟩
  · intro a
    have hz : swapSite (d := d) i a 0 = 0 := by ext j; simp [swap_apply]
    exact ⟨hp.preimage (swapSite (d := d) i a).injective.injOn,by simp [q,hz,hzero]⟩
  · intro a c
    by_cases hac : a = c
    · subst c
      change q a (-ez a)-q a (ez a) = _
      simp [q,swap_neg,swap_e]
    have h1 := ho a a (ez c)
    have h2 := ho a a (-ez c)
    rw [flip_ez,ite_eq_right hac,ite_eq_left rfl] at h1
    rw [flip_neg,flip_ez,ite_eq_right hac,ite_eq_left rfl] at h2
    rw [ite_eq_right hac]
    change q a (-ez c) - q a (ez c) = 0
    linarith
  intro a b
  by_cases hab : a = b
  · subst b
    simp only [ite_true,← sq]
    exact diag_sum i a p
  rw [ite_eq_right hab]
  exact Finset.sum_eq_zero fun c _ => cross_zero ho hab c

end Turn
end Pieces
end HubbardRegion
