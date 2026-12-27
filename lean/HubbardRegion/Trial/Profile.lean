-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Pieces.Profiles
public import HubbardRegion.Discrete.Mesh

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Trial
open Pieces.Turn Resistor Discrete
variable {d : Dim} {s : Sample} {V : Type} [AddCommGroup V] [DecidableEq V]

structure Profile (d : Dim) where
  q : Fin d.toNat → Lattice d → ℝ
  v : ℝ
  S : ℝ
  finite : ∀ a, (Function.support (q a)).Finite
  zero : ∀ a, q a 0 = 0
  ends : ∀ a c, q a (-Pi.single c 1) - q a (Pi.single c 1) = if a = c then v else 0
  orthogonal : ∀ a b, (∑ c, ∑' z : Lattice d, turnDiff q z c a * turnDiff q z c b) =
        if a = b then S else 0

lemma choose_profile (d : Dim) {ε : ℝ} (he : 0 < ε) :
    ∃ p : Profile d, (1-p.v)^2+p.S ≤ alpha d+ε := by
  obtain ⟨q,v,S,h,hf,he,ho⟩ := orthogonal_profiles d (lemma_4_1 d) ε he
  exact ⟨⟨q,v,S,fun a => (hf a).1,fun a => (hf a).2,he,ho⟩,h⟩

namespace Profile
variable (p : Profile d)

def supp (a : Fin d.toNat) := (p.finite a).toFinset

def core := Finset.univ.biUnion p.supp

def frame : Finset (Lattice d) :=
  insert 0 (p.core ∪ Finset.univ.biUnion (fun a =>
    insert (ez a) (insert (-ez a) (p.core.image (fun z => z+ez a)))))

lemma inside {a : Fin d.toNat} {z : Lattice d} (h : p.q a z ≠ 0) : z ∈ p.core :=
  Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _, (p.finite a).mem_toFinset.mpr h⟩

lemma core_sub : p.core ⊆ p.frame :=
  fun _ hz => Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)

lemma shifts (a : Fin d.toNat) : ez a ∈ p.frame ∧ -ez a ∈ p.frame := by
  constructor <;> apply Finset.mem_insert_of_mem <;> apply Finset.mem_union_right <;>
    apply Finset.mem_biUnion.mpr <;> exact ⟨a,Finset.mem_univ _,by simp⟩

lemma translate {z : Lattice d} (hz : z ∈ p.core) (c : Fin d.toNat) :
    z + ez c ∈ p.frame := by
  apply Finset.mem_insert_of_mem
  apply Finset.mem_union_right
  exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_univ _,Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z,hz,rfl⟩))⟩

lemma diff_off {z : Lattice d} (hz : z ∉ p.frame) (c a : Fin d.toNat) :
    turnDiff p.q z c a = 0 := by
  have h1 : p.q a z = 0 := Classical.byContradiction fun h => hz (p.core_sub (p.inside h))
  have h2 : p.q a (z-ez c) = 0 := Classical.byContradiction fun h =>
    hz (by simpa using p.translate (p.inside h) c)
  unfold turnDiff
  split
  · rfl
  exact sub_eq_zero.mpr (h2.trans h1.symm)

lemma frame_cross (a b : Fin d.toNat) :
    (∑ c, ∑ z ∈ p.frame, turnDiff p.q z c a * turnDiff p.q z c b) =
      if a = b then p.S else 0 := by
  rw [← p.orthogonal]
  exact Finset.sum_congr rfl fun c _ => (tsum_eq_sum fun z hz => by simp [p.diff_off hz]).symm

lemma projection_rule (u : Fin d.toNat → Spinor) :
    (∑ c, ∑ z ∈ p.frame, ‖∑ a, turnDiff p.q z c a • u a‖^2) =
      p.S * ∑ a, ‖u a‖^2 := by
  have he (c : Fin d.toNat) (z : Lattice d) :
      ‖∑ a, turnDiff p.q z c a • u a‖^2 =
      ∑ a, ∑ b, (turnDiff p.q z c a * turnDiff p.q z c b) * ⟪u a,u b⟫_ℝ := by
    simp only [← real_inner_self_eq_norm_sq, sum_inner,inner_sum,real_inner_smul_left,
      real_inner_smul_right,mul_assoc]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
      rw [real_inner_comm (u y) (u x)]
  simp only [he]
  have swap {A B : Type} (s : Finset A) (t : Finset B) (f : A → B → Fin d.toNat → Fin d.toNat → ℝ) :
      (∑ x ∈ s, ∑ y ∈ t, ∑ a, ∑ b, f x y a b) =
        ∑ a, ∑ b, ∑ x ∈ s, ∑ y ∈ t, f x y a b := by
    simp_rw [Finset.sum_comm (s := t) (t := (Finset.univ : Finset (Fin d.toNat)))]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [swap]
  simp [← Finset.sum_mul,p.frame_cross,ite_mul,Finset.mul_sum]
end Profile

end Trial

end HubbardRegion
