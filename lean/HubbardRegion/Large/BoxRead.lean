-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Large.BoxWindow

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff


namespace Large
open HubbardSurface HubbardSurface.Sec1 HubbardSurface.Sec5
variable {d : Dim} {j k : ℕ} {s : Sample} {ρ : Operators d s} {W R M E ε : ℝ}

variable {Q : Box d.toNat} {σ : State Q}
open HubbardSurface.CellMeas

def readBox (s : Sample) (Q : Box d.toNat) (X : Finset (Sites d s)) :=
  Finset.univ.filter fun z : ↥Q.sites => toTorus s.L z.val ∈ X

def restrictBox (s : Sample) (Q : Box d.toNat) (S : Occupation d s) :=
  Finset.univ.filter fun z : ↥Q.sites × Fin 2 => (toTorus s.L z.1.val,z.2) ∈ S

open Classical in
def miss (s : Sample) (Q : Box d.toNat) (W : ℝ) (X : Finset (Sites d s)) :=
  if NearBox Q (s.R d) W (readBox s Q X) then (0:ℝ) else 1

def missing (s : Sample) (Q : Box d.toNat) (W : ℝ) (ρ : Operators d s) :=
  ∑ X, miss s Q W X * holeSetProb ρ X

lemma restrict_empty (s : Sample) (Q : Box d.toNat) (S : Occupation d s) :
    readBox s Q (emptySites S) = emptySites (restrictBox s Q S) := by
  ext u
  simp [readBox,emptySites,restrictBox]

lemma insert_law (h : ∀ T, (∑ S : Occupation d s with restrictBox s Q S = T, basisProb ρ S) =
    basisProb σ T) : missing s Q W ρ = boxBad Q (s.R d) W σ := by
  classical
  rw [missing,Readout.hole_sum,boxBad]
  simp_rw [← h,Finset.sum_filter,Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Finset (↥Q.sites × Fin 2)))]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp [miss,restrict_empty,ite_mul,mul_comm]

theorem insert (d : Dim) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Sample) (q j : ℕ) (Q : Box d.toNat),
      1 ≤ q → (∀ a, q ≤ Q.side a ∧ Q.side a ≤ 2*q) → 2*q < s.L →
      1 ≤ j → ∀ σ : State Q, ValidState Q j σ → ∃ ρ : Operators d s,
        Projected d j s ρ ∧ InBox d s ρ Q ∧
        (∀ W, missing s Q W ρ = boxBad Q (s.R d) W σ) ∧
        stateDopingY d s.L s.U j ρ ≤ stateExpect (boxHamiltonian Q (exchangeJ s.U) j) σ +
          exchangeDensity d.toNat * exchangeJ s.U * Q.sites.card +
          C * exchangeJ s.U * (q : ℝ)^(d.toNat-1) := by
  obtain ⟨C,hC,hh⟩ := Sec4.lemma_4_1_state d
  refine ⟨C,hC,?_⟩
  intro s q n Q hq hQ hL hn σ hσ
  obtain ⟨ρ,hN,hp,ht,hr,he,hs,hv,_⟩ := hh q 1 n s.L s.U Q (fun _ => 0) σ hq hQ le_rfl
    hn hσ.1 s.valid hL s.positive (fun _ _ h => False.elim (h (Subsingleton.elim _ _)))
    hσ.2.1 hσ.2.2.1 hσ.2.2.2
  rw [one_mul] at hN hr
  rw [one_mul,Nat.cast_one,one_mul] at he
  refine ⟨ρ,⟨hN,hp,ht,hr⟩,?_,fun W => insert_law ?_,he⟩
  · intro S hS
    simpa using! hs S hS.ne'
  intro T
  simpa only [zero_add,restrictBox] using! hv 0 T

end Large

end HubbardRegion
