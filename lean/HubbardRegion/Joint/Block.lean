-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HubbardRegion.Readout.Measurement
public import HubbardCoexistence.Phys.PhaseMeasure.Cells
public import HubbardCoexistence.Phys.PhaseMeasure.Abstract
public import HubbardCoexistence.Phys.PhaseMeasure.Hopping
import HubbardCoexistence.Phys.PhaseMeasure.Window
import all HubbardSurface.CellMeas

@[expose] public section
noncomputable section
namespace HubbardRegion

open HubbardCoexistence HubbardFerro MeasureTheory Filter Topology
open scoped ENNReal InnerProductSpace ContDiff

namespace Joint
open HubbardSurface HubbardSurface.CellMeas HubbardCoexistence.Phys

open Measurement PhaseMeasure
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {g : TJConf V → ℝ}

def mark (X : Finset V) (η : TJConf V) : ℝ := if holes η = X then 1 else 0

lemma mark_fun (X : Finset V) : HoleFun (mark X) :=
  holeFun_comp (fun Y => if Y = X then 1 else 0)

private lemma local_sing (hg : IsVacancyGauge G g) (φ : Amp V) {x y : V}
    (hxy : G.Adj x y) (η : TJConf V) :
    singletOp x y (fromAmp g φ) (emb η) = (g η : ℂ) * sing x y φ η := by
  rw [singletOp_projected hg _ hxy,fromAmp_emb,fromAmp_emb,sing_apply]
  split
  · have ht : (g (swapAt x y η):ℂ) * g (swapAt x y η) = 1 := by
      rw [← Complex.ofReal_mul,hg.sq_one,Complex.ofReal_one]
    rw [Complex.ofReal_mul]
    linear_combination -(g η:ℂ) * φ (swapAt x y η) / 2 * ht
  simp

private lemma projected_pair (hg : IsVacancyGauge G g) (φ : Amp V) {x y : V}
    (hxy : G.Adj x y) (X : Finset V) :
    stateExpect (holeSetProj X * singletOp x y) (pureOp (fromAmp g φ)) =
      Crossover.sngl x y (fun η => dia (mark X) φ η) := by
  rw [← re_inner_sing x y (dia (mark X) φ),stateExpect_pureOp,Module.End.mul_apply]
  have hh (v w : Fock (V × Fin 2)) : ⟪v,holeSetProj X w⟫_ℂ = ⟪holeSetProj X v,w⟫_ℂ := by
    simp only [PiLp.inner_apply,Complex.inner]
    refine Finset.sum_congr rfl fun S _ => ?_
    change (if emptySites S = X then w S else 0) * _ =
      w S * (starRingEnd ℂ) (if emptySites S = X then v S else 0)
    split <;> simp
  rw [hh,holeSetProj_fromAmp]
  have he : sing x y (dia (mark X) φ) = dia (mark X) (sing x y φ) :=
    DFunLike.congr_fun (dia_comm_sing (mark_fun X) x y).eq.symm φ
  rw [he,PiLp.inner_apply,PiLp.inner_apply]
  congr 1
  symm
  refine Fintype.sum_of_injective emb emb_injective _ _
    (fun S hS => by simp [fromAmp_not_mem g _ hS]) fun η => ?_
  rw [local_sing hg φ hxy,fromAmp_emb]
  simp only [mark,dia_apply]
  split
  · simp only [Complex.ofReal_one,one_mul,← smul_eq_mul,inner_smul_left,inner_smul_right,
      Complex.conj_ofReal,← mul_assoc,← Complex.ofReal_mul,hg.sq_one,Complex.ofReal_one]
    have ht : (g η:ℂ) * g η = 1 := by rw [← Complex.ofReal_mul,hg.sq_one,Complex.ofReal_one]
    simp
    split
    · rw [← mul_assoc,ht,one_mul]
    rfl
  simp

variable {D L : ℕ} [NeZero L]
abbrev Cell (D L : ℕ) := Fin D → Fin (L+1)

def bond (ρ : Module.End ℂ (Fock (Site D L × Fin 2))) (X : Finset (Site D L))
    (x y : Site D L) :=
  if (torusGraph D L).Adj x y then stateExpect (holeSetProj X * singletOp x y) ρ / 2 else 0

def block (b : ℕ) (ρ : Module.End ℂ (Fock (Site D L × Fin 2))) (X : Finset (Site D L))
    (i : Cell D L) :=
  ∑ x, ∑ y, if torCell b x = i ∧ torCell b y = i then bond ρ X x y else 0

private lemma block_pure {g : TJConf (Site D L) → ℝ} (hg : IsVacancyGauge (torusGraph D L) g)
    (φ : Amp (Site D L)) (b : ℕ) (X : Finset (Site D L)) (i : Cell D L) :
    block b (pureOp (fromAmp g φ)) X i =
      cellSinglets b i (fun η => dia (mark X) φ η) := by
  rw [block,cellSinglets,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases ha : (torusGraph D L).Adj x y
  · simp only [bond,ha,ite_true,true_and,projected_pair hg φ ha]
    split <;> ring
  simp [bond,ha]

end Joint
end HubbardRegion
