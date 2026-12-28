module
public import R545.ActualFejerBlocks
public import Mathlib.Analysis.PSeries

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 7000000

def chirpDifference {M:ℕ}(i j:Fin M)(l:ℕ):ℤ:=(i.val:ℤ)-(j.val:ℤ)-(l:ℤ)

theorem chirpDifference_natAbs_bound {M:ℕ}(i j:Fin M){l:ℕ}(hl:l≤M):
    (chirpDifference i j l).natAbs≤2*M:=by
  have hi:i.val<M:=i.isLt
  have hj:j.val<M:=j.isLt
  have h:-(2*(M:ℤ))≤chirpDifference i j l ∧ chirpDifference i j l≤2*(M:ℤ):=by
    unfold chirpDifference
    omega
  have h': |chirpDifference i j l|≤(2*(M:ℕ):ℤ):=by exact_mod_cast abs_le.mpr h
  rw[←Int.natCast_natAbs] at h'
  exact_mod_cast h'

theorem chirpDifference_injective {M:ℕ}(i:Fin M)(l:ℕ):
    Function.Injective (fun j:Fin M=>chirpDifference i j l):=by
  intro j j' h
  change (i.val:ℤ)-(j.val:ℤ)-(l:ℤ)=(i.val:ℤ)-(j'.val:ℤ)-(l:ℤ) at h
  have hEq:(j.val:ℤ)=(j'.val:ℤ):=by linarith only [h]
  exact Fin.ext (by exact_mod_cast hEq)

theorem actual_integer_power_summable {δ:ℝ}(hδ:0<δ):
    Summable (fun z:ℤ=>(z.natAbs:ℝ)^(-1-δ)):=by
  rw[summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only[Int.natAbs_natCast,Int.natAbs_neg] using
    (Real.summable_nat_rpow.mpr (show -1-δ < -1 by linarith))

/-- Actual injective integer-difference sum, with the summable
p-series paying the very small exponent loss. No asymptotic integral
comparison or assumed count of pairs is used. -/
theorem actual_fejer_row_power_budget {γ δ:ℝ}(hγ:0<γ)(hγ1:γ<1)(hδ:0<δ):
    ∃C≥0,∀M:ℕ,0<M→∀i:Fin M,∀l≤M,
      (∑j∈Finset.univ.filter (fun j:Fin M=>chirpDifference i j l≠0),
        ((chirpDifference i j l).natAbs:ℝ)^(-γ))≤C*((2:ℝ)*M)^(1+δ-γ):=by
  let f(z:ℤ):ℝ:=(z.natAbs:ℝ)^(-1-δ)
  have hfs:Summable f:=actual_integer_power_summable hδ
  have hf0(z:ℤ):0≤f z:=by dsimp[f];positivity
  let C:=∑'z,f z
  have hC:0≤C:=tsum_nonneg hf0
  refine ⟨C,hC,fun M hM i l hl=>?_⟩
  let S:Finset (Fin M):=Finset.univ.filter (fun j=>chirpDifference i j l≠0)
  let x:ℝ:=2*M
  have hx:0<x:=by dsimp[x];positivity
  have hp:0≤1+δ-γ:=by linarith
  have hh(j:Fin M)(hj:j∈S):((chirpDifference i j l).natAbs:ℝ)^(-γ)≤
      x^(1+δ-γ)*f (chirpDifference i j l):=by
    let v:ℝ:=(chirpDifference i j l).natAbs
    have hv:0<v:=by
      dsimp[v];exact_mod_cast Int.natAbs_pos.mpr (Finset.mem_filter.mp hj).2
    have hV:v≤x:=by
      dsimp[v,x];exact_mod_cast chirpDifference_natAbs_bound i j hl
    have hfac:v^(-γ)=v^(1+δ-γ)*v^(-1-δ):=by
      rw[←Real.rpow_add hv];congr 1;ring
    rw[hfac]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hv.le hV hp) (Real.rpow_nonneg hv.le _)
  calc
    _≤∑j∈S,x^(1+δ-γ)*f (chirpDifference i j l):=Finset.sum_le_sum hh
    _=x^(1+δ-γ)*(∑j∈S,f (chirpDifference i j l)):=by rw[Finset.mul_sum]
    _≤x^(1+δ-γ)*C:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw[←Finset.sum_image (fun j _ k _ h=>chirpDifference_injective i l h)]
      exact hfs.sum_le_tsum _ (fun z _=>hf0 z)
    _=_:=mul_comm _ _

/-- Exactly M-l distinct diagonal pairs occur, via the explicit
injection j↦(j+l,j) into the finite index square. A lower count is all
that constructive Fourier peaks require. -/
theorem actual_fejer_diagonal_card_lower {M l:ℕ}(hl:l≤M):
    M-l≤(Finset.univ.filter (fun p:Fin M×Fin M=>chirpDifference p.1 p.2 l=0)).card:=by
  let e:Fin (M-l)→Fin M×Fin M:=fun j=>(⟨j.val+l,by have h:=j.isLt;omega⟩,⟨j.val,by have h:=j.isLt;omega⟩)
  have he:Function.Injective e:=by
    intro j j' h
    exact Fin.ext (congrArg (fun p:Fin M×Fin M=>p.2.val) h)
  have hSub:Finset.univ.image e⊆Finset.univ.filter (fun p:Fin M×Fin M=>chirpDifference p.1 p.2 l=0):=by
    intro p hp
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    unfold chirpDifference e
    push_cast
    ring
  have hCard:=Finset.card_le_card hSub
  rwa[Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin] at hCard

theorem actual_fejer_zero_diagonal_card (M:ℕ):
    (Finset.univ.filter (fun p:Fin M×Fin M=>chirpDifference p.1 p.2 0=0)).card=M:=by
  let e:Fin M→Fin M×Fin M:=fun i=>(i,i)
  have he:Function.Injective e:=fun i j h=>congrArg Prod.fst h
  have hEq:Finset.univ.filter (fun p:Fin M×Fin M=>chirpDifference p.1 p.2 0=0)=Finset.univ.image e:=by
    ext p
    constructor
    · intro hp
      have hh:chirpDifference p.1 p.2 0=0:=(Finset.mem_filter.mp hp).2
      change (p.1.val:ℤ)-(p.2.val:ℤ)-(0:ℤ)=0 at hh
      have hEq:(p.1.val:ℤ)=(p.2.val:ℤ):=by linarith only [hh]
      have he:p.1=p.2:=Fin.ext (by exact_mod_cast hEq)
      exact Finset.mem_image.mpr ⟨p.1,Finset.mem_univ _,Prod.ext rfl he⟩
    · intro hp
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hp
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,by simp[chirpDifference,e]⟩
  rw[hEq,Finset.card_image_of_injective _ he,Finset.card_univ,Fintype.card_fin]

end
end R545.Actual
