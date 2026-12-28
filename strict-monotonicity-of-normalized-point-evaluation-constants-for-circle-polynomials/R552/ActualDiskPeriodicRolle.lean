module
public import R552.ActualDiskPhaseCount
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Data.Finset.Sort
@[expose] public section
noncomputable section
namespace R552
open Set Filter Function
open scoped Real

/-- Exact cyclic Rolle injection, including the interval crossing the angle
seam. Each finite subset yields an equal number of distinct derivative zeros
on the genuine circle. -/
theorem actual_disk_periodic_rolle {F G:ℂ→ℝ}
    (hc:Continuous (fun t:ℝ=>F (Circle.exp t:ℂ)))
    (hD:∀t:ℝ,HasDerivAt (fun u:ℝ=>F (Circle.exp u:ℂ)) (G (Circle.exp t:ℂ)) t)
    (k:ℕ):
    (k:ℕ∞)≤({z:ℂ|‖z‖=1∧F z=0}:Set ℂ).encard→
    (k:ℕ∞)≤({z:ℂ|‖z‖=1∧G z=0}:Set ℂ).encard:=by
  classical
  intro hk
  by_cases hk0:k=0
  · simp[hk0]
  have hpos:0<k:=Nat.pos_of_ne_zero hk0
  obtain ⟨x,hx,hxI⟩: ∃x:Fin k→ℂ,(∀i,x i∈({z:ℂ|‖z‖=1∧F z=0}:Set ℂ))∧Injective x :=by
    have H:=(Set.le_encard_iff_exists_fin_injective ({z:ℂ|‖z‖=1∧F z=0}:Set ℂ) k).mp hk
    obtain ⟨f,hf,hfr⟩:=H
    exact ⟨f,hf,hfr⟩
  let xc(i:Fin k):Circle:=⟨x i,mem_sphere_zero_iff_norm.mpr (hx i).1⟩
  let arg(i:Fin k):ℝ:=Complex.arg (xc i:ℂ)
  have hxC(i:Fin k):Circle.exp (arg i)=xc i:=Circle.exp_arg (xc i)
  have hArg:Injective arg:=by
    intro i j h
    apply hxI
    exact congrArg Subtype.val ((hxC i).symm.trans ((congrArg Circle.exp h).trans (hxC j)))
  let S:=Finset.univ.image arg
  have hS:S.card=k:=by rw [Finset.card_image_of_injective _ hArg,Finset.card_univ,Fintype.card_fin]
  let a:Fin k↪o ℝ:=S.orderEmbOfFin hS
  have ha(i:Fin k):∃j:Fin k,a i=arg j:=by
    have H:=S.orderEmbOfFin_mem hS i
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp H
    exact ⟨j,hj.symm⟩
  have ha0(i:Fin k):-Real.pi<a i:=by obtain ⟨j,hj⟩:=ha i;rw[hj];exact Complex.neg_pi_lt_arg _
  have ha1(i:Fin k):a i≤Real.pi:=by obtain ⟨j,hj⟩:=ha i;rw[hj];exact Complex.arg_le_pi _
  have haF(i:Fin k):F (Circle.exp (a i):ℂ)=0:=by
    obtain ⟨j,hj⟩:=ha i
    rw[hj,hxC]
    exact (hx j).2
  let z₀:Fin k:=⟨0,hpos⟩
  let next(i:Fin k):ℝ:=if hi:i.val+1<k then a ⟨i.val+1,hi⟩ else a z₀+2*Real.pi
  have hnext(i:Fin k):a i<next i:=by
    unfold next
    split
    · exact a.strictMono (show i < (⟨i.val+1,by assumption⟩:Fin k) from by change i.val < i.val+1;omega)
    · have H:=ha0 z₀
      linarith[ha1 i]
  have hnextF(i:Fin k):F (Circle.exp (next i):ℂ)=0:=by
    unfold next
    split
    · exact haF _
    · rw[Circle.exp_add_two_pi]
      exact haF _
  have hbetween(i:Fin k):∃b∈Ioo (a i) (next i),G (Circle.exp b:ℂ)=0:=
    exists_hasDerivAt_eq_zero (hnext i) hc.continuousOn ((haF i).trans (hnextF i).symm)
       (fun t _=>hD t)
  choose b hb hG using hbetween
  have hborder(i:Fin k):b i∈Ico (a z₀) (a z₀+2*Real.pi):=by
    refine ⟨(a.monotone (show z₀ ≤ i from by change 0 ≤ i.val;omega)).trans (hb i).1.le,?_⟩
    apply (hb i).2.trans_le
    unfold next
    split
    · have H:=ha0 z₀
      linarith[ha1 ⟨i.val+1,by assumption⟩]
    · exact le_rfl
  have hbI:StrictMono b:=by
    intro i j hij
    have hj:i.val+1<k:=lt_of_le_of_lt (by exact hij) j.isLt
    have hN:next i≤a j:=by
      unfold next
      rw[dif_pos hj]
      exact a.monotone (by change i.val+1≤j.val;exact hij)
    exact ((hb i).2.trans_le hN).trans (hb j).1
  let y(i:Fin k):ℂ:=Circle.exp (b i)
  have hyI:Injective y:=by
    intro i j h
    apply hbI.injective
    exact Circle.exp_injOn_Ico (by ring_nf;exact le_rfl) (hborder i) (hborder j) (Circle.ext h)
  have hyR:range y⊆{z:ℂ|‖z‖=1∧G z=0}:=by
    rintro z ⟨i,rfl⟩
    exact ⟨Circle.norm_coe _,hG i⟩
  have H:=Set.encard_le_encard hyR
  rwa [hyI.encard_range,ENat.card_eq_coe_fintype_card,Fintype.card_fin] at H

theorem actual_disk_periodic_rolle_le {F G:ℂ→ℝ}
    (hc:Continuous (fun t:ℝ=>F (Circle.exp t:ℂ)))
    (hD:∀t:ℝ,HasDerivAt (fun u:ℝ=>F (Circle.exp u:ℂ)) (G (Circle.exp t:ℂ)) t)
    (N:ℕ)(hBound:({z:ℂ|‖z‖=1∧G z=0}:Set ℂ).encard≤N):
    ({z:ℂ|‖z‖=1∧F z=0}:Set ℂ).encard≤N:=by
  by_contra! h
  have h':((N+1:ℕ):ℕ∞)≤({z:ℂ|‖z‖=1∧F z=0}:Set ℂ).encard:=by
    exact (ENat.add_one_le_iff (by simp)).mpr h
  have H:((N+1:ℕ):ℕ∞)≤(N:ℕ∞):=(actual_disk_periodic_rolle hc hD (N+1) h').trans hBound
  exact (by exact_mod_cast H : N+1≤N).not_gt (by omega)
end R552
