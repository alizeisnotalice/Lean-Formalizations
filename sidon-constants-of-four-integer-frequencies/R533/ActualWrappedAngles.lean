module
public import R533.ActualAngleJensen
public import Mathlib.Algebra.Order.ToIntervalMod

@[expose] public section
namespace R533.Actual
open Real Finset Set
open scoped BigOperators
noncomputable section

def wrappedAngle (x:ℝ):ℝ:=toIocMod Real.two_pi_pos (-π) x

theorem wrappedAngle_mem (x:ℝ):wrappedAngle x∈Icc (-π) π :=by
  unfold wrappedAngle
  have h:=toIocMod_mem_Ioc Real.two_pi_pos (-π) x
  exact ⟨h.1.le,by linarith[h.2]⟩

theorem wrappedAngle_eq (x:ℝ):wrappedAngle x=x-(toIocDiv Real.two_pi_pos (-π) x:ℝ)*(2*π) :=by
  unfold wrappedAngle toIocMod
  rw[zsmul_eq_mul]

theorem cos_wrappedAngle (x:ℝ):cos (wrappedAngle x)=cos x :=by
  rw[wrappedAngle_eq]
  exact Real.cos_sub_int_mul_two_pi x _

def oddTurn (x:ℝ):Prop:=∃r:ℤ,x=π+(r:ℝ)*(2*π)

theorem oddTurn_abs_ge_pi {u:ℝ}(hu:oddTurn u):π≤|u|:=by
  obtain ⟨r,rfl⟩:=hu
  by_cases hr:0≤r
  · have hrR:0≤(r:ℝ):=by exact_mod_cast hr
    rw[abs_of_nonneg (by positivity)];nlinarith[Real.pi_pos]
  · have h1:r≤-1:=by omega
    have hR:(r:ℝ)≤-1:=by exact_mod_cast h1
    have hneg:π+(r:ℝ)*(2*π)≤0:=by nlinarith[Real.pi_pos]
    rw[abs_of_nonpos hneg]
    nlinarith[Real.pi_pos]

theorem wrapped_sum_oddTurn {l:ℕ}(x:Fin l→ℝ)(h:oddTurn (∑i,x i)):
    oddTurn (∑i,wrappedAngle (x i)):=by
  obtain ⟨r,hr⟩:=h
  let q:Fin l→ℤ:=fun i=>toIocDiv Real.two_pi_pos (-π) (x i)
  refine ⟨r-∑i,q i,?_⟩
  simp_rw[wrappedAngle_eq]
  rw[Finset.sum_sub_distrib,hr,←Finset.sum_mul]
  push_cast
  dsimp [q]
  ring

/-- The maximal cosine sum under a genuine odd-turn congruence.
Equality forces all canonical signed representatives to agree. -/
theorem angle_sum_cos_oddTurn {l:ℕ}(hl:4≤l)(x:Fin l→ℝ)
    (h:oddTurn (∑i,x i)):
    (∑i,cos (x i))≤(l:ℝ)*cos (π/l) ∧
    ((∑i,cos (x i))=(l:ℝ)*cos (π/l)→
      (∀i,wrappedAngle (x i)=π/l)∨(∀i,wrappedAngle (x i)= -(π/l))) :=by
  classical
  let w:Fin l→ℝ:=fun i=>wrappedAngle (x i)
  let u:Fin l→ℝ:=fun i=>|w i|
  let T:ℝ:=∑i,u i
  have hAbs:π≤|∑i,w i|:=oddTurn_abs_ge_pi (wrapped_sum_oddTurn x h)
  have hT:π≤T:=hAbs.trans (Finset.abs_sum_le_sum_abs _ _)
  have hTp:0<T:=Real.pi_pos.trans_le hT
  let y:Fin l→ℝ:=fun i=>(π/T)*u i
  have hy0 (i):0≤y i:=by unfold y u;positivity
  have hys:∑i,y i=π:=by
    unfold y
    rw[←Finset.mul_sum]
    change (π/T)*T=π
    field_simp
  have hu0 (i):0≤u i:=abs_nonneg _
  have huπ (i):u i≤π:=abs_le.mpr (wrappedAngle_mem (x i))
  have hyu (i):y i≤u i:=by
    have hq:π/T≤1:=(div_le_one hTp).mpr hT
    exact mul_le_of_le_one_left (hu0 i) hq
  have hCos (i):cos (x i)=cos (u i):=by
    unfold u w
    rw[Real.cos_abs,cos_wrappedAngle]
  have hComp (i):cos (u i)≤cos (y i):=Real.cos_le_cos_of_nonneg_of_le_pi (hy0 i) (huπ i) (hyu i)
  have hsum:(∑i,cos (x i))≤∑i,cos (y i):=Finset.sum_le_sum fun i _=>hCos i ▸ hComp i
  have H:=angle_sum_cos_simplex hl y hy0 hys
  refine ⟨hsum.trans H.1,fun hEq=>?_⟩
  have hyEq:(∑i,cos (y i))=(l:ℝ)*cos (π/l):=le_antisymm H.1 (hEq ▸ hsum)
  have hyConst:=H.2 hyEq
  have hCosSum:(∑i,(cos (y i)-cos (u i)))=0:=by
    rw[Finset.sum_sub_distrib]
    have he:(∑i,cos (u i))=∑i,cos (x i):=Finset.sum_congr rfl fun i _=>(hCos i).symm
    rw[he,hEq,hyEq,sub_self]
  have hpt (i):cos (y i)=cos (u i):=
    sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _=>sub_nonneg.mpr (hComp i))).mp hCosSum i (mem_univ _))
  have huConst (i):u i=π/l:=by
    rw[←hyConst i]
    by_contra! hne
    have hlt:=lt_of_le_of_ne (hyu i) (Ne.symm hne)
    exact (ne_of_gt (Real.cos_lt_cos_of_nonneg_of_le_pi (hy0 i) (huπ i) hlt)) (hpt i)
  have hTπ:T=π:=by
    unfold T; simp_rw[huConst]
    have hln:(l:ℝ)≠0:=by positivity
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hSumAbs:|∑i,w i|=π:=le_antisymm ((Finset.abs_sum_le_sum_abs _ _).trans_eq hTπ) hAbs
  by_cases hs:0≤∑i,w i
  · left
    rw[abs_of_nonneg hs] at hSumAbs
    have hz:(∑i,(u i-w i))=0:=by rw[sum_sub_distrib,hSumAbs]; exact sub_eq_zero.mpr hTπ
    intro i
    have hi:= (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>sub_nonneg.mpr (le_abs_self (w i)))).mp hz i (mem_univ _)
    exact (sub_eq_zero.mp hi).symm.trans (huConst i)
  · right
    rw[abs_of_nonpos (le_of_not_ge hs)] at hSumAbs
    have hz:(∑i,(u i+w i))=0:=by rw[sum_add_distrib]; change T+∑i,w i=0;linarith
    intro i
    have hi:= (Finset.sum_eq_zero_iff_of_nonneg (fun i _=>by linarith[neg_le_abs (w i)])).mp hz i (mem_univ _)
    change w i=_
    linarith[huConst i]
end
end R533.Actual
