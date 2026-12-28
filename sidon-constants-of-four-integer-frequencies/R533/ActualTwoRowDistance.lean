module
public import R533.ActualSidonPhaseMinimax

@[expose] public section
namespace R533.Actual
open Real Finset Set Filter
open scoped BigOperators Topology
noncomputable section

def rowDistance {m:ℕ}(k b:Fin m→ℤ)(lam:ℝ):ℝ:=∑i,|(b i:ℝ)-lam*(k i:ℝ)|
def transverseDistance {m:ℕ}(k b:Fin m→ℤ):ℝ:=sInf (range (rowDistance k b))

theorem rowDistance_minimum {m:ℕ}(k b:Fin m→ℤ)(hk:∃j,k j≠0):
    ∃lam:ℝ,IsLeast (range (rowDistance k b)) (rowDistance k b lam):=by
  obtain ⟨j,hj⟩:=hk
  have hj':0< |(k j:ℝ)|:=abs_pos.mpr (by exact_mod_cast hj)
  let R:ℝ:=(rowDistance k b 0+|(b j:ℝ)|+1)/|(k j:ℝ)|
  have h0:0≤rowDistance k b 0:=Finset.sum_nonneg fun _ _=>abs_nonneg _
  have hR:0<R:=by unfold R;positivity
  have HC:Continuous (rowDistance k b):=by unfold rowDistance;fun_prop
  obtain ⟨lam,hlam,hMin⟩:=isCompact_Icc.exists_isMinOn
    (show (Icc (-R) R).Nonempty from ⟨0,by constructor <;> linarith⟩) HC.continuousOn
  refine ⟨lam,⟨⟨lam,rfl⟩,?_⟩⟩
  rintro y ⟨u,rfl⟩
  by_cases hu:u∈Icc (-R) R
  · exact hMin hu
  · have hbig:R< |u|:=by
      by_contra! h
      exact hu (abs_le.mp h)
    have he:= (div_lt_iff₀ hj').mp hbig
    have hjBound:|u*(k j:ℝ)|≤|(b j:ℝ)-u*(k j:ℝ)|+|(b j:ℝ)|:=by
      calc
        _=|(b j:ℝ)-((b j:ℝ)-u*(k j:ℝ))|:=by ring_nf
        _≤|(b j:ℝ)|+|(b j:ℝ)-u*(k j:ℝ)|:=abs_sub _ _
        _=_:=by ring
    rw[abs_mul] at hjBound
    have hsum:|(b j:ℝ)-u*(k j:ℝ)|≤rowDistance k b u:=
      Finset.single_le_sum (f:=fun i=>|(b i:ℝ)-u*(k i:ℝ)|) (fun _ _=>abs_nonneg _) (Finset.mem_univ j)
    exact (hMin (show 0∈Icc (-R) R by constructor <;> linarith)).trans (by linarith)

theorem realSignValue_cases {x:ℝ}(hx:x≠0):(if 0<x then (1:ℝ) else -1)*x=|x|:=by
  by_cases h:0<x
  · simp[h,abs_of_pos h]
  · simp[h,abs_of_nonpos (le_of_not_gt h)]

theorem rowDistance_local_abs {r k:ℝ}(hr:r≠0):
    ∀ᶠ h:ℝ in 𝓝 0, |r-h*k|=|r|-h*k*(if 0<r then 1 else -1):=by
  by_cases hr':0<r
  · have hC:Continuous (fun h:ℝ=>r-h*k):=by fun_prop
    have H:∀ᶠ h:ℝ in 𝓝 0,0<r-h*k:=(hC.continuousAt.eventually (lt_mem_nhds (show (0:ℝ)<r-0*k by simpa using hr')))
    filter_upwards [H] with h hh
    simp[hr',abs_of_pos hr',abs_of_pos hh]
  · have hneg:r<0:=lt_of_le_of_ne (le_of_not_gt hr') hr
    have hC:Continuous (fun h:ℝ=>r-h*k):=by fun_prop
    have H:∀ᶠ h:ℝ in 𝓝 0,r-h*k<0:=(hC.continuousAt.eventually (gt_mem_nhds (show r-0*k<(0:ℝ) by simpa using hneg)))
    filter_upwards [H] with h hh
    rw[if_neg hr',abs_of_neg hneg,abs_of_neg hh]
    ring

theorem min_rowDistance_sign_slopes {m:ℕ}(k b:Fin m→ℤ)(lam:ℝ)
    (hmin:∀u,rowDistance k b lam≤rowDistance k b u):
    let r:Fin m→ℝ:=fun i=>(b i:ℝ)-lam*(k i:ℝ)
    let S:ℝ:=∑i,if r i=0 then 0 else (k i:ℝ)*(if 0<r i then 1 else -1)
    let K:ℝ:=∑i,if r i=0 then |(k i:ℝ)| else 0
    |S|≤K:=by
  classical
  dsimp only
  let r:Fin m→ℝ:=fun i=>(b i:ℝ)-lam*(k i:ℝ)
  let S:ℝ:=∑i,if r i=0 then 0 else (k i:ℝ)*(if 0<r i then 1 else -1)
  let K:ℝ:=∑i,if r i=0 then |(k i:ℝ)| else 0
  change |S|≤K
  have hLoc:∀ᶠ h:ℝ in 𝓝 0,∀i:Fin m,
      |r i-h*(k i:ℝ)|=|r i|-h*(if r i=0 then 0 else (k i:ℝ)*(if 0<r i then 1 else -1))+
        |h| *(if r i=0 then |(k i:ℝ)| else 0):=by
    rw[Filter.eventually_all]
    intro i
    by_cases hi:r i=0
    · filter_upwards [] with h
      simp[hi,abs_mul]
    · filter_upwards [rowDistance_local_abs (k:=(k i:ℝ)) hi] with h hh
      simp[hi,hh] <;> ring
  have hEq:∀ᶠ h:ℝ in 𝓝 0,rowDistance k b (lam+h)=rowDistance k b lam-h*S+|h| *K:=by
    filter_upwards [hLoc] with h hh
    unfold rowDistance S K
    have HF(i:Fin m):(b i:ℝ)-(lam+h)*(k i:ℝ)=r i-h*(k i:ℝ):=by unfold r;ring
    simp_rw[HF,hh,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]
    rfl
  obtain ⟨ε,hε,hεball⟩:=Metric.mem_nhds_iff.mp hEq
  have hp:ε/2∈Metric.ball (0:ℝ) ε:=by
    rw[Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
    linarith
  have hn:-(ε/2)∈Metric.ball (0:ℝ) ε:=by
    rw[Metric.mem_ball,Real.dist_eq,sub_zero,abs_neg,abs_of_nonneg (by positivity)]
    linarith
  have H₁:=hεball hp
  have H₂:=hεball hn
  have L₁:=hmin (lam+ε/2)
  have L₂:=hmin (lam+ -(ε/2))
  simp only[Set.mem_setOf_eq] at H₁ H₂
  have hε':0<ε/2:=by positivity
  rw[abs_of_nonneg hε'.le] at H₁
  rw[abs_neg,abs_of_nonneg hε'.le] at H₂
  have hS:S≤K:=by
    by_contra! h
    nlinarith[mul_pos hε' (sub_pos.mpr h)]
  have hS':-K≤S:=by
    by_contra! h
    nlinarith[mul_pos hε' (sub_pos.mpr h)]
  exact abs_le.mpr ⟨hS',hS⟩

theorem transverseDistance_dual {m:ℕ}(k b:Fin m→ℤ)(hk:∃j,k j≠0):
    ∃lam:ℝ,∃v:Fin m→ℝ,rowDistance k b lam=transverseDistance k b∧
      relationDot k v=0∧(∀i,|v i|≤1)∧relationDot b v=transverseDistance k b:=by
  classical
  obtain ⟨lam,hmin⟩:=rowDistance_minimum k b hk
  let r:Fin m→ℝ:=fun i=>(b i:ℝ)-lam*(k i:ℝ)
  let S:ℝ:=∑i,if r i=0 then 0 else (k i:ℝ)*(if 0<r i then 1 else -1)
  let K:ℝ:=∑i,if r i=0 then |(k i:ℝ)| else 0
  have hK:0≤K:=Finset.sum_nonneg fun i _=>by split_ifs <;> positivity
  have hS:|S|≤K:=min_rowDistance_sign_slopes k b lam (fun u=>hmin.2 ⟨u,rfl⟩)
  let v:Fin m→ℝ:=fun i=>if r i=0 then -(S/K)*angleSign (k i) else if 0<r i then 1 else -1
  have hv(i:Fin m):|v i|≤1:=by
    unfold v
    split_ifs with hi hpos
    · rw[abs_mul,abs_neg,abs_div,abs_of_nonneg hK]
      by_cases h0:K=0
      · simp[h0]
      · calc
          _≤1*1:=mul_le_mul ((div_le_one (lt_of_le_of_ne hK (Ne.symm h0))).2 hS) (angleSign_abs_le _) (abs_nonneg _) (by norm_num)
          _=1:=by norm_num
    · norm_num
    · norm_num
  have hkV:relationDot k v=0:=by
    unfold relationDot v
    have he(i:Fin m):(k i:ℝ)*(if r i=0 then -(S/K)*angleSign (k i) else if 0<r i then 1 else -1)=
      (if r i=0 then 0 else (k i:ℝ)*(if 0<r i then 1 else -1))+
      (-(S/K))*(if r i=0 then |(k i:ℝ)| else 0):=by
      split_ifs with H
      · rw[show (k i:ℝ)*(-(S/K)*angleSign (k i))=-(S/K)*((k i:ℝ)*angleSign (k i)) by ring,angleSign_mul,natAbs_real]
        ring
      · ring
      · ring
    simp_rw[he,Finset.sum_add_distrib,←Finset.mul_sum]
    change S+-(S/K)*K=0
    by_cases h0:K=0
    · have hs:S=0:=abs_eq_zero.mp (le_antisymm (h0 ▸ hS) (abs_nonneg _))
      simp[h0,hs]
    · field_simp
      ring
  have hrV:∑i,r i*v i=rowDistance k b lam:=by
    apply Finset.sum_congr rfl
    intro i _
    change r i*v i=|r i|
    by_cases hi:r i=0
    · simp[hi]
    · rw[show v i=(if 0<r i then 1 else -1) by simp[v,hi],mul_comm]
      exact realSignValue_cases hi
  have hBV:relationDot b v=rowDistance k b lam:=by
    unfold relationDot at *
    unfold r at hrV
    simp_rw[sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,hkV,mul_zero,sub_zero] at hrV
    exact hrV
  have hD:rowDistance k b lam=transverseDistance k b:=hmin.csInf_eq.symm
  exact ⟨lam,v,hD,hkV,hv,hBV.trans hD⟩

theorem transverseDistance_dual_upper {m:ℕ}(k b:Fin m→ℤ)(hk:∃j,k j≠0)
    (v:Fin m→ℝ)(hkv:relationDot k v=0)(hv:∀i,|v i|≤1):
    relationDot b v≤transverseDistance k b:=by
  obtain ⟨lam,_,hD,_,_,_⟩:=transverseDistance_dual k b hk
  rw[←hD]
  have hEq:relationDot b v=∑i,((b i:ℝ)-lam*(k i:ℝ))*v i:=by
    unfold relationDot at *
    simp_rw[sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,hkv,mul_zero,sub_zero]
  rw[hEq]
  apply Finset.sum_le_sum
  intro i _
  calc
    _≤|((b i:ℝ)-lam*(k i:ℝ))*v i|:=le_abs_self _
    _≤_:=by rw[abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (hv i)
end
end R533.Actual
