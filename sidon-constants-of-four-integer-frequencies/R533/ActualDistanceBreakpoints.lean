module
public import R533.ActualFourMinors

@[expose] public section
namespace R533.Actual
open Real Finset Set Filter
open scoped BigOperators Topology
noncomputable section

theorem rowDistance_min_breakpoint {m:ℕ}(k b:Fin m→ℤ)(hk:∃j,k j≠0):
    ∃i:Fin m,k i≠0∧rowDistance k b ((b i:ℝ)/(k i:ℝ))=transverseDistance k b:=by
  classical
  obtain ⟨lam₀,hmin⟩:=rowDistance_minimum k b hk
  have hD:rowDistance k b lam₀=transverseDistance k b:=hmin.csInf_eq.symm
  let S:Set ℝ:={lam|rowDistance k b lam=transverseDistance k b}
  have hS:S.Nonempty:=⟨lam₀,hD⟩
  have hc:Continuous (rowDistance k b):=by unfold rowDistance;fun_prop
  have hClosed:IsClosed S:=isClosed_eq hc continuous_const
  obtain ⟨j,hj⟩:=hk
  have hj':0< |(k j:ℝ)|:=abs_pos.mpr (by exact_mod_cast hj)
  let R:ℝ:=(transverseDistance k b+|(b j:ℝ)|+1)/|(k j:ℝ)|
  have hIn:S⊆Icc (-R) R:=by
    intro lam hlam
    change rowDistance k b lam=transverseDistance k b at hlam
    have h1:|lam*(k j:ℝ)|≤|(b j:ℝ)-lam*(k j:ℝ)|+|(b j:ℝ)|:=by
      calc
        _=|(b j:ℝ)-((b j:ℝ)-lam*(k j:ℝ))|:=by ring_nf
        _≤|(b j:ℝ)|+|(b j:ℝ)-lam*(k j:ℝ)|:=abs_sub _ _
        _=_:=by ring
    rw[abs_mul] at h1
    have h2:|(b j:ℝ)-lam*(k j:ℝ)|≤rowDistance k b lam:=
      Finset.single_le_sum (f:=fun i=>|(b i:ℝ)-lam*(k i:ℝ)|) (fun _ _=>abs_nonneg _) (Finset.mem_univ j)
    rw[hlam] at h2
    apply abs_le.mp
    apply (le_div_iff₀ hj').2
    linarith
  have hComp:IsCompact S:=isCompact_Icc.of_isClosed_subset hClosed hIn
  obtain ⟨lam,hlam,hmax⟩:=hComp.exists_isMaxOn hS continuous_id.continuousOn
  change rowDistance k b lam=transverseDistance k b at hlam
  let r:Fin m→ℝ:=fun i=>(b i:ℝ)-lam*(k i:ℝ)
  by_contra! hB
  have hzero(i:Fin m)(hi:r i=0):k i=0:=by
    by_contra hne
    have hne':(k i:ℝ)≠0:=by exact_mod_cast hne
    have he:lam=(b i:ℝ)/(k i:ℝ):=(eq_div_iff hne').2 (by unfold r at hi;linarith)
    exact hB i hne (he ▸ hlam)
  let T:ℝ:=∑i,if r i=0 then 0 else (k i:ℝ)*(if 0<r i then 1 else -1)
  let K:ℝ:=∑i,if r i=0 then |(k i:ℝ)| else 0
  have hK:K=0:=by
    unfold K
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi:r i=0
    · simp[hi,hzero i hi]
    · simp[hi]
  have hS':|T|≤K:=min_rowDistance_sign_slopes k b lam fun u=>by
    rw[hlam,←hD]
    exact hmin.2 ⟨u,rfl⟩
  have hT:T=0:=abs_eq_zero.mp (le_antisymm (hK ▸ hS') (abs_nonneg _))
  have hLoc:∀ᶠ h:ℝ in 𝓝 0,∀i:Fin m,
      |r i-h*(k i:ℝ)|=|r i|-h*(if r i=0 then 0 else (k i:ℝ)*(if 0<r i then 1 else -1)):=by
    rw[Filter.eventually_all]
    intro i
    by_cases hi:r i=0
    · filter_upwards [] with h
      simp[hi,hzero i hi]
    · filter_upwards [rowDistance_local_abs (k:=(k i:ℝ)) hi] with h hh
      simp[hi,hh] <;> ring
  have hEq:∀ᶠ h:ℝ in 𝓝 0,rowDistance k b (lam+h)=transverseDistance k b:=by
    filter_upwards [hLoc] with h hh
    have HF(i:Fin m):(b i:ℝ)-(lam+h)*(k i:ℝ)=r i-h*(k i:ℝ):=by unfold r;ring
    unfold rowDistance
    simp_rw[HF,hh,Finset.sum_sub_distrib,←Finset.mul_sum]
    change rowDistance k b lam-h*T=_
    rw[hlam,hT,mul_zero,sub_zero]
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp hEq
  have he:ε/2∈Metric.ball (0:ℝ) ε:=by
    rw[Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)];linarith
  have hZ:lam+ε/2∈S:=hball he
  have H:=hmax hZ
  change lam+ε/2≤lam at H
  linarith

theorem rowDistance_breakpoint_formula {m:ℕ}(k b:Fin m→ℤ)(i:Fin m)(hi:k i≠0):
    rowDistance k b ((b i:ℝ)/(k i:ℝ))=
      (∑j,((pairMinor k b i j).natAbs:ℝ))/|(k i:ℝ)|:=by
  have hi':(k i:ℝ)≠0:=by exact_mod_cast hi
  unfold rowDistance
  rw[Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  rw[show (b j:ℝ)-(b i:ℝ)/(k i:ℝ)*(k j:ℝ)=((pairMinor k b i j:ℤ):ℝ)/(k i:ℝ) by
    unfold pairMinor;push_cast;field_simp <;> ring,abs_div,←natAbs_real]

theorem pairMinor_swap {m:ℕ}(k b:Fin m→ℤ)(i j:Fin m):
    (pairMinor k b i j).natAbs=(pairMinor k b j i).natAbs:=by
  rw[show pairMinor k b i j= -pairMinor k b j i by unfold pairMinor;ring,Int.natAbs_neg]

def complementDiameter (A B H:ℕ)(i:Fin 4):ℕ:=![H-A,H,H,B] i

theorem normalized_minor_row_sum {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(h:affineBasis (fourTuple A B H) k b)(i:Fin 4):
    ∑j,(pairMinor k b i j).natAbs=2*complementDiameter A B H i:=by
  obtain ⟨h01,h02,h03,h12,h13,h23⟩:=normalized_four_abs_minors hn h
  have h0(j:Fin 4):pairMinor k b j j=0:=by simp[pairMinor]
  have hAB:=hn.2.1
  have hBH:=hn.2.2.1
  fin_cases i <;> simp[Fin.sum_univ_four,h0,complementDiameter,
    h01,h02,h03,h12,h13,h23,pairMinor_swap k b 1 0,pairMinor_swap k b 2 0,
    pairMinor_swap k b 2 1,pairMinor_swap k b 3 0,pairMinor_swap k b 3 1,pairMinor_swap k b 3 2] <;> omega

theorem normalized_D_formula {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(h:affineBasis (fourTuple A B H) k b):
    IsLeast {d:ℝ|∃i:Fin 4,k i≠0∧d=2*(complementDiameter A B H i:ℝ)/|(k i:ℝ)|}
      (transverseDistance k b):=by
  obtain ⟨i,hi,hEq⟩:=rowDistance_min_breakpoint k b (affineBasis_first_nonzero h)
  obtain ⟨lam,hmin⟩:=rowDistance_minimum k b (affineBasis_first_nonzero h)
  have hD:rowDistance k b lam=transverseDistance k b:=hmin.csInf_eq.symm
  have HF(j:Fin 4)(hj:k j≠0):rowDistance k b ((b j:ℝ)/(k j:ℝ))=
      2*(complementDiameter A B H j:ℝ)/|(k j:ℝ)|:=by
    rw[rowDistance_breakpoint_formula k b j hj]
    exact congrArg (fun n:ℝ=>n/|(k j:ℝ)|) (by exact_mod_cast normalized_minor_row_sum hn h j)
  refine ⟨⟨i,hi,?_⟩,?_⟩
  · rw[←hEq,HF i hi]
  · rintro d ⟨j,hj,rfl⟩
    rw[←HF j hj,←hD]
    exact hmin.2 ⟨_,rfl⟩

theorem normalized_D_upper {A B H:ℕ}(hn:normalizedTuple A B H)
    {k b:Fin 4→ℤ}(h:affineBasis (fourTuple A B H) k b):
    transverseDistance k b≤2*(H:ℝ):=by
  obtain ⟨i,hi⟩:=affineBasis_first_nonzero h
  have hD:transverseDistance k b≤2*(complementDiameter A B H i:ℝ)/|(k i:ℝ)|:=
    (normalized_D_formula hn h).2 ⟨i,hi,rfl⟩
  have hdi:complementDiameter A B H i≤H:=by
    have hBH:=hn.2.2.1
    fin_cases i <;> simp[complementDiameter] <;> omega
  have hden:1≤|(k i:ℝ)|:=by
    rw[←natAbs_real]
    exact_mod_cast (show 1≤(k i).natAbs by omega)
  exact hD.trans ((div_le_self (by positivity) hden).trans (by exact_mod_cast Nat.mul_le_mul_left 2 hdi))
end
end R533.Actual
