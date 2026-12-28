module
public import R533.ActualLPParseval
public import R533.ActualTwoRowTaylor

@[expose] public section
namespace R533.Actual
open Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section
set_option maxHeartbeats 1200000

theorem cosine_taylor_along_max {m:ℕ}(w θ v:Fin m→ℝ)(hw:∀i,0≤w i)
    {K:ℝ}(hK:0≤K)(hv:∀i,|v i|≤K)
    (hMax:∀t:ℝ,cosineWeight w (fun i=>θ i+t*v i)≤cosineWeight w θ):
    cosineWeight w θ-(K^2/2)*(∑i,w i)≤cosineWeight w (fun i=>θ i+v i):=by
  let F:=fun t:ℝ=>cosineWeight w (fun i=>θ i+t*v i)
  have hd:HasDerivAt F (∑i,-(w i*sin (θ i)*v i)) 0:=by
    unfold F cosineWeight
    apply HasDerivAt.fun_sum
    intro i _
    have H:=((Real.hasDerivAt_cos (θ i+0*v i)).comp 0 (((hasDerivAt_id 0).mul_const (v i)).const_add (θ i))).const_mul (w i)
    simp only[zero_mul,add_zero,id_eq,one_mul] at H
    convert H using 1
    · funext y;simp[Function.comp_def] <;> ring
    · ring
  have hlocal:IsLocalMax F 0:=Filter.Eventually.of_forall fun t=>by simpa[F] using hMax t
  have hz:=hlocal.hasDerivAt_eq_zero hd
  rw[Finset.sum_neg_distrib,neg_eq_zero] at hz
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul_of_nonneg_left (cos_taylor_lower (θ i) (v i)) (hw i))
  simp only[mul_sub,Finset.sum_sub_distrib] at H
  have hLin:(∑i,w i*(v i*sin (θ i)))=0:=by
    convert hz using 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw[hLin,sub_zero] at H
  have hQ:∑i,w i*((v i)^2/2)≤K^2/2*(∑i,w i):=by
    calc
      _≤∑i,w i*(K^2/2):=by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hw i)
        have H:=pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
        rw[sq_abs] at H
        linarith
      _=_:=by rw[mul_comm,Finset.sum_mul]
  unfold cosineWeight
  linarith

def rationalLPFeasible (n:Fin 4→ℤ)(N:ℕ)(a:Fin 4→ℂ):Prop:=
  ∀z∈rationalLPGrid N,∀ω∈rationalLPGrid N,(ω*evalLaurent n a z).re≤1

theorem actual_circle_norm_LP_feasible {A B H N:ℕ}(hn:normalizedTuple A B H)(hN:H+1<N)
    (a:Fin 4→ℂ)(ha:rationalLPFeasible (fourTuple A B H) N a):
    (1-((H:ℝ)+1)^2/(N:ℝ)^2)*circleNorm (fourTuple A B H) a≤1:=by
  let n:=fourTuple A B H
  let M:=circleNorm n a
  have hN':0<N:=by omega
  have hNr:0<(N:ℝ):=by exact_mod_cast hN'
  obtain ⟨z,hz,hzM⟩:=circleNorm_attain n a
  obtain ⟨t,rfl⟩:=cis_represent hz
  obtain ⟨s,hs⟩:=rotate_to_real (evalLaurent n a (cis t))
  have hMreal:(cis s*evalLaurent n a (cis t)).re=M:=by rw[hs,Complex.ofReal_re,hzM]
  obtain ⟨δz,hδz,hZ⟩:=rationalLPGrid_angular hN' (cis_norm t)
  obtain ⟨δω,hδω,hW⟩:=rationalLPGrid_angular hN' (cis_norm s)
  let θ:Fin 4→ℝ:=fun i=>(a i).arg+s+(n i:ℝ)*t
  let v:Fin 4→ℝ:=fun i=>δω+(n i:ℝ)*δz
  let w:Fin 4→ℝ:=fun i=>‖a i‖
  let K:ℝ:=((H:ℝ)+1)/N
  have hK:0≤K:=by unfold K;positivity
  have hV(i:Fin 4):|v i|≤K:=by
    have hA:=hn.2.1
    have hB:=hn.2.2.1
    have hni:|(n i:ℝ)|≤H:=by
      fin_cases i <;> simp[n,fourTuple] <;> omega
    unfold v
    calc
      _≤|δω|+|(n i:ℝ)*δz|:=abs_add_le ..
      _≤1/(N:ℝ)+(H:ℝ)*(1/(N:ℝ)):=by
        rw[abs_mul]
        exact add_le_add hδω (mul_le_mul hni hδz (abs_nonneg _) (by positivity))
      _=K:=by unfold K;ring
  have hθ:cosineWeight w θ=M:=by
    rw[←hMreal,cis_mul_laurent_re]
    rfl
  have hMax(u:ℝ):cosineWeight w (fun i=>θ i+u*v i)≤cosineWeight w θ:=by
    rw[hθ]
    have hEq:cosineWeight w (fun i=>θ i+u*v i)=
      (cis (s+u*δω)*evalLaurent n a (cis (t+u*δz))).re:=by
      rw[cis_mul_laurent_re]
      unfold cosineWeight w θ v
      apply Finset.sum_congr rfl
      intro i _
      congr 2
      ring
    rw[hEq]
    calc
      _≤‖cis (s+u*δω)*evalLaurent n a (cis (t+u*δz))‖:=Complex.re_le_norm _
      _=‖evalLaurent n a (cis (t+u*δz))‖:=by rw[norm_mul,cis_norm,one_mul]
      _≤M:=circleNorm_bound n a _ (cis_norm _)
  have hTaylor:=cosine_taylor_along_max w θ v (fun i=>norm_nonneg _) hK hV hMax
  rw[hθ] at hTaylor
  have hBound:cosineWeight w (fun i=>θ i+v i)≤1:=by
    have hEq:cosineWeight w (fun i=>θ i+v i)=
      ((cis s*cis δω)*evalLaurent n a (cis t*cis δz)).re:=by
      rw[←cis_add,←cis_add,cis_mul_laurent_re]
      unfold cosineWeight w θ v
      apply Finset.sum_congr rfl
      intro i _
      congr 2
      ring
    rw[hEq]
    exact ha _ hZ _ hW
  have hMass:∑i,w i≤2*M:=actual_four_mass_le_two_norm n (fourTuple_injective hn.1 hn.2.1 hn.2.2.1) a
  have hP:=mul_le_mul_of_nonneg_left hMass (show 0≤K^2/2 by positivity)
  have hh:M-K^2*M≤1:=by nlinarith
  have hEq:K^2=((H:ℝ)+1)^2/(N:ℝ)^2:=by unfold K;rw[div_pow]
  rw[hEq] at hh
  change (1-((H:ℝ)+1)^2/(N:ℝ)^2)*M≤1
  linarith

end
end R533.Actual
