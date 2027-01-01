module
public import R604.HelperPlanePluckerIdentities
public import R604.HelperPlaneZariskiChart
@[expose] public section
namespace R604
open Set Matrix MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

theorem actualPlucker_noninjective_zero {n d:ℕ}(J:Matrix (Fin n) (Fin d) ℝ)
    (t:Fin d→Fin n)(ht:¬Function.Injective t):actualPlucker J t=0:=by
  obtain ⟨i,j,hEq,hij⟩:=Function.not_injective_iff.mp ht
  unfold actualPlucker
  apply Matrix.det_zero_of_row_eq hij
  funext l
  simp [hEq]

theorem actual_zariski_plucker_repeated_zero {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    {q:Ambient (pluckerCount n d)}(hq:q∈actualSlopeProjectiveZariski e s)
    (t:Fin d→Fin n)(ht:¬Function.Injective t):
    q (pluckerIndex n d t)=0:=by
  unfold actualSlopeProjectiveZariski at hq
  rw [actualProjectiveZariskiCone_eq (actualSlopePluckerCone_cone e s)] at hq
  have H:=hq (X (pluckerIndex n d t)) (by
    rintro _ ⟨z,hz,r,rfl⟩
    simp [saEval,PiLp.smul_apply,actualPluckerVector_coord,actualPlucker_noninjective_zero _ t ht])
  simpa [saEval] using H

theorem actual_zariski_plucker_pivot_matrix {n d k:ℕ}(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    (b:Fin d↪Fin n){q:Ambient (pluckerCount n d)}(hq:q∈actualSlopeProjectiveZariski e s)
    (hb:q (pluckerIndex n d b)=1): (pluckerChartMatrix b q).submatrix b id=1:=by
  ext i j
  change q (pluckerIndex n d (Function.update b j (b i)))=(1:Matrix (Fin d) (Fin d) ℝ) i j
  by_cases hij:i=j
  · subst j; simp [Function.update_eq_self,hb]
  · have hN:¬Function.Injective (Function.update b j (b i)):=by
      intro H
      apply hij
      apply H
      simp [hij]
    rw [actual_zariski_plucker_repeated_zero e s hq _ hN]
    simp [Matrix.one_apply,hij]

theorem actual_zariski_plucker_real_point {n d k:ℕ}(hd:0<d)(e:Fin d↪Fin n)(s:Fin k↪Fin d×Fin n)
    {q:Ambient (pluckerCount n d)}(hq:q∈actualSlopeProjectiveZariski e s)(hq0:q≠0):
    ∃b:Fin d↪Fin n,∃P:PlaneMatrix n,∃r:ℝ,r≠0∧
      P∈actualPlanePluckerChartCarrier (actualSlopeProjectiveZariski e s) b ∧
      ∃J:Matrix (Fin n) (Fin d) ℝ,ActualPlaneGraphChart P b J∧q=r•actualPluckerVector J:=by
  have hex:∃i:Fin (pluckerCount n d),q i≠0:=by
    by_contra! H
    apply hq0;ext i;exact H i
  obtain ⟨i,hi⟩:=hex
  have hNon:(Finset.univ:Finset (Fin (pluckerCount n d))).Nonempty:=⟨i,Finset.mem_univ _⟩
  obtain ⟨l,hl,hMax⟩:=Finset.exists_max_image Finset.univ (fun i:Fin (pluckerCount n d)=>|q i|) hNon
  have hL:q l≠0:=by
    intro h
    have H:=hMax i (Finset.mem_univ _)
    rw [h,abs_zero] at H
    exact hi (abs_eq_zero.mp (le_antisymm H (abs_nonneg _)))
  let t:Fin d→Fin n:=(pluckerIndex n d).symm l
  have hT:pluckerIndex n d t=l:=Equiv.apply_symm_apply _ _
  have hInj:Function.Injective t:=by
    by_contra H
    have h0:=actual_zariski_plucker_repeated_zero e s hq t H
    rw [hT] at h0
    exact hL h0
  let b:Fin d↪Fin n:=⟨t,hInj⟩
  let v:Ambient (pluckerCount n d):=(q l)⁻¹•q
  have hv:v∈actualSlopeProjectiveZariski e s:=(actualSlopeProjectiveZariski_spec e s).2.1 q hq _
  have hb:v (pluckerIndex n d b)=1:=by
    change (q l)⁻¹*q (pluckerIndex n d t)=1
    rw [hT,inv_mul_cancel₀ hL]
  have hBound:∀j:Fin (pluckerCount n d),|v j|≤1:=by
    intro j
    change |(q l)⁻¹*q j|≤1
    rw [abs_mul,abs_inv,←div_eq_inv_mul,div_le_one (abs_pos.mpr hL)]
    exact hMax j (Finset.mem_univ _)
  let J:=pluckerChartMatrix b v
  obtain ⟨P,hP,hJ⟩:=actual_graph_projection_exists b J
    (actual_zariski_plucker_pivot_matrix e s b hv hb) (fun i j=>hBound _)
  have hRec:=actual_zariski_plucker_reconstruction hd e s b hv hb
  refine ⟨b,P,q l,hL,⟨v,⟨hv,hb⟩,hRec,hP,hJ⟩,J,hJ,?_⟩
  rw [←hRec]
  change q=q l•((q l)⁻¹•q)
  rw [smul_smul,mul_inv_cancel₀ hL,one_smul]

end
end R604
