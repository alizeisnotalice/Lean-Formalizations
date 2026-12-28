module
public import R533.ActualChordCells

@[expose] public section
namespace R533.Actual
open Complex Real Finset Set
open scoped BigOperators ComplexConjugate
noncomputable section

theorem dualBound_rotate {m:ℕ}(n:Fin m→ℤ)(u:Fin m→ℂ)(C:ℝ){w z:ℂ}(hw:‖w‖=1)(hz:‖z‖=1):
    dualBound n (fun i=>w*z^(n i)*u i) C↔dualBound n u C:=by
  have hF(w z:ℂ)(hw:‖w‖=1)(hz:‖z‖=1):
      dualBound n u C→dualBound n (fun i=>w*z^(n i)*u i) C:=by
    intro h a M ha
    let b:Fin m→ℂ:=fun i=>w*z^(n i)*a i
    have hb:laurentBound n b M:=by
      intro s hs
      have he:evalLaurent n b s=w*evalLaurent n a (z*s):=by
        unfold b evalLaurent
        simp_rw[mul_zpow,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw[he,norm_mul,hw,one_mul]
      exact ha _ (by simp[norm_mul,hz,hs])
    have H:=h b M hb
    convert H using 2
    apply Finset.sum_congr rfl
    intro i _
    unfold b
    ring
  constructor
  · intro h
    have hG:dualBound n u C→dualBound n (fun i=>(w⁻¹)*(z⁻¹)^(n i)*u i) C:=
      hF _ _ (by simp[norm_inv,hw]) (by simp[norm_inv,hz])
    -- Apply the same forward argument at the rotated target with inverse phases.
    intro a M ha
    let b:Fin m→ℂ:=fun i=>w⁻¹*(z⁻¹)^(n i)*a i
    have hb:laurentBound n b M:=by
      intro s hs
      have he:evalLaurent n b s=w⁻¹*evalLaurent n a (z⁻¹*s):=by
        unfold b evalLaurent
        simp_rw[mul_zpow,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw[he,norm_mul,norm_inv,hw,inv_one,one_mul]
      exact ha _ (by simp[norm_mul,norm_inv,hz,hs])
    have H:=h b M hb
    have hw0:w≠0:=norm_ne_zero_iff.mp (by rw[hw];norm_num)
    have hz0:z≠0:=norm_ne_zero_iff.mp (by rw[hz];norm_num)
    convert H using 2
    apply Finset.sum_congr rfl
    intro i _
    unfold b
    change u i*a i=(w*z^(n i)*u i)*(w⁻¹*(z⁻¹)^(n i)*a i)
    rw[inv_zpow]
    have Hinv:z^(n i)*(z^(n i))⁻¹=1:=mul_inv_cancel₀ (zpow_ne_zero _ hz0)
    have Hw:w*w⁻¹=1:=mul_inv_cancel₀ hw0
    calc
      _=(w*w⁻¹)*(z^(n i)*(z^(n i))⁻¹)*(u i*a i):=by rw[Hw,Hinv];ring
      _=_:=by ring
  · exact hF _ _ hw hz

theorem dualBound_conjugate {m:ℕ}(n:Fin m→ℤ)(u:Fin m→ℂ)(C:ℝ):
    dualBound n (fun i=>conj (u i)) C↔dualBound n u C:=by
  have hF(v:Fin m→ℂ):dualBound n v C→dualBound n (fun i=>conj (v i)) C:=by
    intro h a M ha
    let b:Fin m→ℂ:=fun i=>conj (a i)
    have hb:laurentBound n b M:=by
      intro z hz
      have he:evalLaurent n b z=conj (evalLaurent n a (conj z)):=by
        unfold b evalLaurent
        simp[map_sum,map_mul,map_zpow]
      rw[he,Complex.norm_conj]
      exact ha _ (by simpa using hz)
    have H:=h b M hb
    have he:(∑i,conj (v i)*a i)=conj (∑i,v i*b i):=by simp[b,map_sum,map_mul]
    rw[he,Complex.norm_conj]
    exact H
  constructor
  · intro h
    simpa using hF _ h
  · exact hF _

theorem circleRational_cover_right {z:ℂ}(hz:‖z‖=1)(hr:0≤z.re):
    ∃t:ℝ,-1≤t∧t≤1∧circleRational t=z:=by
  let t:=z.im/(1+z.re)
  have hden:0<1+z.re:=by linarith
  have hSq:=Complex.sq_norm_sub_sq_re z
  rw[hz] at hSq
  have hIm:|z.im|≤1:=by
    have H:=Complex.abs_im_le_norm z
    simpa[hz] using H
  have ht:|t|≤1:=by
    unfold t
    rw[abs_div,abs_of_pos hden]
    exact (div_le_one hden).2 (by linarith)
  refine ⟨t,(abs_le.mp ht).1,(abs_le.mp ht).2,?_⟩
  unfold circleRational
  apply (div_eq_iff (circleDen_ne_zero t)).2
  unfold circleDen
  apply Complex.ext
  · simp[Complex.mul_re,Complex.mul_im]
    unfold t
    field_simp
    nlinarith
  · simp[Complex.mul_re,Complex.mul_im]
    unfold t
    field_simp
    ring

theorem circleRational_cover_first {z:ℂ}(hz:‖z‖=1)(hr:0≤z.re)(hi:0≤z.im):
    ∃t:ℝ,0≤t∧t≤1∧circleRational t=z:=by
  obtain ⟨t,ht0,ht1,he⟩:=circleRational_cover_right hz hr
  refine ⟨t,?_,ht1,he⟩
  have hIm:(circleRational t).im=2*t/(1+t^2):=by
    unfold circleRational circleDen
    rw[Complex.div_im]
    simp[Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  rw[←he,hIm] at hi
  have Hd:0<1+t^2:=by positivity
  have H:0≤2*t:=(div_nonneg_iff.mp hi).resolve_right (fun h=>not_le.mpr Hd h.2) |>.1
  linarith

theorem circleRational_cover_signed_full {z:ℂ}(hz:‖z‖=1):
    ∃s:ℂ,(s=1∨s=-1)∧∃t:ℝ,-1≤t∧t≤1∧z=s*circleRational t:=by
  by_cases hr:0≤z.re
  · obtain ⟨t,h0,h1,he⟩:=circleRational_cover_right hz hr
    exact ⟨1,Or.inl rfl,t,h0,h1,by rw[he,one_mul]⟩
  · obtain ⟨t,h0,h1,he⟩:=circleRational_cover_right (z:=-z) (by simpa using hz) (by simp;linarith)
    exact ⟨-1,Or.inr rfl,t,h0,h1,by rw[he];ring⟩
end
end R533.Actual
