module
public import R587.ActualTraceInterpStrip
@[expose] public section
noncomputable section
namespace R587
open Set Filter NormedSpace Complex
open scoped CStarAlgebra ComplexOrder Topology
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
set_option maxHeartbeats 2000000

theorem rpow_interp_product {x u v t:ℝ}(hx:0≤x)(hu:0<u)(hv:0<v)(ht:t∈Ioo (0:ℝ) 1):
    (x^u)^(1-t)*(x^v)^t=x^(u*(1-t)+v*t):=by
  have ht₀:0<t:=ht.1
  have ht₁:0<1-t:=by linarith [ht.2]
  rw [←Real.rpow_mul hx,←Real.rpow_mul hx]
  rcases eq_or_lt_of_le hx with h|h
  · rw [←h,Real.zero_rpow (mul_pos hu ht₁).ne',Real.zero_rpow (mul_pos hv ht₀).ne',
      Real.zero_rpow (add_pos (mul_pos hu ht₁) (mul_pos hv ht₀)).ne',zero_mul]
  · rw [←Real.rpow_add h]

theorem tracial_interpolation_regularized (τ:ComplexTracialState A)(Φ:A→L[ℂ]A)
    {p₀ p₁ q₀ q₁ p q t C₀ C₁ ε:ℝ}
    (hp₀:1<p₀)(hp₁:1<p₁)(hq₀:1<q₀)(hq₁:1<q₁)
    (hp:1<p)(hq:1<q)
    (hpq₀:1/p₀+1/q₀=1)(hpq₁:1/p₁+1/q₁=1)
    (ht:t∈Ioo (0:ℝ) 1)
    (hpt:(1-t)/p₀+t/p₁=1/p)(hqt:(1-t)/q₀+t/q₁=1/q)
    (hC₀:0≤C₀)(hC₁:0≤C₁)(hε:0<ε)
    (H₀:∀X,freeTracialNorm τ.realTrace (Φ X) p₀≤C₀*freeTracialNorm τ.realTrace X p₀)
    (H₁:∀X,freeTracialNorm τ.realTrace (Φ X) p₁≤C₁*freeTracialNorm τ.realTrace X p₁)
    (X Y:A):
    ‖τ.complexTrace (Φ X*star Y)‖≤C₀^(1-t)*C₁^t*
      (freeMoment τ.realTrace (regularizedSquare X ε) (p/2))^(1/p)*
      (freeMoment τ.realTrace (regularizedSquare Y ε) (q/2))^(1/q):=by
  have ht₀:0<t:=ht.1
  have ht₁:0<1-t:=by linarith [ht.2]
  let D:=regularizedSquare X ε
  let E:=regularizedSquare Y ε
  let U:=regularizedContraction X ε
  let V:=regularizedContraction Y ε
  let a:=p/(2*p₀)
  let b:=p/(2*p₁)
  let c:=q/(2*q₀)
  let d:=q/(2*q₁)
  let F:=tracialInterpStrip τ Φ U V (CFC.log D) (CFC.log E) a b c d
  have hD:IsStrictlyPositive D:=regularizedSquare_strict X hε
  have hE:IsStrictlyPositive E:=regularizedSquare_strict Y hε
  have hU:‖U‖≤1:=regularizedContraction_norm X hε
  have hV:‖V‖≤1:=regularizedContraction_norm Y hε
  have hL:IsSelfAdjoint (CFC.log D):=IsSelfAdjoint.log
  have hM:IsSelfAdjoint (CFC.log E):=IsSelfAdjoint.log
  let A₀:=freeMoment τ.realTrace D (p/2)
  let B₀:=freeMoment τ.realTrace E (q/2)
  have hA₀:0≤A₀:=freeMoment_nonneg τ.realTrace hD.nonneg (by linarith)
  have hB₀:0≤B₀:=freeMoment_nonneg τ.realTrace hE.nonneg (by linarith)
  have hLeft:∀ z:ℂ,z.re=0→‖F z‖≤C₀*A₀^(1/p₀)*B₀^(1/q₀):=by
    intro z hz
    have H:=tracialInterpStrip_endpoint τ Φ hD hE hU hV hp₀ hq₀ hpq₀ hC₀ H₀ a b c d z
    rw [interpLine_re,interpLine_re,hz,mul_zero,mul_zero,add_zero,add_zero] at H
    have ea:a*p₀=p/2:=by unfold a;field_simp
    have ec:c*q₀=q/2:=by unfold c;field_simp
    rw [ea,ec] at H
    exact H
  have hRight:∀ z:ℂ,z.re=1→‖F z‖≤C₁*A₀^(1/p₁)*B₀^(1/q₁):=by
    intro z hz
    have H:=tracialInterpStrip_endpoint τ Φ hD hE hU hV hp₁ hq₁ hpq₁ hC₁ H₁ a b c d z
    rw [interpLine_re,interpLine_re,hz,mul_one,mul_one,show a+(b-a)=b by ring,show c+(d-c)=d by ring] at H
    have eb:b*p₁=p/2:=by unfold b;field_simp
    have ed:d*q₁=q/2:=by unfold d;field_simp
    rw [eb,ed] at H
    exact H
  have H:=Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (f:=F) (z:=(t:ℂ)) (l:=0) (u:=1) (by norm_num)
    (show (t:ℂ)∈Complex.HadamardThreeLines.verticalClosedStrip 0 1 from by
      simpa [Complex.HadamardThreeLines.verticalClosedStrip] using Ioo_subset_Icc_self ht)
    (tracialInterpStrip_diff τ Φ U V _ _ a b c d).diffContOnCl
    (tracialInterpStrip_bounded τ Φ hL hM a b c d) hLeft hRight
  have Ha:a+(b-a)*t=1/2:=by
    unfold a b
    calc
      p/(2*p₀)+(p/(2*p₁)-p/(2*p₀))*t=(p/2)*((1-t)/p₀+t/p₁):=by field_simp;ring
      _=1/2:=by rw [hpt];field_simp
  have Hc:c+(d-c)*t=1/2:=by
    unfold c d
    calc
      q/(2*q₀)+(q/(2*q₁)-q/(2*q₀))*t=(q/2)*((1-t)/q₀+t/q₁):=by field_simp;ring
      _=1/2:=by rw [hqt];field_simp
  have hF:F (t:ℂ)=τ.complexTrace (Φ X*star Y):=by
    unfold F tracialInterpStrip
    rw [interpLine_real,interpLine_real,Ha,Hc]
    change τ.complexTrace (Φ (U*exp ((1/2:ℝ)•CFC.log D))*(exp ((1/2:ℝ)•CFC.log E)*star V))=_
    rw [strictTracePower_exp_log hD,strictTracePower_exp_log hE]
    have heX:U*strictTracePower D (1/2)=X:=regularized_factorization X hε
    have heY:strictTracePower E (1/2)*star V=star Y:=by
      rw [←regularized_factorization Y hε,star_mul]
      congr 1
      exact (show star (strictTracePower E (1/2))=strictTracePower E (1/2) from (strictTracePower_nonneg hE _).isSelfAdjoint).symm
    rw [heX,heY]
  have he:(C₀*A₀^(1/p₀)*B₀^(1/q₀))^(1-t)*(C₁*A₀^(1/p₁)*B₀^(1/q₁))^t=
      C₀^(1-t)*C₁^t*A₀^(1/p)*B₀^(1/q):=by
    rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hC₀ (by positivity),
      Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hC₁ (by positivity)]
    calc
      _=C₀^(1-t)*C₁^t*((A₀^(1/p₀))^(1-t)*(A₀^(1/p₁))^t)*
        ((B₀^(1/q₀))^(1-t)*(B₀^(1/q₁))^t):=by ring
      _=_:=by
        rw [rpow_interp_product hA₀ (by positivity) (by positivity) ht,
          rpow_interp_product hB₀ (by positivity) (by positivity) ht,
          show 1/p₀*(1-t)+1/p₁*t=1/p by rw [←hpt];ring,
          show 1/q₀*(1-t)+1/q₁*t=1/q by rw [←hqt];ring]
  simp only [Complex.ofReal_re,sub_zero,sub_self,div_one] at H
  rw [hF,he] at H
  exact H

theorem actual_tracial_interpolation (τ:ComplexTracialState A)(Φ:A→L[ℂ]A)
    {p₀ p₁ p t C₀ C₁:ℝ}(hp₀:1<p₀)(hp₁:1<p₁)(hp:1<p)
    (ht:t∈Ioo (0:ℝ) 1)(hpt:(1-t)/p₀+t/p₁=1/p)
    (hC₀:0≤C₀)(hC₁:0≤C₁)
    (H₀:∀X,freeTracialNorm τ.realTrace (Φ X) p₀≤C₀*freeTracialNorm τ.realTrace X p₀)
    (H₁:∀X,freeTracialNorm τ.realTrace (Φ X) p₁≤C₁*freeTracialNorm τ.realTrace X p₁)
    (X:A):
    freeTracialNorm τ.realTrace (Φ X) p≤C₀^(1-t)*C₁^t*freeTracialNorm τ.realTrace X p:=by
  let q₀:=p₀/(p₀-1)
  let q₁:=p₁/(p₁-1)
  let q:=p/(p-1)
  have hq₀:1<q₀:=(lt_div_iff₀ (by linarith:0<p₀-1)).mpr (by linarith)
  have hq₁:1<q₁:=(lt_div_iff₀ (by linarith:0<p₁-1)).mpr (by linarith)
  have hq:1<q:=(lt_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
  have hpq₀:1/p₀+1/q₀=1:=by dsimp [q₀];field_simp;ring
  have hpq₁:1/p₁+1/q₁=1:=by dsimp [q₁];field_simp;ring
  have hpq:1/p+1/q=1:=by dsimp [q];field_simp;ring
  have hqt:(1-t)/q₀+t/q₁=1/q:=by
    have H₀:1/q₀=1-1/p₀:=by linarith
    have H₁:1/q₁=1-1/p₁:=by linarith
    calc
      (1-t)/q₀+t/q₁=(1-t)*(1/q₀)+t*(1/q₁):=by ring
      _=1-((1-t)/p₀+t/p₁):=by rw [H₀,H₁];ring
      _=1/q:=by rw [hpt];linarith
  let C:=C₀^(1-t)*C₁^t
  have hC:0≤C:=by unfold C;positivity
  apply actual_tracial_norm_dual τ (Φ X) hp hq hpq (mul_nonneg hC (freeTracialNorm_nonneg τ X (by linarith)))
  intro Y
  have hL:=freeMoment_shift_tendsto τ (star X*X) (star_mul_self_nonneg _) (a:=p/2) (by positivity)
  have hR:=freeMoment_shift_tendsto τ (star Y*Y) (star_mul_self_nonneg _) (a:=q/2) (by positivity)
  have hL':Tendsto (fun ε:ℝ=>(freeMoment τ.realTrace (regularizedSquare X ε) (p/2))^(1/p)) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (freeTracialNorm τ.realTrace X p)):=
    (Real.continuous_rpow_const (by positivity:0≤1/p)).tendsto _ |>.comp hL
  have hR':Tendsto (fun ε:ℝ=>(freeMoment τ.realTrace (regularizedSquare Y ε) (q/2))^(1/q)) (𝓝[Ioi (0:ℝ)] 0)
      (𝓝 (freeTracialNorm τ.realTrace Y q)):=
    (Real.continuous_rpow_const (by positivity:0≤1/q)).tendsto _ |>.comp hR
  have H:‖τ.complexTrace (Φ X*star Y)‖≤C*freeTracialNorm τ.realTrace X p*freeTracialNorm τ.realTrace Y q:=by
    apply ge_of_tendsto ((tendsto_const_nhds.mul hL').mul hR')
    exact (show ∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,0<ε from self_mem_nhdsWithin).mono
      (fun ε hε=>tracial_interpolation_regularized τ Φ hp₀ hp₁ hq₀ hq₁ hp hq hpq₀ hpq₁ ht hpt hqt hC₀ hC₁ hε H₀ H₁ X Y)
  have he:star (τ.complexTrace (Φ X*star Y))=τ.complexTrace (star (Φ X)*Y):=by
    rw [←τ.star_eq,star_mul,star_star,τ.tracial]
  rw [←he]
  exact (Complex.re_le_norm _).trans (by rwa [norm_star])

end R587
