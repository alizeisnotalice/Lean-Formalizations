module
public import R587.ActualTraceSpectralNormingLimit
@[expose] public section
noncomputable section
namespace R587
open Set Filter MeasureTheory
open scoped CStarAlgebra ComplexOrder Topology

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def traceNormingElement (X:A)(p ε:ℝ):A:=
  X*cfc (fun t:ℝ=>(t+ε)^((p-2)/2)) (star X*X)

theorem shift_rpow_cont {D:A}(hD:0≤D){ε:ℝ}(hε:0<ε)(b:ℝ):
    ContinuousOn (fun t:ℝ=>(t+ε)^b) (spectrum ℝ D):=by
  intro t ht
  have h:=spectrum_nonneg_of_nonneg hD ht
  have H:ContinuousAt (fun x:ℝ=>x+ε) t:=continuousAt_id.add continuousAt_const
  exact ((Real.continuousAt_rpow_const (t+ε) b (Or.inl (by positivity:0<t+ε).ne')).comp_of_eq H rfl).continuousWithinAt

theorem traceNorming_pair (τ:ComplexTracialState A)(X:A)(p:ℝ){ε:ℝ}(hε:0<ε):
    (τ.complexTrace (star X*traceNormingElement X p ε)).re=
      ∫t:spectrum ℝ (star X*X),(t:ℝ)*((t:ℝ)+ε)^((p-2)/2) ∂
        tracialSpectralMeasure τ.realTrace (star X*X) (IsSelfAdjoint.star_mul_self X):=by
  let D:=star X*X
  let g:ℝ→ℝ:=fun t=>(t+ε)^((p-2)/2)
  have hD:0≤D:=star_mul_self_nonneg _
  have hg:ContinuousOn g (spectrum ℝ D):=shift_rpow_cont hD hε _
  change (τ.complexTrace (star X*(X*cfc g D))).re=_
  rw [←mul_assoc,τ.re_eq]
  change τ.realTrace (D*cfc g D)=_
  have he:D*cfc g D=cfc (fun t:ℝ=>t*g t) D:=by
    calc
      _=cfc (fun t:ℝ=>t) D*cfc g D:=by rw [cfc_id' ℝ D hD.isSelfAdjoint]
      _=_:=(cfc_mul _ _ D continuous_id.continuousOn hg).symm
  rw [he]
  exact (tracialSpectral_integral τ.realTrace D hD.isSelfAdjoint _ (continuous_id.continuousOn.mul hg)).symm

theorem traceNorming_square (X:A)(p:ℝ){ε:ℝ}(hε:0<ε):
    star (traceNormingElement X p ε)*traceNormingElement X p ε=
      cfc (fun t:ℝ=>t*(t+ε)^(p-2)) (star X*X):=by
  let D:=star X*X
  let g:ℝ→ℝ:=fun t=>(t+ε)^((p-2)/2)
  have hD:0≤D:=star_mul_self_nonneg _
  have hg:ContinuousOn g (spectrum ℝ D):=shift_rpow_cont hD hε _
  have hG:star (cfc g D)=cfc g D:=(show IsSelfAdjoint (cfc g D) from cfc_predicate g D).star_eq
  change star (X*cfc g D)*(X*cfc g D)=_
  rw [star_mul,hG]
  have he:cfc g D*star X*(X*cfc g D)=cfc g D*D*cfc g D:=by dsimp [D];noncomm_ring
  rw [he]
  calc
    _=cfc g D*cfc (fun t:ℝ=>t) D*cfc g D:=by rw [cfc_id' ℝ D hD.isSelfAdjoint]
    _=cfc (fun t:ℝ=>g t*t*g t) D:=by
      have hId : ContinuousOn (fun t:ℝ=>t) (spectrum ℝ D) := continuous_id.continuousOn
      rw [←cfc_mul g (fun t:ℝ=>t) D hg hId,←cfc_mul (fun t:ℝ=>g t*t) g D (hg.mul hId) hg]
    _=_:=by
      apply cfc_congr
      intro t ht
      have ht₀:=spectrum_nonneg_of_nonneg hD ht
      change (t+ε)^((p-2)/2)*t*(t+ε)^((p-2)/2)=_
      rw [mul_comm _ t,mul_assoc,←Real.rpow_add (by positivity:t+ε>0),show (p-2)/2+(p-2)/2=p-2 by ring]

theorem traceNorming_moment (τ:RealTracialState A)(X:A){p q:ℝ}(hq:0<q){ε:ℝ}(hε:0<ε):
    freeMoment τ (star (traceNormingElement X p ε)*traceNormingElement X p ε) (q/2)=
      ∫t:spectrum ℝ (star X*X),(t:ℝ)^(q/2)*((t:ℝ)+ε)^((p-2)*(q/2)) ∂
        tracialSpectralMeasure τ (star X*X) (IsSelfAdjoint.star_mul_self X):=by
  let D:=star X*X
  have hD:0≤D:=star_mul_self_nonneg _
  have hg:ContinuousOn (fun t:ℝ=>t*(t+ε)^(p-2)) (spectrum ℝ D):=
    continuous_id.continuousOn.mul (shift_rpow_cont hD hε _)
  rw [traceNorming_square X p hε]
  unfold freeMoment
  rw [←cfc_comp' (fun t:ℝ=>t^(q/2)) (fun t:ℝ=>t*(t+ε)^(p-2)) D
    (Real.continuous_rpow_const (by positivity:0≤q/2)).continuousOn hg hD.isSelfAdjoint]
  have he:cfc (fun t:ℝ=>(t*(t+ε)^(p-2))^(q/2)) D=
      cfc (fun t:ℝ=>t^(q/2)*(t+ε)^((p-2)*(q/2))) D:=by
    apply cfc_congr
    intro t ht
    have ht₀:=spectrum_nonneg_of_nonneg hD ht
    dsimp only
    rw [Real.mul_rpow ht₀ (Real.rpow_nonneg (by positivity) _),←Real.rpow_mul (by positivity:0≤t+ε)]
  rw [he]
  exact (tracialSpectral_integral τ D hD.isSelfAdjoint _ ((Real.continuous_rpow_const (by positivity:0≤q/2)).continuousOn.mul
    (shift_rpow_cont hD hε _))).symm

theorem traceNorming_pair_tendsto (τ:ComplexTracialState A)(X:A){p:ℝ}(hp:1<p):
    Tendsto (fun ε:ℝ=>(τ.complexTrace (star X*traceNormingElement X p ε)).re)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (freeMoment τ.realTrace (star X*X) (p/2))) :=by
  have H:=spectral_shift_product_limit τ.realTrace (star_mul_self_nonneg X) (d:=1) (b:=(p-2)/2)
    (by norm_num) (by linarith)
  rw [show (1+(p-2)/2:ℝ)=p/2 by ring] at H
  apply H.congr'
  exact (show ∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,0<ε from self_mem_nhdsWithin).mono
    (fun ε hε=>by simpa only [Real.rpow_one] using (traceNorming_pair τ X p hε).symm)

theorem traceNorming_norm_tendsto (τ:ComplexTracialState A)(X:A){p q:ℝ}
    (hp:1<p)(hq:1<q)(hpq:1/p+1/q=1):
    Tendsto (fun ε:ℝ=>freeTracialNorm τ.realTrace (traceNormingElement X p ε) q)
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 ((freeMoment τ.realTrace (star X*X) (p/2))^(1/q))) :=by
  have hp₀:0<p:=by linarith
  have hq₀:0<q:=by linarith
  have hExp:q/2+(p-2)*(q/2)=p/2:=by
    have hh:=hpq
    field_simp [hp₀.ne',hq₀.ne'] at hh
    nlinarith
  have H:=spectral_shift_product_limit τ.realTrace (star_mul_self_nonneg X) (d:=q/2) (b:=(p-2)*(q/2))
    (by positivity) (by rw [hExp];positivity)
  rw [hExp] at H
  have H':Tendsto (fun ε:ℝ=>freeMoment τ.realTrace (star (traceNormingElement X p ε)*traceNormingElement X p ε) (q/2))
      (𝓝[Ioi (0:ℝ)] 0) (𝓝 (freeMoment τ.realTrace (star X*X) (p/2))) :=by
    apply H.congr'
    exact (show ∀ᶠ ε:ℝ in 𝓝[Ioi (0:ℝ)] 0,0<ε from self_mem_nhdsWithin).mono
      (fun ε hε=>(traceNorming_moment τ.realTrace X hq₀ hε).symm)
  exact (Real.continuous_rpow_const (by positivity:0≤1/q)).tendsto _ |>.comp H'

/-- The actual dual norm receiver, including singular X and p<2.
No attainment or polar-decomposition premise is imposed. -/
theorem actual_tracial_norm_dual (τ:ComplexTracialState A)(X:A){p q C:ℝ}
    (hp:1<p)(hq:1<q)(hpq:1/p+1/q=1)(hC:0≤C)
    (H:∀Y:A,(τ.complexTrace (star X*Y)).re≤C*freeTracialNorm τ.realTrace Y q):
    freeTracialNorm τ.realTrace X p≤C:=by
  let m:=freeMoment τ.realTrace (star X*X) (p/2)
  have hm:0 ≤ m :=freeMoment_nonneg τ.realTrace (star_mul_self_nonneg _) (by positivity)
  have hL:=traceNorming_pair_tendsto τ X hp
  have hR:=traceNorming_norm_tendsto τ X hp hq hpq
  have h:=le_of_tendsto_of_tendsto hL (tendsto_const_nhds.mul hR) (Eventually.of_forall fun ε=>H (traceNormingElement X p ε))
  change m≤C*m^(1/q) at h
  rcases eq_or_lt_of_le hm with hz|hm₀
  · change m^(1/p)≤C
    rw [←hz,Real.zero_rpow (by positivity:0<1/p).ne']
    exact hC
  · have he:m^(1/p)*m^(1/q)=m:=by rw [←Real.rpow_add hm₀,hpq,Real.rpow_one]
    change m^(1/p)≤C
    exact le_of_mul_le_mul_right (show m^(1/p)*m^(1/q) ≤ C*m^(1/q) by rw [he]; exact h) (Real.rpow_pos_of_pos hm₀ _)

end R587
