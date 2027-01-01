module
public import R587.ActualTraceInterpPower
@[expose] public section
noncomputable section
namespace R587
open NormedSpace Set Complex Filter
open scoped CStarAlgebra ComplexOrder Topology
set_option maxHeartbeats 1000000
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def interpLine (a b:ℝ)(z:ℂ):ℂ:=(a:ℂ)+((b-a:ℝ):ℂ)*z

theorem interpLine_re (a b:ℝ)(z:ℂ):(interpLine a b z).re=a+(b-a)*z.re:=by
  simp [interpLine,Complex.add_re,Complex.mul_re]

theorem interpLine_real (a b t:ℝ):interpLine a b (t:ℂ)=((a+(b-a)*t:ℝ):ℂ):=by
  unfold interpLine;push_cast;rfl

def tracialInterpStrip (τ:ComplexTracialState A)(Φ:A→L[ℂ]A)(U V L M:A)
    (a b c d:ℝ)(z:ℂ):ℂ:=
  τ.complexTrace (Φ (U*exp (interpLine a b z•L))*(exp (interpLine c d z•M)*star V))

theorem tracialInterpStrip_diff (τ:ComplexTracialState A)(Φ:A→L[ℂ]A)(U V L M:A)(a b c d:ℝ):
    Differentiable ℂ (tracialInterpStrip τ Φ U V L M a b c d):=by
  unfold tracialInterpStrip
  apply τ.complexTrace.differentiable.comp
  have hL:= (differentiable_exp_smul_const ℂ L).comp (by unfold interpLine;fun_prop : Differentiable ℂ (interpLine a b))
  have hM:= (differentiable_exp_smul_const ℂ M).comp (by unfold interpLine;fun_prop : Differentiable ℂ (interpLine c d))
  exact (Φ.differentiable.comp (hL.const_mul U)).mul (hM.mul_const (star V))

theorem interpLineExp_bounded {L:A}(hL:IsSelfAdjoint L)(a b:ℝ):
    ∃ R:ℝ,0≤R∧∀z∈Complex.HadamardThreeLines.verticalClosedStrip 0 1,
      ‖exp (interpLine a b z•L)‖≤R:=by
  let f:ℝ→ℝ:=fun t=>‖exp (interpLine a b (t:ℂ)•L)‖
  have hf:Continuous f:=by
    unfold f
    apply Continuous.norm
    apply (differentiable_exp_smul_const ℂ L).continuous.comp
    unfold interpLine;fun_prop
  obtain ⟨R,hR⟩:=((isCompact_Icc (a:=0) (b:=1)).image hf).bddAbove
  refine ⟨R,(norm_nonneg _).trans (hR ⟨0,by simp,rfl⟩),?_⟩
  intro z hz
  refine (traceExp_re_norm_le hL (interpLine a b z)).trans ?_
  rw [interpLine_re,←interpLine_real]
  exact hR ⟨z.re,hz,rfl⟩

theorem tracialInterpStrip_bounded (τ:ComplexTracialState A)(Φ:A→L[ℂ]A){U V L M:A}
    (hL:IsSelfAdjoint L)(hM:IsSelfAdjoint M)(a b c d:ℝ):
    BddAbove ((norm∘tracialInterpStrip τ Φ U V L M a b c d)''Complex.HadamardThreeLines.verticalClosedStrip 0 1):=by
  obtain ⟨R,hR,H⟩:=interpLineExp_bounded hL a b
  obtain ⟨S,hS,HS⟩:=interpLineExp_bounded hM c d
  refine ⟨‖τ.complexTrace‖*(‖Φ‖*(‖U‖*R)*(S*‖V‖)),?_⟩
  rintro x ⟨z,hz,rfl⟩
  change ‖τ.complexTrace (Φ (U*exp (interpLine a b z•L))*(exp (interpLine c d z•M)*star V))‖≤_
  apply (τ.complexTrace.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_mul_le _ _).trans
  apply mul_le_mul
  · exact (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (H z hz) (norm_nonneg _))) (norm_nonneg _))
  · exact (norm_mul_le _ _).trans (by rw [norm_star];exact mul_le_mul_of_nonneg_right (HS z hz) (norm_nonneg _))
  · exact norm_nonneg _
  · positivity

theorem tracialInterpStrip_endpoint (τ:ComplexTracialState A)(Φ:A→L[ℂ]A){U V D E:A}
    (hD:IsStrictlyPositive D)(hE:IsStrictlyPositive E)(hU:‖U‖≤1)(hV:‖V‖≤1)
    {p q C:ℝ}(hp:1<p)(hq:1<q)(hpq:1/p+1/q=1)(hC:0≤C)
    (H:∀X,freeTracialNorm τ.realTrace (Φ X) p≤C*freeTracialNorm τ.realTrace X p)
    (a b c d:ℝ)(z:ℂ):
    ‖tracialInterpStrip τ Φ U V (CFC.log D) (CFC.log E) a b c d z‖≤
      C*((freeMoment τ.realTrace D ((interpLine a b z).re*p))^(1/p))*
        ((freeMoment τ.realTrace E ((interpLine c d z).re*q))^(1/q)):=by
  let X:=U*exp (interpLine a b z•CFC.log D)
  let Y:=exp (interpLine c d z•CFC.log E)*star V
  change ‖τ.complexTrace (Φ X*Y)‖≤_
  have hX:=strictTracePower_imag_Lp τ hD U hU (interpLine a b z) hp
  have hY':=strictTracePower_imag_Lp τ hE V hV (star (interpLine c d z)) hq
  have hY:freeTracialNorm τ.realTrace (star Y) q≤
      (freeMoment τ.realTrace E ((interpLine c d z).re*q))^(1/q):=by
    unfold Y
    rw [star_mul,star_star,NormedSpace.star_exp,star_smul,show star (CFC.log E)=CFC.log E from IsSelfAdjoint.log]
    simpa only [Complex.star_def,Complex.conj_re] using hY'
  have HH:=actual_tracial_Holder τ (star Y) (Φ X) hq hp (by linarith)
  rw [star_star,τ.tracial Y (Φ X)] at HH
  refine HH.trans ?_
  calc
    _≤((freeMoment τ.realTrace E ((interpLine c d z).re*q))^(1/q))*
        (C*((freeMoment τ.realTrace D ((interpLine a b z).re*p))^(1/p))):=
      mul_le_mul hY ((H X).trans (mul_le_mul_of_nonneg_left hX hC))
        (freeTracialNorm_nonneg τ _ (by linarith))
        ( (freeTracialNorm_nonneg τ _ (by linarith)).trans hY)
    _=_:=by ring

end R587
