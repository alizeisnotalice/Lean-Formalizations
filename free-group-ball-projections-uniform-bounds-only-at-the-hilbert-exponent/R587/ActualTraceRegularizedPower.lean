module
public import R587.ActualTraceStrip
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped CStarAlgebra ComplexOrder ContinuousFunctionalCalculus
open NormedSpace

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def strictTracePower (P:A)(a:ℝ):A:=cfc (fun x:ℝ=>x^a) P

theorem strictTracePower_cont {P:A}(hP:IsStrictlyPositive P)(a:ℝ):
    ContinuousOn (fun x:ℝ=>x^a) (spectrum ℝ P):=
  fun x hx=>(Real.continuousAt_rpow_const x a (Or.inl (hP.spectrum_pos hx).ne')).continuousWithinAt

theorem strictTracePower_nonneg {P:A}(hP:IsStrictlyPositive P)(a:ℝ):0 ≤ strictTracePower P a:=
  (cfc_nonneg_iff _ _ (strictTracePower_cont hP a) hP.nonneg.isSelfAdjoint).mpr
    (fun x hx=>Real.rpow_nonneg (hP.spectrum_pos hx).le a)

theorem strictTracePower_mul {P:A}(hP:IsStrictlyPositive P)(a b:ℝ):
    strictTracePower P a*strictTracePower P b=strictTracePower P (a+b):=by
  unfold strictTracePower
  rw [←cfc_mul _ _ P (strictTracePower_cont hP a) (strictTracePower_cont hP b)]
  exact cfc_congr (fun x hx=>(Real.rpow_add (hP.spectrum_pos hx) a b).symm)

theorem strictTracePower_zero {P:A}(hP:IsStrictlyPositive P):strictTracePower P 0=1:=by
  unfold strictTracePower
  simp [cfc_const_one ℝ P]

theorem strictTracePower_one {P:A}(hP:IsStrictlyPositive P):strictTracePower P 1=P:=by
  unfold strictTracePower
  simp only [Real.rpow_one]
  exact cfc_id' ℝ P hP.nonneg.isSelfAdjoint

theorem strictTracePower_exp_log {P:A}(hP:IsStrictlyPositive P)(a:ℝ):
    exp (a•CFC.log P)=strictTracePower P a:=by
  have ha:IsSelfAdjoint (a•CFC.log P):=by
    change star (a•CFC.log P)=_
    rw [star_smul,star_trivial,show star (CFC.log P)=CFC.log P from IsSelfAdjoint.log]
  rw [←CFC.real_exp_eq_normedSpace_exp ha,
    ←cfc_comp_smul a Real.exp (CFC.log P) Real.continuous_exp.continuousOn IsSelfAdjoint.log]
  unfold CFC.log strictTracePower
  simp only [smul_eq_mul]
  rw [←cfc_comp' (fun x:ℝ=>Real.exp (a*x)) Real.log P
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
    (fun x hx=>(Real.continuousAt_log (hP.spectrum_pos hx).ne').continuousWithinAt) hP.nonneg.isSelfAdjoint]
  apply cfc_congr
  intro x hx
  change Real.exp (a*Real.log x)=x^a
  rw [Real.rpow_def_of_pos (hP.spectrum_pos hx),mul_comm]

def regularizedSquare (X:A)(ε:ℝ):A:=star X*X+ε•1

theorem regularizedSquare_strict (X:A){ε:ℝ}(hε:0<ε):IsStrictlyPositive (regularizedSquare X ε):=
  (isStrictlyPositive_one.smul hε).nonneg_add (star_mul_self_nonneg _)

def regularizedRightFactor (X:A)(ε:ℝ):A:=strictTracePower (regularizedSquare X ε) (1/2)

def regularizedContraction (X:A)(ε:ℝ):A:=X*strictTracePower (regularizedSquare X ε) (-1/2)

theorem regularized_factorization (X:A){ε:ℝ}(hε:0<ε):
    regularizedContraction X ε*regularizedRightFactor X ε=X:=by
  unfold regularizedContraction regularizedRightFactor
  rw [mul_assoc,strictTracePower_mul (regularizedSquare_strict X hε),show (-1/2:ℝ)+1/2=0 by norm_num,
    strictTracePower_zero (regularizedSquare_strict X hε),mul_one]

theorem regularizedRightFactor_self (X:A){ε:ℝ}(hε:0<ε):IsSelfAdjoint (regularizedRightFactor X ε):=
  (strictTracePower_nonneg (regularizedSquare_strict X hε) _).isSelfAdjoint

theorem regularizedContraction_norm (X:A){ε:ℝ}(hε:0<ε):‖regularizedContraction X ε‖≤1:=by
  let D:=regularizedSquare X ε
  let K:=strictTracePower D (-1/2)
  have hD:IsStrictlyPositive D:=regularizedSquare_strict X hε
  have hK:star K=K:=(strictTracePower_nonneg hD _).isSelfAdjoint
  have hLe:star X*X≤D:=by
    unfold D regularizedSquare
    exact le_add_of_nonneg_right (smul_nonneg hε.le zero_le_one)
  have h:=star_left_conjugate_le_conjugate hLe K
  rw [hK] at h
  have hKDK:K*D*K=1:=by
    calc
      _=strictTracePower D (-1/2)*strictTracePower D 1*strictTracePower D (-1/2):=by
        rw [strictTracePower_one hD]
      _=1:=by
        rw [strictTracePower_mul hD,strictTracePower_mul hD,
          show (-1/2:ℝ)+1+(-1/2)=0 by norm_num,strictTracePower_zero hD]
  rw [hKDK] at h
  have he:star (X*K)*(X*K)=K*(star X*X)*K:=by rw [star_mul,hK];noncomm_ring
  rw [←he] at h
  have hn:=CStarAlgebra.norm_le_norm_of_le_of_nonneg h (star_mul_self_nonneg (X*K))
  rw [CStarRing.norm_star_mul_self] at hn
  have hn₀:‖(1:A)‖≤1:=CStarRing.norm_coe_unitary_le_one (1:unitary A)
  change ‖X*K‖≤1
  nlinarith [norm_nonneg (X*K)]

theorem regularized_trace_strip (τ:ComplexTracialState A)(X Y:A){ε p q:ℝ}
    (hε:0<ε)(hp:1<p)(hq:1<q)(hpq:1/p+1/q=1):
    ‖τ.complexTrace (star X*Y)‖≤
      (freeMoment τ.realTrace (regularizedSquare X ε) (p/2))^(1/p)*
      (freeMoment τ.realTrace (regularizedSquare Y ε) (q/2))^(1/q):=by
  let D:=regularizedSquare X ε
  let E:=regularizedSquare Y ε
  let L: A:=(p/2:ℝ)•CFC.log D
  let M: A:=(q/2:ℝ)•CFC.log E
  let U:=regularizedContraction X ε
  let V:=regularizedContraction Y ε
  let P:=regularizedRightFactor X ε
  let Q:=regularizedRightFactor Y ε
  have hL:IsSelfAdjoint L:=by
    change star ((p/2:ℝ)•CFC.log D)=_
    rw [star_smul,star_trivial,show star (CFC.log D)=CFC.log D from IsSelfAdjoint.log]
  have hM:IsSelfAdjoint M:=by
    change star ((q/2:ℝ)•CFC.log E)=_
    rw [star_smul,star_trivial,show star (CFC.log E)=CFC.log E from IsSelfAdjoint.log]
  have hUV:‖star U*V‖≤1:=by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    exact mul_le_one₀ (regularizedContraction_norm X hε) (norm_nonneg _) (regularizedContraction_norm Y hε)
  have ht:1/p∈Icc 0 1:=⟨by positivity,(one_div_le_one_div_of_le (by norm_num:0<(1:ℝ)) hp.le).trans (by norm_num)⟩
  have H:=tracialTrace_strip τ hL hM hUV ht
  have hD:=regularizedSquare_strict X hε
  have hE:=regularizedSquare_strict Y hε
  have heL:exp L=strictTracePower D (p/2):=strictTracePower_exp_log hD _
  have heM:exp M=strictTracePower E (q/2):=strictTracePower_exp_log hE _
  have heP:exp (((1/p:ℝ):ℂ)•L)=P:=by
    change exp ((1/p:ℝ)•L)=P
    dsimp [L,P,regularizedRightFactor]
    rw [smul_smul,show (1/p:ℝ)*(p/2)=1/2 by field_simp,strictTracePower_exp_log hD]
  have heQ:exp (((1-1/p:ℝ):ℂ)•M)=Q:=by
    change exp ((1-1/p:ℝ)•M)=Q
    dsimp [M,Q,regularizedRightFactor]
    rw [smul_smul,show (1-1/p:ℝ)*(q/2)=1/2 by
      have hh:1-1/p=1/q:=by linarith
      rw [hh];field_simp,strictTracePower_exp_log hE]
  rw [heP,heQ,heL,heM,show (1-1/p:ℝ)=1/q by linarith] at H
  have he: P*(star U*V)*Q=star X*Y:=by
    rw [←regularized_factorization X hε,←regularized_factorization Y hε]
    change P*(star U*V)*Q=star (U*P)*(V*Q)
    rw [star_mul,show star P=P from regularizedRightFactor_self X hε]
    noncomm_ring
  rw [he,mul_comm] at H
  exact H

end R587
