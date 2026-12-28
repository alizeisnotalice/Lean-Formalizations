module
public import R533.ActualSignLpGap
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

@[expose] public section
namespace R533.Actual
open MeasureTheory Real Set Finset
open scoped ENNReal ComplexConjugate
noncomputable section

def signLpBound {m:ℕ}(n:Fin m→ℤ)(S:ℂ→Prop)(p:ℝ≥0∞)(C:ℝ):Prop:=
  ∀a:Fin m→ℂ,∀s:Fin m→ℂ,(∀i,S (s i))→
    haarLp p (haarLaurent n (fun i=>s i*a i))≤C*haarLp p (haarLaurent n a)

def signLpConstant {m:ℕ}(n:Fin m→ℤ)(S:ℂ→Prop)(p:ℝ≥0∞):ℝ:=
  sInf {C:ℝ|signLpBound n S p C}

theorem haarLp_mono_exponent {p q:ℝ≥0∞}(hpq:p≤q){F:Torus→ℂ}(hF:Continuous F):
    haarLp p F≤haarLp q F:=by
  unfold haarLp
  rw[←toReal_eLpNorm,←toReal_eLpNorm]
  exact ENNReal.toReal_mono
    (hF.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hpq)

theorem haarLp_coefficient_bound {m:ℕ}(n:Fin m→ℤ)(hn:Function.Injective n)
    (a:Fin m→ℂ)(p:ℝ≥0∞)(hp:1≤p)(i:Fin m):
    ‖a i‖≤haarLp p (haarLaurent n a):=by
  calc
    _≤haarLp 1 (haarLaurent n a):=by
      rw[←haarLaurent_coefficient n hn a i,AddCircle.fourierCoeff,haarLp,
        lpNorm_one_eq_integral_norm (haarLaurent_continuous _ _).aestronglyMeasurable]
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      apply integral_congr_ae
      filter_upwards [] with t
      rw[norm_smul,AddCircle.fourier_apply,Circle.norm_coe,one_mul]
    _≤_:=haarLp_mono_exponent hp (haarLaurent_continuous _ _)

theorem signLpBound_cardinal {m:ℕ}(n:Fin m→ℤ)(hn:Function.Injective n){S:ℂ→Prop}
    (hS:∀s,S s→‖s‖=1){p:ℝ}(hp:1≤p):
    signLpBound n S (ENNReal.ofReal p) m :=by
  intro a s hs
  have hCard:=haarLp_coefficient_bound n hn a (ENNReal.ofReal p) (by simpa using ENNReal.ofReal_le_ofReal hp)
  have hM:0≤coefficientMass a:=by unfold coefficientMass; positivity
  calc
    _≤coefficientMass a:=haarLp_uniform_upper (by linarith) (haarLaurent_continuous _ _) hM fun t=>by
      rw[haarLaurent_toCircle]
      have hh:=evalLaurent_triangle n (fun i=>s i*a i) (Circle.norm_coe (AddCircle.toCircle t))
      convert hh using 1
      unfold coefficientMass
      apply Finset.sum_congr rfl
      intro i _
      rw[norm_mul,hS _ (hs i),one_mul]
    _≤∑_i:Fin m,haarLp (ENNReal.ofReal p) (haarLaurent n a):=Finset.sum_le_sum fun i _=>hCard i
    _=_:=by simp

theorem signLpBound_closed {m:ℕ}(n:Fin m→ℤ)(S:ℂ→Prop)(p:ℝ≥0∞):
    IsClosed {C:ℝ|signLpBound n S p C}:=by
  have he:{C:ℝ|signLpBound n S p C}=⋂a:Fin m→ℂ,⋂s:Fin m→ℂ,⋂_h:(∀i,S (s i)),
    {C:ℝ|haarLp p (haarLaurent n (fun i=>s i*a i))≤C*haarLp p (haarLaurent n a)}:=by
    ext C; simp[signLpBound]
  rw[he]
  exact isClosed_iInter fun _=>isClosed_iInter fun _=>isClosed_iInter fun _=>
    isClosed_le continuous_const (continuous_id.mul continuous_const)

theorem signLpBound_one_le {m:ℕ}(hm:0<m)(n:Fin m→ℤ)(S:ℂ→Prop)(h1:S 1)
    {p:ℝ}(hp:1≤p){C:ℝ}(h:signLpBound n S (ENNReal.ofReal p) C):1≤C:=by
  classical
  let j:Fin m:=⟨0,hm⟩
  let a:Fin m→ℂ:=fun i=>if i=j then 1 else 0
  have hh:=h a (fun _=>1) (fun _=>h1)
  simp only[one_mul] at hh
  have H:haarLp (ENNReal.ofReal p) (haarLaurent n a)=1:=by
    rw[haarLp_formula (by linarith) (haarLaurent_continuous _ _)]
    have he (t:Torus):‖haarLaurent n a t‖=1:=by
      simp[haarLaurent,a,Finset.sum_ite_eq',AddCircle.fourier_apply]
    simp_rw[he,Real.one_rpow]
    rw[←haar_one_volume]
    simp
  rw[H,mul_one] at hh
  exact hh

theorem signLpConstant_isLeast {m:ℕ}(hm:0<m)(n:Fin m→ℤ)(hn:Function.Injective n)
    (S:ℂ→Prop)(h1:S 1)(hS:∀s,S s→‖s‖=1){p:ℝ}(hp:1≤p):
    IsLeast {C:ℝ|signLpBound n S (ENNReal.ofReal p) C} (signLpConstant n S (ENNReal.ofReal p)):=
  (signLpBound_closed n S _).isLeast_csInf ⟨m,signLpBound_cardinal n hn hS hp⟩
    ⟨1,fun _ h=>signLpBound_one_le hm n S h1 hp h⟩

theorem fourHaar_eq (k:ℕ)(a:Fin 4→ℂ):
    haarLaurent (fourTuple k 3 6) a=fourHaarEval k (a 0) (a 1) (a 2) (a 3):=by
  funext t
  rw[haarLaurent_toCircle,four_eval]
  rfl

theorem actual_Lp_sign_separation {p:ℝ}(hp:10000≤p):
    signLpConstant (fourTuple 2 3 6) realSign (ENNReal.ofReal p)≤Real.sqrt 2∧
      Real.sqrt 2<signLpConstant (fourTuple 2 3 6) complexSign (ENNReal.ofReal p):=by
  have hn:Function.Injective (fourTuple 2 3 6):=fourTuple_injective (by decide) (by decide) (by decide)
  have h1:realSign (1:ℂ):=Or.inl rfl
  have hReal:=signLpConstant_isLeast (by decide) _ hn realSign h1
    (fun _ h=>realSign_imp_complexSign h) (show 1≤p by linarith)
  have hComplex:=signLpConstant_isLeast (by decide) _ hn complexSign (by simp[complexSign])
    (fun _ h=>h) (show 1≤p by linarith)
  constructor
  · apply hReal.2
    intro a s hs
    rw[fourHaar_eq,fourHaar_eq]
    exact actual_real_sign_Lp_upper (ENNReal.ofReal p) (by simpa using ENNReal.ofReal_le_ofReal (show 1≤p by linarith))
      2 (Or.inr rfl) (a 0) (a 1) (a 2) (a 3) (s 0) (s 1) (s 2) (s 3)
      (hs 0) (hs 1) (hs 2) (hs 3)
  · obtain ⟨a,b,c,d,u,v,w,y,hu,hv,hw,hy,hgap⟩:=actual_complex_sign_Lp_strict hp
    have H:=hComplex.1 ![a,b,c,d] ![u,v,w,y] (by intro i;fin_cases i <;> assumption)
    rw[fourHaar_eq,fourHaar_eq] at H
    have H':haarLp (ENNReal.ofReal p) (fourHaarEval 2 (u*a) (v*b) (w*c) (y*d))≤
      signLpConstant (fourTuple 2 3 6) complexSign (ENNReal.ofReal p)*
      haarLp (ENNReal.ofReal p) (fourHaarEval 2 a b c d):=by simpa using H
    exact lt_of_mul_lt_mul_right (hgap.trans_le H') (haarLp_nonneg _ _)

/-- The original Theorem 1.4, with actual normalized Haar L^p norms
and arbitrary complex polynomial inputs. -/
theorem actual_theorem14:
    (∀k:ℕ,k=1∨k=2→signOperatorConstant (fourTuple k 3 6) realSign=Real.sqrt 2∧
      Real.sqrt 2<signOperatorConstant (fourTuple k 3 6) complexSign)∧
    (∀m:ℕ,0<m→m≤3→∀n:Fin m→ℤ,Function.Injective n→
      signOperatorConstant n realSign=signOperatorConstant n complexSign)∧
    (∀p:ℝ,10000≤p→
      signLpConstant (fourTuple 2 3 6) realSign (ENNReal.ofReal p)<
      signLpConstant (fourTuple 2 3 6) complexSign (ENNReal.ofReal p)):=by
  refine ⟨fun k hk=>⟨actual_two_real_sign_constants k hk,actual_two_complex_sign_strict k hk⟩,
    fun _ hm hsmall n hn=>actual_minimal_cardinality_lower hm hsmall n hn,
    fun _ hp=>?_⟩
  obtain ⟨hr,hc⟩:=actual_Lp_sign_separation hp
  exact hr.trans_lt hc
end
end R533.Actual
