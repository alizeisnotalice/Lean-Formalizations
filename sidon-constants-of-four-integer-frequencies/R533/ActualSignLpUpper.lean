module
public import R533.ActualFourSpecial
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section
namespace R533.Actual
open MeasureTheory Real Set
open scoped ENNReal ComplexConjugate
noncomputable section
abbrev Torus := AddCircle (1:ℝ)

def fourHaarEval (k:ℕ)(a b c d:ℂ)(t:Torus):ℂ :=
  R533.Phase.eval k a b c d (AddCircle.toCircle t)

theorem continuous_fourHaarEval (k:ℕ)(a b c d:ℂ):Continuous (fourHaarEval k a b c d):=by
  have h:fourHaarEval k a b c d=haarLaurent (fourTuple k 3 6) ![a,b,c,d]:=by
    funext t
    rw[haarLaurent_toCircle,four_eval]
    simp[fourHaarEval,R533.Phase.eval]
  rw[h]
  exact haarLaurent_continuous _ _

def haarLp (p:ℝ≥0∞)(f:Torus→ℂ):ℝ:=lpNorm f p AddCircle.haarAddCircle

theorem haarLp_nonneg (p:ℝ≥0∞)(f:Torus→ℂ):0≤haarLp p f:=lpNorm_nonneg

theorem haarLp_mul (p:ℝ≥0∞)(c:ℂ)(f:Torus→ℂ):
    haarLp p (fun t=>c*f t)=‖c‖*haarLp p f :=by
  change lpNorm (c • f) p AddCircle.haarAddCircle=_
  rw[lpNorm_const_smul]
  rfl

theorem haarLp_add (p:ℝ≥0∞)(hp:1≤p){f g:Torus→ℂ}(hf:Continuous f):
    haarLp p (fun t=>f t+g t)≤haarLp p f+haarLp p g :=by
  exact lpNorm_add_le (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hp

theorem haarLp_translate (p:ℝ≥0∞){f:Torus→ℂ}(hf:Continuous f)(s:Torus):
    haarLp p (fun t=>f (t+s))=haarLp p f:=by
  unfold haarLp
  simp only[←toReal_eLpNorm]
  congr 1
  exact eLpNorm_comp_measurePreserving hf.aestronglyMeasurable
    (measurePreserving_add_right AddCircle.haarAddCircle s)

theorem toCircle_unit_surjective {z:ℂ}(hz:‖z‖=1):∃s:Torus,(AddCircle.toCircle s:ℂ)=z:=by
  let f:=AddCircle.homeomorphCircle (by norm_num : (1:ℝ)≠0)
  have h:=f.surjective (⟨z,by exact mem_sphere_zero_iff_norm.mpr hz⟩ : Circle)
  obtain ⟨s,hs⟩:=h
  refine ⟨s,?_⟩
  rw[AddCircle.homeomorphCircle_apply] at hs
  exact congrArg Subtype.val hs

theorem haarLp_symmetric (p:ℝ≥0∞)(hp:1≤p)(k:ℕ)(a b c d u z:ℂ)(hz:‖z‖=1):
    haarLp p (fun t=>R533.realSymmetricCombo
      (fun v=>R533.Phase.eval k a b c d ((AddCircle.toCircle t:ℂ)*v)) u z)
      ≤‖u‖*haarLp p (fourHaarEval k a b c d):=by
  obtain ⟨s,hs⟩:=toCircle_unit_surjective hz
  obtain ⟨r,hr⟩:=toCircle_unit_surjective (show ‖conj z‖=1 by simpa using hz)
  let F:=fourHaarEval k a b c d
  have hF:Continuous F:=continuous_fourHaarEval k a b c d 
  have hS:(fun t=>R533.realSymmetricCombo
      (fun v=>R533.Phase.eval k a b c d ((AddCircle.toCircle t:ℂ)*v)) u z)
      = fun t=> (1/2:ℂ)*(u*F (t+s)+conj u*F (t+r)):=by
    funext t
    simp only[R533.realSymmetricCombo,F,fourHaarEval,AddCircle.toCircle_add,Circle.coe_mul,hs,hr]
    ring
  rw[hS,haarLp_mul]
  have hT:=haarLp_add p hp (f:=fun t=>u*F (t+s)) (g:=fun t=>conj u*F (t+r))
    (continuous_const.mul (hF.comp (continuous_id.add continuous_const)))
  rw[haarLp_mul,haarLp_mul,haarLp_translate p hF,haarLp_translate p hF,Complex.norm_conj] at hT
  have hc:‖(1/2:ℂ)‖=(1/2:ℝ):=by norm_num[norm_div]
  rw[hc]
  linarith

theorem actual_real_sign_Lp_upper (p:ℝ≥0∞)(hp:1≤p)(k:ℕ)(hk:k=1∨k=2)
    (a b c d u v w y:ℂ)(hu:R533.Phase.realSign u)(hv:R533.Phase.realSign v)
    (hw:R533.Phase.realSign w)(hy:R533.Phase.realSign y):
    haarLp p (fourHaarEval k (u*a) (v*b) (w*c) (y*d))≤
      Real.sqrt 2*haarLp p (fourHaarEval k a b c d):=by
  obtain ⟨q,hq0,hq1,zL,zR,uL,uR,hzL,hzR,huL,huR,h⟩:=
    R533.Phase.real_sign_translation_representation k hk u v w y hu hv hw hy
  let L:Torus→ℂ:=fun t=>R533.realSymmetricCombo (fun v=>R533.Phase.eval k a b c d ((AddCircle.toCircle t:ℂ)*v)) uL zL
  let R:Torus→ℂ:=fun t=>R533.realSymmetricCombo (fun v=>R533.Phase.eval k a b c d ((AddCircle.toCircle t:ℂ)*v)) uR zR
  have hfun:fourHaarEval k (u*a) (v*b) (w*c) (y*d)=fun t=>u*(((1-q:ℝ):ℂ)*L t+(q:ℂ)*R t):=by
    funext t
    exact h a b c d (AddCircle.toCircle t)
  have hL:Continuous L:=by
    unfold L R533.realSymmetricCombo R533.Phase.eval
    fun_prop
  have hn:‖u‖=1:=by rcases hu with rfl|rfl <;> simp
  have hS:=haarLp_add p hp (f:=fun t=>((1-q:ℝ):ℂ)*L t) (g:=fun t=>(q:ℂ)*R t)
    (continuous_const.mul hL)
  have hLB:=haarLp_symmetric p hp k a b c d uL zL hzL
  have hRB:=haarLp_symmetric p hp k a b c d uR zR hzR
  rw[huL] at hLB
  rw[huR] at hRB
  rw[haarLp_mul,haarLp_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hq1),Real.norm_eq_abs,abs_of_nonneg hq0] at hS
  rw[hfun,haarLp_mul,hn,one_mul]
  refine hS.trans ?_
  calc
    _≤(1-q)*(Real.sqrt 2*haarLp p (fourHaarEval k a b c d))+q*(Real.sqrt 2*haarLp p (fourHaarEval k a b c d)) :=
      add_le_add (mul_le_mul_of_nonneg_left hLB (sub_nonneg.mpr hq1)) (mul_le_mul_of_nonneg_left hRB hq0)
    _=_:=by ring
end
end R533.Actual
