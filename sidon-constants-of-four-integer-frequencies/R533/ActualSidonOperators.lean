module
public import R533.ActualSidonNormalized

@[expose] public section
namespace R533.Actual
open Real Set Finset
open scoped BigOperators
noncomputable section

def realSign (s:ℂ):Prop:=s=1∨s=-1
def complexSign (s:ℂ):Prop:=‖s‖=1

def signOperatorBound {m:ℕ}(n:Fin m→ℤ)(S:ℂ→Prop)(C:ℝ):Prop:=
  ∀a:Fin m→ℂ,∀M:ℝ,laurentBound n a M →
    ∀s:Fin m→ℂ,(∀i,S (s i))→laurentBound n (fun i=>s i*a i) (C*M)

def signOperatorConstant {m:ℕ}(n:Fin m→ℤ)(S:ℂ→Prop):ℝ:=
  sInf {C|signOperatorBound n S C}

theorem align_phase (a:ℂ):∃u:ℂ,complexSign u∧u*a=(‖a‖:ℂ):=by
  by_cases ha:a=0
  · exact ⟨1,by simp[complexSign],by simp[ha]⟩
  refine ⟨(‖a‖:ℂ)/a,?_,div_mul_cancel₀ _ ha⟩
  simp[complexSign,norm_div,ha]

theorem complexSignBound_iff_sidonBound {m:ℕ}(n:Fin m→ℤ)(C:ℝ):
    signOperatorBound n complexSign C↔sidonBound n C:=by
  classical
  constructor
  · intro h a M hM
    choose s hs he using fun i:Fin m=>align_phase (a i)
    have H:=h a M hM s hs 1 norm_one
    unfold evalLaurent at H
    simp only[one_zpow,mul_one,he,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] at H
    exact (le_abs_self _).trans H
  · intro h a M hM s hs z hz
    have hm:coefficientMass (fun i=>s i*a i)=coefficientMass a:=by
      unfold coefficientMass
      apply Finset.sum_congr rfl
      intro i _
      rw[norm_mul,hs i,one_mul]
    calc
      _≤coefficientMass (fun i=>s i*a i):=evalLaurent_triangle n _ hz
      _=coefficientMass a:=hm
      _≤C*M:=h a M hM

theorem complexSign_constant_eq_sidon {m:ℕ}(n:Fin m→ℤ):
    signOperatorConstant n complexSign=sidonConstant n:=by
  unfold signOperatorConstant sidonConstant
  congr 1
  ext C
  exact complexSignBound_iff_sidonBound n C

theorem realSign_imp_complexSign {s:ℂ}(h:realSign s):complexSign s:=by
  rcases h with rfl|rfl <;> simp[complexSign]

theorem realSign_bound_of_complex {m:ℕ}(n:Fin m→ℤ){C:ℝ}(h:signOperatorBound n complexSign C):
    signOperatorBound n realSign C:=by
  intro a M hM s hs
  exact h a M hM s (fun i=>realSign_imp_complexSign (hs i))

theorem signBound_set_closed {m:ℕ}(n:Fin m→ℤ)(S:ℂ→Prop):
    IsClosed {C:ℝ|signOperatorBound n S C}:=by
  have he:{C:ℝ|signOperatorBound n S C}=⋂a:Fin m→ℂ,⋂M:ℝ,⋂_h:laurentBound n a M,
      ⋂s:Fin m→ℂ,⋂_hs:(∀i,S (s i)),⋂z:ℂ,⋂_hz:‖z‖=1,
      {C:ℝ|‖evalLaurent n (fun i=>s i*a i) z‖≤C*M}:=by
    ext C
    simp[signOperatorBound,laurentBound]
  rw[he]
  exact isClosed_iInter fun a=>isClosed_iInter fun M=>isClosed_iInter fun _=>
    isClosed_iInter fun s=>isClosed_iInter fun _=>isClosed_iInter fun z=>isClosed_iInter fun _=>
      isClosed_le continuous_const (continuous_id.mul continuous_const)

theorem signBound_one_le {m:ℕ}(hm:0<m)(n:Fin m→ℤ)(S:ℂ→Prop)(h1:S 1)
    (C:ℝ)(h:signOperatorBound n S C):1≤C:=by
  classical
  let j:Fin m:=⟨0,hm⟩
  let a:Fin m→ℂ:=fun i=>if i=j then 1 else 0
  have hP:laurentBound n a 1:=by
    intro z hz
    simp[evalLaurent,a,Finset.sum_ite_eq',norm_zpow,hz]
  have H:=h a 1 hP (fun _=>1) (fun _=>h1) 1 norm_one
  simpa[evalLaurent,a,Finset.sum_ite_eq'] using H

theorem realSignConstant_isLeast {m:ℕ}(hm:0<m)(n:Fin m→ℤ)(hn:Function.Injective n):
    IsLeast {C:ℝ|signOperatorBound n realSign C} (signOperatorConstant n realSign):=
  (signBound_set_closed n realSign).isLeast_csInf
    ⟨m,realSign_bound_of_complex n ((complexSignBound_iff_sidonBound n m).2 (cardinal_sidonBound n hn))⟩
    ⟨1,fun C h=>signBound_one_le hm n _ (Or.inl rfl) C h⟩

theorem signConst_real_le_complex {m:ℕ}(hm:0<m)(n:Fin m→ℤ)(hn:Function.Injective n):
    signOperatorConstant n realSign≤sidonConstant n:=
  (realSignConstant_isLeast hm n hn).2
    (realSign_bound_of_complex n ((complexSignBound_iff_sidonBound n _).2 (sidonConstant_isLeast hm n hn).1))
end
end R533.Actual
