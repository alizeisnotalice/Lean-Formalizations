module
public import R533.ActualSidonOperators
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

@[expose] public section
namespace R533.Actual
open Real Complex Finset Set
open scoped BigOperators
noncomputable section

def cis (x:ℝ):ℂ:=Circle.exp x

theorem cis_norm (x:ℝ):‖cis x‖=1:=Circle.norm_coe _

theorem cis_add (x y:ℝ):cis (x+y)=cis x * cis y:=by
  unfold cis
  rw[Circle.exp_add,Circle.coe_mul]

theorem cis_zero:cis 0=1:=by simp[cis]
theorem cis_pi:cis π=-1:=by
  unfold cis
  rw[Circle.coe_exp,Complex.exp_pi_mul_I]

theorem cis_re (x:ℝ):(cis x).re=Real.cos x:=by
  unfold cis
  rw[Circle.coe_exp,Complex.exp_mul_I]
  simp [←Complex.ofReal_cos]

theorem cis_zpow (x:ℝ)(n:ℤ):cis ((n:ℝ)*x)=cis x ^ n:=by
  have H:=congrArg (fun u:Circle=>(u:ℂ)) (Circle.exp_zsmul x n)
  change cis (n • x)=_ at H
  rw[zsmul_eq_mul] at H
  exact H

theorem cis_congruent_iff (x y:ℝ):cis x=cis y↔phaseCongruent x y:=by
  unfold cis phaseCongruent
  rw[Circle.coe_inj,Circle.exp_eq_exp]

theorem cis_represent {z:ℂ}(hz:‖z‖=1):∃t:ℝ,cis t=z:=by
  refine ⟨z.arg,?_⟩
  unfold cis
  rw[Circle.coe_exp]
  have h:=Complex.norm_mul_exp_arg_mul_I z
  rwa[hz,Complex.ofReal_one,one_mul] at h

theorem coefficient_arg_rep (a:ℂ):a=(‖a‖:ℂ)*cis a.arg:=by
  unfold cis
  rw[Circle.coe_exp]
  exact (Complex.norm_mul_exp_arg_mul_I a).symm

theorem cis_mul_laurent_re {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ)(s t:ℝ):
    (cis s*evalLaurent n a (cis t)).re=
      ∑i,‖a i‖*Real.cos ((a i).arg+s+(n i:ℝ)*t):=by
  unfold evalLaurent
  rw[Finset.mul_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  conv_lhs => rw[coefficient_arg_rep (a i)]
  rw[←cis_zpow,show cis s*((‖a i‖:ℂ)*cis (a i).arg*cis ((n i:ℝ)*t))=
      (‖a i‖:ℂ)*(cis ((a i).arg)*cis s*cis ((n i:ℝ)*t)) by ring,
    ←cis_add,←cis_add,Complex.mul_re]
  simp[cis_re]

/-- True orbit of phases under common phase and translation. -/
def phaseOrbit {m:ℕ}(n:Fin m→ℤ)(φ x:Fin m→ℝ):Prop:=
  ∃s t:ℝ,∀i,phaseCongruent (x i) (φ i+s+(n i:ℝ)*t)

theorem phaseOrbit_cos_bound_to_norm {m:ℕ}(n:Fin m→ℤ)(a:Fin m→ℂ)
    (x:Fin m→ℝ)(hOrbit:phaseOrbit n (fun i=>(a i).arg) x):
    ∑i,‖a i‖*Real.cos (x i)≤circleNorm n a :=by
  obtain ⟨s,t,h⟩:=hOrbit
  have hh(i):Real.cos (x i)=Real.cos ((a i).arg+s+(n i:ℝ)*t):=by
    have he:=(cis_congruent_iff _ _).2 (h i)
    simpa only[cis_re] using congrArg Complex.re he
  simp_rw[hh,←cis_mul_laurent_re]
  calc
    _≤‖cis s*evalLaurent n a (cis t)‖:=Complex.re_le_norm _
    _=‖evalLaurent n a (cis t)‖:=by rw[norm_mul,cis_norm,one_mul]
    _≤circleNorm n a:=circleNorm_bound n a _ (cis_norm t)

theorem phaseCongruent_refl (t:ℝ):phaseCongruent t t:=⟨0,by simp⟩

theorem phaseCongruent_symm {x y:ℝ}(h:phaseCongruent x y):phaseCongruent y x:=by
  obtain ⟨r,hr⟩:=h
  refine ⟨-r,?_⟩
  push_cast
  linarith

theorem phaseCongruent_trans {x y z:ℝ}(h:phaseCongruent x y)(g:phaseCongruent y z):
    phaseCongruent x z:=by
  obtain ⟨r,hr⟩:=h
  obtain ⟨s,hs⟩:=g
  refine ⟨r+s,?_⟩
  push_cast
  linarith

theorem phaseCongruent_cos {x y:ℝ}(h:phaseCongruent x y):Real.cos x=Real.cos y:=by
  obtain ⟨r,rfl⟩:=h
  exact Real.cos_add_int_mul_two_pi y r

theorem rotate_to_real (z:ℂ):∃s:ℝ,cis s*z=(‖z‖:ℂ):=by
  refine ⟨-z.arg,?_⟩
  calc
    _=cis (-z.arg)*((‖z‖:ℂ)*cis z.arg):=congrArg (fun w:ℂ=>cis (-z.arg)*w) (coefficient_arg_rep z)
    _=(‖z‖:ℂ)*(cis (-z.arg)*cis z.arg):=by ring
    _=‖z‖:=by rw[←cis_add,neg_add_cancel,cis_zero,mul_one]
end
end R533.Actual
