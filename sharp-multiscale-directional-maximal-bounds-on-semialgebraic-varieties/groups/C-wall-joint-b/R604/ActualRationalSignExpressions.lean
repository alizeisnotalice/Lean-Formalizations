module
public import R604.ActualFiberSturmExistence

@[expose] public section
namespace R604
open Set MvPolynomial
noncomputable section

/-- A polynomial numerator and denominator, with an explicit domain.
No division assertion is made at an invalid parameter. -/
structure ParameterRational (n:ℕ) where
  num:MvPolynomial (Fin n) ℝ
  den:MvPolynomial (Fin n) ℝ

def ParameterRational.value {n:ℕ}(r:ParameterRational n)(x:Ambient n):ℝ:=
  saEval r.num x/saEval r.den x

def ParameterRational.valid {n:ℕ}(r:ParameterRational n)(x:Ambient n):Prop:=
  saEval r.den x≠0

def ParameterRational.ofPolynomial {n:ℕ}(p:MvPolynomial (Fin n) ℝ):ParameterRational n:=⟨p,1⟩

def ParameterRational.add {n:ℕ}(r s:ParameterRational n):ParameterRational n:=
  ⟨r.num*s.den+s.num*r.den,r.den*s.den⟩

def ParameterRational.mul {n:ℕ}(r s:ParameterRational n):ParameterRational n:=
  ⟨r.num*s.num,r.den*s.den⟩

def ParameterRational.neg {n:ℕ}(r:ParameterRational n):ParameterRational n:=
  ⟨-r.num,r.den⟩

def ParameterRational.inv {n:ℕ}(r:ParameterRational n):ParameterRational n:=
  ⟨r.den,r.num⟩

theorem ParameterRational.ofPolynomial_valid {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(x:Ambient n):
    (ParameterRational.ofPolynomial p).valid x:=by
  simp [ParameterRational.valid,ParameterRational.ofPolynomial,saEval]

theorem ParameterRational.ofPolynomial_value {n:ℕ}(p:MvPolynomial (Fin n) ℝ)(x:Ambient n):
    (ParameterRational.ofPolynomial p).value x=saEval p x:=by
  simp [ParameterRational.value,ParameterRational.ofPolynomial,saEval]

theorem ParameterRational.add_valid {n:ℕ}(r s:ParameterRational n)(x:Ambient n)
    (hr:r.valid x)(hs:s.valid x):(r.add s).valid x:=by
  simpa [ParameterRational.valid,ParameterRational.add,saEval] using
    mul_ne_zero hr hs

theorem ParameterRational.add_value {n:ℕ}(r s:ParameterRational n)(x:Ambient n)
    (hr:r.valid x)(hs:s.valid x):(r.add s).value x=r.value x+s.value x:=by
  unfold ParameterRational.valid at hr hs
  simp [ParameterRational.value,ParameterRational.add,saEval]
  simpa only [saEval,mul_comm (MvPolynomial.eval (fun i=>x i) r.den) (MvPolynomial.eval (fun i=>x i) s.num)] using (div_add_div (a:=saEval r.num x) (c:=saEval s.num x) hr hs).symm

theorem ParameterRational.mul_valid {n:ℕ}(r s:ParameterRational n)(x:Ambient n)
    (hr:r.valid x)(hs:s.valid x):(r.mul s).valid x:=by
  simpa [ParameterRational.valid,ParameterRational.mul,saEval] using
    mul_ne_zero hr hs

theorem ParameterRational.mul_value {n:ℕ}(r s:ParameterRational n)(x:Ambient n):
    (r.mul s).value x=r.value x*s.value x:=by
  simp [ParameterRational.value,ParameterRational.mul,saEval,mul_div_mul_comm]

theorem ParameterRational.neg_value {n:ℕ}(r:ParameterRational n)(x:Ambient n):
    r.neg.value x= -r.value x:=by simp [ParameterRational.value,ParameterRational.neg,saEval,neg_div]

theorem ParameterRational.inv_valid {n:ℕ}(r:ParameterRational n)(x:Ambient n)
    (h:r.value x≠0):r.inv.valid x:=by
  exact fun h0=>h (by simp [ParameterRational.value,show saEval r.num x=0 from h0])

theorem ParameterRational.inv_value {n:ℕ}(r:ParameterRational n)(x:Ambient n):
    r.inv.value x=(r.value x)⁻¹:=by
  simp [ParameterRational.value,ParameterRational.inv,inv_div]

def ParameterRational.validExpr {n:ℕ}(r:ParameterRational n):SAExpr n:=
  .neg (.eqZero r.den)

def ParameterRational.zeroExpr {n:ℕ}(r:ParameterRational n):SAExpr n:=
  .conj r.validExpr (.eqZero r.num)

def ParameterRational.posExpr {n:ℕ}(r:ParameterRational n):SAExpr n:=
  .conj r.validExpr (.gtZero (r.num*r.den))

theorem ParameterRational.validExpr_exact {n:ℕ}(r:ParameterRational n)(x:Ambient n):
    r.validExpr.holds x↔r.valid x:=Iff.rfl

theorem ParameterRational.zeroExpr_exact {n:ℕ}(r:ParameterRational n)(x:Ambient n):
    r.zeroExpr.holds x↔r.valid x∧r.value x=0:=by
  change r.valid x ∧ saEval r.num x=0 ↔ _
  simp [ParameterRational.valid,ParameterRational.value,div_eq_zero_iff]; tauto

theorem ParameterRational.posExpr_exact {n:ℕ}(r:ParameterRational n)(x:Ambient n):
    r.posExpr.holds x↔r.valid x∧0<r.value x:=by
  change r.valid x ∧ 0<saEval (r.num*r.den) x ↔ _
  rw [show saEval (r.num*r.den) x=saEval r.num x*saEval r.den x from map_mul _ _ _]
  simp [ParameterRational.value,div_pos_iff,mul_pos_iff]

end
end R604
