module
public import R587.PublicPaperVocabulary
public import R587.ActualCornerWordRecurrence
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A:Type*}[CStarAlgebra A]

-- R587.cornerRoot is defined in the literal public mathematical vocabulary.
-- R587.cornerSigma is defined in the literal public mathematical vocabulary.
def cornerRadial (Q:A)(U:Bool→A)(t:ℝ):A:=(1/(2*cornerRoot t))•cornerSignSum Q U t 1
def cornerNormalizedSum (Q:A)(U:Bool→A)(t:ℝ)(m:ℕ):A:=(cornerRoot t)⁻¹^m•cornerSignSum Q U t m

def cornerChebU (Q S:A):ℕ→A
  | 0=>Q
  | 1=>(2:ℝ)•S
  | m+2=>((2:ℝ)•S)*cornerChebU Q S (m+1)-cornerChebU Q S m

def cornerChebP (Q S:A)(t:ℝ):ℕ→A
  | 0=>Q
  | 1=>(Real.sqrt (1+cornerSigma t))⁻¹•cornerChebU Q S 1
  | m+2=>(Real.sqrt (1+cornerSigma t))⁻¹•(cornerChebU Q S (m+2)-cornerSigma t•cornerChebU Q S m)

theorem cornerRoot_pos {t:ℝ}(ht:0<t)(ht2:t<2):0<cornerRoot t:=
  Real.sqrt_pos_of_pos (mul_pos ht (sub_pos.mpr ht2))

theorem cornerRoot_sq {t:ℝ}(ht:0<t)(ht2:t<2):cornerRoot t^2=t*(2-t):=
  Real.sq_sqrt (mul_nonneg ht.le (sub_nonneg.mpr ht2.le))

theorem cornerNormalizedSum_one (Q:A)(U:Bool→A){t:ℝ}(ht:0<t)(ht2:t<2):
    cornerNormalizedSum Q U t 1=(2:ℝ)•cornerRadial Q U t:=by
  simp only [cornerNormalizedSum,pow_one,cornerRadial,smul_smul]
  congr 1
  have hd:cornerRoot t≠0:=(cornerRoot_pos ht ht2).ne'
  field_simp

theorem cornerNormalizedSum_recurrence_one (Q:A)(U:Bool→A){t:ℝ}(ht:0<t)(ht2:t<2)
    (hQ:Q*Q=Q)(hU₁:U false*U true=1)(hU₂:U true*U false=1):
    cornerNormalizedSum Q U t 1*cornerNormalizedSum Q U t 1=
      cornerNormalizedSum Q U t 2+(1+cornerSigma t)•Q:=by
  simp only [cornerNormalizedSum,pow_one,mul_smul_comm,smul_mul_assoc,smul_smul,
    cornerSignSum_recurrence_one Q U t hQ hU₁ hU₂,smul_add]
  rw [←pow_two]
  congr 1
  congr 1
  have hd:cornerRoot t≠0:=(cornerRoot_pos ht ht2).ne'
  rw [←mul_assoc,←pow_two,inv_pow,cornerRoot_sq ht ht2]
  unfold cornerSigma
  field_simp [ht.ne',show 2-t≠0 by linarith]
  <;> ring

theorem cornerNormalizedSum_recurrence_succ (Q:A)(U:Bool→A){t:ℝ}(ht:0<t)(ht2:t<2)
    (hQ:Q*Q=Q)(hU₁:U false*U true=1)(hU₂:U true*U false=1)(m:ℕ):
    cornerNormalizedSum Q U t 1*cornerNormalizedSum Q U t (m+2)=
      cornerNormalizedSum Q U t (m+3)+cornerNormalizedSum Q U t (m+1):=by
  simp only [cornerNormalizedSum,pow_one,mul_smul_comm,smul_mul_assoc,smul_smul,
    cornerSignSum_recurrence_succ Q U t hQ hU₁ hU₂,smul_add]
  have hd:cornerRoot t≠0:=(cornerRoot_pos ht ht2).ne'
  have he:((cornerRoot t)⁻¹)^(m+2)*(cornerRoot t)⁻¹=((cornerRoot t)⁻¹)^(m+3):=by
    rw [pow_succ];ring
  rw [he]
  congr 1
  congr 1
  rw [←mul_assoc,he,show m+3=m+1+2 by omega,pow_add,mul_assoc]
  have hh:(cornerRoot t)⁻¹^2*(t*(2-t))=1:=by
    rw [←cornerRoot_sq ht ht2]
    field_simp
  rw [hh,mul_one]

theorem cornerChebU_left (Q S:A)(hQ:Q*Q=Q)(hS:Q*S=S)(m:ℕ):
    Q*cornerChebU Q S m=cornerChebU Q S m:=by
  induction m using Nat.twoStepInduction with
  | zero=>exact hQ
  | one=>simp [cornerChebU,mul_smul_comm,hS]
  | more m ih₀ ih₁=>simp [cornerChebU,mul_sub,←mul_assoc,mul_smul_comm,hS,ih₀]

theorem cornerChebU_right (Q S:A)(hQ:Q*Q=Q)(hS:S*Q=S)(m:ℕ):
    cornerChebU Q S m*Q=cornerChebU Q S m:=by
  induction m using Nat.twoStepInduction with
  | zero=>exact hQ
  | one=>simp [cornerChebU,smul_mul_assoc,hS]
  | more m ih₀ ih₁=>simp [cornerChebU,sub_mul,mul_assoc,ih₀,ih₁]

theorem cornerNormalizedSum_cheb (Q:A)(U:Bool→A){t:ℝ}(ht:0<t)(ht2:t<2)
    (hQ:Q*Q=Q)(hU₁:U false*U true=1)(hU₂:U true*U false=1):
    ∀m,cornerNormalizedSum Q U t (m+2)=
      cornerChebU Q (cornerRadial Q U t) (m+2)-cornerSigma t•cornerChebU Q (cornerRadial Q U t) m:=by
  let S:=cornerRadial Q U t
  have hOne:cornerNormalizedSum Q U t 1=(2:ℝ)•S:=cornerNormalizedSum_one Q U ht ht2
  have hS: S*Q=S:=by
    unfold S cornerRadial
    rw [smul_mul_assoc,cornerSignSum_right_unit Q U t hQ]
  have hS2:cornerNormalizedSum Q U t 2=cornerChebU Q S 2-cornerSigma t•cornerChebU Q S 0:=by
    have H:=cornerNormalizedSum_recurrence_one Q U ht ht2 hQ hU₁ hU₂
    rw [hOne] at H
    simp only [cornerChebU,add_smul,one_smul] at *
    rw [eq_sub_of_add_eq H.symm]
    abel
  intro m
  induction m using Nat.twoStepInduction with
  | zero=>exact hS2
  | one=>
    have H:=cornerNormalizedSum_recurrence_succ Q U ht ht2 hQ hU₁ hU₂ 0
    rw [hOne,hS2] at H
    change ((2:ℝ)•S)*(cornerChebU Q S 2-cornerSigma t•Q)=cornerNormalizedSum Q U t 3+(2:ℝ)•S at H
    change cornerNormalizedSum Q U t 3=((2:ℝ)•S)*cornerChebU Q S 2-cornerChebU Q S 1-cornerSigma t•cornerChebU Q S 1
    simp only [cornerChebU,mul_sub,mul_smul_comm,smul_mul_assoc,hS] at H ⊢
    rw [eq_sub_of_add_eq H.symm]
    abel
  | more m ih₀ ih₁=>
    have H:=cornerNormalizedSum_recurrence_succ Q U ht ht2 hQ hU₁ hU₂ (m+1)
    rw [hOne,ih₁,ih₀] at H
    change cornerNormalizedSum Q U t (m+4)=
      (((2:ℝ)•S)*cornerChebU Q S (m+3)-cornerChebU Q S (m+2))-
      cornerSigma t•(((2:ℝ)•S)*cornerChebU Q S (m+1)-cornerChebU Q S m)
    simp only [mul_sub,mul_smul_comm,smul_sub] at H ⊢
    rw [eq_sub_of_add_eq H.symm]
    abel

theorem cornerChebP_expansion (Q:A)(U:Bool→A){t:ℝ}(ht:0<t)(ht2:t<2)
    (hQ:Q*Q=Q)(hU₁:U false*U true=1)(hU₂:U true*U false=1)(m:ℕ):
    cornerChebP Q (cornerRadial Q U t) t (m+1)=
      ((Real.sqrt (1+cornerSigma t))⁻¹*((cornerRoot t)⁻¹)^(m+1))•
        ((allCornerSigns (m+1)).map (cornerWord Q U t)).sum:=by
  cases m with
  | zero=>
    change (Real.sqrt (1+cornerSigma t))⁻¹•((2:ℝ)•cornerRadial Q U t)=_
    rw [←cornerNormalizedSum_one Q U ht ht2]
    simp only [cornerNormalizedSum,cornerSignSum_wordSum,smul_smul]
  | succ m=>
    rw [cornerChebP,←cornerNormalizedSum_cheb Q U ht ht2 hQ hU₁ hU₂ m]
    simp only [cornerNormalizedSum,cornerSignSum_wordSum,smul_smul]

end R587
