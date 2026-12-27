module

public import R466.ActualCDModifiedKernelPair
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

/-! Genuine two-variable higher Szegő atoms and their radial Haar H¹/H²
bounds. All pairing calculations refer to the complex analytic kernel. -/
namespace R466.CD
noncomputable section
open Classical Complex MeasureTheory Set
open scoped BigOperators ENNReal ComplexConjugate
local instance : Fact (0<(1:ℝ)) := ⟨zero_lt_one⟩

abbrev CDPoint := Fin 2→ℂ
abbrev CDTorus := Fin 2→CAngle
def cdHaar : Measure CDTorus := Measure.pi (fun _=>cHaar)
def cdDisk (z:CDPoint) : Prop := ∀j,‖z j‖<1
def cdWeight (z:CDPoint) : ℝ := ∏j,(1-‖z j‖^2)
def cdDenom (z w:CDPoint) : ℝ := ∏j,‖1-conj (z j)*w j‖
def cdGramSq (z w:CDPoint) : ℝ := cdWeight z*cdWeight w/(cdDenom z w)^2

lemma cdWeight_pos {z : CDPoint} (hz:cdDisk z) : 0<cdWeight z := by
  unfold cdWeight
  exact Finset.prod_pos fun j hj=>by have := hz j; nlinarith [norm_nonneg (z j)]

lemma cdDenom_pos {z w:CDPoint} (hz:cdDisk z) (hw:cdDisk w) : 0<cdDenom z w := by
  unfold cdDenom
  apply Finset.prod_pos
  intro j hj
  apply norm_pos_iff.mpr
  intro h
  have he : conj (z j)*w j=1 := by linear_combination -h
  have hn := congrArg norm he
  rw [norm_mul,norm_conj,norm_one] at hn
  have h1:=hz j
  have h2:=hw j
  nlinarith [norm_nonneg (z j),norm_nonneg (w j)]

lemma cdGramSq_nonneg {z w:CDPoint} (hz:cdDisk z) (hw:cdDisk w) : 0≤cdGramSq z w := by
  unfold cdGramSq
  positivity [cdWeight_pos hz,cdWeight_pos hw]

lemma cdGramSq_symm (z w:CDPoint) : cdGramSq z w=cdGramSq w z := by
  have h : cdDenom z w=cdDenom w z := by
    unfold cdDenom
    apply Finset.prod_congr rfl
    intro j hj
    rw [←norm_conj]
    congr 1
    simp [mul_comm]
  rw [cdGramSq,cdGramSq,h,mul_comm (cdWeight z)]

lemma cdGramSq_le_one {z w:CDPoint} (hz:cdDisk z) (hw:cdDisk w) : cdGramSq z w≤1 := by
  have hcoord : ∀j,(1-‖z j‖^2)*(1-‖w j‖^2)≤‖1-conj (z j)*w j‖^2 := by
    intro j
    have he : ‖1-conj (z j)*w j‖^2-(1-‖z j‖^2)*(1-‖w j‖^2)=‖z j-w j‖^2 := by
      simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
        Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,Complex.conj_re,Complex.conj_im]
      ring
    linarith [sq_nonneg ‖z j-w j‖]
  apply (div_le_iff₀ (sq_pos_of_pos (cdDenom_pos hz hw))).mpr
  unfold cdWeight cdDenom
  rw [←Finset.prod_mul_distrib,←Finset.prod_pow,one_mul]
  exact Finset.prod_le_prod₀ (fun j _=>by
    have h1:=hz j; have h2:=hw j
    exact mul_nonneg (by nlinarith [norm_nonneg (z j)]) (by nlinarith [norm_nonneg (w j)]))
    (fun j _=>hcoord j)

def rawCDAtom (k:ℕ) (z:CDPoint) (w:CDPoint) : ℂ :=
  (cdWeight z:ℂ)^(k+1)*∏j,(1-conj (z j)*w j)⁻¹^(k+1)

def radCDPoint (r:ℝ) (ξ:CDTorus) : CDPoint := fun j=>(r:ℂ)*circPhase (ξ j)

def radialCDAtom (k:ℕ) (r:ℝ) (z:CDPoint) (ξ:CDTorus) : ℂ :=
  rawCDAtom k z (radCDPoint r ξ)

set_option maxHeartbeats 2000000 in
lemma radialCDAtom_eq (k:ℕ) (r:ℝ) (z:CDPoint) (ξ:CDTorus) :
    radialCDAtom k r z ξ=(cdWeight z:ℂ)^(k+1)*
      ∏j,modifiedKernel k ((r:ℂ)*conj (z j)) (ξ j) := by
  unfold radialCDAtom rawCDAtom radCDPoint
  apply congrArg (fun u:ℂ=>(cdWeight z:ℂ)^(k+1)*u)
  apply Finset.prod_congr rfl
  intro j hj
  unfold modifiedKernel
  rw [←mul_assoc,mul_comm (conj (z j)) (r:ℂ)]

lemma radialMul_norm_lt {r:ℝ} (hr:0≤r) (hr1:r≤1) {z:ℂ} (hz:‖z‖<1) :
    ‖(r:ℂ)*conj z‖<1 := by
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,norm_conj]
  nlinarith [mul_le_mul_of_nonneg_right hr1 (norm_nonneg z)]

lemma radialCDAtom_cont (k:ℕ) {r:ℝ} (hr:0≤r) (hr1:r≤1) {z:CDPoint} (hz:cdDisk z) :
    Continuous (radialCDAtom k r z) := by
  have he : radialCDAtom k r z = fun ξ : CDTorus => (cdWeight z:ℂ)^(k+1)* ∏j,modifiedKernel k ((r:ℂ)*conj (z j)) (ξ j) := funext (radialCDAtom_eq k r z)
  rw [he]
  exact continuous_const.mul (continuous_finsetProd _ fun j _=>
    (modifiedKernel_cont k (radialMul_norm_lt hr hr1 (hz j))).comp (continuous_apply j))

theorem radialCDAtom_L1_bound (k:ℕ) (hk:1≤k) {r:ℝ} (hr:0≤r) (hr1:r≤1)
    {z:CDPoint} (hz:cdDisk z) :
    (∫ξ,‖radialCDAtom k r z ξ‖ ∂cdHaar)≤(2:ℝ)^(2*(k-1))*cdWeight z := by
  have hpos:=cdWeight_pos hz
  simp_rw [radialCDAtom_eq,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos, norm_prod]
  rw [integral_const_mul,cdHaar,integral_fintype_prod_eq_prod (fun (j:Fin 2) (θ:CAngle)=>‖modifiedKernel k ((r:ℂ)*conj (z j)) θ‖)]
  have h : ∀j:Fin 2,(∫θ,‖modifiedKernel k ((r:ℂ)*conj (z j)) θ‖ ∂cHaar) ≤
      (2:ℝ)^(k-1)/(1-‖z j‖^2)^k := by
    intro j
    have hh:=modifiedKernel_L1_bound k hk (radialMul_norm_lt hr hr1 (hz j))
    apply hh.trans
    apply div_le_div_of_nonneg_left (by positivity) (pow_pos (by
      have := hz j
      nlinarith [norm_nonneg (z j)]) _)
    apply pow_le_pow_left₀ (by have := hz j; nlinarith [norm_nonneg (z j)])
    simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,norm_conj]
    have hj := hz j
    nlinarith [mul_self_le_mul_self hr hr1,mul_nonneg (sub_nonneg.mpr (mul_self_le_mul_self hr hr1)) (sq_nonneg ‖z j‖)]
  calc
    _ ≤ cdWeight z^(k+1)*∏j:Fin 2, (2:ℝ)^(k-1)/(1-‖z j‖^2)^k := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.prod_le_prod₀ (fun j _=>integral_nonneg fun _=>norm_nonneg _) (fun j _=>h j)
    _ = _ := by
      rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        Finset.prod_pow,←cdWeight,pow_succ,←pow_mul,mul_comm (k-1) 2]
      field_simp [hpos.ne']
      <;> ring

lemma radial_denom_compare {a:ℂ} (ha:‖a‖≤1) {t:ℝ} (ht:0≤t) (ht1:t≤1) :
    ‖1-a‖≤2*‖1-(t:ℂ)*a‖ := by
  have h1 : (1-t)*‖a‖≤‖1-(t:ℂ)*a‖ := by
    have hh:=norm_sub_norm_le (1:ℂ) ((t:ℂ)*a)
    simp [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht] at hh
    nlinarith [ha]
  calc
    _ ≤ ‖1-(t:ℂ)*a‖+‖((t:ℂ)-1)*a‖ := by
      convert norm_add_le (1-(t:ℂ)*a) (((t:ℂ)-1)*a) using 1
      ring
    _ ≤ _ := by
      rw [norm_mul,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonpos (sub_nonpos.mpr ht1)]
      rw [show -(t-1)=1-t by ring]
      change ‖(1:ℂ)-(t:ℂ)*a‖+(1-t)*‖a‖≤2*‖(1:ℂ)-(t:ℂ)*a‖
      rw [two_mul]
      exact add_le_add le_rfl h1

def radialPairConstant (k:ℕ) : ℝ := (squareCoeffConstant k)^2 * 2^(2*(2*k+1))

lemma radialCDAtom_pair_bound (k:ℕ) {r:ℝ} (hr:0≤r) (hr1:r≤1)
    {z w:CDPoint} (hz:cdDisk z) (hw:cdDisk w) :
    ‖∫ξ,radialCDAtom k r z ξ*conj (radialCDAtom k r w ξ) ∂cdHaar‖ ≤
      radialPairConstant k*
        (cdWeight z*cdWeight w)^(k+1)/(cdDenom z w)^(2*k+1) := by
  have hWz := cdWeight_pos hz
  have hWw := cdWeight_pos hw
  have he : (fun ξ=>radialCDAtom k r z ξ*conj (radialCDAtom k r w ξ)) =
      fun ξ=>((cdWeight z*cdWeight w:ℝ):ℂ)^(k+1)*
        ∏j,modifiedKernel k ((r:ℂ)*conj (z j)) (ξ j)*
          conj (modifiedKernel k ((r:ℂ)*conj (w j)) (ξ j)) := by
    funext ξ
    simp only [radialCDAtom_eq,map_mul,map_pow,map_prod,Complex.conj_ofReal,
      Complex.ofReal_mul,mul_pow,Finset.prod_mul_distrib]
    ring
  rw [he,integral_const_mul,cdHaar,integral_fintype_prod_eq_prod (fun (j:Fin 2) (θ:CAngle)=>modifiedKernel k ((r:ℂ)*conj (z j)) θ*conj (modifiedKernel k ((r:ℂ)*conj (w j)) θ)),norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos hWz hWw),norm_prod]
  have hOne : ∀j:Fin 2,‖∫θ,modifiedKernel k ((r:ℂ)*conj (z j)) θ*
      conj (modifiedKernel k ((r:ℂ)*conj (w j)) θ) ∂cHaar‖ ≤
      squareCoeffConstant k*2^(2*k+1)/‖1-conj (z j)*w j‖^(2*k+1) := by
    intro j
    apply (modifiedKernel_pair_bound k (radialMul_norm_lt hr hr1 (hz j))
      (radialMul_norm_lt hr hr1 (hw j))).trans
    have h := radial_denom_compare (a:=conj (z j)*w j)
      (by rw [norm_mul,norm_conj]; nlinarith [hz j,hw j,norm_nonneg (z j),norm_nonneg (w j)])
      (t:=r^2) (sq_nonneg _) (by nlinarith)
    have he : ((r:ℂ)*conj (z j))*conj ((r:ℂ)*conj (w j)) =
        ((r^2:ℝ):ℂ)*(conj (z j)*w j) := by simp [map_mul,Complex.conj_conj,Complex.ofReal_pow]; ring
    rw [he]
    have hD : 0<‖1-conj (z j)*w j‖ := by
      apply norm_pos_iff.mpr
      intro he'
      have hn:=congrArg norm (show conj (z j)*w j=1 by linear_combination -he')
      rw [norm_mul,norm_conj,norm_one] at hn
      nlinarith [hz j,hw j,norm_nonneg (z j),norm_nonneg (w j)]
    have hD' : 0<‖1-((r^2:ℝ):ℂ)*(conj (z j)*w j)‖ := by linarith
    apply (div_le_div_iff₀ (pow_pos hD' _) (pow_pos hD _)).mpr
    have hp := pow_le_pow_left₀ hD.le h (2*k+1)
    rw [mul_pow] at hp
    nlinarith [mul_le_mul_of_nonneg_left hp (squareCoeffConstant_pos k).le]
  calc
    _ ≤ (cdWeight z*cdWeight w)^(k+1)*
      ∏j:Fin 2,squareCoeffConstant k*2^(2*k+1)/‖1-conj (z j)*w j‖^(2*k+1) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.prod_le_prod₀ (fun _ _=>norm_nonneg _) (fun j _=>hOne j)
    _ = _ := by
      unfold radialPairConstant cdDenom
      rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        Finset.prod_pow,div_eq_mul_inv]
      rw [mul_pow (squareCoeffConstant k),←pow_mul,mul_comm (2*k+1) 2]
      ring

end
end R466.CD
