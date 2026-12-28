module
public import R533.ActualSecondInverseBridge
public import R533.ActualSecondMomentIdentity

@[expose] public section
namespace R533.Actual
open Complex Real Finset
open scoped BigOperators ComplexConjugate
noncomputable section

theorem ivX_actual:ivX=secondX secondY:=by
  simp only[iv0,iv1,iv2,iv3,iv4,iv5,ivX]
  simp only[secondX,secondW,secondK,secondMass,secondQ,secondSsq,secondMean]
  ring

theorem ivW_actual:ivW=secondW secondY:=by
  simp only[iv0,iv10,iv6,iv7,iv8,iv9,ivW]
  simp only[secondX,secondW,secondK,secondMass,secondQ,secondSsq,secondMean]
  ring

theorem ivK_actual:ivK=secondK secondY:=by
  simp only[iv0,iv11,iv12,iv13,iv14,iv15,iv16,ivK]
  simp only[secondX,secondW,secondK,secondMass,secondQ,secondSsq,secondMean]
  ring

theorem ivMass_actual:ivMass=secondMass secondY:=by
  simp only[iv0,iv1,iv10,iv2,iv20,iv21,iv22,iv23,iv3,iv4,iv5,iv6,iv7,iv8,iv9,ivMass]
  simp only[secondX,secondW,secondK,secondMass,secondQ,secondSsq,secondMean]
  ring

theorem ivQ_actual:ivQ=secondQ secondY:=by
  simp only[iv0,iv1,iv10,iv11,iv12,iv13,iv14,iv15,iv16,iv17,iv18,iv19,iv2,iv24,iv25,iv26,iv27,iv28,iv29,iv3,iv30,iv31,iv32,iv33,iv34,iv35,iv36,iv37,iv38,iv4,iv5,iv6,iv7,iv8,iv9,ivQ]
  simp only[secondX,secondW,secondK,secondMass,secondQ,secondSsq,secondMean]
  ring

theorem ivSsq_actual:ivSsq=secondSsq secondY:=by
  simp only[iv0,iv39,iv40,iv41,iv42,iv43,iv44,iv45,iv46,ivSsq]
  simp only[secondX,secondW,secondK,secondMass,secondQ,secondSsq,secondMean]
  ring

theorem ivMean_actual:ivMean=secondMean secondY:=by
  simp only[iv0,iv47,iv48,iv49,iv50,iv51,iv52,iv53,ivMean]
  simp only[secondX,secondW,secondK,secondMass,secondQ,secondSsq,secondMean]
  ring

theorem iv68_actual:iv68=ivX^2-4*(ivK-2):=by
  simp only[iv64,iv65,iv66,iv67,iv68,ivX,ivK]
  ring

theorem ivC1_actual:ivC1=(-ivX-Real.sqrt (ivX^2-4*(ivK-2)))/4:=by
  rw[←iv68_actual]
  simp only[iv70,iv71,iv72,iv73,iv74,ivC1,ivX,iv69]
  ring

theorem ivC2_actual:ivC2=(-ivX+Real.sqrt (ivX^2-4*(ivK-2)))/4:=by
  rw[←iv68_actual]
  simp only[iv75,iv76,iv77,iv78,ivC2,ivX,iv69]
  ring

theorem numericSecond_cos_order:(-1:ℝ)< ivC1∧ivC1< ivMean∧ivMean< ivC2∧ivC2<1:=by
  obtain ⟨h1,h2⟩:=ivC1_bound
  obtain ⟨h3,h4⟩:=ivC2_bound
  obtain ⟨hm1,hm2⟩:=ivMean_bound
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem numericSecond_c1_quad:4*ivC1^2+2*ivX*ivC1+ivK-2=0:=by
  have h:0≤ ivX^2-4*(ivK-2):=by
    rw[←iv68_actual]
    have H:=iv68_bound.1
    linarith
  rw[ivC1_actual]
  nlinarith[Real.sq_sqrt h]

theorem numericSecond_c2_quad:4*ivC2^2+2*ivX*ivC2+ivK-2=0:=by
  have h:0≤ ivX^2-4*(ivK-2):=by
    rw[←iv68_actual]
    have H:=iv68_bound.1
    linarith
  rw[ivC2_actual]
  nlinarith[Real.sq_sqrt h]

def numericSecondCos:Fin 4→ℝ:=![ivC1,ivC2,ivC1,ivC2]
theorem numericSecond_root_formula_0:numericSecondRoots 0=secondPair ivC1 (Real.sqrt (1-ivC1^2)):=by
  change secondPair ivRoot0Re ivRoot0Im=_
  simp only[iv81,iv82,iv83,iv84,ivRoot0Im,ivRoot0Re,ivC1]
  congr 1 <;> first | rfl | ring | (congr 1;ring) | (congr 1;congr 1;ring)

theorem numericSecond_root_formula_1:numericSecondRoots 1=secondPair ivC2 (Real.sqrt (1-ivC2^2)):=by
  change secondPair ivRoot1Re ivRoot1Im=_
  simp only[iv85,iv86,iv87,iv88,ivRoot1Im,ivRoot1Re,ivC2]
  congr 1 <;> first | rfl | ring | (congr 1;ring) | (congr 1;congr 1;ring)

theorem numericSecond_root_formula_2:numericSecondRoots 2=secondPair ivC1 (-Real.sqrt (1-ivC1^2)):=by
  change secondPair ivRoot2Re ivRoot2Im=_
  simp only[iv89,iv90,iv91,iv92,iv93,ivRoot2Im,ivRoot2Re,ivC1]
  congr 1 <;> first | rfl | ring | (congr 1;ring) | (congr 1;congr 1;ring)

theorem numericSecond_root_formula_3:numericSecondRoots 3=secondPair ivC2 (-Real.sqrt (1-ivC2^2)):=by
  change secondPair ivRoot3Re ivRoot3Im=_
  simp only[iv94,iv95,iv96,iv97,iv98,ivRoot3Im,ivRoot3Re,ivC2]
  congr 1 <;> first | rfl | ring | (congr 1;ring) | (congr 1;congr 1;ring)

theorem numericSecond_root_re(j:Fin 4):(numericSecondRoots j).re=numericSecondCos j:=by
  fin_cases j
  · change (numericSecondRoots 0).re=ivC1
    rw[numericSecond_root_formula_0,secondPair_re]
  · change (numericSecondRoots 1).re=ivC2
    rw[numericSecond_root_formula_1,secondPair_re]
  · change (numericSecondRoots 2).re=ivC1
    rw[numericSecond_root_formula_2,secondPair_re]
  · change (numericSecondRoots 3).re=ivC2
    rw[numericSecond_root_formula_3,secondPair_re]
theorem numericSecond_root_unit(j:Fin 4):‖numericSecondRoots j‖=1:=by
  have hC:=numericSecond_cos_order
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw[Complex.sq_norm]
  fin_cases j
  · change Complex.normSq (numericSecondRoots 0)=1^2
    rw[numericSecond_root_formula_0,secondPair_normSq]
    have h:0≤1-ivC1^2:=by nlinarith[hC.1,hC.2.1,hC.2.2.1,hC.2.2.2]
    rw[Real.sq_sqrt h]
    ring
  · change Complex.normSq (numericSecondRoots 1)=1^2
    rw[numericSecond_root_formula_1,secondPair_normSq]
    have h:0≤1-ivC2^2:=by nlinarith[hC.1,hC.2.1,hC.2.2.1,hC.2.2.2]
    rw[Real.sq_sqrt h]
    ring
  · change Complex.normSq (numericSecondRoots 2)=1^2
    rw[numericSecond_root_formula_2,secondPair_normSq]
    have h:0≤1-ivC1^2:=by nlinarith[hC.1,hC.2.1,hC.2.2.1,hC.2.2.2]
    rw[neg_sq,Real.sq_sqrt h]
    ring
  · change Complex.normSq (numericSecondRoots 3)=1^2
    rw[numericSecond_root_formula_3,secondPair_normSq]
    have h:0≤1-ivC2^2:=by nlinarith[hC.1,hC.2.1,hC.2.2.1,hC.2.2.2]
    rw[neg_sq,Real.sq_sqrt h]
    ring
theorem numericSecond_root_conj0:numericSecondRoots 2=conj (numericSecondRoots 0):=by
  rw[numericSecond_root_formula_2,numericSecond_root_formula_0]
  apply Complex.ext <;> simp[secondPair_re,secondPair_im]

theorem numericSecond_root_conj1:numericSecondRoots 3=conj (numericSecondRoots 1):=by
  rw[numericSecond_root_formula_3,numericSecond_root_formula_1]
  apply Complex.ext <;> simp[secondPair_re,secondPair_im]

theorem numericSecond_root_quadratic(j:Fin 4):numericSecondRoots j^2-
    2*(numericSecondCos j:ℂ)*numericSecondRoots j+1=0:=by
  let z:=numericSecondRoots j
  have hC:z.re=numericSecondCos j:=numericSecond_root_re j
  have hUnit:z.re^2+z.im^2=1:=by
    have h:=numericSecond_root_unit j
    change ‖z‖=1 at h
    have H:=Complex.sq_norm_sub_sq_re z
    rw[h] at H
    linarith
  change z^2-2*(numericSecondCos j:ℂ)*z+1=0
  rw[←hC]
  apply Complex.ext
  · rw[pow_two]
    simp[Complex.mul_re,Complex.mul_im]
    nlinarith
  · rw[pow_two]
    simp[Complex.mul_re,Complex.mul_im]
    ring

theorem numericSecond_root_Z_zero(j:Fin 4):secondZ secondY (numericSecondRoots j)=0:=by
  have hQ:=numericSecond_root_quadratic j
  let z:=numericSecondRoots j
  let c:=numericSecondCos j
  have hC:4*c^2+2*ivX*c+ivK-2=0:=by
    fin_cases j
    · exact numericSecond_c1_quad
    · exact numericSecond_c2_quad
    · exact numericSecond_c1_quad
    · exact numericSecond_c2_quad
  have hCc:(4*(c:ℂ)^2+2*(ivX:ℂ)*c+(ivK:ℂ)-2)=0:=by exact_mod_cast hC
  unfold secondZ
  rw[←ivX_actual,←ivK_actual]
  change 1+(ivX:ℂ)*z+(ivK:ℂ)*z^2+(ivX:ℂ)*z^3+z^4=0
  change z^2-2*(c:ℂ)*z+1=0 at hQ
  linear_combination ((z^2+(2*(c:ℂ)+(ivX:ℂ))*z+1)*hQ)+z^2*hCc

end
end R533.Actual
