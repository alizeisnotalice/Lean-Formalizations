module

public import R324.ActualAngularSymbolLinearity
public import R324.FiniteDisjointPath
public import R324.ActualJumpPerturbation

/-! ## R324.ActualFrequencyEnergyNorm -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def frequencyEnergyNorm (S:Finset ℤ)(K:Circle→ℂ)(ξ:Plane):ℝ≥0∞:=
  (∑j∈S,frequencyCircularEnergy K ((2:ℝ)^j) ξ)^(1/2:ℝ)
def shortFrequencyMeasure (S:Finset ℤ):Measure (ℤ×ℝ):=
  (Measure.count.restrict (↑S:Set ℤ)).prod (volume.restrict (Ioc (1:ℝ) 2))
def shortWeightedSymbol (K:Circle→ℂ)(ξ:Plane)(p:ℤ×ℝ):ℝ≥0∞:=
  (radialEnergyWeight p.2)^(1/2:ℝ)*ENNReal.ofReal ‖circularSymbol K (((2:ℝ)^p.1)*p.2) ξ‖
lemma shortWeightedSymbol_measurable {K:Circle→ℂ}(hmK:Measurable K)(ξ:Plane):
    Measurable (shortWeightedSymbol K ξ):=by
  have h1:Measurable (fun j:ℤ=>(2:ℝ)^j):=measurable_of_countable _
  let b:ℝ×Plane→ℂ:=fun p=>circularSymbol K p.1 p.2
  let c:ℤ×ℝ→ℝ×Plane:=fun p=>(((2:ℝ)^p.1)*p.2,ξ)
  have hb:Measurable b:=circularSymbol_joint_measurable hmK
  have hc:Measurable c:=((h1.comp measurable_fst).mul measurable_snd).prodMk measurable_const
  have hB:Measurable (b∘c):=hb.comp hc
  have hW:Measurable (fun p:ℤ×ℝ=>(radialEnergyWeight p.2)^(1/2:ℝ)):=
    (radialEnergyWeight_measurable.comp measurable_snd).pow_const _
  have hF:Measurable (fun p:ℤ×ℝ=>(radialEnergyWeight p.2)^(1/2:ℝ)*ENNReal.ofReal ‖(b∘c) p‖):=
    hW.mul hB.norm.ennreal_ofReal
  change Measurable (fun p : ℤ × ℝ => (radialEnergyWeight p.2)^(1/2:ℝ)*ENNReal.ofReal ‖circularSymbol K (((2:ℝ)^p.1)*p.2) ξ‖)
  simpa only [b,c,Function.comp_def] using hF

lemma shortWeightedSymbol_square (K:Circle→ℂ)(ξ:Plane)(p:ℤ×ℝ):
    shortWeightedSymbol K ξ p^(2:ℝ)=
      radialEnergyWeight p.2*ENNReal.ofReal (‖circularSymbol K (((2:ℝ)^p.1)*p.2) ξ‖^2):=by
  unfold shortWeightedSymbol
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),←ENNReal.rpow_mul,
      show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),Real.rpow_two]

lemma frequencyEnergyNorm_eq (S:Finset ℤ){K:Circle→ℂ}(hmK:Measurable K)(ξ:Plane):
    frequencyEnergyNorm S K ξ=
      (∫⁻p,shortWeightedSymbol K ξ p^(2:ℝ) ∂shortFrequencyMeasure S)^(1/2:ℝ):=by
  unfold frequencyEnergyNorm shortFrequencyMeasure
  congr 1
  rw [lintegral_prod _ ((shortWeightedSymbol_measurable hmK ξ).pow_const 2).aemeasurable]
  rw [lintegral_finset]
  simp_rw [shortWeightedSymbol_square]
  simp [frequencyCircularEnergy,radialSquare]

lemma circularSymbol_add {K L:Circle→ℂ}(hK:Integrable K circleProb)(hL:Integrable L circleProb)(r:ℝ)(ξ:Plane):
    circularSymbol (fun z=>K z+L z) r ξ=circularSymbol K r ξ+circularSymbol L r ξ:=by
  unfold circularSymbol shiftMultiplier
  simp_rw [add_mul]
  have hi (A:Circle→ℂ)(hA:Integrable A circleProb):
      Integrable (fun z=>A z*cexp (↑(-2*π*⟪circularShift r z,ξ⟫)*I)) circleProb:=by
    have h:Measurable (fun z:Circle=>cexp (↑(-2*π*⟪circularShift r z,ξ⟫)*I)):=by
      have hI:Measurable (fun z:Circle=>⟪circularShift r z,ξ⟫):=
        continuous_inner.measurable.comp ((circularShift_measurable r).prodMk measurable_const)
      exact continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp (measurable_const.mul hI)).mul_const I)
    simpa only [mul_comm] using hA.bdd_mul_uniform h.aestronglyMeasurable ⟨1,fun z=>by rw [Complex.norm_exp];simp⟩
  exact integral_add (hi K hK) (hi L hL)

/-- Actual finite frequency energy norm has the triangle inequality
with a single product measure on scales and radial parameter. -/
theorem frequencyEnergyNorm_add {K L:Circle→ℂ}(hmK:Measurable K)(hmL:Measurable L)
    (hK:Integrable K circleProb)(hL:Integrable L circleProb)(S:Finset ℤ)(ξ:Plane):
    frequencyEnergyNorm S (fun z=>K z+L z) ξ≤ frequencyEnergyNorm S K ξ+frequencyEnergyNorm S L ξ:=by
  change frequencyEnergyNorm S (K+L) ξ ≤ frequencyEnergyNorm S K ξ+frequencyEnergyNorm S L ξ
  rw [frequencyEnergyNorm_eq S (hmK.add hmL),frequencyEnergyNorm_eq S hmK,frequencyEnergyNorm_eq S hmL]
  let μ:=shortFrequencyMeasure S
  let A:=shortWeightedSymbol K ξ
  let B:=shortWeightedSymbol L ξ
  have hP:∀p:ℤ×ℝ,shortWeightedSymbol (fun z=>K z+L z) ξ p≤ A p+B p:=by
    intro p
    simp only [A,B,shortWeightedSymbol]
    rw [circularSymbol_add hK hL,←mul_add]
    apply mul_le_mul_right
    exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans_eq (ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _))
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun p=>ENNReal.rpow_le_rpow (hP p) (by norm_num:0≤(2:ℝ))) (by norm_num:0≤(1/2:ℝ))).trans ?_
  exact ENNReal.lintegral_Lp_add_le (μ:=μ) (shortWeightedSymbol_measurable hmK ξ).aemeasurable
    (shortWeightedSymbol_measurable hmL ξ).aemeasurable (by norm_num:1≤(2:ℝ))
end
end R324

end

/-! ## R324.ActualAngularActiveRare -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1600000

theorem active_angular_annular_ratio {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(m:ℕ)
    (hA:angularDyadicActive K m):
    annularL2 (angularAtom K (angularDyadicBand K m))≤(2:ℝ≥0∞)^(4*m+4)*angularDyadicCost K m:=by
  let μ:=circleProb (angularDyadicBand K m)
  let a:=angularDyadicCost K m
  have hμ:μ≤1:=by simpa [μ] using (measure_mono (Set.subset_univ (angularDyadicBand K m)):circleProb (angularDyadicBand K m)≤ circleProb univ)
  have hS:μ^(1/2:ℝ)≤1:=by
    simpa using ENNReal.rpow_le_rpow hμ (by norm_num:0≤(1/2:ℝ))
  have hD:1≤(2:ℝ≥0∞)^(4*m)*μ:=by
    have hh:=mul_le_mul_right hA ((2:ℝ≥0∞)^(4*m))
    rwa [ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)] at hh
  have hB:(2:ℝ≥0∞)^m*μ≤ a:=dyadicBand_lower hK hmK m
  calc
    _≤8*(2:ℝ≥0∞)^(m+1)*μ^(1/2:ℝ):=dyadicBand_annularL2 hK hmK m
    _≤8*(2:ℝ≥0∞)^(m+1)*((2:ℝ≥0∞)^(4*m)*μ):=mul_le_mul_right (hS.trans hD) _
    _=(2:ℝ≥0∞)^(4*m+4)*((2:ℝ≥0∞)^m*μ):=by
      rw [pow_add,pow_add]
      have he:(2:ℝ≥0∞)^4=16:=by norm_num
      rw [he,pow_one]
      calc
        _=(8*2)*((2:ℝ≥0∞)^(4*m))*((2:ℝ≥0∞)^m)*μ:=by ac_rfl
        _=_:=by norm_num;ac_rfl
    _≤_:=mul_le_mul_right hB _

theorem rare_angular_annular_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(m:ℕ)
    (hA:¬angularDyadicActive K m):
    annularL2 (angularAtom K (angularDyadicBand K m))≤16*((2:ℝ≥0∞)⁻¹)^m:=by
  let μ:=circleProb (angularDyadicBand K m)
  have hμ:μ≤((2:ℝ≥0∞)^(4*m))⁻¹:=(lt_of_not_ge hA).le
  have hS:=ENNReal.rpow_le_rpow hμ (by norm_num:0≤(1/2:ℝ))
  have hI:(((2:ℝ≥0∞)^(4*m))⁻¹)^(1/2:ℝ)=((2:ℝ≥0∞)^(2*m))⁻¹:=by
    rw [ENNReal.inv_rpow,←ENNReal.rpow_natCast,←ENNReal.rpow_mul,←ENNReal.rpow_natCast]
    congr 2
    push_cast
    ring
  rw [hI] at hS
  calc
    _≤8*(2:ℝ≥0∞)^(m+1)*μ^(1/2:ℝ):=dyadicBand_annularL2 hK hmK m
    _≤8*(2:ℝ≥0∞)^(m+1)*((2:ℝ≥0∞)^(2*m))⁻¹:=mul_le_mul_right hS _
    _=16*((2:ℝ≥0∞)⁻¹)^m:=by
      rw [two_mul m,pow_add,pow_add]
      rw [ENNReal.mul_inv (Or.inl (by positivity)) (Or.inr (by positivity))]
      simp only [pow_one]
      have he:(2:ℝ≥0∞)^m*((2:ℝ≥0∞)^m)⁻¹=1:=
        ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      calc
        _=(8*2)*((2:ℝ≥0∞)^m*((2:ℝ≥0∞)^m)⁻¹)*((2:ℝ≥0∞)^m)⁻¹:=by ac_rfl
        _=_:=by rw [he,mul_one,ENNReal.inv_pow];norm_num

theorem active_angular_circular_ratio {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(m:ℕ)
    (hA:angularDyadicActive K m):
    circularEnergyL2 (angularAtom K (angularDyadicBand K m))≤(2:ℝ≥0∞)^(4*m+6)*(angularDyadicCost K m)^2:=by
  let μ:=circleProb (angularDyadicBand K m)
  let a:=angularDyadicCost K m
  have hD:1≤(2:ℝ≥0∞)^(4*m)*μ:=by
    have hh:=mul_le_mul_right hA ((2:ℝ≥0∞)^(4*m))
    rwa [ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)] at hh
  have hU:μ≤(2:ℝ≥0∞)^(4*m)*μ^2:=by
    have hh:=mul_le_mul_left hD μ
    rwa [one_mul,mul_assoc,←pow_two] at hh
  have hB:((2:ℝ≥0∞)^m*μ)^2≤ a^2:=pow_le_pow_left' (dyadicBand_lower hK hmK m) 2
  calc
    _≤16*((2:ℝ≥0∞)^(m+1))^2*μ:=dyadicBand_circularL2 hK hmK m
    _≤16*((2:ℝ≥0∞)^(m+1))^2*((2:ℝ≥0∞)^(4*m)*μ^2):=mul_le_mul_right hU _
    _=(2:ℝ≥0∞)^(4*m+6)*((2:ℝ≥0∞)^m*μ)^2:=by
      rw [pow_add,pow_add,pow_one,mul_pow,mul_pow]
      rw [show (2:ℝ≥0∞)^6=64 by norm_num,show (2:ℝ≥0∞)^2=4 by norm_num]
      calc
        _=(16*4)*((2:ℝ≥0∞)^m)^2*((2:ℝ≥0∞)^(4*m))*μ^2:=by ring
        _=_:=by rw [show (16:ℝ≥0∞)*4=64 by norm_num];ring
    _≤_:=mul_le_mul_right hB _

theorem rare_angular_circular_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(m:ℕ)
    (hA:¬angularDyadicActive K m):
    circularEnergyL2 (angularAtom K (angularDyadicBand K m))≤64*((2:ℝ≥0∞)⁻¹)^(2*m):=by
  let μ:=circleProb (angularDyadicBand K m)
  have hμ:μ≤((2:ℝ≥0∞)^(4*m))⁻¹:=(lt_of_not_ge hA).le
  calc
    _≤16*((2:ℝ≥0∞)^(m+1))^2*μ:=dyadicBand_circularL2 hK hmK m
    _≤16*((2:ℝ≥0∞)^(m+1))^2*((2:ℝ≥0∞)^(4*m))⁻¹:=mul_le_mul_right hμ _
    _=64*((2:ℝ≥0∞)⁻¹)^(2*m):=by
      rw [show 4*m=2*m+2*m by omega,pow_add (2:ℝ≥0∞),pow_one,mul_pow,←pow_mul,pow_add,ENNReal.mul_inv (Or.inl (by positivity)) (Or.inr (by positivity))]
      have he:(2:ℝ≥0∞)^(2*m)*((2:ℝ≥0∞)^(2*m))⁻¹=1:=
        ENNReal.mul_inv_cancel (by positivity) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)
      calc
        _=(16*2^2)*((2:ℝ≥0∞)^(2*m)*((2:ℝ≥0∞)^(2*m))⁻¹)*((2:ℝ≥0∞)^(2*m))⁻¹:=by ac_rfl
        _=_:=by rw [he,mul_one,ENNReal.inv_pow];norm_num
end
end R324

end

/-! ## R324.ActualFrequencyEnergyAtomBudget -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def shortGeom:ℝ≥0∞:=(1-circularEnergyRatio)⁻¹
lemma shortGeom_ne_top:shortGeom≠⊤:=ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt circularEnergyRatio_lt_one))
def shortAtomConstant:ℝ≥0∞:=2000+64*shortGeom
lemma shortAtomConstant_ne_top:shortAtomConstant≠⊤:=ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top (by norm_num) shortGeom_ne_top⟩

lemma ennsqrt_le_of_le_sq {a b:ℝ≥0∞}(h:a≤ b^2):a^(1/2:ℝ)≤ b:=by
  have hh:=ENNReal.rpow_le_rpow h (by norm_num:0≤(1/2:ℝ))
  rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul] at hh
  norm_num at hh
  exact hh

lemma frequencyEnergyNorm_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(ξ:Plane):
    frequencyEnergyNorm S K ξ≤(2*circularEnergyL1 K+circularEnergyL2 K*shortGeom)^(1/2:ℝ):=by
  unfold frequencyEnergyNorm
  simp_rw [frequencyCircularEnergy_eq K hmK]
  exact ENNReal.rpow_le_rpow (actual_circular_energy_sum hmK hK hZero S ξ) (by norm_num)

lemma frequencyEnergyNorm_log_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(ξ:Plane)(m:ℕ)(A:ℝ≥0∞)
    (hLA:circularEnergyL1 K≤ A)(hAtom:circularEnergyL2 K≤(2:ℝ≥0∞)^m*A):
    frequencyEnergyNorm S K ξ≤(2*A+((8*m:ℕ):ℝ≥0∞)*A+A*shortGeom)^(1/2:ℝ):=by
  unfold frequencyEnergyNorm
  simp_rw [frequencyCircularEnergy_eq K hmK]
  exact ENNReal.rpow_le_rpow (actual_circular_energy_log_budget hmK hK hZero S ξ m A hLA hAtom) (by norm_num)

/-- Actual square-root norm budget per centered dyadic angular atom,
uniform in frequency and finite scale set; rare band summable. -/
theorem actual_dyadicBand_frequencyEnergyNorm_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (m:ℕ)(S:Finset ℤ)(ξ:Plane):
    frequencyEnergyNorm S (angularAtom K (angularDyadicBand K m)) ξ≤
      shortAtomConstant*(((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m+((2:ℝ≥0∞)⁻¹)^m):=by
  let E:=angularDyadicBand K m
  let Q:=angularAtom K E
  let a:=angularDyadicCost K m
  let n:ℝ≥0∞:=((m+1:ℕ):ℝ≥0∞)
  let d:ℝ≥0∞:=((2:ℝ≥0∞)⁻¹)^m
  let C:=shortAtomConstant
  have hn:1≤ n:=by simp [n]
  have hC:1≤ C:=by unfold C shortAtomConstant;exact (by norm_num:(1:ℝ≥0∞)≤2000).trans le_self_add
  have hmE:MeasurableSet E:=angularDyadicBand_measurable hmK m
  have hmq:Measurable Q:=angularAtom_measurable hmK hmE
  have hq:Integrable Q circleProb:=angularAtom_integrable hK hmE
  have hz:∫z,Q z ∂circleProb=0:=angularAtom_zero hK hmE
  have hL:circularEnergyL1 Q≤16*a^2:=by
    unfold circularEnergyL1
    refine (mul_le_mul_right (pow_le_pow_left' (dyadicBand_annularL1 hK hmK m) 2) 4).trans_eq ?_
    unfold a
    ring
  by_cases h:angularDyadicActive K m
  · have hA:circularEnergyL2 Q≤(2:ℝ≥0∞)^(4*m+6)*(16*a^2):=
      (active_angular_circular_ratio hmK hK m h).trans (mul_le_mul_right (le_mul_of_one_le_left' (by norm_num)) _)
    refine (frequencyEnergyNorm_log_bound hmq hq hz S ξ (4*m+6) (16*a^2) hL hA).trans ?_
    apply ennsqrt_le_of_le_sq
    have hN:((8*(4*m+6):ℕ):ℝ≥0∞)=32*(m:ℝ≥0∞)+48:=by push_cast;ring
    rw [hN]
    have hn2:n≤ n^2:=by rw [pow_two];exact le_mul_of_one_le_right' hn
    have hc1:16*(82+shortGeom)≤ C:=by
      unfold C shortAtomConstant
      rw [mul_add]
      apply add_le_add
      · norm_num
      · exact mul_le_mul_left (by norm_num:(16:ℝ≥0∞)≤64) _
    have hc2:C≤ C^2:=by rw [pow_two];exact le_mul_of_one_le_right' hC
    calc
      _=16*(50+32*(m:ℝ≥0∞)+shortGeom)*a^2:=by ring
      _≤16*((82+shortGeom)*n)*a^2:=by
        apply mul_le_mul_left
        apply mul_le_mul_right
        unfold n
        push_cast
        rw [mul_add,mul_one,add_mul]
        calc
          _=32*(m:ℝ≥0∞)+(50+shortGeom):=by ring
          _≤82*(m:ℝ≥0∞)+(82+shortGeom):=add_le_add (mul_le_mul_left (by norm_num) _) (add_le_add_left (by norm_num) _)
          _≤_:=add_le_add_left le_self_add _
      _=(16*(82+shortGeom))*n*a^2:=by ring
      _≤ C^2*n^2*a^2:=mul_le_mul_left (mul_le_mul' (hc1.trans hc2) hn2) _
      _=(C*(n*a))^2:=by ring
      _≤(C*(n*a+d))^2:=pow_le_pow_left' (mul_le_mul_right le_self_add _) 2
  · have hA:circularEnergyL2 Q≤64*d^2:=by
      have hh:=rare_angular_circular_budget hmK hK m h
      rw [two_mul m,pow_add,←pow_two] at hh
      exact hh
    refine (frequencyEnergyNorm_bound hmq hq hz S ξ).trans (ENNReal.rpow_le_rpow (add_le_add (mul_le_mul_right hL 2) (mul_le_mul_left hA shortGeom)) (by norm_num:0≤(1/2:ℝ))) |>.trans ?_
    apply ennsqrt_le_of_le_sq
    have hC1:32≤ C^2:= (show (32:ℝ≥0∞)≤ C by unfold C shortAtomConstant;exact (by norm_num:(32:ℝ≥0∞)≤2000).trans le_self_add).trans (by rw [pow_two];exact le_mul_of_one_le_right' hC)
    have hC2:64*shortGeom≤ C^2:= (show (64:ℝ≥0∞)*shortGeom≤ C by unfold C shortAtomConstant;exact le_add_self).trans
      (by rw [pow_two];exact le_mul_of_one_le_right' hC)
    calc
      _=32*a^2+(64*shortGeom)*d^2:=by ring
      _≤ C^2*a^2+C^2*d^2:=add_le_add (mul_le_mul_left hC1 _) (mul_le_mul_left hC2 _)
      _=(C*a)^2+(C*d)^2:=by ring
      _≤(C*a+C*d)^2:=by
        rw [add_sq]
        calc
          _≤(C*a)^2+(C*d)^2+2*(C*a)*(C*d):=le_self_add
          _=_:=by ring
      _=(C*(a+d))^2:=by ring
      _≤(C*(n*a+d))^2:=pow_le_pow_left' (mul_le_mul_right (add_le_add_left (le_mul_of_one_le_left' hn) _) _) 2
end
end R324

end

/-! ## R324.ActualFrequencyEnergyCutoff -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2200000

lemma circularSymbol_cutoff_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(r:ℝ)(ξ:Plane):
    Tendsto (fun N:ℕ=>circularSymbol (angularAtom K (angularCutoff K N)) r ξ) atTop (𝓝 (circularSymbol K r ξ)):=by
  have hP:∀N:ℕ,‖circularSymbol (angularAtom K (angularCutoff K N)) r ξ-circularSymbol K r ξ‖≤
      2*(∫z,‖(angularCutoff K N)ᶜ.indicator K z‖ ∂circleProb):=by
    intro N
    let E:=angularCutoff K N
    let Q:=angularAtom K E
    let L:=angularAtom K Eᶜ
    have hE:MeasurableSet E:=angularCutoff_measurable hmK N
    have hQ:=angularAtom_integrable hK hE
    have hL:=angularAtom_integrable hK hE.compl
    have he:K=fun z=>Q z+L z:=by
      have hh:=angularAtom_cutoff_error hmK hK hZero N
      funext z
      have hz:K z-Q z=L z:=congrFun hh z
      linear_combination hz
    have hEq:circularSymbol K r ξ=circularSymbol Q r ξ+circularSymbol L r ξ:=by
      calc
        _=circularSymbol (fun z=>Q z+L z) r ξ:=congrArg (fun A=>circularSymbol A r ξ) he
        _=_:=circularSymbol_add hQ hL r ξ
    change ‖circularSymbol Q r ξ-circularSymbol K r ξ‖≤_
    rw [hEq,sub_add_cancel_left,norm_neg]
    refine (shiftMultiplier_bound circleProb (h:=L) (z:=circularShift r) ξ).trans ?_
    have hh:=angularAtom_L1 hK hE.compl
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hh
  have ht:Tendsto (fun N:ℕ=>2*(∫z,‖(angularCutoff K N)ᶜ.indicator K z‖ ∂circleProb)) atTop (𝓝 0):=by
    simpa using (tendsto_const_nhds (x:=2)).mul (angularCutoff_tail_norm_tendsto hmK hK)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _=>norm_nonneg _) hP ht)

lemma angularAtom_L1_uniform {K:Circle→ℂ}(hK:Integrable K circleProb){E:Set Circle}(hmE:MeasurableSet E):
    (∫z,‖angularAtom K E z‖ ∂circleProb)≤2*(∫z,‖K z‖ ∂circleProb):=by
  have hh:=angularAtom_L1 hK hmE
  have h1:(∫z,‖angularAtom K E z‖ ∂circleProb)≤2*angularAtomMass K E:=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num) (angularAtom_mass_nonneg _ _))).1 hh
  have h2:angularAtomMass K E≤∫z,‖K z‖ ∂circleProb:=by
    unfold angularAtomMass
    apply integral_mono (hK.indicator hmE).norm hK.norm
    intro z
    by_cases hz:z∈E <;> simp [hz]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))

lemma circularEnergySymbol_cutoff_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(R:ℝ)(ξ:Plane):
    Tendsto (fun N:ℕ=>circularEnergySymbol (angularAtom K (angularCutoff K N)) R ξ) atTop (𝓝 (circularEnergySymbol K R ξ)):=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  let M:ℝ:=2*(∫z,‖K z‖ ∂circleProb)
  haveI:IsProbabilityMeasure η:=radialIntervalProbability
  let F:ℕ→ℝ→ℝ:=fun N t=>t⁻¹*‖circularSymbol (angularAtom K (angularCutoff K N)) (R*t) ξ‖^2
  let G:ℝ→ℝ:=fun t=>t⁻¹*‖circularSymbol K (R*t) ξ‖^2
  have hM:∀N,Measurable (F N):=by
    intro N
    let b:ℝ×Plane→ℂ:=fun p=>circularSymbol (angularAtom K (angularCutoff K N)) p.1 p.2
    let c:ℝ→ℝ×Plane:=fun t=>(R*t,ξ)
    have hb:Measurable b:=circularSymbol_joint_measurable (angularAtom_measurable hmK (angularCutoff_measurable hmK N))
    have hc:Measurable c:=(measurable_const.mul measurable_id).prodMk measurable_const
    have hh:Measurable (fun t:ℝ=>t⁻¹*‖(b∘c) t‖^2):=measurable_id.inv.mul ((hb.comp hc).norm.pow_const 2)
    simpa only [F,b,c,Function.comp_def] using hh
  have hDom:∀N,∀ᵐt∂η,‖F N t‖≤ M^2:=by
    intro N
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hpos:0<t:=zero_lt_one.trans ht.1
    have hB:‖circularSymbol (angularAtom K (angularCutoff K N)) (R*t) ξ‖≤ M:=
      (shiftMultiplier_bound circleProb ξ).trans (angularAtom_L1_uniform hK (angularCutoff_measurable hmK N))
    unfold F
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hpos.le) (sq_nonneg _))]
    exact (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ ht.1.le)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hB 2)
  have hp:∀t:ℝ,Tendsto (fun N:ℕ=>F N t) atTop (𝓝 (G t)):=fun t=>
    tendsto_const_nhds.mul ((circularSymbol_cutoff_tendsto hmK hK hZero (R*t) ξ).norm.pow 2)
  change Tendsto (fun N:ℕ=>∫t,F N t ∂η) atTop (𝓝 (∫t,G t ∂η))
  have hi:Integrable (fun _:ℝ=>M^2) η:=integrable_const _
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi
  · exact Eventually.of_forall hp
  · exact Eventually.of_forall fun N=>(hM N).aestronglyMeasurable
  · exact Eventually.of_forall hDom

theorem frequencyEnergyNorm_cutoff_tendsto {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(ξ:Plane):
    Tendsto (fun N:ℕ=>frequencyEnergyNorm S (angularAtom K (angularCutoff K N)) ξ) atTop (𝓝 (frequencyEnergyNorm S K ξ)):=by
  unfold frequencyEnergyNorm
  have hT:Tendsto (fun N:ℕ=>∑j∈S,frequencyCircularEnergy (angularAtom K (angularCutoff K N)) ((2:ℝ)^j) ξ)
      atTop (𝓝 (∑j∈S,frequencyCircularEnergy K ((2:ℝ)^j) ξ)):=by
    apply tendsto_finsetSum
    intro j hj
    rw [frequencyCircularEnergy_eq K hmK]
    have hE:∀N:ℕ,frequencyCircularEnergy (angularAtom K (angularCutoff K N)) ((2:ℝ)^j) ξ =
      ENNReal.ofReal (circularEnergySymbol (angularAtom K (angularCutoff K N)) ((2:ℝ)^j) ξ):=fun N=>
      frequencyCircularEnergy_eq _ (angularAtom_measurable hmK (angularCutoff_measurable hmK N)) _ _
    simp_rw [hE]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (circularEnergySymbol_cutoff_tendsto hmK hK hZero _ ξ)
  exact (ENNReal.continuous_rpow_const (y:=1/2)).continuousAt.tendsto.comp hT
end
end R324

end

/-! ## R324.ActualAngularAtomBudget -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def annularGeom :ℝ≥0∞:=(1-annularHighRatio)⁻¹
lemma annularGeom_ne_top:annularGeom≠⊤:=ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt annularHighRatio_lt_one))

/-- True low-band and logarithmic (large active or rare) atom bounds in
a single uniform finite dyadic annular Fourier receiver. -/
theorem actual_dyadicBand_symbol_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (m:ℕ)(S:Finset ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol (angularAtom K (angularDyadicBand K m)) ((2:ℝ)^j) ξ‖≤
      (28+2*annularGeom)*((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m+16*annularGeom*((2:ℝ≥0∞)⁻¹)^m:=by
  let E:=angularDyadicBand K m
  let Q:=angularAtom K E
  let a:=angularDyadicCost K m
  have hmE:MeasurableSet E:=angularDyadicBand_measurable hmK m
  have hmq:Measurable Q:=angularAtom_measurable hmK hmE
  have hq:Integrable Q circleProb:=angularAtom_integrable hK hmE
  have hz:∫z,Q z ∂circleProb=0:=angularAtom_zero hK hmE
  have hL:annularL1 Q≤2*a:=dyadicBand_annularL1 hK hmK m
  by_cases h:angularDyadicActive K m
  · have hA:annularL2 Q≤(2:ℝ≥0∞)^(4*m+4)*(2*a):=
      (active_angular_annular_ratio hmK hK m h).trans (mul_le_mul_right (le_mul_of_one_le_left' (by norm_num)) _)
    refine (actual_annular_atom_log_budget_of_le hmq hq hz S ξ (4*m+4) (2*a) hL hA).trans ?_
    refine le_trans ?_ le_self_add
    have hE:((3*(4*m+4):ℕ):ℝ≥0∞)=12*((m:ℕ):ℝ≥0∞)+12:=by push_cast;ring
    rw [hE]
    change 2*(2*a)+(12*(m:ℝ≥0∞)+12)*(2*a)+(2*a)*annularGeom≤_
    push_cast
    have h1:annularGeom≤ annularGeom*((m:ℝ≥0∞)+1):=le_mul_of_one_le_right' (by simp)
    calc
      _=(24*(m:ℝ≥0∞)+28)*a+2*annularGeom*a:=by ring
      _≤(28*((m:ℝ≥0∞)+1))*a+2*annularGeom*((m:ℝ≥0∞)+1)*a:=by
        apply add_le_add
        · apply mul_le_mul_left
          rw [mul_add,mul_one]
          exact add_le_add_left (mul_le_mul_left (by norm_num: (24:ℝ≥0∞)≤28) _) _
        · rw [mul_assoc 2 annularGeom,←mul_assoc 2 annularGeom]
          exact mul_le_mul_left (by rw [mul_assoc];exact mul_le_mul_right h1 _) _
      _=_:=by ring
  · have hA:annularL2 Q≤16*((2:ℝ≥0∞)⁻¹)^m:=rare_angular_annular_budget hmK hK m h
    refine (actual_annular_dyadic_symbol_sum hmq hq hz S ξ).trans ?_
    have hh:=add_le_add (mul_le_mul_right hL 2) (mul_le_mul_left hA annularGeom)
    refine hh.trans ?_
    rw [show 2*(2*a)=4*a by ring,show 16*((2:ℝ≥0∞)⁻¹)^m*annularGeom=16*annularGeom*((2:ℝ≥0∞)⁻¹)^m by ring]
    apply add_le_add_left
    apply mul_le_mul_left
    calc
      (4:ℝ≥0∞)≤28:=by norm_num
      _≤28+2*annularGeom:=le_self_add
      _≤_:=le_mul_of_one_le_right' (by push_cast;simp)
theorem actual_lowBand_symbol_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol (angularAtom K (angularLowBand K)) ((2:ℝ)^j) ξ‖≤4+8*annularGeom:=by
  let E:=angularLowBand K
  let Q:=angularAtom K E
  have hmE:MeasurableSet E:=angularLowBand_measurable hmK
  have hmq:Measurable Q:=angularAtom_measurable hmK hmE
  have hq:Integrable Q circleProb:=angularAtom_integrable hK hmE
  have hz:∫z,Q z ∂circleProb=0:=angularAtom_zero hK hmE
  have hμ:circleProb E≤1:=by simpa using (measure_mono (Set.subset_univ E):circleProb E≤ circleProb univ)
  have hM:∀z∈E,‖K z‖≤1:=fun z hz=>le_of_lt hz
  have ha:=angularAtom_mass_upper hK hmE (by norm_num:0≤(1:ℝ)) hM
  simp only [ENNReal.ofReal_one,one_mul] at ha
  have hL:annularL1 Q≤2:=by
    refine (angularAtom_L1 hK hmE).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
    exact (mul_le_mul_right (ha.trans hμ) 2).trans_eq (mul_one _)
  have hA:annularL2 Q≤8:=by
    refine (angularAtom_annularL2 hK hmE (by norm_num:0≤(1:ℝ)) hM).trans ?_
    rw [ENNReal.ofReal_one,mul_one]
    exact (mul_le_mul_right (by simpa using ENNReal.rpow_le_rpow hμ (by norm_num:0≤(1/2:ℝ))) 8).trans_eq (mul_one _)
  exact (actual_annular_dyadic_symbol_sum hmq hq hz S ξ).trans (by
    have hh:=add_le_add (mul_le_mul_right hL 2) (mul_le_mul_left hA annularGeom)
    exact hh.trans_eq (by norm_num))
end
end R324

end

/-! ## R324.ActualLlogLAnnularSymbol -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2100000

def annularModularBudget (K:Circle→ℂ):ℝ≥0∞:=
  4+40*annularGeom+(28+2*annularGeom)*ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1

lemma annularModularBudget_finite {K:Circle→ℂ}(hK:orliczModular circleProb K 1<⊤):annularModularBudget K≠⊤:=by
  unfold annularModularBudget
  apply ENNReal.add_ne_top.mpr
  refine ⟨ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top (by norm_num) annularGeom_ne_top⟩,?_⟩
  apply ENNReal.mul_ne_top _ hK.ne
  apply ENNReal.mul_ne_top _ ENNReal.ofReal_ne_top
  exact ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top (by norm_num) annularGeom_ne_top⟩

theorem actual_annular_cutoff_symbol_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (N:ℕ)(S:Finset ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol (angularAtom K (angularCutoff K N)) ((2:ℝ)^j) ξ‖≤ annularModularBudget K:=by
  let L:=angularAtom K (angularLowBand K)
  let Q:ℕ→Circle→ℂ:=fun m=>angularAtom K (angularDyadicBand K m)
  let f:ℤ→ℝ≥0∞:=fun j=>ENNReal.ofReal ‖actualAnnularSymbol L ((2:ℝ)^j) ξ‖
  let g:ℕ→ℤ→ℝ≥0∞:=fun m j=>ENNReal.ofReal ‖actualAnnularSymbol (Q m) ((2:ℝ)^j) ξ‖
  have hPoint:∀j:ℤ,ENNReal.ofReal ‖actualAnnularSymbol (angularAtom K (angularCutoff K N)) ((2:ℝ)^j) ξ‖≤ f j+∑m∈Finset.range N,g m j:=by
    intro j
    rw [actualAnnularSymbol_sum_cutoff hmK hK N]
    refine (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans ?_
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    apply add_le_add_right
    refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>norm_nonneg _)]
  refine (Finset.sum_le_sum (fun j _=>hPoint j)).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_comm]
  have hL:∑j∈S,f j≤4+8*annularGeom:=actual_lowBand_symbol_budget hmK hK S ξ
  have hg:∀m:ℕ,∑j∈S,g m j≤(28+2*annularGeom)*((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m+16*annularGeom*((2:ℝ≥0∞)⁻¹)^m:=
    fun m=>actual_dyadicBand_symbol_budget hmK hK m S ξ
  have hG:=Finset.sum_le_sum (s:=Finset.range N) (fun m _=>hg m)
  rw [Finset.sum_add_distrib] at hG
  have hG1:∑m∈Finset.range N,(28+2*annularGeom)*((m+1:ℕ):ℝ≥0∞)*angularDyadicCost K m≤
      (28+2*annularGeom)*(ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1):=by
    simp_rw [mul_assoc]
    rw [←Finset.mul_sum]
    exact mul_le_mul_right (angularDyadic_modular_sum hmK hK (Finset.range N)) _
  have hG2:∑m∈Finset.range N,16*annularGeom*((2:ℝ≥0∞)⁻¹)^m≤32*annularGeom:=by
    rw [←Finset.mul_sum]
    have hGeo:∑m∈Finset.range N,((2:ℝ≥0∞)⁻¹)^m≤2:=by
      refine (sum_le_tsum (Finset.range N)).trans_eq ?_
      rw [ENNReal.tsum_geometric]
      norm_num
    exact (mul_le_mul_right hGeo _).trans_eq (by ring)
  exact (add_le_add hL (hG.trans (add_le_add hG1 hG2))).trans_eq (by unfold annularModularBudget;ring)

/-- Actual finite dyadic Fourier absolute sum for an arbitrary mean-zero
angular LlogL kernel, no finite-layer assumption. -/
theorem actual_LlogL_annular_symbol_sum {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(ξ:Plane):
    ∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤ annularModularBudget K:=by
  let F:ℕ→ℝ≥0∞:=fun N=>∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol (angularAtom K (angularCutoff K N)) ((2:ℝ)^j) ξ‖
  have hT:Tendsto F atTop (𝓝 (∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖)):=by
    apply tendsto_finsetSum
    intro j hj
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((actualAnnularSymbol_cutoff_tendsto hmK hK hZero ((2:ℝ)^j) ξ).norm)
  exact le_of_tendsto hT (Eventually.of_forall fun N=>actual_annular_cutoff_symbol_sum hmK hK N S ξ)
end
end R324

end

/-! ## R324.ActualFiniteAnnuliL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000
local instance : SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance

def dyadicAnnulusOperator (K:Circle→ℂ)(j:ℤ)(f:Plane→ℂ):Plane→ℂ:=
  shiftConvolution annulusParamMeasure (annulusWeight K) (annulusShift ((2:ℝ)^j)) f

def dyadicAnnuliSum (S:Finset ℤ)(K:Circle→ℂ)(f:Plane→ℂ)(x:Plane):ℂ:=
  ∑j∈S,dyadicAnnulusOperator K j f x

def annularSumBudget (K:Circle→ℂ):ℝ≥0∞:=2*annularL1 K+annularL2 K*(1-annularHighRatio)⁻¹

lemma dyadicAnnuliSum_fourier {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ){f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f)(ξ:Plane):
    𝓕 (dyadicAnnuliSum S K f) ξ=(∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ)*𝓕 f ξ:=by
  have hI:∀j:ℤ,Integrable (dyadicAnnulusOperator K j f):=fun j=>
    shiftConvolution_integrable _ (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK)
      (annulusShift_measurable _) hmf hf
  have hEq:∀j:ℤ,𝓕 (dyadicAnnulusOperator K j f) ξ=actualAnnularSymbol K ((2:ℝ)^j) ξ*𝓕 f ξ:=fun j=>
    actual_shiftConvolution_fourier _ (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK)
      (annulusShift_measurable _) hmf hf ξ
  have hSum:𝓕 (dyadicAnnuliSum S K f) ξ=∑j∈S,𝓕 (dyadicAnnulusOperator K j f) ξ:=by
    simp only [Real.fourier_eq,dyadicAnnuliSum,smul_sum]
    rw [integral_finsetSum]
    intro j hj
    exact (Real.fourierIntegral_convergent_iff ξ).2 (hI j)
  rw [hSum,Finset.sum_congr rfl (fun j hj=>hEq j),Finset.sum_mul]

lemma annularSumBudget_finite {K:Circle→ℂ}(hK2:∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb <⊤):
    annularSumBudget K≠⊤:=by
  unfold annularSumBudget annularL1 annularL2
  refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top,?_⟩
  apply ENNReal.mul_ne_top
  · exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK2.ne) ENNReal.ofReal_ne_top
  · exact ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt annularHighRatio_lt_one))

/-- Actual uniform L² bound for arbitrarily many signed dyadic annuli
with L² angular kernel. The operator and symbol both use the literal
normalized circle and dr/r. This is a scoped analytic component, not a
jump or LlogL theorem. -/
theorem actual_finite_annuli_L2_bound {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:(∫z,K z ∂circleProb)=0)(hK2:∫⁻z,ENNReal.ofReal (‖K z‖^2) ∂circleProb <⊤)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ):
    (∫x,‖dyadicAnnuliSum S K (f:Plane→ℂ) x‖^2)≤(annularSumBudget K).toReal^2*(∫x,‖f x‖^2):=by
  obtain ⟨M,hM⟩:=f.decay' 0 0
  have hcoe : f.toFun = (f : Plane → ℂ) := rfl
  rw [hcoe] at hM
  have hBound:∀x,‖f x‖≤ M:=fun x=>by simpa using hM x
  let B:ℝ:=(annularSumBudget K).toReal
  have hB:∀ξ,‖∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤ B:=by
    intro ξ
    have h:=actual_annular_dyadic_symbol_sum hmK hK hZero S ξ
    have h1:ENNReal.ofReal ‖∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤ annularSumBudget K:=by
      refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>norm_nonneg _)]
      exact h
    have hh:=ENNReal.toReal_mono (annularSumBudget_finite hK2) h1
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hh
    exact hh
  have hI:∀j:ℤ,Integrable (dyadicAnnulusOperator K j (f:Plane→ℂ)):=fun j=>
    shiftConvolution_integrable _ (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK)
      (annulusShift_measurable _) f.continuous.measurable f.integrable
  have hC:∀j:ℤ,Continuous (dyadicAnnulusOperator K j (f:Plane→ℂ)):=fun j=>
    shiftConvolution_continuous _ (annulusWeight_integrable hmK hK)
      (annulusShift_measurable _) f.continuous hBound
  have hi:Integrable (dyadicAnnuliSum S K (f:Plane→ℂ)):=integrable_finsetSum S (fun j _=>hI j)
  have hc:Continuous (dyadicAnnuliSum S K (f:Plane→ℂ)):=continuous_finsetSum S (fun j _=>hC j)
  have hBd:∃A:ℝ,∀x,‖dyadicAnnuliSum S K (f:Plane→ℂ) x‖≤ A:=by
    refine ⟨S.card*(M*(∫p,‖annulusWeight K p‖ ∂annulusParamMeasure)),fun x=>?_⟩
    refine (norm_sum_le _ _).trans ?_
    rw [←nsmul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro j hj
    exact shiftConvolution_bound _ _ _ _ (annulusWeight_integrable hmK hK) (annulusShift_measurable _) f.continuous.measurable hBound x
  have hF:∀ξ,𝓕 (dyadicAnnuliSum S K (f:Plane→ℂ)) ξ=
      (∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ)*𝓕 (f:Plane→ℂ) ξ:=
    dyadicAnnuliSum_fourier hmK hK S f.continuous.measurable f.integrable
  have hSm:Measurable (fun ξ:Plane=>∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ):=
    S.measurable_sum (fun j _=>shiftMultiplier_measurable _ (annulusWeight_measurable hmK) (annulusShift_measurable _))
  have hFi:Integrable (𝓕 (dyadicAnnuliSum S K (f:Plane→ℂ))):=by
    change Integrable (fun ξ=>𝓕 (dyadicAnnuliSum S K (f:Plane→ℂ)) ξ)
    simp_rw [hF]
    exact (schwartz_fourier_integrable f).bdd_mul_uniform hSm.aestronglyMeasurable ⟨B,hB⟩
  have hp:=(actual_fourier_parseval_L2 hi hFi hc hBd).symm
  simp_rw [hF,norm_mul,mul_pow] at hp
  rw [hp,←actual_schwartz_parseval f,←integral_const_mul]
  have hf2:Integrable (fun x=>‖𝓕 (f:Plane→ℂ) x‖^2):=by
    have hI2:Integrable (fun x=>‖𝓕 (f:Plane→ℂ) x‖):=(schwartz_fourier_integrable f).norm
    simpa only [pow_two] using hI2.bdd_mul_uniform hI2.aestronglyMeasurable ⟨∫x,‖f x‖,fun x=>by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall fun x=>by positivity
  · exact hf2.const_mul _
  · exact Eventually.of_forall fun x=>mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) (sq_nonneg _)
end
end R324

end

/-! ## R324.ActualFiniteAnnuliAtom -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000
local instance : SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance

theorem actual_finite_annuli_L2_of_symbol_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ)(Budget:ℝ≥0∞)(hFin:Budget≠⊤)
    (hBudget:∀ξ:Plane,∑j∈S,ENNReal.ofReal ‖actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤ Budget):
    (∫x,‖dyadicAnnuliSum S K (f:Plane→ℂ) x‖^2)≤ Budget.toReal^2*(∫x,‖f x‖^2):=by
  obtain ⟨M,hM⟩:=f.decay' 0 0
  have hcoe : f.toFun = (f : Plane → ℂ) := rfl
  rw [hcoe] at hM
  have hBound:∀x,‖f x‖≤ M:=fun x=>by simpa using hM x
  let B:ℝ:=Budget.toReal
  have hB:∀ξ,‖∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤ B:=by
    intro ξ
    have h:=hBudget ξ
    have h1:ENNReal.ofReal ‖∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ‖≤ Budget:=by
      refine (ENNReal.ofReal_le_ofReal (norm_sum_le _ _)).trans ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>norm_nonneg _)]
      exact h
    have hh:=ENNReal.toReal_mono hFin h1
    rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hh
    exact hh
  have hI:∀j:ℤ,Integrable (dyadicAnnulusOperator K j (f:Plane→ℂ)):=fun j=>
    shiftConvolution_integrable _ (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK)
      (annulusShift_measurable _) f.continuous.measurable f.integrable
  have hC:∀j:ℤ,Continuous (dyadicAnnulusOperator K j (f:Plane→ℂ)):=fun j=>
    shiftConvolution_continuous _ (annulusWeight_integrable hmK hK)
      (annulusShift_measurable _) f.continuous hBound
  have hi:Integrable (dyadicAnnuliSum S K (f:Plane→ℂ)):=integrable_finsetSum S (fun j _=>hI j)
  have hc:Continuous (dyadicAnnuliSum S K (f:Plane→ℂ)):=continuous_finsetSum S (fun j _=>hC j)
  have hBd:∃A:ℝ,∀x,‖dyadicAnnuliSum S K (f:Plane→ℂ) x‖≤ A:=by
    refine ⟨S.card*(M*(∫p,‖annulusWeight K p‖ ∂annulusParamMeasure)),fun x=>?_⟩
    refine (norm_sum_le _ _).trans ?_
    rw [←nsmul_eq_mul,←Finset.sum_const]
    apply Finset.sum_le_sum
    intro j hj
    exact shiftConvolution_bound _ _ _ _ (annulusWeight_integrable hmK hK) (annulusShift_measurable _) f.continuous.measurable hBound x
  have hF:∀ξ,𝓕 (dyadicAnnuliSum S K (f:Plane→ℂ)) ξ=
      (∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ)*𝓕 (f:Plane→ℂ) ξ:=
    dyadicAnnuliSum_fourier hmK hK S f.continuous.measurable f.integrable
  have hSm:Measurable (fun ξ:Plane=>∑j∈S,actualAnnularSymbol K ((2:ℝ)^j) ξ):=
    S.measurable_sum (fun j _=>shiftMultiplier_measurable _ (annulusWeight_measurable hmK) (annulusShift_measurable _))
  have hFi:Integrable (𝓕 (dyadicAnnuliSum S K (f:Plane→ℂ))):=by
    change Integrable (fun ξ=>𝓕 (dyadicAnnuliSum S K (f:Plane→ℂ)) ξ)
    simp_rw [hF]
    exact (schwartz_fourier_integrable f).bdd_mul_uniform hSm.aestronglyMeasurable ⟨B,hB⟩
  have hp:=(actual_fourier_parseval_L2 hi hFi hc hBd).symm
  simp_rw [hF,norm_mul,mul_pow] at hp
  rw [hp,←actual_schwartz_parseval f,←integral_const_mul]
  have hf2:Integrable (fun x=>‖𝓕 (f:Plane→ℂ) x‖^2):=by
    have hI2:Integrable (fun x=>‖𝓕 (f:Plane→ℂ) x‖):=(schwartz_fourier_integrable f).norm
    simpa only [pow_two] using hI2.bdd_mul_uniform hI2.aestronglyMeasurable ⟨∫x,‖f x‖,fun x=>by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
  apply integral_mono_of_nonneg
  · exact Eventually.of_forall fun x=>by positivity
  · exact hf2.const_mul _
  · exact Eventually.of_forall fun x=>mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hB x) 2) (sq_nonneg _)
end
end R324

end

/-! ## R324.ActualLlogLFiniteAnnuliL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2100000
def annularUnitBudget:ℝ≥0∞:=
  4+40*annularGeom+(28+2*annularGeom)*ENNReal.ofReal (1+(Real.log 2)⁻¹)
lemma annularUnitBudget_finite:annularUnitBudget≠⊤:=by
  unfold annularUnitBudget
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top (by norm_num) annularGeom_ne_top⟩,
    ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.mul_ne_top (by norm_num) annularGeom_ne_top⟩) ENNReal.ofReal_ne_top⟩

theorem actual_LlogL_unit_finite_annuli_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ):
    (∫x,‖dyadicAnnuliSum S K (f:Plane→ℂ) x‖^2)≤ annularUnitBudget.toReal^2*(∫x,‖f x‖^2):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  apply actual_finite_annuli_L2_of_symbol_budget hmK hK S f annularUnitBudget annularUnitBudget_finite
  intro ξ
  refine (actual_LlogL_annular_symbol_sum hmK hK hZero S ξ).trans ?_
  unfold annularModularBudget annularUnitBudget
  apply add_le_add_right
  exact mul_le_of_le_one_right' hMod

lemma dyadicAnnulusOperator_smul {K:Circle→ℂ}(a:ℂ)(j:ℤ)(f:Plane→ℂ)(x:Plane):
    dyadicAnnulusOperator (fun z=>a*K z) j f x=a*dyadicAnnulusOperator K j f x:=by
  unfold dyadicAnnulusOperator shiftConvolution annulusWeight
  rw [←integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro p;ring
lemma dyadicAnnuliSum_smul (K:Circle→ℂ)(a:ℂ)(S:Finset ℤ)(f:Plane→ℂ)(x:Plane):
    dyadicAnnuliSum S (fun z=>a*K z) f x=a*dyadicAnnuliSum S K f x:=by
  unfold dyadicAnnuliSum
  simp_rw [dyadicAnnulusOperator_smul]
  rw [Finset.mul_sum]

/-- Actual uniform planar L² bounds for arbitrary finite dyadic annular
sums and a genuine arbitrary measurable angular LlogL kernel.  This is
a strong-type preparatory result, not the long-jump endpoint. -/
theorem actual_LlogL_finite_annuli_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0){A:ℝ}(hA:0<A)(hMod:orliczModular circleProb K A≤1)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ):
    (∫x,‖dyadicAnnuliSum S K (f:Plane→ℂ) x‖^2)≤(A*annularUnitBudget.toReal)^2*(∫x,‖f x‖^2):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK hA (hMod.trans_lt ENNReal.one_lt_top)
  let L:Circle→ℂ:=fun z=>(A:ℂ)⁻¹*K z
  have hmL:Measurable L:=measurable_const.mul hmK
  have hL0:∫z,L z ∂circleProb=0:=by unfold L;rw [integral_const_mul,hZero,mul_zero]
  have hLM:orliczModular circleProb L 1=orliczModular circleProb K A:=by
    unfold orliczModular L
    apply lintegral_congr
    intro z
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA,div_one,mul_comm,←div_eq_mul_inv]
  have hh:=actual_LlogL_unit_finite_annuli_L2 hmL hL0 (hLM.trans_le hMod) S f
  have he:K=fun z=>(A:ℂ)*L z:=by
    funext z
    unfold L
    have ha:(A:ℂ)≠0:=by exact_mod_cast hA.ne'
    rw [←mul_assoc,mul_inv_cancel₀ ha,one_mul]
  rw [he]
  simp_rw [dyadicAnnuliSum_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hA,mul_pow,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg A)).trans_eq (by ring)
end
end R324

end

/-! ## R324.ActualLlogLShortEnergy -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def shortModularBudget (K:Circle→ℂ):ℝ≥0∞:=
  shortAtomConstant*(3+ENNReal.ofReal (1+(Real.log 2)⁻¹)*orliczModular circleProb K 1)
def shortUnitBudget:ℝ≥0∞:=shortAtomConstant*(3+ENNReal.ofReal (1+(Real.log 2)⁻¹))
lemma shortUnitBudget_finite:shortUnitBudget≠⊤:=
  ENNReal.mul_ne_top shortAtomConstant_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.ofReal_ne_top⟩)

theorem actual_lowBand_frequencyEnergyNorm_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (S:Finset ℤ)(ξ:Plane):
    frequencyEnergyNorm S (angularAtom K (angularLowBand K)) ξ≤ shortAtomConstant:=by
  let E:=angularLowBand K
  let Q:=angularAtom K E
  have hmE:MeasurableSet E:=angularLowBand_measurable hmK
  have hmq:Measurable Q:=angularAtom_measurable hmK hmE
  have hq:Integrable Q circleProb:=angularAtom_integrable hK hmE
  have hz:∫z,Q z ∂circleProb=0:=angularAtom_zero hK hmE
  have hμ:circleProb E≤1:=by simpa using (measure_mono (Set.subset_univ E):circleProb E≤ circleProb univ)
  have hM:∀z∈E,‖K z‖≤1:=fun z hz=>le_of_lt hz
  have ha:=angularAtom_mass_upper hK hmE (by norm_num:0≤(1:ℝ)) hM
  simp only [ENNReal.ofReal_one,one_mul] at ha
  have hL:annularL1 Q≤2:=by
    refine (angularAtom_L1 hK hmE).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat]
    exact (mul_le_mul_right (ha.trans hμ) 2).trans_eq (mul_one _)
  have hL2:circularEnergyL1 Q≤16:=by
    unfold circularEnergyL1
    exact (mul_le_mul_right (pow_le_pow_left' hL 2) 4).trans_eq (by norm_num)
  have hA:circularEnergyL2 Q≤16:=by
    refine (angularAtom_circularL2 hK hmE (by norm_num:0≤(1:ℝ)) hM).trans ?_
    simp only [one_pow,ENNReal.ofReal_one,mul_one]
    exact (mul_le_mul_right hμ _).trans_eq (mul_one _)
  refine (frequencyEnergyNorm_bound hmq hq hz S ξ).trans ?_
  apply ennsqrt_le_of_le_sq
  have hC:1≤ shortAtomConstant:= (by norm_num:(1:ℝ≥0∞)≤2000).trans le_self_add
  calc
    _≤2*16+16*shortGeom:=add_le_add (mul_le_mul_right hL2 _) (mul_le_mul_left hA _)
    _≤ shortAtomConstant:=by unfold shortAtomConstant;exact add_le_add (by norm_num) (mul_le_mul_left (by norm_num) _)
    _≤ shortAtomConstant^2:=by rw [pow_two];exact le_mul_of_one_le_right' hC

theorem frequencyEnergyNorm_cutoff_triangle {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (N:ℕ)(S:Finset ℤ)(ξ:Plane):
    frequencyEnergyNorm S (angularAtom K (angularCutoff K N)) ξ≤ frequencyEnergyNorm S (angularAtom K (angularLowBand K)) ξ+
      ∑m∈Finset.range N,frequencyEnergyNorm S (angularAtom K (angularDyadicBand K m)) ξ:=by
  induction N with
  | zero =>
    have he:angularCutoff K 0=angularLowBand K:=by ext z;simp [angularCutoff,angularLowBand]
    rw [he]
    simp
  | succ N ih =>
    rw [angularCutoff_split,angularAtom_union hK (angularCutoff_measurable hmK N)
      (angularDyadicBand_measurable hmK N) (angularCutoff_disjoint_next K N),Finset.sum_range_succ]
    exact (frequencyEnergyNorm_add (angularAtom_measurable hmK (angularCutoff_measurable hmK N))
      (angularAtom_measurable hmK (angularDyadicBand_measurable hmK N))
      (angularAtom_integrable hK (angularCutoff_measurable hmK N))
      (angularAtom_integrable hK (angularDyadicBand_measurable hmK N)) S ξ).trans
      ((add_le_add_left ih _).trans_eq (by ring))

theorem frequencyEnergyNorm_cutoff_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (N:ℕ)(S:Finset ℤ)(ξ:Plane):
    frequencyEnergyNorm S (angularAtom K (angularCutoff K N)) ξ≤ shortModularBudget K:=by
  refine (frequencyEnergyNorm_cutoff_triangle hmK hK N S ξ).trans ?_
  have hL:=actual_lowBand_frequencyEnergyNorm_budget hmK hK S ξ
  have hh:=Finset.sum_le_sum (s:=Finset.range N) (fun m _=>actual_dyadicBand_frequencyEnergyNorm_budget hmK hK m S ξ)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at hh
  have hG:∑m∈Finset.range N,((2:ℝ≥0∞)⁻¹)^m≤2:=by
    refine (sum_le_tsum (Finset.range N)).trans_eq ?_
    rw [ENNReal.tsum_geometric]
    norm_num
  have hM:=angularDyadic_modular_sum hmK hK (Finset.range N)
  exact (add_le_add hL (hh.trans (mul_le_mul_right (add_le_add hM hG) _))).trans_eq (by unfold shortModularBudget;ring)

theorem actual_frequencyEnergyNorm_LlogL_budget {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(S:Finset ℤ)(ξ:Plane):
    frequencyEnergyNorm S K ξ≤ shortModularBudget K:=
  le_of_tendsto (frequencyEnergyNorm_cutoff_tendsto hmK hK hZero S ξ)
    (Eventually.of_forall fun N=>frequencyEnergyNorm_cutoff_budget hmK hK N S ξ)

/-- Actual LlogL (all measurable angular kernels) short radial
square-function estimate on arbitrary finite dyadic scales, at normalized
Luxemburg modular. The long variational theorem remains separate. -/
theorem actual_LlogL_unit_short_energy {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ):
    (∫⁻x,∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x)≤ shortUnitBudget^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hK:Integrable K circleProb:=orlicz_g_integrable hmK (by norm_num) (hMod.trans_lt ENNReal.one_lt_top)
  apply actual_circular_spatial_energy_receiver hmK hK S f (shortUnitBudget^2)
  intro ξ
  have h:=actual_frequencyEnergyNorm_LlogL_budget hmK hK hZero S ξ
  have hB:shortModularBudget K≤ shortUnitBudget:=by
    unfold shortModularBudget shortUnitBudget
    apply mul_le_mul_right
    exact add_le_add_right (mul_le_of_le_one_right' hMod) _
  have hh:=ENNReal.rpow_le_rpow (h.trans hB) (by norm_num:0≤(2:ℝ))
  unfold frequencyEnergyNorm at hh
  rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at hh
  simp_rw [frequencyCircularEnergy_eq K hmK] at hh
  simpa only [show shortUnitBudget^(2:ℝ)=shortUnitBudget^(2:ℕ) from ENNReal.rpow_natCast shortUnitBudget 2] using hh
end
end R324

end

/-! ## R324.ActualShortRadialVariation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def weightedRadialIntegral (a:ℝ→ℂ)(u v:ℝ):ℂ:=
  ∫t in Ioc u v,(t:ℂ)⁻¹*a t

theorem actual_short_radial_interval_bound {a:ℝ→ℂ}(ha:Measurable a){u v:ℝ}
    (hu:1≤ u)(hv:v≤2)(huv:u≤ v):
    ENNReal.ofReal (‖weightedRadialIntegral a u v‖^2)≤
      ∫⁻t in Ioc u v,radialEnergyWeight t*ENNReal.ofReal (‖a t‖^2):=by
  let η:Measure ℝ:=volume.restrict (Ioc u v)
  let f:ℝ→ℂ:=fun t=>(t:ℂ)⁻¹*a t
  let F:ℝ→ℝ≥0∞:=fun t=>ENNReal.ofReal ‖f t‖
  let G:ℝ→ℝ≥0∞:=fun _=>1
  have hF:Measurable F:=((Complex.continuous_ofReal.measurable.inv.mul ha).norm.ennreal_ofReal)
  have hG:Measurable G:=measurable_const
  have hH:=ENNReal.lintegral_mul_le_Lp_mul_Lq η Real.HolderConjugate.two_two hF.aemeasurable hG.aemeasurable
  have h1:η univ≤1:=by
    change volume.restrict (Ioc u v) univ≤1
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.ofReal_le_one.mpr (by linarith)
  have hG2:(∫⁻t,G t^(2:ℝ) ∂η)^(1/2:ℝ)≤1:=by
    have he:(∫⁻t,G t^(2:ℝ) ∂η)=η univ:=by simp [G]
    rw [he]
    simpa using ENNReal.rpow_le_rpow h1 (by norm_num:0≤(1/2:ℝ))
  have hLeft:(∫⁻t,(F*G) t ∂η)=∫⁻t,F t ∂η:=by simp [G]
  rw [hLeft] at hH
  have hStep:(∫⁻t,F t ∂η)≤(∫⁻t,F t^(2:ℝ) ∂η)^(1/2:ℝ):=
    hH.trans (mul_le_of_le_one_right' hG2)
  have hSquare:=ENNReal.rpow_le_rpow hStep (by norm_num:0≤(2:ℝ))
  rw [←ENNReal.rpow_mul,show (1/2:ℝ)*2=1 by norm_num,ENNReal.rpow_one] at hSquare
  have hN:ENNReal.ofReal ‖weightedRadialIntegral a u v‖≤∫⁻t,F t ∂η:=by
    rw [ofReal_norm]
    exact (enorm_integral_le_lintegral_enorm f).trans_eq (lintegral_congr fun t=>(ofReal_norm _).symm)
  have hSq:=ENNReal.rpow_le_rpow hN (by norm_num:0≤(2:ℝ))
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)] at hSq
  -- ENNReal powers of genuine norms; convert all exponent 2 back to nat.
  have hP:∀ᵐt∂η,F t^(2:ℝ)≤ radialEnergyWeight t*ENNReal.ofReal (‖a t‖^2):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht1:1<t:=hu.trans_lt ht.1
    unfold F f radialEnergyWeight
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),Real.rpow_two,
      norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans ht1),
      ←ENNReal.ofReal_mul (inv_nonneg.mpr (zero_lt_one.trans ht1).le)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by
      have hh:=inv_le_one_of_one_le₀ ht1.le
      nlinarith only [mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (zero_lt_one.trans ht1).le)]) (sq_nonneg _)
  have hEnergy:=lintegral_mono_ae hP
  have hFinal:=hSq.trans (hSquare.trans hEnergy)
  simpa only [Real.rpow_two] using hFinal

/-- Any finite genuinely disjoint family of short intervals charges one
and only one radial square energy. All endpoints are real and arbitrary. -/
theorem actual_short_radial_disjoint_sum {a:ℝ→ℂ}(ha:Measurable a){I:Type*}(S:Finset I)(u v:I→ℝ)
    (hU:∀i∈S,1≤ u i)(hV:∀i∈S,v i≤2)(hUV:∀i∈S,u i≤ v i)
    (hDis:Set.PairwiseDisjoint (↑S:Set I) (fun i=>Ioc (u i) (v i))):
    ∑i∈S,ENNReal.ofReal (‖weightedRadialIntegral a (u i) (v i)‖^2)≤ radialSquare a:=by
  refine (Finset.sum_le_sum (fun i hi=>actual_short_radial_interval_bound ha (hU i hi) (hV i hi) (hUV i hi))).trans ?_
  rw [←lintegral_biUnion_finset hDis (fun _ _=>measurableSet_Ioc)]
  unfold radialSquare
  refine lintegral_mono' (Measure.restrict_mono ?_ le_rfl) le_rfl
  intro t ht
  rcases Set.mem_iUnion₂.mp ht with ⟨i,hi,hit⟩
  exact ⟨(hU i hi).trans_lt hit.1,hit.2.trans (hV i hi)⟩
end
end R324

end

/-! ## R324.ActualFramePairLaw -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {n:ℕ}

def polarCircle (a:ℝ):Circle:=
  if ha:a^2≤1 then
    ⟨⟨a,Real.sqrt (1-a^2)⟩,by
      apply mem_sphere_zero_iff_norm.mpr
      change ‖(⟨a,Real.sqrt (1-a^2)⟩:ℂ)‖=1
      rw [Complex.norm_def,Complex.normSq_apply]
      have hs:Real.sqrt (1-a^2)*Real.sqrt (1-a^2)=1-a^2:=Real.mul_self_sqrt (sub_nonneg.mpr ha)
      change Real.sqrt (a*a+Real.sqrt (1-a^2)*Real.sqrt (1-a^2))=1
      rw [hs,show a*a+(1-a^2)=1 by ring,Real.sqrt_one]⟩
  else 1

lemma polarCircle_measurable:Measurable polarCircle:=by
  have hEmb:MeasurableEmbedding (fun z:Circle=>(z:ℂ)):=by
    apply Topology.IsClosedEmbedding.measurableEmbedding
    exact Topology.IsClosedEmbedding.subtypeVal isClosed_sphere
  apply hEmb.measurable_comp_iff.1
  have he:(fun a:ℝ=>(polarCircle a:ℂ))=fun a=>if a^2≤1 then (⟨a,Real.sqrt (1-a^2)⟩:ℂ) else 1:=by
    funext a
    unfold polarCircle
    split_ifs with ha <;> simp [ha]
  change Measurable (fun a:ℝ=>(polarCircle a:ℂ))
  rw [he]
  apply Measurable.ite
  · exact measurableSet_le (measurable_id.pow_const _) measurable_const
  · have heq:(fun a:ℝ=>(⟨a,Real.sqrt (1-a^2)⟩:ℂ))=fun a:ℝ=>Complex.ofReal a+Complex.ofReal (Real.sqrt (1-a^2))*Complex.I:=funext fun a=>(Complex.re_add_im (⟨a,Real.sqrt (1-a^2)⟩:ℂ)).symm
    rw [heq]
    fun_prop
  · exact measurable_const

lemma circleVec_polarCircle {a:ℝ}(ha:a^2≤1):
    circleVec n (polarCircle a)=polarCoord n a:=by simp [circleVec,polarCircle,polarCoord,ha]

def angleLaw (n:ℕ):Measure Circle:=Measure.map polarCircle (cosineLaw n)
instance angleLaw_probability (n:ℕ):IsProbabilityMeasure (angleLaw n):=
  (Measure.isProbabilityMeasure_map_iff polarCircle_measurable.aemeasurable).mpr inferInstance

lemma cosineLaw_ae_bound (n:ℕ):∀ᵐ a∂cosineLaw n,a^2≤1:=by
  unfold cosineLaw
  rw [ae_map_iff (show AEMeasurable (fun w:Vec (n+2)=>w 0) (sphereLaw n) from (measurable_pi_apply (0:Fin (n+2))).aemeasurable) (show MeasurableSet {a:ℝ|a^2≤1} from measurableSet_le (measurable_id.pow_const _) measurable_const)]
  exact (sphereLaw_ae_unit n).mono fun _ hw=>unit_coord_bound hw

def frameDir (n:ℕ)(Q:O (n+2))(z:Circle):Vec (n+2):=
  Q.val *ᵥ circleVec n z

lemma frameDir_measurable:Measurable (fun p:O (n+2)×Circle=>frameDir n p.1 p.2):=
  ortho_mulVec_measurable.comp (measurable_fst.prodMk (circleVec_measurable.comp measurable_snd))

lemma frameDir_twist (Q:O (n+2))(z w:Circle):
    frameDir n Q (z*w) = frameDir n (Q*circleRotation n z) w:=by
  unfold frameDir
  rw [←circleRotation_mulVec]
  exact mulVec_mulVec _ _ _

lemma frameDir_one (Q:O (n+2)):frameDir n Q 1=Q.val *ᵥ e0 n:=by
  unfold frameDir;rw [circleVec_one]

/-- Actual probability law of independent uniform directions, with exact
Haar random ordered plane and uniform circle rotation. The polar law is
the genuine projection of normalized sphere probability, equivalent to
the classical sine coordinate density. This proof does not assume an
independence premise. -/
theorem actual_frame_pair_lintegral (f:Vec (n+2)×Vec (n+2)→ℝ≥0∞)(hf:Measurable f):
    (∫⁻Q:O (n+2),∫⁻z:Circle,∫⁻w:Circle,
      f (frameDir n Q z,frameDir n Q (z*w)) ∂angleLaw n ∂circleProb ∂orthoHaar (n+2))=
      ∫⁻u:Vec (n+2),∫⁻v:Vec (n+2),f (u,v) ∂sphereLaw n ∂sphereLaw n:=by
  let h:O (n+2)×(Circle×Circle)→ℝ≥0∞:=
    fun p=>f (frameDir n p.1 p.2.1,frameDir n p.1 (p.2.1*p.2.2))
  have hh:Measurable h:=hf.comp ((frameDir_measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (frameDir_measurable.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).mul (measurable_snd.comp measurable_snd)))))
  have h2:Measurable (fun p:O (n+2)×Circle=>∫⁻w:Circle,h (p.1,(p.2,w)) ∂angleLaw n):=
    Measurable.lintegral_prod_right (f:=fun (p:O (n+2)×Circle) (w:Circle)=>h (p.1,(p.2,w)))
      (hh.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  change (∫⁻Q,∫⁻z,∫⁻w,h (Q,(z,w)) ∂angleLaw n ∂circleProb ∂orthoHaar (n+2))=_
  rw [lintegral_lintegral_swap h2.aemeasurable]
  have hShift(z:Circle):(∫⁻Q:O (n+2),∫⁻w:Circle,h (Q,(z,w)) ∂angleLaw n ∂orthoHaar (n+2))=
      ∫⁻Q:O (n+2),∫⁻w:Circle,f (Q.val *ᵥ e0 n,frameDir n Q w) ∂angleLaw n ∂orthoHaar (n+2):=by
    unfold h
    have he(Q:O (n+2))(w:Circle):f (frameDir n Q z,frameDir n Q (z*w))=
        f ((Q*circleRotation n z).val *ᵥ e0 n,frameDir n (Q*circleRotation n z) w):=by
      have h0:frameDir n Q z=(Q*circleRotation n z).val *ᵥ e0 n:=by
        rw [←frameDir_one,←frameDir_twist,mul_one]
      rw [h0,frameDir_twist]
    simp_rw [he]
    exact lintegral_mul_right_eq_self (fun Q:O (n+2)=>∫⁻w:Circle,f (Q.val *ᵥ e0 n,frameDir n Q w) ∂angleLaw n) (circleRotation n z)
  simp_rw [hShift]
  rw [lintegral_const,measure_univ,mul_one]
  have hA(Q:O (n+2)):(∫⁻w:Circle,f (Q.val *ᵥ e0 n,frameDir n Q w) ∂angleLaw n)=
      ∫⁻a:ℝ,f (Q.val *ᵥ e0 n,Q.val *ᵥ polarCoord n a) ∂cosineLaw n:=by
    unfold angleLaw
    have hm:Measurable (fun w:Circle=>f (Q.val *ᵥ e0 n,frameDir n Q w)):=
      hf.comp (measurable_const.prodMk (frameDir_measurable.comp (measurable_const.prodMk measurable_id)))
    rw [lintegral_map hm polarCircle_measurable]
    apply lintegral_congr_ae
    filter_upwards [cosineLaw_ae_bound n] with a ha
    change f (Q.val *ᵥ e0 n,Q.val *ᵥ circleVec n (polarCircle a))=_
    rw [circleVec_polarCircle ha]
  simp_rw [hA]
  exact actual_independent_plane_lintegral f hf

end
end R324

end

/-! ## R324.ActualFrameMeasure -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {n:ℕ}

def frameDomainLaw (n:ℕ):Measure (O (n+2)×(Circle×Circle)):=
  (orthoHaar (n+2)).prod (circleProb.prod (angleLaw n))
def framePair (n:ℕ)(p:O (n+2)×(Circle×Circle)):Vec (n+2)×Vec (n+2):=
  (frameDir n p.1 p.2.1,frameDir n p.1 (p.2.1*p.2.2))
lemma framePair_measurable:Measurable (framePair n):=
  (frameDir_measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (frameDir_measurable.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).mul (measurable_snd.comp measurable_snd))))

theorem actual_frame_pair_measure (n:ℕ):
    Measure.map (framePair n) (frameDomainLaw n)=(sphereLaw n).prod (sphereLaw n):=by
  ext s hs
  let f:Vec (n+2)×Vec (n+2)→ℝ≥0∞:=s.indicator (fun _=>1)
  have hf:Measurable f:=measurable_const.indicator hs
  have h:=actual_frame_pair_lintegral (n:=n) f hf
  have hP:Measurable (fun p:O (n+2)×(Circle×Circle)=>f (framePair n p)):=hf.comp framePair_measurable
  have h1:(∫⁻p,f (framePair n p) ∂frameDomainLaw n)=
      ∫⁻Q:O (n+2),∫⁻z:Circle,∫⁻w:Circle,f (frameDir n Q z,frameDir n Q (z*w)) ∂angleLaw n ∂circleProb ∂orthoHaar (n+2):=by
    unfold frameDomainLaw
    rw [lintegral_prod _ hP.aemeasurable]
    apply lintegral_congr
    intro Q
    have hM:Measurable (fun p:Circle×Circle=>f (framePair n (Q,p))):=hP.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hM.aemeasurable]
    rfl
  have h2:(∫⁻p,f p ∂(sphereLaw n).prod (sphereLaw n))=
      ∫⁻u:Vec (n+2),∫⁻v:Vec (n+2),f (u,v) ∂sphereLaw n ∂sphereLaw n:=lintegral_prod _ hf.aemeasurable
  have h3:(∫⁻p,f p ∂Measure.map (framePair n) (frameDomainLaw n))=
      ∫⁻p,f p ∂(sphereLaw n).prod (sphereLaw n):=
    (lintegral_map hf framePair_measurable).trans (h1.trans (h.trans h2.symm))
  change (Measure.map (framePair n) (frameDomainLaw n)) s=((sphereLaw n).prod (sphereLaw n)) s
  change (∫⁻p,s.indicator (1:(Vec (n+2)×Vec (n+2))→ℝ≥0∞) p ∂Measure.map (framePair n) (frameDomainLaw n))=(∫⁻p,s.indicator (1:(Vec (n+2)×Vec (n+2))→ℝ≥0∞) p ∂(sphereLaw n).prod (sphereLaw n)) at h3
  simpa only [lintegral_indicator_one hs] using h3

theorem actual_frame_marginal (n:ℕ):
    Measure.map (fun p:O (n+2)×Circle=>frameDir n p.1 p.2)
      ((orthoHaar (n+2)).prod circleProb)=sphereLaw n:=by
  ext s hs
  let f:Vec (n+2)→ℝ≥0∞:=s.indicator (fun _=>1)
  have hf:Measurable f:=measurable_const.indicator hs
  have hM:Measurable (fun p:O (n+2)×Circle=>f (frameDir n p.1 p.2)):=hf.comp frameDir_measurable
  have hEq(z:Circle):(∫⁻Q:O (n+2),f (frameDir n Q z) ∂orthoHaar (n+2))=∫⁻w,f w ∂sphereLaw n:=by
    unfold frameDir
    rw [←lintegral_map hf (ortho_fixed_vec_measurable (circleVec n z)),sphereLaw_of_unit n (circleVec_unit z)]
  have h0:(∫⁻p,f p ∂Measure.map (fun p:O (n+2)×Circle=>frameDir n p.1 p.2) ((orthoHaar (n+2)).prod circleProb))=∫⁻w,f w ∂sphereLaw n:=by
    rw [lintegral_map hf frameDir_measurable,lintegral_prod _ hM.aemeasurable,
      lintegral_lintegral_swap hM.aemeasurable]
    simp_rw [hEq,lintegral_const,measure_univ,mul_one]
  change (∫⁻p,s.indicator (1:Vec (n+2)→ℝ≥0∞) p ∂Measure.map (fun p:O (n+2)×Circle=>frameDir n p.1 p.2) ((orthoHaar (n+2)).prod circleProb))=(∫⁻p,s.indicator (1:Vec (n+2)→ℝ≥0∞) p ∂sphereLaw n) at h0
  simpa only [lintegral_indicator_one hs] using h0
end
end R324

end

/-! ## R324.ActualFrameResponse -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {n:ℕ}

def frameKernelComplex (Ω:Vec (n+2)→ℂ)(Q:O (n+2))(z:Circle):ℂ:=
  circleKernel (angleLaw n) (fun b=>Ω (frameDir n Q b)) z

lemma frame_angular_measurable {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω):
    Measurable (fun p:O (n+2)×Circle=>Ω (frameDir n p.1 p.2)):=
  hm.comp frameDir_measurable
lemma frame_angular_integrable {Ω:Vec (n+2)→ℂ}(hΩ:Integrable Ω (sphereLaw n)):
    Integrable (fun p:O (n+2)×Circle=>Ω (frameDir n p.1 p.2)) ((orthoHaar (n+2)).prod circleProb):=by
  have hMP:MeasurePreserving (fun p:O (n+2)×Circle=>frameDir n p.1 p.2)
      ((orthoHaar (n+2)).prod circleProb) (sphereLaw n):=⟨frameDir_measurable,actual_frame_marginal n⟩
  exact (hMP.integrable_comp hΩ.aestronglyMeasurable).mpr hΩ
lemma frame_angular_ae_integrable {Ω:Vec (n+2)→ℂ}(hΩ:Integrable Ω (sphereLaw n)):
    ∀ᵐQ∂orthoHaar (n+2),Integrable (fun z=>Ω (frameDir n Q z)) circleProb:=
  (frame_angular_integrable hΩ).prod_right_ae

theorem actual_frame_kernel_mean_zero {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n)):
    ∀ᵐ Q∂orthoHaar (n+2),Integrable (frameKernelComplex Ω Q) circleProb∧
      (∫z,frameKernelComplex Ω Q z ∂circleProb)=0:=by
  filter_upwards [frame_angular_ae_integrable hΩ] with Q hQ
  have hmQ:Measurable (fun z=>Ω (frameDir n Q z)):= (frame_angular_measurable hm).comp (measurable_const.prodMk measurable_id)
  exact ⟨circleKernel_integrable hmQ hQ _,circleKernel_mean_zero hmQ hQ _⟩

lemma pair_response_integrable {Ω B:Vec (n+2)→ℂ}
    (hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hmB:Measurable B)
    {M:ℝ}(hM:∀v,‖B v‖≤ M):
    Integrable (fun p:Vec (n+2)×Vec (n+2)=>Ω p.1*(B p.1-B p.2)) ((sphereLaw n).prod (sphereLaw n)):=by
  have hA:=integrable_fst_prob (ν:=sphereLaw n) hΩ
  have hm:Measurable (fun p:Vec (n+2)×Vec (n+2)=>B p.1-B p.2):=(hmB.comp measurable_fst).sub (hmB.comp measurable_snd)
  simpa only [mul_comm] using hA.bdd_mul_uniform hm.aestronglyMeasurable ⟨2*M,fun p=>(norm_sub_le _ _).trans (by linarith [hM p.1,hM p.2])⟩

/-- Actual independent-plane representation of the angular response
against arbitrary measurable bounded B, with complex mean-zero L¹ kernel. -/
theorem actual_frame_response {Ω B:Vec (n+2)→ℂ}
    (hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hZero:(∫w,Ω w ∂sphereLaw n)=0)
    (hmB:Measurable B){M:ℝ}(hM:∀v,‖B v‖≤ M):
    (∫v,Ω v*B v ∂sphereLaw n)=
      ∫Q:O (n+2),∫z:Circle,frameKernelComplex Ω Q z*B (frameDir n Q z) ∂circleProb ∂orthoHaar (n+2):=by
  let P:=fun p:Vec (n+2)×Vec (n+2)=>Ω p.1*(B p.1-B p.2)
  have hP:Integrable P ((sphereLaw n).prod (sphereLaw n)):=pair_response_integrable hmΩ hΩ hmB hM
  have hPm:Measurable P:=(hmΩ.comp measurable_fst).mul ((hmB.comp measurable_fst).sub (hmB.comp measurable_snd))
  have hB:Integrable B (sphereLaw n):=(integrable_const M).mono' hmB.aestronglyMeasurable (Eventually.of_forall hM)
  have hi:Integrable (fun v=>Ω v*B v) (sphereLaw n):=by simpa only [mul_comm] using hΩ.bdd_mul_uniform hmB.aestronglyMeasurable ⟨M,hM⟩
  have hA:(∫p,P p ∂(sphereLaw n).prod (sphereLaw n))=∫v,Ω v*B v ∂sphereLaw n:=by
    rw [integral_prod _ hP]
    have he(u:Vec (n+2)):(∫v,P (u,v) ∂sphereLaw n)=Ω u*B u-Ω u*(∫v,B v ∂sphereLaw n):=by
      unfold P
      simp_rw [mul_sub]
      rw [integral_sub (integrable_const _) (hB.const_mul _),integral_const,Measure.real_def,measure_univ,
        ENNReal.toReal_one,one_smul,integral_const_mul]
    simp_rw [he]
    rw [integral_sub hi (hΩ.mul_const _),integral_mul_const,hZero,zero_mul,sub_zero]
  have hMP:MeasurePreserving (framePair n) (frameDomainLaw n) ((sphereLaw n).prod (sphereLaw n)):=
    ⟨framePair_measurable,actual_frame_pair_measure n⟩
  have hI:Integrable (fun p=>P (framePair n p)) (frameDomainLaw n):=
    (hMP.integrable_comp hP.aestronglyMeasurable).mpr hP
  rw [←hA,←hMP.map_eq,integral_map framePair_measurable.aemeasurable hPm.aestronglyMeasurable]
  unfold frameDomainLaw at hI ⊢
  rw [integral_prod _ hI]
  have hQ:∀ᵐQ∂orthoHaar (n+2),Integrable (fun p:Circle×Circle=>P (framePair n (Q,p))) (circleProb.prod (angleLaw n)):=
    hI.prod_right_ae
  apply integral_congr_ae
  filter_upwards [hQ,frame_angular_ae_integrable hΩ] with Q hQI hQΩ
  rw [integral_prod _ hQI]
  have hmQ:Measurable (fun z=>Ω (frameDir n Q z)):= (frame_angular_measurable hmΩ).comp (measurable_const.prodMk measurable_id)
  have hmBQ:Measurable (fun z=>B (frameDir n Q z)):=hmB.comp (frameDir_measurable.comp (measurable_const.prodMk measurable_id))
  exact circleKernel_response hmQ hQΩ hmBQ M (fun _=>hM _) (angleLaw n)
end
end R324

end

/-! ## R324.ActualRadialAnnulus -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {n:ℕ}

def radialResponse (f:Vec (n+2)→ℂ)(x:Vec (n+2))(ε R:ℝ)(θ:Vec (n+2)):ℂ:=
  ∫r in Ioc ε R,r⁻¹ • f (x-r • θ)

def angularTruncation (Ω f:Vec (n+2)→ℂ)(ε R:ℝ)(x:Vec (n+2)):ℂ:=
  ∫θ,Ω θ*radialResponse f x ε R θ ∂sphereLaw n

def planarTruncation (Ω f:Vec (n+2)→ℂ)(Q:O (n+2))(ε R:ℝ)(x:Vec (n+2)):ℂ:=
  ∫z,frameKernelComplex Ω Q z*radialResponse f x ε R (frameDir n Q z) ∂circleProb

lemma radialResponse_measurable {f:Vec (n+2)→ℂ}(hm:Measurable f)(x:Vec (n+2))(ε R:ℝ):
    Measurable (radialResponse f x ε R):=by
  have H:Measurable (fun p:(Vec (n+2))×ℝ=>p.2⁻¹ • f (x-p.2 • p.1)):=
    measurable_snd.inv.smul (hm.comp (measurable_const.sub (measurable_snd.smul measurable_fst)))
  unfold radialResponse
  exact (H.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc ε R))).measurable

lemma radialResponse_bound {f:Vec (n+2)→ℂ}(hmf:Measurable f)(x:Vec (n+2)){ε R:ℝ}
    (hε:0<ε)(hR:ε<R){M:ℝ}(hM:∀x,‖f x‖≤ M)(θ:Vec (n+2)):
    ‖radialResponse f x ε R θ‖≤ε⁻¹*M*(R-ε):=by
  have hMn:0≤ M:=(norm_nonneg (f x)).trans (hM _)
  unfold radialResponse
  refine (norm_integral_le_integral_norm _).trans ?_
  have hMeas:Measurable (fun r:ℝ=>r⁻¹ • f (x-r • θ)):=measurable_id.inv.smul
    (hmf.comp (measurable_const.sub (measurable_id.smul measurable_const)))
  have hI:IntegrableOn (fun r:ℝ=>r⁻¹ • f (x-r • θ)) (Ioc ε R) volume:=by
    have hC:IntegrableOn (fun _:ℝ=>ε⁻¹*M) (Ioc ε R) volume:=integrableOn_const measure_Ioc_lt_top.ne
    apply hC.mono' hMeas.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hε.trans hr.1).le)]
    exact mul_le_mul (inv_le_inv₀ (hε.trans hr.1) hε |>.2 hr.1.le) (hM _) (norm_nonneg _) (inv_nonneg.mpr hε.le)
  have hB:(∫r in Ioc ε R,‖r⁻¹ • f (x-r • θ)‖)≤∫r in Ioc ε R,ε⁻¹*M:=by
    apply integral_mono_ae hI.norm (integrableOn_const measure_Ioc_lt_top.ne)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hε.trans hr.1).le)]
    exact mul_le_mul (inv_le_inv₀ (hε.trans hr.1) hε |>.2 hr.1.le) (hM _) (norm_nonneg _) (inv_nonneg.mpr hε.le)
  refine hB.trans_eq ?_
  rw [setIntegral_const,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hR.le),smul_eq_mul]
  ring

/-- Actual finite annulus (equation 5), with the same physical radii in
every frame and no independent truncation selectors. -/
theorem actual_radial_annulus_representation {Ω f:Vec (n+2)→ℂ}
    (hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hZero:(∫w,Ω w ∂sphereLaw n)=0)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)
    (x:Vec (n+2)){ε R:ℝ}(hε:0<ε)(hR:ε<R):
    angularTruncation Ω f ε R x=∫Q,planarTruncation Ω f Q ε R x ∂orthoHaar (n+2):=
  actual_frame_response hmΩ hΩ hZero (radialResponse_measurable hmf x ε R)
    (fun θ=>radialResponse_bound hmf x hε hR hM θ)
end
end R324

end

/-! ## R324.ActualPlaneCoordinates -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace
open scoped ENNReal NNReal Topology Classical Matrix
noncomputable section
variable {n:ℕ}

lemma ortho_det_abs {d:ℕ}(Q:O d):|Q.val.det|=1:=by
  have h:=congrArg Matrix.det Q.prop.1
  rw [Matrix.det_mul,Matrix.det_one] at h
  have hs:star Q.val=Q.valᵀ:=by ext i j;simp [Matrix.star_apply]
  rw [hs,Matrix.det_transpose] at h
  have H:=congrArg abs h
  rw [abs_mul,abs_one] at H
  nlinarith [abs_nonneg Q.val.det]

theorem ortho_volume_preserving {d:ℕ}(Q:O d):MeasurePreserving (fun x:Vec d=>Q.val *ᵥ x)
    (volume:Measure (Vec d)) volume:=by
  refine ⟨ortho_vec_fixed_measurable Q,?_⟩
  have hD:Q.val.det≠0:=by intro h;have H:=ortho_det_abs Q;rw [h,abs_zero] at H;norm_num at H
  have h:=Real.map_matrix_volume_pi_eq_smul_volume_pi hD
  change Measure.map (fun x:Vec d=>Q.val *ᵥ x) volume=volume
  change Measure.map (Matrix.mulVecLin Q.val) volume=_
  rw [h,abs_inv,ortho_det_abs,inv_one,ENNReal.ofReal_one,one_smul]

/-- Explicit splitting into the first two coordinates and remaining n
coordinates, via the existing measure-preserving finite product equivalence.
The index swap n+2 ↔ 2+n is a literal Fin equivalence. -/
def planeIndex (n:ℕ):Fin 2 ⊕ Fin n ≃ Fin (n+2):=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 2 n))

def joinPlane (n:ℕ)(p:Vec 2×Vec n):Vec (n+2):=
  fun i=>Sum.elim p.1 p.2 ((planeIndex n).symm i)

lemma joinPlane_volume_preserving (n:ℕ):
    MeasurePreserving (joinPlane n) ((volume:Measure (Vec 2)).prod (volume:Measure (Vec n))) volume:=by
  have h1:=volume_measurePreserving_sumPiEquivProdPi_symm (fun _:Fin 2⊕Fin n=>ℝ)
  have h2:=volume_measurePreserving_piCongrLeft (fun _:Fin (n+2)=>ℝ) (planeIndex n)
  have h3:MeasurePreserving (fun p:Vec 2×Vec n=>Sum.elim p.1 p.2) ((volume:Measure (Vec 2)).prod (volume:Measure (Vec n))) (volume:Measure ((Fin 2⊕Fin n)→ℝ)):=h1
  have h4:MeasurePreserving (fun w:(Fin 2⊕Fin n)→ℝ=>fun i:Fin (n+2)=>w ((planeIndex n).symm i)) (volume:Measure ((Fin 2⊕Fin n)→ℝ)) (volume:Measure (Vec (n+2))):=by
    simpa [MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft,Equiv.piCongrLeft',Equiv.piCongrRight] using h2
  exact h4.comp h3

def frameChart (Q:O (n+2))(p:Vec 2×Vec n):Vec (n+2):=Q.val *ᵥ joinPlane n p

theorem frameChart_volume_preserving (Q:O (n+2)):
    MeasurePreserving (frameChart Q) ((volume:Measure (Vec 2)).prod (volume:Measure (Vec n))) volume:=
  (ortho_volume_preserving Q).comp (joinPlane_volume_preserving n)

lemma joinPlane_sub_smul (p q:Vec 2×Vec n)(r:ℝ):joinPlane n p-r • joinPlane n q=
    joinPlane n (p.1-r • q.1,p.2-r • q.2):=by
  funext i
  unfold joinPlane
  rcases h:(planeIndex n).symm i with j|j <;> simp [Pi.sub_apply,Pi.smul_apply,h]

lemma joinPlane_circleVec (z:Circle):joinPlane n (circleVec 0 z,0)=circleVec n z:=by
  funext i
  unfold joinPlane circleVec e0 e1 planeIndex
  have hi:((finSumFinEquiv:Fin 2⊕Fin n ≃ Fin (2+n)).trans (finCongr (Nat.add_comm 2 n))).symm i=
      (finSumFinEquiv:Fin 2⊕Fin n ≃ Fin (2+n)).symm ((finCongr (Nat.add_comm n 2)) i):=rfl
  rw [hi]
  obtain ⟨j,hj⟩:=((finSumFinEquiv:Fin 2⊕Fin n ≃ Fin (2+n)).surjective ((finCongr (Nat.add_comm n 2)) i))
  rw [←hj,Equiv.symm_apply_apply]
  have hval:(finSumFinEquiv j:Fin (2+n)).val=i.val:=congrArg Fin.val hj
  rcases j with j|j
  · fin_cases j
    · have he:i=0:=Fin.ext (by simpa using hval.symm)
      subst i
      simp
    · have he:i=1:=Fin.ext (by simpa using hval.symm)
      subst i
      simp [Fin.zero_ne_one]
  · have hjv:(2:ℕ) ≤ i.val:=by
      rw [←hval,finSumFinEquiv_apply_right]
      simp
    have h0:i≠0:=by intro h;subst i;norm_num at hjv
    have h1:i≠1:=by intro h;subst i;norm_num at hjv
    simp [Pi.single_apply,h0,h1]

lemma frameChart_radial (Q:O (n+2))(p:Vec 2×Vec n)(z:Circle)(r:ℝ):
    frameChart Q p-r • frameDir n Q z=frameChart Q (p.1-r • circleVec 0 z,p.2):=by
  unfold frameChart frameDir
  rw [←joinPlane_circleVec,←mulVec_smul,←mulVec_sub,joinPlane_sub_smul]
  simp

def sliceFunction (Q:O (n+2))(f:Vec (n+2)→ℂ)(y:Vec n):Vec 2→ℂ:=
  fun x=>f (frameChart Q (x,y))

lemma actual_slice_radialResponse (Q:O (n+2))(f:Vec (n+2)→ℂ)
    (x:Vec 2)(y:Vec n)(z:Circle)(ε R:ℝ):
    radialResponse f (frameChart Q (x,y)) ε R (frameDir n Q z)=
      radialResponse (sliceFunction Q f y) x ε R (circleVec 0 z):=by
  unfold radialResponse sliceFunction
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro r
  rw [frameChart_radial]

end
end R324

end

/-! ## R324.ActualCircleModular -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section

lemma measurable_Phi_norm_div {X:Type*}[MeasurableSpace X]{g:X→ℂ}(hm:Measurable g)
    {a:ℝ}(ha:0<a):Measurable (fun x=>Phi (‖g x‖/a)):=by
  have H:=continuous_PhiAbs.measurable.comp (hm.norm.div_const a)
  have he:(fun x=>PhiAbs (‖g x‖/a))=fun x=>Phi (‖g x‖/a):=funext fun x=>PhiAbs_eq_Phi (div_nonneg (norm_nonneg _) ha.le)
  rw [←he]
  exact H

theorem circleKernel_actual_modular {Ω:Circle→ℂ}
    (hm:Measurable Ω)(hΩ:Integrable Ω circleProb)
    {a:ℝ}(ha:0<a)(hΦ:Integrable (fun z=>Phi (‖Ω z‖/a)) circleProb)
    (ν:Measure Circle)[IsProbabilityMeasure ν]:
    Integrable (fun z=>Phi (‖circleKernel ν Ω z‖/(2*a))) circleProb ∧
      (∫z,Phi (‖circleKernel ν Ω z‖/(2*a)) ∂circleProb)≤
        ∫z,Phi (‖Ω z‖/a) ∂circleProb:=by
  let φ:=fun z=>Phi (‖Ω z‖/a)
  have hmφ:Measurable φ:=measurable_Phi_norm_div hm ha
  have hShiftΩ:=circle_shift_product_integrable hm hΩ ν
  have hShiftφ:=circle_shift_product_integrable hmφ hΦ ν
  have hShiftφ' : Integrable (fun p:Circle×Circle=>φ (p.1*p.2⁻¹)) (circleProb.prod ν):=hShiftφ
  have hPt:∀ᵐz∂circleProb,Phi (‖circleKernel ν Ω z‖/(2*a))≤
      (φ z+∫w,φ (z*w⁻¹) ∂ν)/2:=by
    filter_upwards [hShiftΩ.prod_right_ae,hShiftφ.prod_right_ae] with z hzΩ hzφ
    have hTri:‖circleKernel ν Ω z‖≤‖Ω z‖+∫w,‖Ω (z*w⁻¹)‖ ∂ν:=
      (norm_sub_le _ _).trans (add_le_add_right (norm_integral_le_integral_norm _) _)
    have hD:‖circleKernel ν Ω z‖/(2*a)≤(‖Ω z‖/a+∫w,‖Ω (z*w⁻¹)‖/a ∂ν)/2:=by
      calc
        _≤(‖Ω z‖+∫w,‖Ω (z*w⁻¹)‖ ∂ν)/(2*a):=div_le_div_of_nonneg_right hTri (by positivity)
        _=_:=by
          rw [integral_div]
          ring
    have hN:0≤∫w,‖Ω (z*w⁻¹)‖/a ∂ν:=integral_nonneg fun _=>div_nonneg (norm_nonneg _) ha.le
    have hMo:=Phi_le_Phi (div_nonneg (norm_nonneg _) (by positivity)) hD
    have hMi:=Phi_add_div_two_le (div_nonneg (norm_nonneg (Ω z)) ha.le) hN
    have hj:=Phi_integral_le_integral_Phi (fun w=>div_nonneg (norm_nonneg (Ω (z*w⁻¹))) ha.le)
      (hzΩ.norm.div_const a) hzφ
    unfold φ at *
    linarith
  have hR:Integrable (fun z=>(φ z+(∫w,φ (z*w⁻¹) ∂ν))/2) circleProb:=
    (hΦ.add hShiftφ'.integral_prod_left).div_const 2
  have hL:Integrable (fun z=>Phi (‖circleKernel ν Ω z‖/(2*a))) circleProb:=
    hR.mono' (measurable_Phi_norm_div (circleKernel_measurable hm ν) (by positivity)).aestronglyMeasurable
      (by filter_upwards [hPt] with z hz
          rw [Real.norm_of_nonneg (Phi_nonneg (div_nonneg (norm_nonneg _) (by positivity)))]
          exact hz)
  refine ⟨hL,(integral_mono_ae hL hR hPt).trans_eq ?_⟩
  rw [integral_div,integral_add hΦ hShiftφ'.integral_prod_left,integral_integral_swap hShiftφ']
  have he(w:Circle):(∫z,φ (z*w⁻¹) ∂circleProb)=∫z,φ z ∂circleProb:=
    integral_mul_right_eq_self φ w⁻¹
  simp_rw [he,integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul]
  unfold φ
  ring

end
end R324

end

/-! ## R324.ActualFrameOrlicz -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
variable {n:ℕ}

def frameBudget (Ω:Vec (n+2)→ℂ)(a:ℝ)(Q:O (n+2)):ℝ:=
  ∫z,Phi (‖Ω (frameDir n Q z)‖/a) ∂circleProb

lemma frameBudget_measurable {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω){a:ℝ}(ha:0<a):Measurable (frameBudget Ω a):=
  ((measurable_Phi_norm_div hm ha).comp frameDir_measurable).stronglyMeasurable.integral_prod_right'.measurable

lemma frameBudget_nonneg (Ω:Vec (n+2)→ℂ){a:ℝ}(ha:0<a)(Q:O (n+2)):0≤ frameBudget Ω a Q:=
  integral_nonneg fun _=>Phi_nonneg (div_nonneg (norm_nonneg _) ha.le)

/-- The exact frame Orlicz cost from equation (6), with measurable finite
envelope, no unproved Fubini/normalization assumptions and true extended
Luxemburg modular. Bad null frames are excluded explicitly. -/
theorem frame_actual_orlicz_budget {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω)
    {a:ℝ}(ha:0<a)(hMod:orliczModular (sphereLaw n) Ω a≤1):
    Integrable (frameBudget Ω a) (orthoHaar (n+2))∧
    (∫Q,frameBudget Ω a Q ∂orthoHaar (n+2))≤1 ∧
    (∀ᵐQ∂orthoHaar (n+2),Integrable (frameKernelComplex Ω Q) circleProb∧
      actualLuxNorm circleProb (frameKernelComplex Ω Q)≤2*a*max 1 (frameBudget Ω a Q))∧
    (∫Q,2*a*max 1 (frameBudget Ω a Q) ∂orthoHaar (n+2))≤4*a:=by
  have hFin:orliczModular (sphereLaw n) Ω a<⊤:=hMod.trans_lt ENNReal.one_lt_top
  have hΦI:=orliczModular_integrable hm ha hFin
  have hΩI:=orlicz_g_integrable hm ha hFin
  have hM:MeasurePreserving (fun p:O (n+2)×Circle=>frameDir n p.1 p.2)
      ((orthoHaar (n+2)).prod circleProb) (sphereLaw n):=
    ⟨frameDir_measurable,actual_frame_marginal n⟩
  have hΦP:Integrable (fun p:O (n+2)×Circle=>Phi (‖Ω (frameDir n p.1 p.2)‖/a))
      ((orthoHaar (n+2)).prod circleProb):=(hM.integrable_comp hΦI.aestronglyMeasurable).mpr hΦI
  have hBI:Integrable (frameBudget Ω a) (orthoHaar (n+2)):=hΦP.integral_prod_left
  have hB: (∫Q,frameBudget Ω a Q ∂orthoHaar (n+2))≤1:=by
    unfold frameBudget
    rw [←integral_prod _ hΦP]
    have hEq: (∫p:O (n+2)×Circle,Phi (‖Ω (frameDir n p.1 p.2)‖/a) ∂(orthoHaar (n+2)).prod circleProb)=
        ∫w,Phi (‖Ω w‖/a) ∂sphereLaw n:=by
      rw [←hM.map_eq]
      exact (integral_map frameDir_measurable.aemeasurable (measurable_Phi_norm_div hm ha).aestronglyMeasurable).symm
    rw [hEq]
    rw [orliczModular_eq_of_integrable ha hΦI] at hMod
    exact ENNReal.ofReal_le_one.mp hMod
  refine ⟨hBI,hB,?_,?_⟩
  · filter_upwards [frame_angular_ae_integrable hΩI,hΦP.prod_right_ae] with Q hQ hΦ
    have hmQ:Measurable (fun z=>Ω (frameDir n Q z)):=(frame_angular_measurable hm).comp (measurable_const.prodMk measurable_id)
    obtain ⟨hI,hM'⟩:=circleKernel_actual_modular hmQ hQ ha hΦ (angleLaw n)
    refine ⟨circleKernel_integrable hmQ hQ _,?_⟩
    exact actualLuxNorm_bound_of_real_modular (by positivity:0<2*a) (frameBudget_nonneg Ω ha Q) hI hM'
  · have hB1:Integrable (fun Q=>1+frameBudget Ω a Q) (orthoHaar (n+2)):=(integrable_const _).add hBI
    have hI:Integrable (fun Q=>max 1 (frameBudget Ω a Q)) (orthoHaar (n+2)):=
      hB1.mono' (measurable_const.max (frameBudget_measurable hm ha)).aestronglyMeasurable
        (Eventually.of_forall fun Q=>by rw [Real.norm_of_nonneg (zero_le_one.trans (le_max_left _ _))]; 
                                          exact max_le (le_add_of_nonneg_right (frameBudget_nonneg Ω ha Q)) (le_add_of_nonneg_left zero_le_one))
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (integral_mono hI hB1 (fun Q=>max_le (le_add_of_nonneg_right (frameBudget_nonneg Ω ha Q)) (le_add_of_nonneg_left zero_le_one))) (by positivity)).trans
    rw [integral_add (integrable_const _) hBI,integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,smul_eq_mul,one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hB (show 0≤2*a by positivity)]
end
end R324

end
/-! ## R324.ActualWeightedJumpAverage -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E]
  [MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

lemma finiteJumpCount_smul (a:Time N→E){c:ℝ}(hc:0<c)(u:ℝ):
    finiteJumpCount (fun i=>c•a i) u=finiteJumpCount a (u/c):=by
  unfold finiteJumpCount
  congr 1
  apply Finset.filter_congr
  intro S hS
  unfold FiniteJumpFamily
  simp_rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  constructor
  · intro h
    exact ⟨h.1,fun p hp=>(div_lt_iff₀ hc).2 (by simpa [mul_comm] using h.2 p hp)⟩
  · intro h
    exact ⟨h.1,fun p hp=>by simpa [mul_comm] using (div_lt_iff₀ hc).1 (h.2 p hp)⟩

/-- Actual varying frame jump budgets are averaged with no loss depending
on the number of frames. The measure is explicitly tilted by its positive
budget and the path scaled reciprocally; the physical average is identical. -/
theorem actual_weighted_finite_jump_average (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][SigmaFinite ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    (w:Y→ℝ)(hw:Measurable w)(hwpos:∀y,0<w y)(H:ℝ)(hH:0<H)
    (hInt:∫⁻y,ENNReal.ofReal (w y) ∂ν=ENNReal.ofReal H)
    {r s lam:ℝ}(hr:1≤ r)(hr2:r<2)(hs:0<s)(hrs:1≤ r*s)(hlam:0<lam)
    (hJump:∀ᵐ y ∂ν,∀u,0<u→positiveMoment μ s (fun x=>(finiteJumpCount (a (y,x)) u:ℝ≥0∞))≤
      ENNReal.ofReal ((w y/u)^(2*min 1 s))):
    positiveMoment μ s (fun x=>(finiteJumpCount (fun i=>∫y,a (y,x) i ∂ν) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((H/lam)^(2*min 1 s))*geometricJumpFactor r s:=by
  let f:Y→ℝ≥0∞:=fun y=>ENNReal.ofReal (w y/H)
  have hf:Measurable f:=(hw.div_const H).ennreal_ofReal
  let ν':Measure Y:=ν.withDensity f
  have hFint:∫⁻y,f y ∂ν=1:=by
    unfold f
    simp_rw [div_eq_mul_inv,ENNReal.ofReal_mul (le_of_lt (hwpos _)),lintegral_mul_const'' _ hw.ennreal_ofReal.aemeasurable]
    rw [hInt,←ENNReal.ofReal_mul hH.le]
    simp [mul_inv_cancel₀ hH.ne']
  haveI:IsProbabilityMeasure ν':=⟨by change ν.withDensity f Set.univ=1; rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hFint]⟩
  let b:Y×X→Time N→E:=fun z i=>(H/w z.1)•a z i
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>(measurable_const.div (hw.comp measurable_fst)).smul (ha i)
  have hscale:∀y x i,(f y).toReal•b (y,x) i=a (y,x) i:=by
    intro y x i
    change (ENNReal.ofReal (w y/H)).toReal•((H/w y)•a (y,x) i)=_
    rw [ENNReal.toReal_ofReal (div_nonneg (hwpos y).le hH.le),smul_smul]
    have he:w y/H*(H/w y)=1:=by field_simp [(hwpos y).ne',hH.ne']
    rw [he,one_smul]
  have hbi:∀x i,Integrable (fun y=>b (y,x) i) ν':=by
    intro x i
    apply (integrable_withDensity_iff_integrable_smul' hf (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).2
    simpa only [hscale] using hi x i
  have hbInt:∀x i,(∫y,b (y,x) i ∂ν')=(∫y,a (y,x) i ∂ν):=by
    intro x i
    rw [integral_withDensity_eq_integral_toReal_smul hf (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
    simp_rw [hscale]
  have hbJ:∀ᵐ y ∂ν',∀u,0<u→positiveMoment μ s (fun x=>(finiteJumpCount (b (y,x)) u:ℝ≥0∞))≤
      ENNReal.ofReal ((H/u)^(2*min 1 s)):=by
    filter_upwards [(withDensity_absolutelyContinuous ν f).ae_le hJump] with y hj
    intro u hu
    change positiveMoment μ s (fun x=>(finiteJumpCount (fun i=>(H/w y)•a (y,x) i) u:ℝ≥0∞))≤_
    simp_rw [finiteJumpCount_smul _ (div_pos hH (hwpos y))]
    have hh:=hj (u/(H/w y)) (div_pos hu (div_pos hH (hwpos y)))
    have he:w y/(u/(H/w y))=H/u:=by field_simp [(hwpos y).ne',hH.ne',hu.ne'] <;> ring
    simpa only [he] using hh
  have h:=actual_normalized_finite_jump_average μ ν' b hb hbi hr hr2 hs hrs hlam hH hbJ
  simpa only [hbInt] using h
end
end R324

end

/-! ## R324.ActualFramePath -/

@[expose] public section
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {n N:ℕ}

lemma frameKernel_joint_measurable {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω):
    Measurable (fun p:O (n+2)×Circle=>frameKernelComplex Ω p.1 p.2):=by
  unfold frameKernelComplex circleKernel
  apply (frame_angular_measurable hm).sub
  have h:Measurable (fun p:(O (n+2)×Circle)×Circle=>Ω (frameDir n p.1.1 (p.1.2*p.2⁻¹))):=
    (frame_angular_measurable hm).comp ((measurable_fst.fst).prodMk ((measurable_fst.snd).mul measurable_snd.inv))
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=angleLaw n)).measurable

lemma frameKernel_joint_integrable {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n)):
    Integrable (fun p:O (n+2)×Circle=>frameKernelComplex Ω p.1 p.2)
      ((orthoHaar (n+2)).prod circleProb):=by
  unfold frameKernelComplex circleKernel
  apply (frame_angular_integrable hΩ).sub
  let F:(O (n+2)×Circle)×Circle→ℂ:=fun p=>Ω (frameDir n p.1.1 (p.1.2*p.2⁻¹))
  have hf:Measurable F:=(frame_angular_measurable hm).comp
    ((measurable_fst.fst).prodMk ((measurable_fst.snd).mul measurable_snd.inv))
  have hMP(w:Circle):MeasurePreserving (fun p:O (n+2)×Circle=>(p.1,p.2*w⁻¹))
      ((orthoHaar (n+2)).prod circleProb) ((orthoHaar (n+2)).prod circleProb):=
    (MeasurePreserving.id _).prod (⟨measurable_id.mul_const _,map_mul_right_eq_self _ _⟩:
      MeasurePreserving (fun z:Circle=>z*w⁻¹) circleProb circleProb)
  have hI(w:Circle):Integrable (fun p:O (n+2)×Circle=>F (p,w)) ((orthoHaar (n+2)).prod circleProb):=
    ((hMP w).integrable_comp (frame_angular_integrable hΩ).aestronglyMeasurable).mpr (frame_angular_integrable hΩ)
  have hInt:Integrable F (((orthoHaar (n+2)).prod circleProb).prod (angleLaw n)):=by
    apply (integrable_prod_iff' hf.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hI,?_⟩
    have he:∀w:Circle,(∫p:O (n+2)×Circle,‖F (p,w)‖ ∂(orthoHaar (n+2)).prod circleProb)=
        ∫p:O (n+2)×Circle,‖Ω (frameDir n p.1 p.2)‖ ∂(orthoHaar (n+2)).prod circleProb:=by
      intro w
      calc
        _=∫p:O (n+2)×Circle,‖Ω (frameDir n p.1 p.2)‖ ∂Measure.map (fun p:O (n+2)×Circle=>(p.1,p.2*w⁻¹)) ((orthoHaar (n+2)).prod circleProb):=
          (integral_map (hMP w).measurable.aemeasurable (frame_angular_measurable hm).norm.aestronglyMeasurable).symm
        _=_:=by rw [(hMP w).map_eq]
    simp_rw [he]
    exact integrable_const _
  exact hInt.integral_prod_left

lemma radialResponse_joint_measurable {f:Vec (n+2)→ℂ}(hm:Measurable f)(ε R:ℝ):
    Measurable (fun p:Vec (n+2)×Vec (n+2)=>radialResponse f p.1 ε R p.2):=by
  have h:Measurable (fun p:(Vec (n+2)×Vec (n+2))×ℝ=>p.2⁻¹ • f (p.1.1-p.2 • p.1.2)):=
    measurable_snd.inv.smul (hm.comp ((measurable_fst.fst).sub (measurable_snd.smul measurable_fst.snd)))
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc ε R))).measurable

lemma planarTruncation_joint_measurable {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (ε R:ℝ):Measurable (fun p:O (n+2)×Vec (n+2)=>planarTruncation Ω f p.1 ε R p.2):=by
  have hA:Measurable (fun p:(O (n+2)×Vec (n+2))×Circle=>frameKernelComplex Ω p.1.1 p.2):=
    (frameKernel_joint_measurable hmΩ).comp ((measurable_fst.fst).prodMk measurable_snd)
  have hB:Measurable (fun p:(O (n+2)×Vec (n+2))×Circle=>radialResponse f p.1.2 ε R (frameDir n p.1.1 p.2)):=
    (radialResponse_joint_measurable hmf ε R).comp ((measurable_fst.snd).prodMk
      (frameDir_measurable.comp ((measurable_fst.fst).prodMk measurable_snd)))
  exact ((hA.mul hB).stronglyMeasurable.integral_prod_right' (ν:=circleProb)).measurable

lemma planarTruncation_integrable_frame {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤ M)(x:Vec (n+2)){ε R:ℝ}(hε:0<ε)(hR:ε<R):
    Integrable (fun Q=>planarTruncation Ω f Q ε R x) (orthoHaar (n+2)):=by
  let B:O (n+2)×Circle→ℂ:=fun p=>radialResponse f x ε R (frameDir n p.1 p.2)
  have hb:Measurable B:=(radialResponse_measurable hmf x ε R).comp frameDir_measurable
  have hI:Integrable (fun p:O (n+2)×Circle=>frameKernelComplex Ω p.1 p.2*B p)
      ((orthoHaar (n+2)).prod circleProb):=by
    simpa only [mul_comm] using (frameKernel_joint_integrable hmΩ hΩ).bdd_mul_uniform hb.aestronglyMeasurable
      ⟨ε⁻¹*M*(R-ε),fun p=>radialResponse_bound hmf x hε hR hM _⟩
  exact hI.integral_prod_left

def planeAnnulus (K:Circle→ℂ)(g:Vec 2→ℂ)(ε R:ℝ)(x:Vec 2):ℂ:=
  ∫z,K z*radialResponse g x ε R (circleVec 0 z) ∂circleProb

lemma actual_slice_planarTruncation (Ω f:Vec (n+2)→ℂ)(Q:O (n+2))(x:Vec 2)(y:Vec n)(ε R:ℝ):
    planarTruncation Ω f Q ε R (frameChart Q (x,y))=
      planeAnnulus (frameKernelComplex Ω Q) (sliceFunction Q f y) ε R x:=by
  unfold planarTruncation planeAnnulus
  simp_rw [actual_slice_radialResponse]

lemma angularTruncation_measurable {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(ε R:ℝ):
    Measurable (angularTruncation Ω f ε R):=by
  unfold angularTruncation
  exact (((hmΩ.comp measurable_snd).mul (radialResponse_joint_measurable hmf ε R)).stronglyMeasurable.integral_prod_right' (ν:=sphereLaw n)).measurable

lemma planeAnnulus_measurable {K:Circle→ℂ}{g:Vec 2→ℂ}(hmK:Measurable K)(hmg:Measurable g)(ε R:ℝ):
    Measurable (planeAnnulus K g ε R):=by
  unfold planeAnnulus
  have hb:Measurable (fun p:Vec 2×Circle=>radialResponse g p.1 ε R (circleVec 0 p.2)):=
    (radialResponse_joint_measurable hmg ε R).comp
      (measurable_fst.prodMk ((circleVec_measurable (n:=0)).comp measurable_snd))
  exact (((hmK.comp measurable_snd).mul hb).stronglyMeasurable.integral_prod_right' (ν:=circleProb)).measurable
end
end R324

end

/-! ## R324.ActualScaledRadialInterval -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators Interval
noncomputable section
set_option maxHeartbeats 1700000

/-- Real dilation of the actual signed complex radial Haar integral. -/
theorem weightedRadialIntegral_scale (a:ℝ→ℂ){R u v:ℝ}(hR:0<R)(huv:u≤ v):
    weightedRadialIntegral (fun t=>a (R*t)) u v=weightedRadialIntegral a (R*u) (R*v):=by
  let b:ℝ→ℂ:=fun r=>(r:ℂ)⁻¹*a r
  have hB:=intervalIntegral.smul_integral_comp_mul_left b R (a:=u) (b:=v)
  rw [intervalIntegral.integral_of_le huv,intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left huv hR.le)] at hB
  unfold weightedRadialIntegral
  change (∫t in Ioc u v,(t:ℂ)⁻¹*a (R*t))=∫r in Ioc (R*u) (R*v),b r
  rw [←hB,←integral_smul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro t
  unfold b
  rw [Complex.real_smul,Complex.ofReal_mul,mul_inv_rev]
  have hr:(R:ℂ)≠0:=by exact_mod_cast hR.ne'
  symm
  calc
    _=((R:ℂ)*(R:ℂ)⁻¹)*((t:ℂ)⁻¹*a (R*t)):=by ring
    _=_:=by rw [mul_inv_cancel₀ hr,one_mul]

lemma euclideanCircle_to_pi (z:Circle):(WithLp.equiv 2 (Fin 2→ℝ)) (euclideanCircle z)=circleVec 0 z:=by
  unfold euclideanCircle circleVec e0 e1
  ext i
  fin_cases i <;> simp [Pi.single_apply]

def euclideanPlaneAnnulus (K:Circle→ℂ)(f:Plane→ℂ)(u v:ℝ)(x:Plane):ℂ:=
  weightedRadialIntegral (fun r=>circularConvolution K r f x) u v

/-- Exact source planar annulus, with raw-coordinate versus Euclidean
WithLp representation identified. The radial order of integration is
proved by genuine Bochner Fubini. -/
theorem actual_euclideanPlaneAnnulus_eq {K:Circle→ℂ}{f:Plane→ℂ}
    (hmK:Measurable K)(hK:Integrable K circleProb)(hmf:Measurable f)
    {M:ℝ}(hM:∀x,‖f x‖≤ M){u v:ℝ}(hu:0<u)(huv:u≤ v)(x:Plane):
    euclideanPlaneAnnulus K f u v x=planeAnnulus K (fun y=>f ((WithLp.equiv 2 (Fin 2→ℝ)).symm y))
      u v ((WithLp.equiv 2 (Fin 2→ℝ)) x):=by
  let η:Measure ℝ:=volume.restrict (Ioc u v)
  let F:Circle×ℝ→ℂ:=fun p=>K p.1*((p.2:ℂ)⁻¹*f (x-circularShift p.2 p.1))
  have hmF:Measurable F:=(hmK.comp measurable_fst).mul
    ((Complex.continuous_ofReal.measurable.comp measurable_snd).inv.mul
      (hmf.comp (measurable_const.sub (circularShift_joint_measurable.comp (measurable_snd.prodMk measurable_fst)))))
  have hInv:Integrable (fun r:ℝ=>(r:ℂ)⁻¹) η:=by
    apply (integrable_const u⁻¹).mono' Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    change ‖(r:ℂ)⁻¹‖ ≤ u⁻¹
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hu.trans hr.1)]
    exact inv_anti₀ hu hr.1.le
  have hI:Integrable F (circleProb.prod η):=by
    have hP:Integrable (fun p:Circle×ℝ=>K p.1*(p.2:ℂ)⁻¹) (circleProb.prod η):=hK.mul_prod hInv
    have hB:Measurable (fun p:Circle×ℝ=>f (x-circularShift p.2 p.1)):=
      hmf.comp (measurable_const.sub (circularShift_joint_measurable.comp (measurable_snd.prodMk measurable_fst)))
    exact (hP.bdd_mul_uniform hB.aestronglyMeasurable ⟨M,fun p=>hM _⟩).congr (Eventually.of_forall fun p=>by simp [F,mul_assoc,mul_comm,mul_left_comm])
  unfold euclideanPlaneAnnulus weightedRadialIntegral circularConvolution shiftConvolution planeAnnulus radialResponse
  have hL:(∫r in Ioc u v,(r:ℂ)⁻¹*(∫z,K z*f (x-circularShift r z) ∂circleProb))=∫p,F p ∂circleProb.prod η:=by
    rw [integral_prod_symm _ hI]
    apply integral_congr_ae (Eventually.of_forall _)
    intro r
    rw [←integral_const_mul]
    apply integral_congr_ae (Eventually.of_forall _)
    intro z
    unfold F
    ring
  rw [hL,integral_prod _ hI]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  rw [←integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro r
  have hE:((WithLp.equiv 2 (Fin 2→ℝ)).symm
       ((WithLp.equiv 2 (Fin 2→ℝ)) x-r•circleVec 0 z))=x-circularShift r z:=by
    apply (WithLp.equiv 2 (Fin 2→ℝ)).injective
    change (WithLp.equiv 2 (Fin 2→ℝ)) ((WithLp.equiv 2 (Fin 2→ℝ)).symm
       ((WithLp.equiv 2 (Fin 2→ℝ)) x-r•circleVec 0 z))=
      (WithLp.equiv 2 (Fin 2→ℝ)) (x-r•euclideanCircle z)
    rw [Equiv.apply_symm_apply]
    change (WithLp.equiv 2 (Fin 2→ℝ)) x-r•circleVec 0 z=
      (WithLp.equiv 2 (Fin 2→ℝ)) x-r•(WithLp.equiv 2 (Fin 2→ℝ)) (euclideanCircle z)
    rw [euclideanCircle_to_pi]
  change F (z,r)=K z*(r⁻¹•f ((WithLp.equiv 2 (Fin 2→ℝ)).symm ((WithLp.equiv 2 (Fin 2→ℝ)) x-r•circleVec 0 z)))
  rw [hE]
  unfold F
  rw [Complex.real_smul,Complex.ofReal_inv]
end
end R324

end

/-! ## R324.ActualLlogLShortVariation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 1800000

/-- Arbitrary pointwise finite disjoint real intervals within a true
dyadic shell. The kernel and shift are exactly the source planar
annular operator in Euclidean coordinates. -/
theorem actual_short_euclidean_shell_bound {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)
    (j:ℤ)(x:Plane){I:Type*}(S:Finset I)(u v:I→ℝ)
    (hU:∀i∈S,1≤ u i)(hV:∀i∈S,v i≤2)(hUV:∀i∈S,u i≤ v i)
    (hDis:Set.PairwiseDisjoint (↑S:Set I) (fun i=>Ioc (u i) (v i))):
    ∑i∈S,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (((2:ℝ)^j)*u i) (((2:ℝ)^j)*v i) x‖^2)≤
      spatialCircularEnergy K ((2:ℝ)^j) f x:=by
  let R:ℝ:=(2:ℝ)^j
  let a:ℝ→ℂ:=fun t=>circularConvolution K (R*t) f x
  have hP:Measurable (fun t:ℝ=>(R*t,x)):=(measurable_const.mul measurable_id).prodMk measurable_const
  have ha:Measurable a:=(circularConvolution_joint_measurable hmK hmf).comp hP
  have h:=actual_short_radial_disjoint_sum ha S u v hU hV hUV hDis
  have he:∀i∈S,weightedRadialIntegral a (u i) (v i)=euclideanPlaneAnnulus K f (R*u i) (R*v i) x:=fun i hi=>
    weightedRadialIntegral_scale (fun r=>circularConvolution K r f x) (by unfold R;positivity) (hUV i hi)
  have hE:∑i∈S,ENNReal.ofReal (‖weightedRadialIntegral a (u i) (v i)‖^2)=
      ∑i∈S,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (R*u i) (R*v i) x‖^2):=
    Finset.sum_congr rfl (fun i hi=>by rw [he i hi])
  rw [hE] at h
  exact h

/-- All pointwise choices of finite short intervals can be arbitrary
functions of space. No data-dependent interval selection is frozen
before integration; nonnegative extended integrals preserve the bound. -/
theorem actual_LlogL_unit_short_disjoint_variation {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    (S:Finset ℤ)(f:SchwartzMap Plane ℂ){I:Type*}(T:Plane→ℤ→Finset I)(u v:Plane→ℤ→I→ℝ)
    (hU:∀x j i,i∈T x j→1≤ u x j i)(hV:∀x j i,i∈T x j→v x j i≤2)
    (hUV:∀x j i,i∈T x j→u x j i≤ v x j i)
    (hDis:∀x j,Set.PairwiseDisjoint (↑(T x j):Set I) (fun i=>Ioc (u x j i) (v x j i))):
    (∫⁻x,∑j∈S,∑i∈T x j,ENNReal.ofReal (‖euclideanPlaneAnnulus K f (((2:ℝ)^j)*u x j i) (((2:ℝ)^j)*v x j i) x‖^2))≤
      shortUnitBudget^2*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  refine (lintegral_mono fun x=>Finset.sum_le_sum (fun j _=>actual_short_euclidean_shell_bound hmK
    f.continuous.measurable j x (T x j) (u x j) (v x j) (hU x j) (hV x j) (hUV x j) (hDis x j))).trans ?_
  exact actual_LlogL_unit_short_energy hmK hZero hMod S f
end
end R324

end

/-! ## R324.ActualFourierFunctionClass -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2000000

/-- A genuine Fourier-integrable test-function class. Every field is
checked by actual integrability/continuity, not a theorem premise. -/
structure FourierFunctionClass (f:Plane→ℂ):Prop where
  integrable:Integrable f
  continuous:Continuous f
  bounded:∃M:ℝ,∀x,‖f x‖≤ M
  fourier:Integrable (𝓕 f)

lemma fourierFunction_schwartz (f:SchwartzMap Plane ℂ):FourierFunctionClass f:=by
  obtain ⟨M,hM⟩:=f.decay' 0 0
  have hcoe : f.toFun = (f : Plane → ℂ) := rfl
  rw [hcoe] at hM
  exact ⟨f.integrable,f.continuous,⟨M,fun x=>by simpa using hM x⟩,schwartz_fourier_integrable f⟩

lemma actual_fourier_add {f g:Plane→ℂ}(hf:Integrable f)(hg:Integrable g)(ξ:Plane):
    𝓕 (fun x=>f x+g x) ξ=𝓕 f ξ+𝓕 g ξ:=by
  simp only [Real.fourier_eq,smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hf) ((Real.fourierIntegral_convergent_iff ξ).2 hg)
lemma actual_fourier_sub {f g:Plane→ℂ}(hf:Integrable f)(hg:Integrable g)(ξ:Plane):
    𝓕 (fun x=>f x-g x) ξ=𝓕 f ξ-𝓕 g ξ:=by
  simp only [Real.fourier_eq,smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf) ((Real.fourierIntegral_convergent_iff ξ).2 hg)
lemma actual_fourier_sum {I:Type*}(S:Finset I)(f:I→Plane→ℂ)(hf:∀i∈S,Integrable (f i))(ξ:Plane):
    𝓕 (fun x=>∑i∈S,f i x) ξ=∑i∈S,𝓕 (f i) ξ:=by
  simp only [Real.fourier_eq,smul_sum]
  exact integral_finsetSum S (fun i hi=>(Real.fourierIntegral_convergent_iff ξ).2 (hf i hi))

lemma FourierFunctionClass.sub {f g:Plane→ℂ}(hf:FourierFunctionClass f)(hg:FourierFunctionClass g):
    FourierFunctionClass (fun x=>f x-g x):=by
  obtain ⟨M,hM⟩:=hf.bounded
  obtain ⟨L,hL⟩:=hg.bounded
  refine ⟨hf.integrable.sub hg.integrable,hf.continuous.sub hg.continuous,
    ⟨M+L,fun x=>(norm_sub_le _ _).trans (add_le_add (hM x) (hL x))⟩,?_⟩
  change Integrable (fun ξ=>𝓕 (fun x=>f x-g x) ξ)
  simp_rw [actual_fourier_sub hf.integrable hg.integrable]
  exact hf.fourier.sub hg.fourier

lemma FourierFunctionClass.sum {I:Type*}(S:Finset I)(f:I→Plane→ℂ)(h:∀i∈S,FourierFunctionClass (f i)):
    FourierFunctionClass (fun x=>∑i∈S,f i x):=by
  let b:I→ℝ:=fun i=>if hi:i∈S then Classical.choose (h i hi).bounded else 0
  have hB:∀i∈S,∀x,‖f i x‖≤ b i:=by intro i hi x;simpa [b,hi] using (Classical.choose_spec (h i hi).bounded x)
  refine ⟨integrable_finsetSum S (fun i hi=>(h i hi).integrable),
    continuous_finsetSum S (fun i hi=>(h i hi).continuous),⟨∑i∈S,b i,fun x=>?_⟩,?_⟩
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i hi=>hB i hi x))
  · change Integrable (fun ξ=>𝓕 (fun x=>∑i∈S,f i x) ξ)
    simp_rw [actual_fourier_sum S f (fun i hi=>(h i hi).integrable)]
    exact integrable_finsetSum S (fun i hi=>(h i hi).fourier)

lemma FourierFunctionClass.shift {P:Type*}[MeasurableSpace P](ν:Measure P)[SigmaFinite ν]
    {w:P→ℂ}{z:P→Plane}(hmw:Measurable w)(hw:Integrable w ν)(hmz:Measurable z)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (shiftConvolution ν w z f):=by
  obtain ⟨M,hM⟩:=hf.bounded
  refine ⟨shiftConvolution_integrable ν hmw hw hmz hf.continuous.measurable hf.integrable,
    shiftConvolution_continuous ν hw hmz hf.continuous hM,
    ⟨_,shiftConvolution_bound ν w z f hw hmz hf.continuous.measurable hM⟩,?_⟩
  change Integrable (fun ξ=>𝓕 (shiftConvolution ν w z f) ξ)
  simp_rw [actual_shiftConvolution_fourier ν hmw hw hmz hf.continuous.measurable hf.integrable]
  exact hf.fourier.bdd_mul_uniform (shiftMultiplier_measurable ν hmw hmz).aestronglyMeasurable ⟨_,shiftMultiplier_bound ν⟩
lemma FourierFunctionClass.heat (v:ℝ≥0){f:Plane→ℂ}(hf:FourierFunctionClass f):
    FourierFunctionClass (heatConvolution v f):=by
  rw [heatConvolution_eq_shift]
  exact hf.shift (planeGaussian v) measurable_const (integrable_const _) measurable_id

local instance : SigmaFinite annulusParamMeasure:=by unfold annulusParamMeasure;infer_instance
lemma FourierFunctionClass.annulus {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)(j:ℤ)
    {f:Plane→ℂ}(hf:FourierFunctionClass f):FourierFunctionClass (dyadicAnnulusOperator K j f):=
  hf.shift annulusParamMeasure (annulusWeight_measurable hmK) (annulusWeight_integrable hmK hK) (annulusShift_measurable _)

lemma fourierFunction_square_integrable {f:Plane→ℂ}(hf:FourierFunctionClass f):
    Integrable (fun x=>‖f x‖^2):=by
  obtain ⟨M,hM⟩:=hf.bounded
  simpa only [pow_two] using hf.integrable.norm.bdd_mul_uniform hf.integrable.norm.aestronglyMeasurable
    ⟨M,fun x=>by simpa only [Real.norm_of_nonneg (norm_nonneg _)] using hM x⟩
lemma fourierFunction_fourier_square_integrable {f:Plane→ℂ}(hf:FourierFunctionClass f):
    Integrable (fun x=>‖𝓕 f x‖^2):=by
  simpa only [pow_two] using hf.fourier.norm.bdd_mul_uniform hf.fourier.norm.aestronglyMeasurable
    ⟨∫x,‖f x‖,fun x=>by rw [Real.norm_of_nonneg (norm_nonneg _)];exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _⟩
lemma fourierFunction_parseval {f:Plane→ℂ}(hf:FourierFunctionClass f):
    (∫⁻x,ENNReal.ofReal (‖f x‖^2))=∫⁻ξ,ENNReal.ofReal (‖𝓕 f ξ‖^2):=by
  rw [←ofReal_integral_eq_lintegral_ofReal (fourierFunction_square_integrable hf) (Eventually.of_forall fun _=>sq_nonneg _),
    ←ofReal_integral_eq_lintegral_ofReal (fourierFunction_fourier_square_integrable hf) (Eventually.of_forall fun _=>sq_nonneg _)]
  exact congrArg ENNReal.ofReal (actual_fourier_parseval_L2 hf.integrable hf.fourier hf.continuous hf.bounded).symm

end
end R324

end

/-! ## R324.ActualGaussianDyadicSymbol -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def heatScale (j:ℤ):ℝ≥0:=((2:ℝ≥0)^j)^2
lemma heatScale_pos (j:ℤ):0<heatScale j:=by unfold heatScale;positivity
lemma heatScale_mono:Monotone heatScale:=by
  intro i j hij
  unfold heatScale
  exact pow_le_pow_left' (zpow_le_zpow_right₀ (by norm_num) hij) 2

def frequencySize (j:ℤ)(ξ:Plane):ℝ:=(2:ℝ)^j*(2*π*‖ξ‖)
def heatPhi (j:ℤ)(ξ:Plane):ℝ:=Real.exp (-(frequencySize j ξ)^2/2)
def heatPhiDiff (j:ℤ)(ξ:Plane):ℝ:=heatPhi j ξ-heatPhi (j+1) ξ

lemma heatPhi_eq_multiplier (j:ℤ)(ξ:Plane):gaussianMultiplier (heatScale j) ξ=(heatPhi j ξ:ℂ):=by
  rw [actual_gaussianMultiplier]
  unfold heatPhi frequencySize heatScale
  apply congrArg Complex.ofReal
  apply congrArg Real.exp
  push_cast
  ring
lemma frequencySize_succ (j:ℤ)(ξ:Plane):frequencySize (j+1) ξ=2*frequencySize j ξ:=by
  unfold frequencySize
  rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one]
  ring
lemma frequencySize_nonneg (j:ℤ)(ξ:Plane):0≤ frequencySize j ξ:=by unfold frequencySize;positivity
lemma heatPhi_pos (j:ℤ)(ξ:Plane):0<heatPhi j ξ:=Real.exp_pos _
lemma heatPhi_le_one (j:ℤ)(ξ:Plane):heatPhi j ξ≤1:=Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
lemma heatPhiDiff_nonneg (j:ℤ)(ξ:Plane):0≤ heatPhiDiff j ξ:=by
  unfold heatPhiDiff heatPhi
  rw [frequencySize_succ,sub_nonneg]
  apply Real.exp_le_exp.mpr
  nlinarith [sq_nonneg (frequencySize j ξ)]
lemma heatPhiDiff_le_left (j:ℤ)(ξ:Plane):heatPhiDiff j ξ≤ heatPhi j ξ:=sub_le_self _ (heatPhi_pos _ _).le

lemma one_sub_heatPhi_low (j:ℤ)(ξ:Plane):1-heatPhi j ξ≤(frequencySize j ξ)^2/2:=by
  unfold heatPhi
  have h:=Real.add_one_le_exp (-(frequencySize j ξ)^2/2)
  linarith
lemma heatPhi_high (j:ℤ){ξ:Plane}(hξ:0 < ‖ξ‖):heatPhi j ξ≤2/(frequencySize j ξ)^2:=by
  let t:=frequencySize j ξ
  have ht:0<t:=by unfold t frequencySize;positivity
  have hE:t^2/2≤ Real.exp (t^2/2):=by linarith [Real.add_one_le_exp (t^2/2)]
  unfold heatPhi
  change Real.exp (-(t^2)/2)≤2/t^2
  rw [show -(t^2)/2=-(t^2/2) by ring,Real.exp_neg]
  exact (inv_anti₀ (by positivity:0<t^2/2) hE).trans_eq (by field_simp <;> ring)
lemma heatPhiDiff_low (j:ℤ)(ξ:Plane):heatPhiDiff j ξ≤2*(frequencySize j ξ)^2:=by
  unfold heatPhiDiff
  refine (sub_le_sub_right (heatPhi_le_one _ _) _).trans ?_
  have h:=one_sub_heatPhi_low (j+1) ξ
  rw [frequencySize_succ] at h
  exact h.trans_eq (by ring)
lemma heatPhiDiff_high (j:ℤ){ξ:Plane}(hξ:0 < ‖ξ‖):heatPhiDiff j ξ≤2/(frequencySize j ξ)^2:=
  (heatPhiDiff_le_left j ξ).trans (heatPhi_high j hξ)

def dyadicDistance (j c:ℤ):ℕ:=(j-c).natAbs
lemma frequencySize_from_center (j c:ℤ)(ξ:Plane):
    frequencySize j ξ=(2:ℝ)^(j-c)*frequencySize c ξ:=by
  unfold frequencySize
  rw [zpow_sub₀ (by norm_num:(2:ℝ)≠0)]
  field_simp
  <;> ring
lemma distance_low {j c:ℤ}(h:j ≤ c):dyadicDistance j c=(c-j).toNat:=by unfold dyadicDistance;omega
lemma distance_high {j c:ℤ}(h:c ≤ j):dyadicDistance j c=(j-c).toNat:=by unfold dyadicDistance;omega

/-- Localized Gaussian frequency difference, with an exact dyadic
two-sided geometric majorant about the frequency center. -/
theorem heatPhiDiff_geometric {c:ℤ}{ξ:Plane}(hξ:0 < ‖ξ‖)
    (hC:1≤ frequencySize c ξ∧frequencySize c ξ<2)(j:ℤ):
    heatPhiDiff j ξ≤8*((2:ℝ)⁻¹)^(2*dyadicDistance j c):=by
  by_cases hj:j ≤ c
  · let l:=dyadicDistance j c
    have hL:(l:ℤ)=c-j:=by rw [show l=(c-j).toNat from distance_low hj,Int.toNat_of_nonneg (by omega)]
    have hE:frequencySize j ξ=(2:ℝ)⁻¹^l*frequencySize c ξ:=by
      rw [frequencySize_from_center j c ξ,show j-c=-(l:ℤ) by omega,zpow_neg,zpow_natCast,inv_pow]
    have hU:frequencySize j ξ≤2*((2:ℝ)⁻¹)^l:=by
      rw [hE]
      exact (mul_le_mul_of_nonneg_left hC.2.le (by positivity)).trans_eq (mul_comm _ _)
    refine (heatPhiDiff_low j ξ).trans ?_
    have hh:=pow_le_pow_left₀ (frequencySize_nonneg _ _) hU 2
    calc
      _≤2*(2*((2:ℝ)⁻¹)^l)^2:=mul_le_mul_of_nonneg_left hh (by norm_num)
      _=_:=by rw [mul_pow,←pow_mul,mul_comm l 2];ring
  · have hj':c ≤ j:=le_of_lt (lt_of_not_ge hj)
    let l:=dyadicDistance j c
    have hL:(l:ℤ)=j-c:=by rw [show l=(j-c).toNat from distance_high hj',Int.toNat_of_nonneg (by omega)]
    have hE:frequencySize j ξ=(2:ℝ)^l*frequencySize c ξ:=by
      rw [frequencySize_from_center j c ξ,←hL,zpow_natCast]
    have hLo:(2:ℝ)^l≤ frequencySize j ξ:=by
      rw [hE]
      exact le_mul_of_one_le_right (by positivity) hC.1
    refine (heatPhiDiff_high j hξ).trans ?_
    calc
      _≤2/((2:ℝ)^l)^2:=div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) hLo 2)
      _=2*((2:ℝ)⁻¹)^(2*l):=by rw [←pow_mul,div_eq_mul_inv,←inv_pow,mul_comm l 2]
      _≤_:=mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
end
end R324

end

/-! ## R324.ActualOffsetGeometry -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1700000

lemma dyadicDistance_signed_bounds (j c:ℤ):
    -(dyadicDistance j c:ℤ)≤ j-c ∧ j-c≤(dyadicDistance j c:ℤ):=by unfold dyadicDistance;omega
lemma dyadic_signed_le_distance (j c:ℤ):(2:ℝ)^(j-c)≤(2:ℝ)^dyadicDistance j c:=by
  rw [←zpow_natCast]
  exact zpow_le_zpow_right₀ (by norm_num) (dyadicDistance_signed_bounds j c).2
lemma dyadic_signed_ge_distance (j c:ℤ):((2:ℝ)^dyadicDistance j c)⁻¹≤(2:ℝ)^(j-c):=by
  rw [←zpow_natCast,←zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (dyadicDistance_signed_bounds j c).1

def qReal:ℝ:=(2:ℝ)^(-1/3:ℝ)
lemma qReal_pos:0<qReal:=by unfold qReal;positivity
lemma qReal_le_one:qReal≤1:=by
  unfold qReal
  exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
lemma qReal_ge_half:(1/2:ℝ)≤ qReal:=by
  unfold qReal
  have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) (by norm_num:-1≤(-1/3:ℝ))
  simpa [Real.rpow_neg_one] using h

lemma qReal_signed_le_distance (j c:ℤ):qReal^(j-c)≤(2:ℝ)^dyadicDistance j c:=by
  have hh:=zpow_le_zpow_right_of_le_one₀ qReal_pos qReal_le_one (dyadicDistance_signed_bounds j c).1
  rw [zpow_neg,zpow_natCast,←inv_pow] at hh
  have hq:qReal⁻¹≤2:=by
    have h:=inv_anti₀ (by norm_num:0<(1/2:ℝ)) qReal_ge_half
    norm_num at h
    exact h
  exact hh.trans (pow_le_pow_left₀ (inv_nonneg.mpr qReal_pos.le) hq _)

def offsetFactor (m:ℕ)(h:ℤ):ℝ≥0∞:=
  if h < 0 then ENNReal.ofReal ((2:ℝ)^h) else
    if h < ((3*m:ℕ):ℤ) then 1 else (2:ℝ≥0∞)^m*ENNReal.ofReal (qReal^h)

lemma offsetFactor_nonneg (m:ℕ)(h:ℤ):0≤ offsetFactor m h:=bot_le

theorem offsetFactor_sum (m:ℕ)(S:Finset ℤ):
    ∑h∈S,offsetFactor m h≤2+((3*m:ℕ):ℝ≥0∞)+(1-annularHighRatio)⁻¹:=by
  have h:=dyadic_middle_budget (offsetFactor m) S 0 (3*m) 1 annularHighRatio
  simp only [mul_one,one_mul] at h
  apply h
  · intro j hj
    unfold offsetFactor
    rw [if_pos hj]
    have hN:((0-j-1).toNat:ℤ)= -j-1:=by
      have hh:=Int.toNat_of_nonneg (show 0 ≤ 0-j-1 by omega)
      omega
    have hh:(2:ℝ)^j≤((2:ℝ)⁻¹)^((0-j-1).toNat):=by
      rw [inv_pow,←zpow_natCast,←zpow_neg,hN]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hE:=ENNReal.ofReal_le_ofReal hh
    rwa [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hE
  · intro j hj hj'
    have hh:j < ((3*m:ℕ):ℤ):=by omega
    rw [offsetFactor,if_neg (not_lt_of_ge hj),if_pos hh]
  · intro j hj
    have h0:0 ≤ j:=by omega
    have hj':((3*m:ℕ):ℤ) ≤ j:=by omega
    unfold offsetFactor
    rw [if_neg (not_lt_of_ge h0),if_neg (not_lt_of_ge hj')]
    let l:ℕ:=(j-0-((3*m:ℕ):ℤ)).toNat
    have hl:(l:ℤ)=j-(3*m:ℕ):=by
      unfold l
      have hh:=Int.toNat_of_nonneg (show 0 ≤ j-0-((3*m:ℕ):ℤ) by omega)
      omega
    have he:j=(3*m:ℕ)+(l:ℤ):=by omega
    rw [he,zpow_add₀ qReal_pos.ne',zpow_natCast,zpow_natCast,ENNReal.ofReal_mul (pow_nonneg qReal_pos.le _),
      ENNReal.ofReal_pow qReal_pos.le,ENNReal.ofReal_pow qReal_pos.le,←mul_assoc]
    rw [show (((3*m:ℕ):ℤ)+(l:ℤ)-0-((3*m:ℕ):ℤ)).toNat=l by omega]
    change (2:ℝ≥0∞)^m*annularHighRatio^(3*m)*annularHighRatio^l≤ annularHighRatio^l
    rw [annular_ratio_cancel,one_mul]
end
end R324

end

