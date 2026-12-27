module

public import R466.ActualCDPolydiscSynthesis
public import R466.ActualCDCrossScale
public import R466.ActualCDInfiniteSynthesis
public import R466.ActualClassicalBridge
public import R466Transfer

@[expose] public section

/-! Actual unconditioned Banach-space interpolation receiver from the
literal finite Gram and off-diagonal kernel estimates; not a declaration
assuming interpolation, Carleson embedding, or the CD witness. -/
namespace R466.CD
noncomputable section
open Classical MeasureTheory Complex Set
open scoped BigOperators ENNReal NNReal ComplexConjugate
local instance : IsProbabilityMeasure cdHaar := by unfold cdHaar; infer_instance

lemma cdHaar_eq : cdHaar=R466.torusMeasure 2 := by
  unfold cdHaar R466.torusMeasure
  congr 1
  funext i
  have h : (volume:Measure CAngle)=cHaar := by
    simpa using (AddCircle.volume_eq_smul_haarAddCircle (T:=1))
  exact h.symm

lemma circPhase_eq (x:CAngle) : circPhase x=R466.circlePoint x := rfl

lemma cdWeight_eq (z:CDPoint) : cdWeight z=R466.hardyWeight z := by
  unfold cdWeight R466.hardyWeight
  rfl

lemma cdRadial_eq (r:ℝ) (ξ:CDTorus) : radCDPoint r ξ=R466.radialPoint r ξ := rfl

lemma cdDisk_eq (z:CDPoint) : cdDisk z ↔ z∈R466.polydisc 2 1 := Iff.rfl

lemma rawCDAtom_analytic (k:ℕ) {z:CDPoint} (hz:cdDisk z) :
    R466.PolydiscAnalytic (rawCDAtom k z) := by
  apply R466.classical_holomorphic_is_polydiscAnalytic
  unfold rawCDAtom
  apply DifferentiableOn.const_mul
  simp_rw [Fin.prod_univ_two]
  have hF (j:Fin 2) : DifferentiableOn ℂ (fun w:CDPoint=>(1-conj (z j)*w j)⁻¹^(k+1)) (R466.polydisc 2 1) := by
    apply DifferentiableOn.pow
    apply DifferentiableOn.inv
    · exact ((differentiable_const (1:ℂ)).sub ((differentiable_const (conj (z j))).mul (differentiable_apply (𝕜:=ℂ) j))).differentiableOn
    · intro w hw h
      have he : conj (z j)*w j=1 := by linear_combination -h
      have hn:=congrArg norm he
      rw [norm_mul,norm_conj,norm_one] at hn
      have hzj:=hz j
      have hwj:‖w j‖<1:=hw j
      nlinarith [norm_nonneg (z j),norm_nonneg (w j)]
  exact (hF 0).mul (hF 1)

def cdMomentConstant (k:ℕ) (Δ p:ℝ) : ℝ :=
  if p=1 then 2^(2*(k-1)) else if p=2 then radialPairConstant k*Δ
  else 2^p*p*(2^(2*(k-1))/(p-1)+(radialPairConstant k*Δ)/(2-p))

lemma cdMomentConstant_pos (k:ℕ) {Δ p:ℝ} (hΔ:0<Δ) (hp:1≤p) (hp2:p≤2) :
    0<cdMomentConstant k Δ p := by
  unfold cdMomentConstant
  split
  · positivity
  · rename_i h1
    split
    · unfold radialPairConstant
      positivity [squareCoeffConstant_pos k]
    · rename_i h2
      have h1' : 1<p := lt_of_le_of_ne hp (Ne.symm h1)
      have h2' : p<2 := lt_of_le_of_ne hp2 h2
      unfold radialPairConstant
      positivity [squareCoeffConstant_pos k]

lemma radialSynth_moment {I:Type} [Fintype I] (k:ℕ) (hk:1≤k) {z:I→CDPoint}
    (hz:∀ i,cdDisk (z i)) {Δ p r:ℝ} (hΔ:0<Δ)
    (hRow:∀i,∑j,cdGramSq (z i) (z j)≤Δ) (hp:1≤p) (hp2:p≤2) (hr:0≤r) (hr1:r≤1) (c:I→ℂ) :
    (∫⁻ξ,ENNReal.ofReal (‖radialSynth k r z c ξ‖^p) ∂cdHaar) ≤
      ENNReal.ofReal (cdMomentConstant k Δ p*∑i,cdWeight (z i)*‖c i‖^p) := by
  by_cases h1:p=1
  · subst p
    simp only [Real.rpow_one,cdMomentConstant,if_true]
    rw [←ofReal_integral_eq_lintegral_ofReal
      ((radialSynth_cont k hr hr1 hz c).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (ae_of_all _ fun ξ=>norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (radialSynth_L1 k hk hr hr1 hz c)
  by_cases h2:p=2
  · subst p
    simp only [Real.rpow_two,cdMomentConstant,show (2:ℝ)≠1 by norm_num,if_false,if_true]
    have hI : Integrable (fun ξ:CDTorus=>‖radialSynth k r z c ξ‖^2) cdHaar :=
      ((radialSynth_cont k hr hr1 hz c).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun ξ=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (radialSynth_L2 k hk hr hr1 hz c Δ hRow)
  simp only [cdMomentConstant,h1,h2,if_false]
  exact actual_radialSynth_intermediate k hk hr hr1 hz Δ hΔ.le hRow (lt_of_le_of_ne hp (Ne.symm h1))
    (lt_of_le_of_ne hp2 h2) c

def normalizedRawAtom (k:ℕ) (p:ℝ) (z:CDPoint) (w:CDPoint) : ℂ :=
  ((cdWeight z^(-(1/p)):ℝ):ℂ)*rawCDAtom k z w

lemma normalizedRawAtom_analytic (k:ℕ) (p:ℝ) {z:CDPoint} (hz:cdDisk z) :
    R466.PolydiscAnalytic (normalizedRawAtom k p z) := (rawCDAtom_analytic k hz).smul _

lemma normalizedRawAtom_trace_norm (k:ℕ) {p:ℝ} (hp:0<p) {z w:CDPoint} (hz:cdDisk z)
    (hw:cdDisk w) :
    ‖((cdWeight w^(1/p):ℝ):ℂ)*normalizedRawAtom k p z w‖=evalAbs (k+1) p w z := by
  unfold normalizedRawAtom rawCDAtom evalAbs
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (cdWeight_pos hz).le _),
    abs_of_nonneg (Real.rpow_nonneg (cdWeight_pos hw).le _),norm_pow,norm_prod,norm_inv,
    abs_of_pos (cdWeight_pos hz)]
  have hProd : (∏j:Fin 2,‖1-conj (z j)*w j‖⁻¹^(k+1))=(cdDenom z w)⁻¹^(k+1) := by
    unfold cdDenom
    simp only [Fin.prod_univ_two,mul_inv_rev,mul_pow]
    ring
  rw [hProd,cdDenom_symm z w,inv_pow,←Real.rpow_natCast (cdWeight z) (k+1)]
  rw [show ((k+1:ℕ):ℝ)-1/p=-(1/p)+((k+1:ℕ):ℝ) by ring,Real.rpow_add (cdWeight_pos hz)]
  simp only [div_eq_mul_inv]
  ring

lemma normalizedRawAtom_trace_diag (k:ℕ) {p:ℝ} (hp:0<p) {z:CDPoint} (hz:cdDisk z) :
    ((cdWeight z^(1/p):ℝ):ℂ)*normalizedRawAtom k p z z=1 := by
  unfold normalizedRawAtom rawCDAtom
  rw [←mul_assoc,←mul_assoc]
  have hNorm : ((cdWeight z^(1/p):ℝ):ℂ)*((cdWeight z^(-(1/p)):ℝ):ℂ)=1 := by
    rw [←Complex.ofReal_mul,←Real.rpow_add (cdWeight_pos hz),add_neg_cancel,Real.rpow_zero,Complex.ofReal_one]
  rw [hNorm,one_mul]
  -- conj (z)*z equals the squared Euclidean norm as a real scalar.
  have he : ∀j:Fin 2,conj (z j)*z j=((‖z j‖^2:ℝ):ℂ) := by
    intro j
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [he,←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_inv,←Complex.ofReal_pow]
  rw [←Complex.ofReal_prod,←Complex.ofReal_mul]
  congr 1
  have hProd : (∏j:Fin 2,(1-‖z j‖^2)⁻¹^(k+1))=(cdWeight z)⁻¹^(k+1) := by
    unfold cdWeight
    simp only [Fin.prod_univ_two,mul_inv_rev,mul_pow]
    ring
  rw [hProd,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ (cdWeight_pos hz).ne')]

lemma singleton_atom_class (k:ℕ) (hk:1≤k) {p:ℝ} (hp:1≤p) (hp2:p≤2) {z:CDPoint} (hz:cdDisk z) :
    R466.HardyClass p (normalizedRawAtom k p z) := by
  refine ⟨normalizedRawAtom_analytic k p hz,?_⟩
  unfold R466.hardyPowerIntegral
  have hP:0<p:=by linarith
  have hb : (⨆ R:R466.HardyRadius,∫⁻ξ,ENNReal.ofReal (‖normalizedRawAtom k p z (R466.radialPoint R.val ξ)‖^p)
      ∂R466.torusMeasure 2) ≤ ENNReal.ofReal (cdMomentConstant k 1 p) := by
    apply iSup_le
    intro R
    let c : Unit→ℂ := fun _=>((cdWeight z^(-(1/p)):ℝ):ℂ)
    let Z : Unit→CDPoint := fun _=>z
    have hRow : ∀i,∑j,cdGramSq (Z i) (Z j)≤(1:ℝ) := by intro i; simpa [Z] using cdGramSq_le_one hz hz
    have h:=radialSynth_moment k hk (z:=Z) (fun _=>hz) zero_lt_one hRow hp hp2 R.2.1.le R.2.2.le c
    have he : (∑i:Unit,cdWeight (Z i)*‖c i‖^p)=1 := by
      simp only [Fintype.sum_unique,Z,c,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (cdWeight_pos hz).le _)]
      rw [←Real.rpow_mul (cdWeight_pos hz).le,show -(1/p)*p=(-1:ℝ) by field_simp,
        Real.rpow_neg_one,mul_inv_cancel₀ (cdWeight_pos hz).ne']
    rw [he,mul_one,cdHaar_eq] at h
    simpa [radialSynth,radialCDAtom,normalizedRawAtom,c,Z,cdRadial_eq] using h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb

def cdHardyAtom (k:ℕ) (hk:1≤k) {p:ℝ} [Fact (1≤p)] (hp2:p≤2) {z:CDPoint} (hz:cdDisk z) :
    R466.HardySpace 2 p :=
  Classical.choose (R466.hardy_class_has_hardySpace_representative _
    (singleton_atom_class k hk Fact.out hp2 hz))

lemma cdHardyAtom_eval (k:ℕ) (hk:1≤k) {p:ℝ} [Fact (1≤p)] (hp2:p≤2) {z:CDPoint} (hz:cdDisk z)
    {w:CDPoint} (hw:cdDisk w) :
    (cdHardyAtom k hk hp2 hz).val w=normalizedRawAtom k p z w :=
  Classical.choose_spec (R466.hardy_class_has_hardySpace_representative _
    (singleton_atom_class k hk Fact.out hp2 hz)) w hw

/-- The actual finite Hardy norm bound for all finite sets of nodes. -/
theorem cdHardyAtom_finite_norm {ι:Type} (k:ℕ) (hk:1≤k) {p:ℝ} [Fact (1≤p)] (hp2:p≤2)
    (z:ι→CDPoint) (hz:∀i,cdDisk (z i)) {Δ:ℝ} (hΔ:0<Δ)
    (hRow:∀i (J:Finset ι),∑j∈J,cdGramSq (z i) (z j)≤Δ) (J:Finset ι) (b:ι→ℂ) :
    ‖∑i∈J,b i•cdHardyAtom k hk hp2 (hz i)‖ ≤
      (cdMomentConstant k Δ p)^(1/p)*‖∑i∈J,lp.single (ENNReal.ofReal p) i (b i)‖ := by
  let V:=fun i=>cdHardyAtom k hk hp2 (hz i)
  let F : R466.HardySpace 2 p:=∑i∈J,b i•V i
  have hp : 1≤p:=Fact.out
  have hp0 : 0<p:=by linarith
  have hC:=cdMomentConstant_pos k hΔ hp hp2
  have hMass : R466.hardyPowerIntegral 2 p F.val ≤
      ENNReal.ofReal (cdMomentConstant k Δ p*∑i∈J,‖b i‖^p) := by
    unfold R466.hardyPowerIntegral
    apply iSup_le
    intro R
    let Z : J→CDPoint:=fun i=>z i.val
    let c : J→ℂ:=fun i=>b i.val*((cdWeight (z i.val)^(-(1/p)):ℝ):ℂ)
    have hR : ∀i,∑j,cdGramSq (Z i) (Z j)≤Δ := by
      intro i
      calc
        _ = ∑j∈J,cdGramSq (z i.val) (z j) := Finset.sum_attach J _
        _ ≤ Δ := hRow i.val J
    have h:=radialSynth_moment k hk (z:=Z) (fun i=>hz i.val) hΔ hR hp hp2 R.2.1.le R.2.2.le c
    have he : ∀i:J,cdWeight (Z i)*‖c i‖^p=‖b i.val‖^p := by
      intro i
      unfold Z c
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (cdWeight_pos (hz i.val)).le _),
        Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg (cdWeight_pos (hz i.val)).le _),
        ←Real.rpow_mul (cdWeight_pos (hz i.val)).le,show -(1/p)*p=(-1:ℝ) by field_simp,
        Real.rpow_neg_one]
      field_simp [(cdWeight_pos (hz i.val)).ne']
    simp_rw [he] at h
    have hSum : (∑i:J,‖b i.val‖^p)=∑i∈J,‖b i‖^p := by
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach J (fun i=>‖b i‖^p)
    rw [hSum,cdHaar_eq] at h
    have hf : ∀ξ:CDTorus,F.val (R466.radialPoint R.val ξ)=radialSynth k R.val Z c ξ := by
      intro ξ
      have hξ : cdDisk (R466.radialPoint R.val ξ):=R466.radialPoint_mem _ R.2.1.le R.2.2 ξ
      have hξ' : R466.radialPoint R.val ξ∈R466.polydisc 2 1 := (cdDisk_eq (R466.radialPoint R.val ξ)).mp hξ
      have hF : F.val (R466.radialPoint R.val ξ) = ∑i∈J,b i*(V i).val (R466.radialPoint R.val ξ) := by
        rw [←R466.hardyEvaluation_apply _ hξ' F]
        unfold F
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [map_smul,smul_eq_mul,R466.hardyEvaluation_apply _ hξ' (V i)]
      rw [hF]
      have hV (i:ι) : (V i).val (R466.radialPoint R.val ξ)=normalizedRawAtom k p (z i) (R466.radialPoint R.val ξ) :=
        cdHardyAtom_eval k hk hp2 (hz i) hξ
      simp_rw [hV]
      change (∑i∈J,b i*normalizedRawAtom k p (z i) (R466.radialPoint R.val ξ)) =
        ∑i:J,c i*radialCDAtom k R.val (Z i) ξ
      simp only [c,Z,Finset.univ_eq_attach,normalizedRawAtom,radialCDAtom,cdRadial_eq,mul_assoc]
      exact (Finset.sum_attach J (fun i=>b i*(((cdWeight (z i)^(-(1/p)):ℝ):ℂ)*rawCDAtom k (z i) (R466.radialPoint R.val ξ)))).symm
    simp_rw [hf]
    exact h
  have hnorm : ENNReal.ofReal ‖F‖= (R466.hardyPowerIntegral 2 p F.val)^(1/p) := by
    rw [R466.hardyNorm_ennreal,PTZ.R466.radial_norm_eq F.val hp0]
  have hN := ENNReal.rpow_le_rpow hMass (show 0≤1/p by positivity)
  rw [←hnorm,ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hN
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hN
  have he : (∑i∈J,‖b i‖^p) = ‖∑i∈J,lp.single (ENNReal.ofReal p) i (b i)‖^p := by
    symm
    simpa [ENNReal.toReal_ofReal hp0.le] using
      (lp.norm_sum_single (p:=ENNReal.ofReal p) (by simpa [ENNReal.toReal_ofReal hp0.le] using hp0)
        (f:=b) J)
  rw [he,Real.mul_rpow hC.le (by positivity),←Real.rpow_mul (norm_nonneg _),
      mul_one_div_cancel hp0.ne',Real.rpow_one] at hreal
  exact hreal

/- True countable simple interpolation once the genuine finite Gram rows
and small off-diagonal normalized evaluations of the chosen nodes hold. -/
set_option maxHeartbeats 1800000 in
theorem cd_actual_simple_receiver {ι:Type} (k:ℕ) (hk:1≤k) {p:ℝ} [Fact (1≤p)] (hp2:p≤2)
    (z:ι→CDPoint) (hz:∀i,cdDisk (z i)) {Δ δ:ℝ} (hΔ:0<Δ) (hδ:0<δ) (hδ1:δ<1)
    (hRow:∀i (J:Finset ι),∑j∈J,cdGramSq (z i) (z j)≤Δ)
    (hEvalR:∀i (J:Finset ι),(∑j∈J,if i=j then 0 else evalAbs (k+1) p (z i) (z j))≤δ)
    (hEvalC:∀j (I:Finset ι),(∑i∈I,if i=j then 0 else evalAbs (k+1) p (z i) (z j))≤δ) :
    R466.SimplyInterpolating (p:=p) z := by
  have hp0 : 0<p:=by linarith [(Fact.out:1≤p)]
  have hp : ENNReal.ofReal p≠⊤:=ENNReal.ofReal_ne_top
  let V:=fun i=>cdHardyAtom k hk hp2 (hz i)
  let C:= (cdMomentConstant k Δ p)^(1/p)
  have hC:0≤C:=Real.rpow_nonneg (cdMomentConstant_pos k hΔ Fact.out hp2).le _
  let S:=boundedSynthesis hp V C hC (cdHardyAtom_finite_norm k hk hp2 z hz hΔ hRow)
  let E (i j:ι) : ℂ := if i=j then 0 else R466.traceCoordinate (p:=p) (z i) (V j)
  have hE : ∀i j,‖E i j‖=if i=j then 0 else evalAbs (k+1) p (z i) (z j) := by
    intro i j
    unfold E
    split
    · simp
    · unfold R466.traceCoordinate V
      rw [←cdWeight_eq,cdHardyAtom_eval k hk hp2 (hz j) (hz i)]
      exact normalizedRawAtom_trace_norm k hp0 (hz j) (hz i)
  have hER : ∀i (J:Finset ι),∑j∈J,‖E i j‖≤δ := by intro i J; simp_rw [hE]; exact hEvalR i J
  have hEC : ∀j (I:Finset ι),∑i∈I,‖E i j‖≤δ := by intro j I; simp_rw [hE]; exact hEvalC j I
  let M:=schurMap hp E hδ hER hEC
  have hM:‖M‖<1:=(schurMap_norm hp E hδ hER hEC).trans_lt hδ1
  intro b
  obtain ⟨a,ha⟩:=one_add_surjective M hM b
  refine ⟨S a,fun i=>?_⟩
  let T : R466.HardySpace 2 p→L[ℂ]ℂ :=
    ((cdWeight (z i)^(1/p):ℝ):ℂ) • R466.hardyEvaluation (z i) (hz i)
  let eval:=lp.evalCLM ℂ (fun _:ι=>ℂ) (ENNReal.ofReal p) i
  have hSame : T.comp S = eval.comp (1+M) := by
    apply lp.ext_continuousLinearMap hp
    intro j
    apply ContinuousLinearMap.ext
    intro d
    change T (S (lp.single _ j d))=eval ((1+M) (lp.single _ j d))
    rw [show S (lp.single _ j d)=d•V j from boundedSynthesis_single hp _ _ _ _ _ _]
    simp only [map_smul]
    have hAdd : (1+M) (lp.single (ENNReal.ofReal p) j d) =
        lp.single (ENNReal.ofReal p) j d + M (lp.single (ENNReal.ofReal p) j d) := by rfl
    rw [hAdd,map_add]
    have hTrace : T (V j)=R466.traceCoordinate (p:=p) (z i) (V j) := by
      unfold T R466.traceCoordinate; rw [←cdWeight_eq]; rfl
    rw [hTrace]
    have hDiag : R466.traceCoordinate (p:=p) (z j) (V j)=1 := by
      unfold R466.traceCoordinate V
      rw [←cdWeight_eq,cdHardyAtom_eval k hk hp2 (hz j) (hz j)]
      exact normalizedRawAtom_trace_diag k hp0 (hz j)
    have hEval : eval (M (lp.single _ j d))=d*E i j := schurMap_single hp E hδ hER hEC i j d
    rw [hEval]
    by_cases hij:i=j
    · subst i
      simp [E,hDiag,eval,smul_eq_mul]
      change d=(lp.single (E:=fun _:ι=>ℂ) (ENNReal.ofReal p) j d) j
      simp
    · simp [E,hij,eval,smul_eq_mul]
      change (lp.single (E:=fun _:ι=>ℂ) (ENNReal.ofReal p) j d) i=0
      simp [lp.single_apply,hij]
  have he := congrArg (fun L:(R466.TraceLp ι p→L[ℂ]ℂ)=>L a) hSame
  change R466.traceCoordinate (p:=p) (z i) (S a)=((1+M) a) i at he
  rw [ha] at he
  exact he.symm

end
end R466.CD
