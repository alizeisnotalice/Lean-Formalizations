module
public import R532.CFJLZ36.AdjointRows

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter Metric
open scoped Classical ENNReal Topology ContDiff Interval
noncomputable section
set_option maxHeartbeats 4000000

def WeakAdjointSquare (α s σ:ℝ):Prop:=
  ∃C>0,∀T:ℝ→ℝ,Measurable T→(∀y,|T y|≤1)→
    ∀g:ℝ→ℂ,Measurable g→Integrable g→∀B≥0,(∀y,‖g y‖≤B)→
    ∀I:Finset ℕ, (∑j∈I,∫⁻x,ENNReal.ofReal (‖annulusAdj α s σ (freqN j) T g x‖^2))≤
      ENNReal.ofReal C*(lorentzLayer (fun y=>‖g y‖))^(2:ℝ)

def levelEnergy (α s σ:ℝ)(h:ℕ)(I:Finset ℕ)(T:ℝ→ℝ)(g:ℝ→ℂ)(l:ℝ):ℝ≥0∞:=
  ∑j∈I,∫⁻x in {x|l<highB α h j g x},ENNReal.ofReal (‖annulusAdj α s σ (freqN j) T g x‖^2)

theorem levelEnergy_bound {α s σ:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)(hσ:0≤σ)
    (hWeak:WeakAdjointSquare α s σ):
    ∃A>0,∃K≥1,∀h:ℕ,∀I:Finset ℕ,(∀j∈I,(h:ℝ)≤(j:ℝ)*α)→
      ∀T:ℝ→ℝ,Measurable T→(∀y,|T y|≤1)→∀g:ℝ→ℂ,Measurable g→Integrable g→
      ∀B≥0,(∀x,‖g x‖≤B)→(∀y,g y≠0→y∈timeCell T h)→∀l>0,
      levelEnergy α s σ h I T g l ≤ ENNReal.ofReal A*
        ((lorentzLayer ((levelRegion (shortInteriorCenteredMax (fun y=>‖g y‖)) K l).indicator (fun y=>‖g y‖)))^(2:ℝ)+
          ∫⁻x in levelRegion (shortInteriorCenteredMax (fun y=>‖g y‖)) K l,ENNReal.ofReal ((shortInteriorCenteredMax (fun y=>‖g y‖) x)^2)):=by
  obtain ⟨C,hC,K,hK,hRow⟩:=high_adjoint_rows (σ:=σ) hα hα1 hs
  obtain ⟨D,hD,hD'⟩:=timeR_inv_sq_sum hα
  obtain ⟨E,hE,hW⟩:=hWeak
  let A:=2*(E+C^2*D)
  have hA:0<A:=by dsimp[A];positivity
  let K':ℝ:=1+K
  have hK':1≤K':=by dsimp[K'];linarith
  refine ⟨A,hA,K',hK',?_⟩
  intro h I hI T hT hTb g hg hInt B hB hb hSupport l hl
  let G:=fun y=>‖g y‖
  let m:=shortInteriorCenteredMax G
  let Ω:=levelRegion m K' l
  have hm:Measurable m:=shortInteriorCenteredMax_measurable G
  have hΩ:MeasurableSet Ω:=measurableSet_lt measurable_const (hm.const_mul K')
  let g₀:=Ω.indicator g
  let g₁:=Ωᶜ.indicator g
  have hg₀:Measurable g₀:=hg.indicator hΩ
  have hg₀I:Integrable g₀:=hInt.indicator hΩ
  have hg₀b:∀y,‖g₀ y‖≤B:=by intro y;by_cases hy:y∈Ω;simp [g₀,indicator_of_mem hy,hb];simp [g₀,indicator_of_notMem hy,hB]
  have hLor:(fun y=>‖g₀ y‖)=Ω.indicator G:=by
    funext y
    by_cases hy:y∈Ω <;> simp [g₀,G,hy,indicator_of_mem,indicator_of_notMem]
  have hDSet (j:ℕ):MeasurableSet {x|l<highB α h j g x}:=measurableSet_lt measurable_const (highB_measurable _ _ _ hg)
  have hn (j:ℕ){x:ℝ}(hx:l<highB α h j g x){y:ℝ}(hy:dist y x≤K*spatialR α h j):y∈Ω:=by
    apply truncatedMax_level_neighbors hg.norm (fun _=>norm_nonneg _) hB hb (spatialR_pos α h j) hl (zero_le_one.trans hK) hx
    rwa [dist_comm]
  have hInc (j:ℕ):{x|l<highB α h j g x}⊆Ω:=fun x hx=>hn j hx (by rw [dist_self];positivity [spatialR_pos α h j])
  have hFar (j:ℕ)(hj:j∈I){x:ℝ}(hx:l<highB α h j g x):
      ‖annulusAdj α s σ (freqN j) T g₁ x‖≤C/(timeR α h j)*m x:=by
    have hh:∀y∈Ωᶜ,K*spatialR α h j≤dist y x:=by
      intro y hy
      by_contra h
      exact hy (hn j hx (le_of_lt (lt_of_not_ge h)))
    have H:=(hRow h j (hI j hj) T hT g hg hInt B hB hb hSupport x).2 Ωᶜ hΩ.compl hh
    have hN:(freqN j)^(-σ)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (freqN_ge_one j) (neg_nonpos.mpr hσ)
    have hM:highB α h j g x ≤ m x:=highB_le_HL _ _ _ hg hB hb x
    have hN0:0≤(freqN j)^(-σ):=Real.rpow_nonneg (zero_le_one.trans (freqN_ge_one j)) _
    have hR:=timeR_pos α h j
    refine H.trans ?_
    calc
      _≤C/(timeR α h j)*highB α h j g x:=by
        have H':C*(freqN j)^(-σ)≤C:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left hN hC.le
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right H' hR.le) (highB_nonneg _ _ _ _ _)
      _≤_:=mul_le_mul_of_nonneg_left hM (div_nonneg hC.le hR.le)
  let J:=fun j:ℕ=>∫⁻x,ENNReal.ofReal (‖annulusAdj α s σ (freqN j) T g₀ x‖^2)
  let M:=∫⁻x in Ω,ENNReal.ofReal ((m x)^2)
  have hEach (j:ℕ)(hj:j∈I):
      (∫⁻x in {x|l<highB α h j g x},ENNReal.ofReal (‖annulusAdj α s σ (freqN j) T g x‖^2))
      ≤2*(J j+ENNReal.ofReal (C^2*(timeR α h j)⁻¹^2)*M):=by
    let a:=fun x=>‖annulusAdj α s σ (freqN j) T g₀ x‖
    let f:=fun x=>‖annulusAdj α s σ (freqN j) T g x‖
    let c:=C/(timeR α h j)
    let μ:=volume.restrict {x|l<highB α h j g x}
    have ha:Measurable a:=(annulusAdj_measurable hα s σ (freqN_ge_one j) hT hg₀).norm
    have hPoint:∀ᵐx∂μ,ENNReal.ofReal (f x^2)≤
       2*(ENNReal.ofReal (a x^2)+ENNReal.ofReal (C^2*(timeR α h j)⁻¹^2)*ENNReal.ofReal ((m x)^2)):=by
      filter_upwards [ae_restrict_mem (μ:=volume) (hDSet j)] with x hx
      have hh:=hFar j hj hx
      change ‖annulusAdj α s σ (freqN j) T g₁ x‖≤c*m x at hh
      have hSplit:=annulusAdj_split hα hα1 hs σ (freqN_ge_one j) hT hg hInt hΩ x
      have hF:f x≤a x+c*m x:=by unfold f a;rw [hSplit];exact (norm_add_le _ _).trans (add_le_add_right hh _)
      have hF0:0≤f x:=norm_nonneg _
      have hP:=pow_le_pow_left₀ hF0 hF 2
      have hh2:(a x+c*m x)^2≤2*((a x)^2+(c*m x)^2):=by nlinarith [sq_nonneg (a x-c*m x)]
      have he:(c*m x)^2=C^2*(timeR α h j)⁻¹^2*(m x)^2:=by dsimp[c];rw [div_eq_mul_inv,mul_pow,mul_pow]
      refine (ENNReal.ofReal_le_ofReal (hP.trans hh2)).trans_eq ?_
      rw [he,ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_add (sq_nonneg _) (by positivity),
        ENNReal.ofReal_mul (by positivity:0≤C^2*(timeR α h j)⁻¹^2)]
      norm_num
    have hInt':(∫⁻x,ENNReal.ofReal (f x^2)∂μ)≤
       ∫⁻x,2*(ENNReal.ofReal (a x^2)+ENNReal.ofReal (C^2*(timeR α h j)⁻¹^2)*ENNReal.ofReal ((m x)^2))∂μ:=lintegral_mono_ae hPoint
    refine hInt'.trans ?_
    have ha':Measurable (fun x=>ENNReal.ofReal (a x^2)):=(ha.pow_const (2:ℕ)).ennreal_ofReal
    have hm':Measurable (fun x=>ENNReal.ofReal ((m x)^2)):=(hm.pow_const (2:ℕ)).ennreal_ofReal
    have hM':Measurable (fun x=>ENNReal.ofReal (C^2*(timeR α h j)⁻¹^2)*ENNReal.ofReal ((m x)^2)):=hm'.const_mul _
    have hSum:Measurable (fun x=>ENNReal.ofReal (a x^2)+ENNReal.ofReal (C^2*(timeR α h j)⁻¹^2)*ENNReal.ofReal ((m x)^2)):=ha'.add hM'
    rw [lintegral_const_mul _ hSum,lintegral_add_left ha',lintegral_const_mul _ hm']
    apply mul_le_mul_right
    apply add_le_add
    · exact lintegral_mono' Measure.restrict_le_self le_rfl
    · exact mul_le_mul_right (lintegral_mono_set (hInc j)) _
  unfold levelEnergy
  refine (Finset.sum_le_sum hEach).trans ?_
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul]
  have hW':∑j∈I,J j≤ENNReal.ofReal E*(lorentzLayer (Ω.indicator G))^(2:ℝ):=by
    rw [←hLor]
    exact hW T hT hTb g₀ hg₀ hg₀I B hB hg₀b I
  have hSum:(∑j∈I,ENNReal.ofReal (C^2*(timeR α h j)⁻¹^2))≤ENNReal.ofReal (C^2*D):=by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity),←Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hD' h I hI) (sq_nonneg _))
  refine (mul_le_mul_right (add_le_add hW' (mul_le_mul_left hSum _)) _).trans ?_
  have hAE:2*ENNReal.ofReal E≤ENNReal.ofReal A:=by
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    dsimp[A];nlinarith [mul_nonneg (sq_nonneg C) hD.le]
  have hAD:2*ENNReal.ofReal (C^2*D)≤ENNReal.ofReal A:=by
    rw [←ENNReal.ofReal_ofNat,←ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    dsimp[A];linarith
  rw [mul_add,←mul_assoc,←mul_assoc,mul_add]
  exact add_le_add (mul_le_mul_left hAE _) (mul_le_mul_left hAD _)

end
end R532.CFJLZ36
