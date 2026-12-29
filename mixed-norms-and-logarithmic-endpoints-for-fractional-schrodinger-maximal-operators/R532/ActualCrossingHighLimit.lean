module
public import R532.ActualLorentzFatou

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function Metric
open scoped Classical ENNReal NNReal Topology FourierTransform InnerProductSpace ComplexConjugate ContDiff SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def actualCrossingCutoffMultiplier (α s:ℝ)(A:ℝ→ℂ)(t x:ℝ)(g:SchwartzMap ℝ ℂ):ℂ:=
  (∫ξ,A ξ*(actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ*actualEndpointFourier g ξ))/(2*(Real.pi:ℂ))

theorem actualCrossingCutoffMultiplier_continuous {α s:ℝ}(hα:0<α)(hs:0<s)
    (A:ℝ→ℂ)(hA:Continuous A)(B:ℝ)(hB:∀ξ,‖A ξ‖≤B)(g:SchwartzMap ℝ ℂ):
    Continuous (fun z:ℝ×ℝ=>actualCrossingCutoffMultiplier α s A z.1 z.2 g):=by
  let F:ℝ×ℝ→ℝ→ℂ:=fun z ξ=>A ξ*(actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 z.1 z.2 ξ*actualEndpointFourier g ξ)
  have H:Continuous (fun z=>∫ξ,F z ξ):=by
    apply continuous_of_dominated (bound:=fun ξ=>B*‖actualEndpointFourier g ξ‖)
    · intro z
      exact (hA.mul ((actualFractionalPhysicalRay_continuous hα 1 s 0 0 0 z.1 z.2).mul (actualEndpointFourier_continuous g))).aestronglyMeasurable
    · intro z
      exact ae_of_all _ fun ξ=>by
        change ‖A ξ*(_*actualEndpointFourier g ξ)‖≤_
        rw [norm_mul,norm_mul,actualCrossingRay_norm]
        have h1:actualJapanese ξ^(-s)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (actualJapanese_ge_one _) (neg_nonpos.mpr hs.le)
        exact ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) h1) (norm_nonneg _))).trans
          (mul_le_mul_of_nonneg_right (hB ξ) (norm_nonneg _))
    · exact (actualEndpointFourier_integrable g).norm.const_mul B
    · apply ae_of_all
      intro ξ
      have h:Continuous (fun z:ℝ×ℝ=>1*z.2*ξ+z.1*|ξ|^α):=
        ((continuous_const.mul continuous_snd).mul continuous_const).add (continuous_fst.mul continuous_const)
      exact continuous_const.mul ((continuous_const.mul (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp h).mul continuous_const))).mul continuous_const)
  exact H.div_const _

theorem actualCrossingCutoffMultiplier_bound {α s:ℝ}(hα:0<α)(hs:0<s)
    (A:ℝ→ℂ)(hA:Continuous A){B:ℝ}(hB0:0≤B)(hB:∀ξ,‖A ξ‖≤B)
    (t x:ℝ)(g:SchwartzMap ℝ ℂ):
    ‖actualCrossingCutoffMultiplier α s A t x g‖≤B*(∫ξ,‖actualEndpointFourier g ξ‖)/(2*Real.pi):=by
  have hF:=actualCrossingRay_integrable hα hs t x g
  let F:=fun ξ=>A ξ*(actualFractionalPhysicalRayIntegrand α 1 s 0 0 0 t x ξ*actualEndpointFourier g ξ)
  have hI:Integrable (fun ξ=>B*‖actualEndpointFourier g ξ‖):=(actualEndpointFourier_integrable g).norm.const_mul _
  have hM:∀ᵐ ξ ∂volume,‖F ξ‖≤B*‖actualEndpointFourier g ξ‖:=ae_of_all _ fun ξ=>by
    change ‖A ξ*(_*actualEndpointFourier g ξ)‖≤_
    rw [norm_mul,norm_mul,actualCrossingRay_norm]
    have h1:actualJapanese ξ^(-s)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (actualJapanese_ge_one _) (neg_nonpos.mpr hs.le)
    exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) h1) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hB ξ) (norm_nonneg _))
  have hFI:Integrable F:=hI.mono' (hA.aestronglyMeasurable.mul hF.aestronglyMeasurable) hM
  unfold actualCrossingCutoffMultiplier
  rw [norm_div,←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.two_pi_pos]
  apply div_le_div_of_nonneg_right _ Real.two_pi_pos.le
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae hFI.norm hI hM).trans_eq (integral_const_mul _ _))

def actualCrossingHighBump (ξ:ℝ):ℂ:=1-actualCrossingLowCutoff (2*ξ)

def actualCrossingPartialBump (n:ℕ)(ξ:ℝ):ℂ:=actualCrossingLowCutoff (2*ξ/(2:ℝ)^n)-actualCrossingLowCutoff (2*ξ)

theorem actualCrossingHighBump_data:
    Continuous actualCrossingHighBump∧∀ξ,‖actualCrossingHighBump ξ‖≤2:=by
  refine ⟨continuous_const.sub (actualCrossingLowCutoff_smooth.continuous.comp (continuous_const.mul continuous_id)),?_⟩
  intro ξ
  unfold actualCrossingHighBump
  exact (norm_sub_le _ _).trans (by rw [norm_one];linarith [actualCrossingLowCutoff_norm (2*ξ)])

theorem actualCrossingPartialBump_data (n:ℕ):
    Continuous (actualCrossingPartialBump n)∧∀ξ,‖actualCrossingPartialBump n ξ‖≤2:=by
  refine ⟨(actualCrossingLowCutoff_smooth.continuous.comp ((continuous_const.mul continuous_id).div_const _)).sub
    (actualCrossingLowCutoff_smooth.continuous.comp (continuous_const.mul continuous_id)),?_⟩
  intro ξ
  exact (norm_sub_le _ _).trans (by linarith [actualCrossingLowCutoff_norm (2*ξ/(2:ℝ)^n),actualCrossingLowCutoff_norm (2*ξ)])

theorem actualCrossingHigh_eq (α s t x:ℝ)(g:SchwartzMap ℝ ℂ):
    actualCrossingHighMultiplier α s t x g=actualCrossingCutoffMultiplier α s actualCrossingHighBump t x g:=by
  unfold actualCrossingHighMultiplier actualCrossingCutoffMultiplier actualCrossingHighBump
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by ring

theorem actualCrossingPartial_eq (α s:ℝ)(n:ℕ)(t x:ℝ)(g:SchwartzMap ℝ ℂ):
    actualCrossingHighPartial α s n t x g=actualCrossingCutoffMultiplier α s (actualCrossingPartialBump n) t x g:=by
  unfold actualCrossingHighPartial actualCrossingCutoffMultiplier actualCrossingPartialBump
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun ξ=>by ring

theorem actualCrossingOrder_pos {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hp3:p<3):0<actualCrossingOrder α p:=by
  unfold actualCrossingOrder
  have H:(3/2-α)/3<(3/2-α)/p:=div_lt_div_of_pos_left (by linarith) (by linarith) hp3
  linarith

theorem actualCrossingHigh_linearized {α p:ℝ}(hα:0<α)(hα1:α<1)(hp:2<p)(hp3:p<3):
    ∃K:ℝ≥0∞,K≠⊤∧∀(T:ℝ→ℝ),Measurable T→(∀x,|T x|≤1)→∀(g:SchwartzMap ℝ ℂ),
      actualLorentzPower volume (fun x=>actualCrossingHighMultiplier α (actualCrossingOrder α p) (T x) x g) p≤
      K*(∫⁻x,‖g x‖ₑ^p):=by
  let s:=actualCrossingOrder α p
  have hs:0<s:=actualCrossingOrder_pos hα hα1 hp hp3
  obtain ⟨K,hK,H⟩:=actualCrossingPhysical_finite_lorentz hα hα1 hp hp3 actualCrossingOuterCutoff
    actualCrossingOuterCutoff_smooth actualCrossingOuterCutoff_support
  obtain ⟨L,hL,HL⟩:=actualCrossingWeightedPacket_LP hp.le s
  refine ⟨K*L,ENNReal.mul_ne_top hK hL,?_⟩
  intro T hT hTabs g
  let P:ℕ→ℝ→ℂ:=fun n x=>actualCrossingHighPartial α s n (T x) x g
  let F:ℝ→ℂ:=fun x=>actualCrossingHighMultiplier α s (T x) x g
  have hFm:Measurable F:=by
    simp_rw [F,actualCrossingHigh_eq]
    exact (actualCrossingCutoffMultiplier_continuous hα hs _ actualCrossingHighBump_data.1 2 actualCrossingHighBump_data.2 g).measurable.comp
      (hT.prodMk measurable_id)
  have hPm(n:ℕ):Measurable (P n):=by
    simp_rw [P,actualCrossingPartial_eq]
    exact (actualCrossingCutoffMultiplier_continuous hα hs _ (actualCrossingPartialBump_data n).1 2 (actualCrossingPartialBump_data n).2 g).measurable.comp
      (hT.prodMk measurable_id)
  let B:=2*(∫ξ,‖actualEndpointFourier g ξ‖)/(2*Real.pi)
  have hB0:0≤B:=by unfold B;exact div_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _=>norm_nonneg _)) Real.two_pi_pos.le
  have hFb(x:ℝ):‖F x‖≤B:=by
    unfold F;rw [actualCrossingHigh_eq]
    exact actualCrossingCutoffMultiplier_bound hα hs _ actualCrossingHighBump_data.1 (by norm_num) actualCrossingHighBump_data.2 _ _ _
  have hPb(n:ℕ)(x:ℝ):‖P n x‖≤B:=by
    unfold P;rw [actualCrossingPartial_eq]
    exact actualCrossingCutoffMultiplier_bound hα hs _ (actualCrossingPartialBump_data n).1 (by norm_num) (actualCrossingPartialBump_data n).2 _ _ _
  let I:ℕ→Set ℝ:=fun n=>Icc (-(n:ℝ)) (n:ℝ)
  let W:ℕ→ℝ→ℂ:=fun n=>(I n).indicator (P n)
  have hWm(n:ℕ):Measurable (W n):=(hPm n).indicator measurableSet_Icc
  have hWb(n:ℕ)(x:ℝ):‖W n x‖≤B:=by
    by_cases hx:x∈I n
    · unfold W;rw [indicator_of_mem hx];exact hPb n x
    · unfold W;rw [indicator_of_notMem hx,norm_zero];exact hB0
  have hWt(x:ℝ):Tendsto (fun n=>W n x) atTop (𝓝 (F x)):=by
    have hE:∀ᶠ n:ℕ in atTop,x∈I n:=by
      filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop |x|] with n hn
      exact ⟨(neg_le_neg hn).trans (neg_abs_le x),(le_abs_self x).trans hn⟩
    refine (actualCrossingHighPartial_tendsto hα hs (T x) x g).congr' ?_
    filter_upwards [hE] with n hn
    exact (indicator_of_mem hn (P n)).symm
  have hW(n:ℕ):actualLorentzPower volume (W n) p≤(K*L)*(∫⁻x,‖g x‖ₑ^p):=by
    have Hn:=H T hT hTabs (I n) measurableSet_Icc (by unfold I;rw [Real.volume_Icc];exact ENNReal.ofReal_ne_top)
      (Finset.range n) (fun j=>actualCrossingWeightedPacket s j g)
    have he:actualCrossingFiniteSum (Finset.range n) α p T actualCrossingOuterCutoff (fun j=>actualCrossingWeightedPacket s j g)=P n:=
      funext (fun x=>actualCrossingHighPartial_eq hα hα1 hp hp3 T n x g)
    rw [he] at Hn
    refine Hn.trans ?_
    rw [mul_assoc]
    apply mul_le_mul_right
    change (∑j:(Finset.range n),∫⁻x,‖actualCrossingWeightedPacket s j.val g x‖ₑ^p)≤_
    change (∑j∈(Finset.range n).attach,∫⁻x,‖actualCrossingWeightedPacket s j.val g x‖ₑ^p)≤_
    rw [Finset.sum_attach (Finset.range n) (fun j=>∫⁻x,‖actualCrossingWeightedPacket s j g x‖ₑ^p)]
    rw [←Fin.sum_univ_eq_sum_range (fun j=>∫⁻x,‖actualCrossingWeightedPacket s j g x‖ₑ^p)]
    exact HL n g
  exact (actualLorentzPower_bounded_fatou volume W F hWm hFm hWt hB0 hWb hFb (by linarith)).trans
    ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hW)))

end
end R532
