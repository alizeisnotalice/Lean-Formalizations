module
public import R532.ZeroTTFullEnergy

@[expose] public section
namespace R532
open MeasureTheory Set Filter FourierTransform CFJLZ36
open scoped Classical ENNReal Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 4000000

def zeroTTSelected (α q:ℝ)(T:ℝ→ℝ)(f:GlideSchwartz)(x:ℝ):ℂ:=
  actualEndpointMultiplier α (zeroTTWeight q) 0 0 0 (T x) x f

theorem zeroTT_selected_measurable {α q:ℝ}(hα:0<α)(hq:4≤ q)
    {T:ℝ→ℝ}(hT:Measurable T)(f:GlideSchwartz):Measurable (zeroTTSelected α q T f):=
  (actualEndpoint_multiplier_continuous hα (zeroTTWeight_pos hq) 0 0 0 f).measurable.comp (hT.prodMk measurable_id)

theorem zeroTT_selected_bound {α q:ℝ}(hq:4≤ q)(T:ℝ→ℝ)(f:GlideSchwartz):
    ∃B≥0,∀x,‖zeroTTSelected α q T f x‖≤B:=by
  let v:GlideSchwartz:=𝓕 f
  refine ⟨∫η,‖v η‖,integral_nonneg (fun η=>norm_nonneg _),?_⟩
  intro x
  unfold zeroTTSelected
  rw [show f=(𝓕⁻ v) by unfold v;rw [fourierInv_fourier_eq],adjointForward_integral]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono
  · apply Integrable.norm
    have H:Measurable (fun η:ℝ=>((actualJapanese (2*Real.pi*η)^(-zeroTTWeight q):ℝ):ℂ)*
      Complex.exp ((adjointPhase α (fun _=>T x) x η:ℝ)*Complex.I)):=by
      have hA:Measurable (fun η:ℝ=>actualJapanese (2*Real.pi*η)^(-zeroTTWeight q)):=
        (actualJapanese_smooth.continuous.measurable.comp (measurable_const.mul measurable_id)).pow_const _
      have hB:Measurable (fun η:ℝ=>adjointPhase α (fun _=>T x) x η):=
        (adjointPhase_measurable α (measurable_const (a:=T x))).comp (measurable_const.prodMk measurable_id)
      exact (Complex.continuous_ofReal.measurable.comp hA).mul
        (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp hB).mul measurable_const))
    apply v.integrable.bdd_mul H.aestronglyMeasurable (c:=1)
    exact ae_of_all _ (fun η=>by
      rw [norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (actualJapanese_ge_one _)) _)]
      exact Real.rpow_le_one_of_one_le_of_nonpos (actualJapanese_ge_one _) (neg_nonpos.mpr (zeroTTWeight_pos hq).le))
  · exact v.integrable.norm
  · intro η
    dsimp only
    rw [norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (actualJapanese_ge_one _)) _)]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_one_of_one_le_of_nonpos (actualJapanese_ge_one _) (neg_nonpos.mpr (zeroTTWeight_pos hq).le)) (norm_nonneg _)).trans_eq (one_mul _)

theorem zeroTT_selected_restricted {α q:ℝ}(hα:0<α)(hα1:α<1)(hq:4≤ q):
    ∃C>0,∀{T:ℝ→ℝ},Measurable T→(∀y z,|T y-T z|≤1)→∀f:GlideSchwartz,
      ∀E:Set ℝ,MeasurableSet E→volume E<⊤→
      (∫⁻x in E,‖zeroTTSelected α q T f x‖ₑ^q)^(1/q)≤ENNReal.ofReal C*eLpNorm f 2 volume:=by
  obtain ⟨C,hC,hPair⟩:=zeroTT_pair_bound hα hα1 hq
  refine ⟨C,hC,?_⟩
  intro T hT ht f E hE hEV
  let F:=zeroTTSelected α q T f
  let K:=E.indicator F
  let p:=Real.conjExponent q
  have hq1:1<q:=by linarith
  have hq0:0<q:=by linarith
  have hF:Measurable F:=zeroTT_selected_measurable hα hq hT f
  obtain ⟨B,hB,hFB⟩:=zeroTT_selected_bound hq T f
  have hK:Measurable K:=hF.indicator hE
  have hMem:MemLp K (ENNReal.ofReal q) volume:=by
    letI:IsFiniteMeasure (volume.restrict E):=⟨by rwa [Measure.restrict_apply MeasurableSet.univ,univ_inter]⟩
    apply (memLp_indicator_iff_restrict hE.nullMeasurableSet).mpr
    exact MemLp.of_bound hF.aestronglyMeasurable B (ae_of_all _ hFB)
  have hConj:Real.HolderConjugate q p:=Real.HolderConjugate.conjExponent hq1
  letI:ENNReal.HolderConjugate (ENNReal.ofReal q) (ENNReal.ofReal p):=hConj.ennrealOfReal
  have hTest:∀v:GlideSchwartz,‖∫x,K x*v x‖ₑ≤
      (ENNReal.ofReal C*eLpNorm f 2 volume)*eLpNorm v (ENNReal.ofReal p) volume:=by
    intro v
    let G:=fun y:ℝ=>starRingEnd ℂ (E.indicator v y)
    have hG:Measurable G:=Complex.continuous_conj.measurable.comp (v.continuous.measurable.indicator hE)
    have hGI:Integrable G:=by
      have H:Integrable (E.indicator (v:ℝ→ℂ)) volume:=v.integrable.indicator hE
      exact H.mono hG.aestronglyMeasurable (ae_of_all _ (fun y=>by unfold G;rw [Complex.norm_conj]))
    let Bv:=SchwartzMap.seminorm ℝ 0 0 v
    have hBv:0≤Bv:=(norm_nonneg (v 0)).trans (SchwartzMap.norm_le_seminorm ℝ v 0)
    have hGv:∀y,‖G y‖≤‖v y‖:=by
      intro y
      unfold G
      rw [Complex.norm_conj]
      by_cases hy:y∈E <;> simp [hy,norm_nonneg]
    have hGM:MemLp G (ENNReal.ofReal p) volume:=
      (v.memLp (ENNReal.ofReal p) (ENNReal.ofReal_ne_zero_iff.mpr hConj.symm.pos) volume).mono hG.aestronglyMeasurable (ae_of_all _ hGv)
    have hGb:∀y,‖G y‖≤Bv:=fun y=>(hGv y).trans (SchwartzMap.norm_le_seminorm ℝ v y)
    have H:=hPair hT ht hG hGI Bv hBv hGb hGM f
    have hEpair:(∫x,K x*v x)=∫y,(starRingEnd ℂ (G y))*F y:=by
      apply integral_congr_ae
      exact ae_of_all _ (fun y=>by
        unfold K G
        dsimp only
        rw [Complex.conj_conj]
        by_cases hy:y∈E <;> simp [hy,mul_comm])
    rw [hEpair]
    have hN:eLpNorm G (ENNReal.ofReal p) volume≤eLpNorm v (ENNReal.ofReal p) volume:=
      eLpNorm_mono hG.aestronglyMeasurable hGv
    refine H.trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_right hN _
  have H:=shortDual_finite_exact hK hq1 hMem (ENNReal.ofReal C*eLpNorm f 2 volume) hTest
  have hEq:(∫⁻x,‖K x‖ₑ^q)=∫⁻x in E,‖F x‖ₑ^q:=by
    rw [←lintegral_indicator hE]
    apply lintegral_congr
    intro x
    unfold K
    by_cases hx:x∈E
    · rw [indicator_of_mem hx,indicator_of_mem hx]
    · rw [indicator_of_notMem hx,indicator_of_notMem hx,eNorm_zero,ENNReal.zero_rpow_of_pos hq0]
  rw [hEq] at H
  exact H

theorem zeroTT_selected_full {α q:ℝ}(hα:0<α)(hα1:α<1)(hq:4≤ q):
    ∃C>0,∀{T:ℝ→ℝ},Measurable T→(∀y z,|T y-T z|≤1)→∀f:GlideSchwartz,
      (∫⁻x,‖zeroTTSelected α q T f x‖ₑ^q)^(1/q)≤ENNReal.ofReal C*eLpNorm f 2 volume:=by
  obtain ⟨C,hC,hTest⟩:=zeroTT_selected_restricted hα hα1 hq
  refine ⟨C,hC,?_⟩
  intro T hT ht f
  let F:=fun x=>‖zeroTTSelected α q T f x‖ₑ^q
  let E:=fun n:ℕ=>Icc (-(n:ℝ)-1) ((n:ℝ)+1)
  have hq0:0<q:=by linarith
  let B:=ENNReal.ofReal C*eLpNorm f 2 volume
  have hB(n:ℕ):(∫⁻x in E n,F x)≤B^q:=by
    have H:=hTest hT ht f (E n) measurableSet_Icc measure_Icc_lt_top
    have H':=(ENNReal.rpow_le_rpow H hq0.le)
    rw [←ENNReal.rpow_mul,show (1/q)*q=1 by field_simp,ENNReal.rpow_one] at H'
    exact H'
  let G:=fun n:ℕ=>(E n).indicator F
  have hg:∀n,Measurable (G n):=fun n=>((zeroTT_selected_measurable hα hq hT f).eNorm.pow_const _).indicator measurableSet_Icc
  have hMono:Monotone G:=by
    intro i j hij x
    apply Set.indicator_le_indicator_of_subset (f:=F)
    · intro y hy
      have H:(i:ℝ)≤j:=by exact_mod_cast hij
      exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
    · intro x;exact bot_le
  have hEq:(fun x=>F x)=fun x=>⨆n:ℕ,G n x:=by
    funext x
    refine le_antisymm ?_ ?_
    · obtain ⟨n,hn⟩:=exists_nat_gt |x|
      have H:x∈E n:=⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩
      rw [←show G n x=F x from indicator_of_mem H _]
      exact le_iSup (fun n=>G n x) n
    · apply iSup_le
      intro n
      by_cases h:x∈E n <;> simp [G,h]
  have H:(∫⁻x,F x)≤B^q:=by
    rw [hEq,lintegral_iSup hg hMono]
    apply iSup_le
    intro n
    unfold G
    rw [lintegral_indicator measurableSet_Icc]
    exact hB n
  have HH:=ENNReal.rpow_le_rpow H (by positivity :0≤1/q)
  rw [←ENNReal.rpow_mul,show q*(1/q)=1 by field_simp,ENNReal.rpow_one] at HH
  exact HH

end
end R532
