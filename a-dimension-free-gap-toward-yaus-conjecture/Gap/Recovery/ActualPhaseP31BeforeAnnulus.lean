module
public import Gap.Recovery.ActualPhaseP31BeforeTransport
public import Gap.Recovery.Section10.PhaseTransportHeatSplit

@[expose] public noncomputable section
namespace YauGap.Recovery
open MeasureTheory Filter Set Geometry Endpoint Moving Selection Heat InnerProductSpace Transport
open scoped ENNReal ContDiff Topology InnerProductSpace Interval
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Positive annular kernel with exact endpoints, before conversion to a real
Bochner transform. -/
def actualP31AnnulusKernel (a l : ℝ) (x y : Amb n) : ℝ≥0∞ :=
  ∫⁻ v in Ioc a l, ENNReal.ofReal (kernel n v x y)

theorem actualP31AnnulusKernel_measurable (a l : ℝ) :
    Measurable (Function.uncurry (actualP31AnnulusKernel (n:=n) a l)) :=
  ((Transfer.kernel_measurable measurable_snd measurable_fst.fst measurable_fst.snd).ennreal_ofReal :
    Measurable (fun p : (Amb n×Amb n)×ℝ=>ENNReal.ofReal (kernel n p.2 p.1.1 p.1.2))).lintegral_prod_right'

theorem actualP31AnnulusKernel_le {a l : ℝ} (ha : 0<a) (x y : Amb n) :
    actualP31AnnulusKernel a l x y≤primitiveKernel l x y := by
  unfold actualP31AnnulusKernel primitiveKernel
  rw [restrict_Ioo_eq_restrict_Ioc]
  exact lintegral_mono' (Measure.restrict_mono (show Ioc a l ⊆ Ioc 0 l from fun _ h=>⟨ha.trans h.1,h.2⟩) le_rfl) le_rfl

set_option maxHeartbeats 1100000 in
theorem actual_P31_annular_heat_eq (hn : 0<n) {σ:Measure (Amb n)} [SFinite σ]
    (hσ : ∀ᵐ y∂σ,‖y‖=Real.sqrt n) {a l : ℝ} (ha:0<a) (hal:a≤l)
    {x:Amb n}(hx:‖x‖=Real.sqrt n) {v:Amb n→E}(hv:StronglyMeasurable v)
    (hi : (∫⁻ y,primitiveKernel l x y*‖v y‖ₑ∂σ)<⊤) :
    (∫ t in a..l,∫ y,kernel n t x y • v y∂σ)=
      ∫ y,(actualP31AnnulusKernel a l x y).toReal • v y∂σ := by
  have hI:=heat_integrable hn hσ l hx hv hi
  rw [restrict_Ioo_eq_restrict_Ioc] at hI
  have hI':Integrable (fun q : ℝ×Amb n=>kernel n q.1 x q.2 • v q.2)
      ((volume.restrict (Ioc a l)).prod σ) :=
    hI.mono_measure (Measure.prod_mono (Measure.restrict_mono (show Ioc a l ⊆ Ioc 0 l from fun _ h=>⟨ha.trans h.1,h.2⟩) le_rfl) le_rfl)
  rw [intervalIntegral.integral_of_le hal,integral_integral_swap hI']
  apply integral_congr_ae
  filter_upwards [hσ] with y hy
  have hm := Transfer.kernel_measurable (n:=n) measurable_id (measurable_const (a:=x)) (measurable_const (a:=y))
  have hK:0≤ᵐ[volume.restrict (Ioc a l)] fun z=>kernel n z x y :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hz=>(kernel_positive hn (ha.trans hz.1) hx hy).le
  rw [integral_smul_const,integral_eq_lintegral_of_nonneg_ae hK hm.aestronglyMeasurable]
  rfl

variable {ρ : Amb n→ℝ} {A : Amb n→End n} {s c C T : ℝ}
  {hn:0<n} {p : RoundDensityBounds ρ} {pair : SmoothPair ρ A} {ι : Type*}
  {S : CommonPhysicalSources hn p pair s ι}

set_option maxHeartbeats 1400000 in
theorem actual_M20_before_annulus_trace_at (B : Transport.Range S c C T)
    {t r a : ℝ} (ht : t∈Ioc 0 T) (hr : r∈Ioc 0 1) (ha:0<a)(hal:a≤r*t)
    {Y v : Amb n→E} (hv : StronglyMeasurable v)
    (hi : (∫⁻ y,‖v y‖ₑ^2 ∂S.law)≠⊤)
    (hy : Y=ᵐ[weighted ρ] supportedSource S c C t v) :
    (∫⁻ x,‖s⁻¹ • (∫ z in a..r*t,∫ y,kernel n z x y•Y y∂weighted ρ)‖ₑ^2 ∂S.law)≤
      ENNReal.ofReal (transportConstant C*r^(2*Comparison.gainExponent))*(∫⁻ y,‖v y‖ₑ^2∂S.law) := by
  let : IsFiniteMeasure S.law := law_finite S B.hs.le
  let I:=centralBand c C s S.scale t
  let L x y:=I.indicator (actualP31AnnulusKernel a (r*t) x) y
  have hI:MeasurableSet I:=band_measurable S B.hs.le _ _ _
  have hB:=local_schur B ht hr
  have hLm:Measurable (Function.uncurry L):=
    (actualP31AnnulusKernel_measurable a (r*t)).indicator (measurable_snd hI)
  have hDom (x y : Amb n) : L x y≤localKernel s c C r S.scale t x y := by
    by_cases hy:y∈I
    · simp only [L,localKernel,show centralBand c C s S.scale t=I from rfl,indicator_of_mem hy]
      exact actualP31AnnulusKernel_le ha x y
    · simp [L,localKernel,show centralBand c C s S.scale t=I from rfl,hy]
  have hL:=hB.mono hLm (ae_of_all _ fun x=>ae_of_all _ (hDom x))
    (ae_of_all _ fun y=>ae_of_all _ fun x=>hDom x y)
  have he : ∀ᵐ x∂S.law,(∫ z in a..r*t,∫ y,kernel n z x y•Y y∂weighted ρ)=
      Schur.transform S.law L v x := by
    filter_upwards [law_support S,hB.abs_integrable ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top hv hi] with x hx hf
    have hfin:(∫⁻ y in I,primitiveKernel (r*t) x y*‖v y‖ₑ∂S.law)<⊤:=by
      rw [←lintegral_indicator hI]
      refine lt_of_le_of_lt ?_ hf
      apply lintegral_mono
      intro y
      by_cases hy:y∈I <;> simp [Schur.action,localKernel,show centralBand c C s S.scale t=I from rfl,hy]
    have hEq:(∫ z in a..r*t,∫ y,kernel n z x y•Y y∂weighted ρ)=
        (∫ z in a..r*t,∫ y,kernel n z x y•v y∂S.law.restrict I) :=by
      rw [intervalIntegral.integral_of_le hal,intervalIntegral.integral_of_le hal]
      apply integral_congr_ae
      apply ae_of_all
      intro l
      change (∫ y,kernel n l x y • Y y∂weighted ρ) = ∫ y,kernel n l x y • v y∂S.law.restrict I
      rw [←integral_indicator hI,law_integral S B.hs]
      apply integral_congr_ae
      filter_upwards [hy] with y hy
      rw [hy]
      by_cases h:y∈I
      · simp only [supportedSource,show centralBand c C s S.scale t=I from rfl,indicator_of_mem h]
        exact smul_comm _ _ _
      · simp [supportedSource,show centralBand c C s S.scale t=I from rfl,h]
    rw [hEq,actual_P31_annular_heat_eq hn (ae_restrict_of_ae (law_support S)) ha hal hx hv hfin,
      ←integral_indicator hI]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    by_cases hy:y∈I <;> simp [Schur.transform,L,hy]
  have hNorm:=normalize_bound (v:=fun x=>Schur.transform S.law L v x)
    (B.hc.trans_le B.hcc) B.hs hr.1 (by norm_num : (0:ℝ)≤1)
      (by simpa only [mul_one] using hL.square hv)
  refine le_trans ?_ (by simpa only [mul_one] using hNorm)
  apply lintegral_mono_ae
  filter_upwards [he] with x hx
  rw [hx]

end YauGap.Recovery
