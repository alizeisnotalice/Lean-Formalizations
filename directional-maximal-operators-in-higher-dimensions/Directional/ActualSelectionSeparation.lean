module

public import Directional.ActualTheoremA
public import R17.ActualStrongMax
public import Directional.AnnularCombineRegional

/-! ## Directional.ActualBallStrong -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000

def ballStrongC (d:ℕ) (α p:ℝ):ℝ≥0∞:=
  ENNReal.ofReal (2*(1+α)^d*3^d*p*2^(p-1)/(p-1))

def clip {d:ℕ} (f:EVec d→ℝ≥0∞) (n:ℕ) (x:EVec d):ℝ≥0∞:=
  if ‖x‖ ≤ (n:ℝ) then min (f x) (n:ℝ≥0∞) else 0
lemma clip_measurable {d:ℕ} {f:EVec d→ℝ≥0∞} (hf:Measurable f) (n:ℕ):Measurable (clip f n):=
  (hf.min measurable_const).ite (measurableSet_le continuous_norm.measurable measurable_const) measurable_const
lemma clip_mono {d:ℕ} (f:EVec d→ℝ≥0∞):Monotone (clip f):=by
  intro n m hnm x
  unfold clip
  split_ifs with hn hm
  · exact min_le_min_left _ (by exact_mod_cast hnm)
  · exfalso;exact hm (hn.trans (by exact_mod_cast hnm))
  · exact zero_le
  · rfl
lemma clip_le {d:ℕ} (f:EVec d→ℝ≥0∞) (n:ℕ) (x:EVec d):clip f n x ≤ f x:=by
  unfold clip;split_ifs
  · exact min_le_left _ _
  · exact zero_le
lemma clip_bound {d:ℕ} (f:EVec d→ℝ≥0∞) (n:ℕ) (x:EVec d):clip f n x ≤ (n:ℝ≥0∞):=by
  unfold clip;split_ifs
  · exact min_le_right _ _
  · exact zero_le
lemma clip_iSup {d:ℕ} (f:EVec d→ℝ≥0∞) (x:EVec d): (⨆ n,clip f n x)=f x:=by
  apply le_antisymm (iSup_le (fun n=>clip_le f n x))
  by_contra! H
  obtain ⟨m,hm⟩:=(lt_iSup_iff.mp (show (⨆ n,clip f n x)<⨆ n:ℕ,(n:ℝ≥0∞) by
    rw [ENNReal.iSup_natCast];exact H.trans_le le_top))
  obtain ⟨k,hk⟩:=exists_nat_gt ‖x‖
  let n:=max k m
  have hn:‖x‖ ≤ (n:ℝ):=hk.le.trans (by exact_mod_cast (le_max_left k m))
  have hh:(⨆ n,clip f n x)<(n:ℝ≥0∞):=hm.trans_le (by exact_mod_cast (le_max_right k m))
  have H':(⨆ n,clip f n x) < min (f x) (n:ℝ≥0∞):=lt_min H hh
  have hle:=le_iSup (fun n=>clip f n x) n
  unfold clip at hle
  rw [if_pos hn] at hle
  exact (not_lt_of_ge hle) H'

lemma posMax_monotone {d:ℕ} (α:ℝ):Monotone (R136.posMax (d:=d) α):=by
  intro f g hfg x
  unfold R136.posMax R136.posApertureAvg
  apply iSup_mono
  intro r
  apply iSup_mono
  intro y
  split_ifs
  · exact ENNReal.div_le_div_right (lintegral_mono hfg) _
  · rfl

lemma posMax_clip_bound {d:ℕ} [Nonempty (Fin d)] (α:ℝ) (f:EVec d→ℝ≥0∞)
    (n:ℕ) (x:EVec d):R136.posMax α (clip f n) x ≤ (n:ℝ≥0∞):=by
  unfold R136.posMax R136.posApertureAvg
  apply iSup_le; intro r
  apply iSup_le; intro y
  split_ifs with h
  · refine le_trans ?_ (R17.posBallAvg_const (d:=d) (n:ℝ≥0∞) y h.1).le
    unfold R136.posBallAvg
    exact ENNReal.div_le_div_right (lintegral_mono (clip_bound f n)) _
  · exact zero_le

lemma posMax_iSup_clip {d:ℕ} (α:ℝ) (f:EVec d→ℝ≥0∞) (hf:Measurable f) (x:EVec d):
    R136.posMax α f x=⨆ n,R136.posMax α (clip f n) x:=by
  apply le_antisymm ?_ (iSup_le (fun n=>posMax_monotone α (clip_le f n) x))
  conv_lhs=>unfold R136.posMax R136.posApertureAvg
  refine iSup_le (fun r=>iSup_le (fun y=>?_))
  split_ifs with h
  · have hAvg:R136.posBallAvg f y r=⨆ n,R136.posBallAvg (clip f n) y r:=by
      unfold R136.posBallAvg
      have He:f=(fun z=>⨆ n,clip f n z):=funext (fun z=>(clip_iSup f z).symm)
      conv_lhs=>rw [He]
      rw [lintegral_iSup (fun n=>clip_measurable hf n) (clip_mono f),
        ENNReal.div_eq_inv_mul,ENNReal.mul_iSup]
      simp [ENNReal.div_eq_inv_mul]
    rw [hAvg]
    exact iSup_le (fun n=>(R136.posAvg_le_max h.1 h.2).trans
      (le_iSup (fun n=>R136.posMax α (clip f n) x) n))
  · exact zero_le

lemma ennreal_rpow_iSup_mono (p:ℝ) (hp:0 ≤ p) (f:ℕ→ℝ≥0∞) (hf:Monotone f):
    (⨆ n,f n)^p=⨆ n,(f n)^p:=by
  have H:Tendsto (fun n=>(f n)^p) atTop (𝓝 ((⨆ n,f n)^p)):=
    ENNReal.continuous_rpow_const.continuousAt.tendsto.comp (tendsto_atTop_iSup hf)
  have HM:Monotone (fun n=>(f n)^p):=fun n m hnm=>ENNReal.rpow_le_rpow (hf hnm) hp
  exact tendsto_nhds_unique H (tendsto_atTop_iSup HM)

lemma clip_real_integrable {d:ℕ} (f:EVec d→ℝ≥0∞) (hf:Measurable f) (n:ℕ):
    Integrable (fun x=>(clip f n x).toReal) volume:=by
  let B:Set (EVec d):=closedBall 0 (n:ℝ)
  have hI:Integrable (B.indicator (fun _:EVec d=>(n:ℝ))) volume:=
    (integrableOn_const (by exact measure_closedBall_lt_top.ne)).integrable_indicator measurableSet_closedBall
  apply hI.mono' (clip_measurable hf n).aemeasurable.ennreal_toReal.aestronglyMeasurable
  filter_upwards with x
  by_cases hx:x∈B
  · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (clip_bound f n x)).trans_eq (by simp)
  · have hx':¬‖x‖ ≤ (n:ℝ):=by simpa [B,mem_closedBall,dist_eq_norm] using hx
    rw [indicator_of_notMem hx,clip,if_neg hx',ENNReal.toReal_zero,norm_zero]

/-- Strong p bound for the actual full continuum nonnegative aperture
maximal operator, including all measurable extended inputs. Extends
the independently audited real integrable R17 theorem by monotone
bounded-support truncations, not by a new maximal assumption. -/
theorem actual_ball_strong_measurable {d:ℕ} [Nonempty (Fin d)] (f:EVec d→ℝ≥0∞)
    (hf:Measurable f) {α p:ℝ} (hα:0 ≤ α) (hp:1<p):
    (∫⁻ x,(R136.posMax α f x)^p) ≤ ballStrongC d α p*(∫⁻ x,(f x)^p):=by
  have hclip {n:ℕ}: (∫⁻ x,(R136.posMax α (clip f n) x)^p) ≤ 
      ballStrongC d α p*(∫⁻ x,(clip f n x)^p):=by
    let g:=fun x=>(clip f n x).toReal
    have hfg:Measurable g:=(clip_measurable hf n).ennreal_toReal
    have hin:=clip_real_integrable f hf n
    have hgne:∀ x,ENNReal.ofReal (g x)=clip f n x:=fun x=>ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (clip_bound f n x))
    have H:=R17.actual_maximal_strong_rpow hfg hin (fun _=>ENNReal.toReal_nonneg) hα hp
    have hEq:∀ x,ENNReal.ofReal ((R17.maxReal α g x)^p)=(R136.posMax α (clip f n) x)^p:=by
      intro x
      unfold R17.maxReal
      simp only [hgne]
      rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (posMax_clip_bound α f n x))]
    have hgEq:∀ x,ENNReal.ofReal (g x^p)=(clip f n x)^p:=fun x=>by
      rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),hgne]
    simpa only [hEq,hgEq,ballStrongC] using H
  have hM:Monotone (fun n x=>R136.posMax α (clip f n) x):=fun n m hnm=>posMax_monotone α (clip_mono f hnm)
  have he:∀ x,(R136.posMax α f x)^p=⨆ n,(R136.posMax α (clip f n) x)^p:=by
    intro x
    rw [posMax_iSup_clip α f hf x]
    exact ennreal_rpow_iSup_mono p (by linarith) _ (fun n m hnm=>hM hnm x)
  simp_rw [he]
  rw [lintegral_iSup (f:=fun n x=>(R136.posMax α (clip f n) x)^p) (fun n=>ENNReal.continuous_rpow_const.measurable.comp (R136.posMax_measurable hα _))
    (fun n m hnm x=>ENNReal.rpow_le_rpow (hM hnm x) (by linarith))]
  exact iSup_le (fun n=>(hclip (n:=n)).trans (mul_le_mul_right (lintegral_mono (fun x=>
      ENNReal.rpow_le_rpow (clip_le f n x) (by linarith))) _))
end
end Directional

end

/-! ## Directional.ActualRealLine -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1500000

def realLineIso : ℝ ≃ₗᵢ[ℝ] EVec 1 where
  toLinearEquiv:=(LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).toLinearEquiv.symm
  norm_map' r:=by
    rw [EuclideanSpace.norm_eq]
    simp [LinearEquiv.funUnique,EuclideanSpace.equiv]
    rw [Real.sqrt_sq_eq_abs]

lemma realLineIso_measurePreserving:MeasurePreserving realLineIso volume volume:=realLineIso.measurePreserving
lemma realLineIso_preimage_ball (x r:ℝ):
    realLineIso ⁻¹' ball (realLineIso x) r=ball x r:=by
  ext y
  change dist (realLineIso y) (realLineIso x)<r↔dist y x<r
  rw [realLineIso.dist_map]

def realCentered (f:ℝ→ℝ≥0∞) (x:ℝ):ℝ≥0∞:=⨆ t:{t:ℝ//0<t},lineAverage f x 1 t.val

lemma real_lineAverage_eq_ball (f:ℝ→ℝ≥0∞) (x:ℝ) {r:ℝ} (hr:0<r):
    lineAverage f x 1 r=(∫⁻ z in ball x r,f z)/volume (ball x r):=by
  have hP:MeasurePreserving (fun s:ℝ=>x+s) (volume.restrict (Icc (-r) r))
      (volume.restrict (Icc (x-r) (x+r))):=by
    have H:=(measurePreserving_add_left volume x).restrict_preimage
      (measurableSet_Icc:MeasurableSet (Icc (x-r) (x+r)))
    have he:(fun s:ℝ=>x+s) ⁻¹' Icc (x-r) (x+r)=Icc (-r) r:=by
      ext y;change (x-r ≤ x+y∧x+y ≤ x+r)↔(-r ≤ y∧y ≤ r)
      constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
    rwa [he] at H
  have hemb:MeasurableEmbedding (fun s:ℝ=>x+s):=(MeasurableEquiv.addLeft x).measurableEmbedding
  have hI:=hP.lintegral_comp_emb hemb f
  have hR:(volume:Measure ℝ).restrict (Icc (x-r) (x+r))=volume.restrict (ball x r):=by
    rw [Real.ball_eq_Ioo];exact Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  rw [hR] at hI
  have hV:volume (ball x r)=ENNReal.ofReal (2*r):=by
    rw [Real.ball_eq_Ioo,Real.volume_Ioo];congr 1;ring
  unfold lineAverage
  rw [hV,ENNReal.div_eq_inv_mul]
  simp only [smul_eq_mul,mul_one]
  rw [hI]

lemma realCentered_eq_actualBall (f:ℝ→ℝ≥0∞) (x:ℝ):
    realCentered f x=R136.posMax 0 (fun z=>f (realLineIso.symm z)) (realLineIso x):=by
  let g:=fun z:EVec 1=>f (realLineIso.symm z)
  have hAvg (t:ℝ) (ht:0<t):lineAverage f x 1 t=R136.posBallAvg g (realLineIso x) t:=by
    rw [real_lineAverage_eq_ball f x ht]
    have hP:MeasurePreserving realLineIso (volume.restrict (ball x t))
      (volume.restrict (ball (realLineIso x) t)):=by
      have H:=realLineIso_measurePreserving.restrict_preimage (measurableSet_ball:MeasurableSet (ball (realLineIso x) t))
      rwa [realLineIso_preimage_ball] at H
    have hI:=hP.lintegral_comp_emb realLineIso.toMeasurableEquiv.measurableEmbedding g
    have he:∀ x:ℝ,g (realLineIso x)=f x:=by intro x;simp [g]
    simp_rw [he] at hI
    have hv:volume (ball x t)=volume (ball (realLineIso x) t):=by
      have H:=realLineIso_measurePreserving.measure_preimage (measurableSet_ball:MeasurableSet (ball (realLineIso x) t)).nullMeasurableSet
      rwa [realLineIso_preimage_ball] at H
    unfold R136.posBallAvg
    rw [hI,hv]
  apply le_antisymm
  · unfold realCentered
    exact iSup_le (fun t=>by rw [hAvg t.val t.property];exact R136.posAvg_le_max t.property (by simp))
  · unfold R136.posMax R136.posApertureAvg
    refine iSup_le (fun r=>iSup_le (fun y=>?_))
    split_ifs with hy
    · rcases hy with ⟨hr,hd⟩
      have he:y=realLineIso x:=dist_eq_zero.mp (le_antisymm (by simpa using hd) dist_nonneg)
      subst y
      rw [←hAvg r hr]
      exact le_iSup (fun t:{t:ℝ//0<t}=>lineAverage f x 1 t.val) ⟨r,hr⟩
    · exact zero_le

lemma realCentered_measurable (f:ℝ→ℝ≥0∞):Measurable (realCentered f):=by
  have h:(realCentered f)=(fun x=>R136.posMax 0 (fun z=>f (realLineIso.symm z)) (realLineIso x)):=
    funext (realCentered_eq_actualBall f)
  rw [h]
  exact (R136.posMax_measurable (by norm_num:0 ≤ (0:ℝ)) _).comp realLineIso.continuous.measurable

def realStrongC (p:ℝ):ℝ:=((2*3)*p*2^(p-1)/(p-1))^(p⁻¹)
lemma realStrongC_nonneg (p:ℝ) (hp:1<p):0 ≤ realStrongC p:=
  Real.rpow_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith:0≤ p)) (Real.rpow_nonneg (by norm_num) _)) (by linarith)) _
lemma realStrongC_power {p:ℝ} (hp:1<p):ENNReal.ofReal ((realStrongC p)^p)=ballStrongC 1 0 p:=by
  unfold realStrongC ballStrongC
  rw [Real.rpow_inv_rpow (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith:0≤ p)) (Real.rpow_nonneg (by norm_num) _)) (by linarith)) (by linarith :p≠0)]
  simp

theorem actual_realCentered_strong (f:ℝ→ℝ≥0∞) (hf:Measurable f) {p:ℝ} (hp:1<p):
    (∫⁻ x,(realCentered f x)^p) ≤ ENNReal.ofReal ((realStrongC p)^p)*(∫⁻ x,(f x)^p):=by
  let g:=fun z:EVec 1=>f (realLineIso.symm z)
  have hg:Measurable g:=hf.comp realLineIso.symm.continuous.measurable
  have H:=actual_ball_strong_measurable g hg (by norm_num:0 ≤ (0:ℝ)) hp
  rw [←realLineIso_measurePreserving.lintegral_comp_emb realLineIso.toMeasurableEquiv.measurableEmbedding,
    ←realLineIso_measurePreserving.lintegral_comp_emb realLineIso.toMeasurableEquiv.measurableEmbedding] at H
  have he :∀ x:ℝ,g (realLineIso x)=f x:=by intro x;simp [g]
  change (∫⁻ x:ℝ,(R136.posMax 0 g (realLineIso x))^p) ≤ ballStrongC 1 0 p*(∫⁻ x:ℝ,(g (realLineIso x))^p) at H
  have hM:∀ x:ℝ,R136.posMax 0 g (realLineIso x)=realCentered f x:=fun x=>(realCentered_eq_actualBall f x).symm
  rw [realStrongC_power hp]
  simpa only [hM,he] using H

lemma realCentered_ae_invariant {f g:ℝ→ℝ≥0∞} (h:f=ᵐ[volume]g):
    ∀ x,realCentered f x=realCentered g x:=by
  intro x
  unfold realCentered
  apply iSup_congr
  intro t
  rw [real_lineAverage_eq_ball f x t.property,real_lineAverage_eq_ball g x t.property,
    lintegral_congr_ae (ae_restrict_of_ae h)]

theorem actual_realCentered_strong_ae (f:ℝ→ℝ≥0∞) (hf:AEMeasurable f volume) {p:ℝ} (hp:1<p):
    (∫⁻ x,(realCentered f x)^p) ≤ ENNReal.ofReal ((realStrongC p)^p)*(∫⁻ x,(f x)^p):=by
  let g:=hf.mk f
  have hg:Measurable g:=hf.measurable_mk
  have hfg:f=ᵐ[volume]g:=hf.ae_eq_mk
  have H:=actual_realCentered_strong g hg hp
  have he:realCentered f=realCentered g:=funext (realCentered_ae_invariant hfg)
  rw [he]
  have heq:(∫⁻ x,f x^p)=(∫⁻ x,g x^p):=lintegral_congr_ae (hfg.fun_comp (fun t=>t^p))
  rw [heq]
  exact H
end
end Directional

end

/-! ## Directional.ActualLineMeasurable -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1600000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

lemma lineAverage_lt_iff (f:V→ℝ≥0∞) (x u:V) {t:ℝ} (ht:0<t) {c:ℝ≥0∞}:
    c < lineAverage f x u t↔c*ENNReal.ofReal (2*t)<∫⁻ s in Icc (-t) t,f (x+s•u):=by
  have hpos:0<ENNReal.ofReal (2*t):=ENNReal.ofReal_pos.mpr (by positivity)
  unfold lineAverage
  rw [←ENNReal.div_eq_inv_mul,ENNReal.lt_div_iff_mul_lt]
  · exact Or.inl hpos.ne'
  · exact Or.inl ENNReal.ofReal_ne_top

/-- Exact rational-radius reduction, for every nonnegative datum,
even before measurability and without changing any line. -/
theorem actual_line_rational_sup (f:V→ℝ≥0∞) (x u:V):
    (⨆ t:{t:ℝ//0<t},lineAverage f x u t.val)=
      ⨆ r:{r:ℚ//0<r},lineAverage f x u (r.val:ℝ):=by
  let L : {t:ℝ//0<t}→ℝ≥0∞:=fun t=>lineAverage f x u t.val
  let Q : {r:ℚ//0<r}→ℝ≥0∞:=fun r=>lineAverage f x u (r.val:ℝ)
  change (⨆ t,L t)=⨆ r,Q r
  apply le_antisymm
  swap
  · apply iSup_le
    intro r
    let t:{t:ℝ//0<t}:=⟨(r.val:ℝ),by exact_mod_cast r.property⟩
    exact le_iSup L t
  by_contra! h
  let c:ℝ≥0∞:=⨆ r:{r:ℚ//0<r},lineAverage f x u (r.val:ℝ)
  obtain ⟨t,ht⟩:=lt_iSup_iff.mp h
  change c < lineAverage f x u t.val at ht
  have hc:c≠⊤:=ne_top_of_lt ht
  have ht': c*ENNReal.ofReal (2*t.val)<∫⁻ s in Icc (-t.val) t.val,f (x+s•u):=
    (lineAverage_lt_iff f x u t.property).mp ht
  have hC:ContinuousAt (fun s:ℝ=>c*ENNReal.ofReal (2*s)) t.val:=
    (ENNReal.continuous_const_mul hc).continuousAt.comp
      (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul continuousAt_id))
  have he:∀ᶠ s:ℝ in 𝓝 t.val,c*ENNReal.ofReal (2*s)<∫⁻ r in Icc (-t.val) t.val,f (x+r•u):=
    hC.eventually (Iio_mem_nhds ht')
  obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhds_iff.mp he
  obtain ⟨r,hr1,hr2⟩:=exists_rat_btwn (show t.val<t.val+ε by linarith)
  have hrp:0<(r:ℝ):=t.property.trans hr1
  have hrq:0<r:=by exact_mod_cast hrp
  have hrb:(r:ℝ)∈ball t.val ε:=by
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hr1)]
    linarith
  have hR:Icc (-t.val) t.val⊆Icc (-(r:ℝ)) (r:ℝ):=
    Icc_subset_Icc (by linarith) hr1.le
  have htR: c < lineAverage f x u (r:ℝ):=
    (lineAverage_lt_iff f x u hrp).mpr ((hsub hrb).trans_le (lintegral_mono_set hR))
  have hB:Q ⟨r,hrq⟩ ≤ c:=le_iSup Q ⟨r,hrq⟩
  exact (not_lt_of_ge hB) htR

lemma lineMax_singleton (f:V→ℝ≥0∞) (u x:V):
    lineMax ({u}:Set V) f x=⨆ t:{t:ℝ//0<t},lineAverage f x u t.val:=by
  apply le_antisymm (iSup_le (fun v=>by have h:v.val=u:=v.property;rw [h]))
  exact iSup_le (fun t=>lineAverage_le _ f x (mem_singleton u) t.property)

lemma lineAverage_measurable {f:V→ℝ≥0∞} (hf:Measurable f) (u:V) (t:ℝ):
    Measurable (fun x=>lineAverage f x u t):=by
  let g:V×ℝ→ℝ≥0∞:=fun z=>f (z.1+z.2•u)
  have hcont:Continuous (fun z:V×ℝ=>z.1+z.2•u):=continuous_fst.add (continuous_snd.smul continuous_const)
  have hg:Measurable g:=hf.comp hcont.measurable
  exact measurable_const.mul (hg.lintegral_prod_right' (ν:=volume.restrict (Icc (-t) t)))

theorem actual_lineMax_singleton_measurable {f:V→ℝ≥0∞} (hf:Measurable f) (u:V):
    Measurable (lineMax {u} f):=by
  have he:(lineMax {u} f)=(fun x=>⨆ r:{r:ℚ//0<r},lineAverage f x u (r.val:ℝ)):=by
    funext x;rw [lineMax_singleton,actual_line_rational_sup]
  rw [he]
  exact Measurable.iSup (fun r=>lineAverage_measurable hf u (r.val:ℝ))

theorem actual_lineMax_countable_measurable (S:Set V) (hS:S.Countable) {f:V→ℝ≥0∞} (hf:Measurable f):
    Measurable (lineMax S f):=by
  letI : Countable S:=hS
  have he:lineMax S f=(fun x=>⨆ u:S,lineMax {u.val} f x):=by
    funext x
    simp_rw [lineMax_singleton]
    rfl
  rw [he]
  exact Measurable.iSup (fun u=>actual_lineMax_singleton_measurable hf u.val)

end
end Directional

end

/-! ## Directional.ActualFixedAxis -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

lemma lineMax_singleton_zero (f:V→ℝ≥0∞) (x:V):
    lineMax ({0}:Set V) f x=f x:=by
  rw [lineMax_singleton]
  have h (t:{r:ℝ//0<r}):lineAverage f x 0 t.val=f x:=by
    unfold lineAverage
    simp only [smul_zero,add_zero,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
    rw [show t.val-(-t.val)=2*t.val by ring]
    have hT:0<ENNReal.ofReal (2*t.val):=ENNReal.ofReal_pos.mpr (by linarith [t.property])
    rw [mul_comm (f x),ENNReal.inv_mul_cancel_left hT.ne' ENNReal.ofReal_ne_top]
  simp_rw [h,iSup_const]

lemma chartSplit_self (u:V) (hu:u≠0):
    chartSplit (axialForm u) u (axialForm_self hu) u=(1,0):=by
  apply Prod.ext
  · exact axialForm_self hu
  · apply Subtype.ext
    change u-axialForm u u•u=0
    rw [axialForm_self hu,one_smul,sub_self]

lemma chartSplit_line (u:V) (hu:u≠0) (f:V→ℝ≥0∞) (x:ℝ)
    (z:LinearMap.ker (axialForm u)):
    lineMax {u} f ((chartSplit (axialForm u) u (axialForm_self hu)).symm (x,z))=
      realCentered (fun t=>f ((chartSplit (axialForm u) u (axialForm_self hu)).symm (t,z))) x:=by
  let T:=chartSplit (axialForm u) u (axialForm_self hu)
  rw [lineMax_singleton]
  unfold realCentered
  apply iSup_congr
  intro t
  unfold lineAverage
  congr 1
  apply lintegral_congr
  intro s
  congr 1
  have huT:T u=(1,0):=chartSplit_self u hu
  have huS:T.symm (1,0)=u:=by rw [←huT,LinearEquiv.symm_apply_apply]
  change T.symm (x,z)+s•u=T.symm (x+s•1,z)
  calc
    T.symm (x,z)+s•u=T.symm (x,z)+s•T.symm (1,0):=congrArg (fun t:V=>T.symm (x,z)+s•t) huS.symm
    _=T.symm (x+s•1,z):=by
      rw [←map_smul,←map_add]
      congr 1
      simp


/-- The true noncenter-degenerate one-axis Euclidean maximal estimate under
any Haar normalization; the input may be only AE measurable. -/
theorem actual_single_axis_strong (μ:Measure V) [μ.IsAddHaarMeasure]
    (u:V) {p:ℝ} (hp:1<p):
    StrongEnergy (lineMax {u}) μ p (realStrongC p):=by
  classical
  intro f hf hfin
  by_cases hu:u=0
  · subst u
    have he:lineMax ({0}:Set V) f=f:=funext (lineMax_singleton_zero f)
    rw [he]
    refine ⟨hf,?_⟩
    have hC:1≤ ENNReal.ofReal ((realStrongC p)^p):=by
      rw [realStrongC_power hp]
      unfold ballStrongC
      norm_num only [Nat.cast_one,one_mul,mul_one,zero_add]
      apply ENNReal.one_le_ofReal.mpr
      have hpp:1≤(2:ℝ)^(p-1):=Real.one_le_rpow (by norm_num) (by linarith)
      apply (le_div_iff₀ (show 0<p-1 by linarith)).mpr
      have hprod:p≤ p*2^(p-1):=by nth_rw 1 [←mul_one p];exact mul_le_mul_of_nonneg_left hpp (by linarith)
      nlinarith
    simpa using mul_le_mul_left hC (∫⁻ x,f x^p ∂μ)
  let H:=LinearMap.ker (axialForm u)
  let ν:Measure H:=Measure.addHaar
  let ρ:Measure (ℝ×H):=volume.prod ν
  letI : ν.IsAddHaarMeasure:=by dsimp [ν];infer_instance
  letI : ρ.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let T:=chartSplit (axialForm u) u (axialForm_self hu)
  let L:=T.toContinuousLinearEquiv
  let μ':Measure (ℝ×H):=μ.map L
  letI : μ'.IsAddHaarMeasure:=ContinuousLinearEquiv.isAddHaarMeasure_map L μ
  let c:=Measure.addHaarScalarFactor μ' ρ
  have hc:0<c:=Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ' ρ
  have he:μ'=c•ρ:=Measure.isAddLeftInvariant_eq_smul μ' ρ
  let e := L.toHomeomorph.toMeasurableEquiv
  have hmap:∀ F:ℝ×H→ℝ≥0∞,(∫⁻ z,F z ∂μ')=(∫⁻ x,F (T x) ∂μ):=fun F=>e.measurableEmbedding.lintegral_map F
  let g:=hf.mk f
  have hg:Measurable g:=hf.measurable_mk
  let F:ℝ×H→ℝ≥0∞:=fun z=>f (T.symm z)
  let G:ℝ×H→ℝ≥0∞:=fun z=>g (T.symm z)
  have hG:Measurable G:=hg.comp L.symm.continuous.measurable
  have hFG':F=ᵐ[μ']G:=by
    apply e.measurableEmbedding.ae_map_iff.mpr
    change ∀ᵐ x ∂μ,f (T.symm (T x))=g (T.symm (T x))
    filter_upwards [hf.ae_eq_mk] with x hx
    rw [LinearEquiv.symm_apply_apply]
    exact hx
  have hFG:F=ᵐ[ρ]G:=by
    rw [he] at hFG'
    exact (Measure.ae_smul_measure_iff hc.ne').mp hFG'
  have hFGswap:(fun z:H×ℝ=>F (z.2,z.1))=ᵐ[ν.prod volume](fun z=>G (z.2,z.1)):=
    hFG.comp_tendsto Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae
  have hslice:∀ᵐ z ∂ν, (fun t=>F (t,z))=ᵐ[volume](fun t=>G (t,z)):=
    Measure.ae_ae_of_ae_prod hFGswap
  let Mf:ℝ×H→ℝ≥0∞:=fun z=>lineMax {u} f (T.symm z)
  let Mg:ℝ×H→ℝ≥0∞:=fun z=>lineMax {u} g (T.symm z)
  have hM:Measurable Mg:=(actual_lineMax_singleton_measurable hg u).comp L.symm.continuous.measurable
  have hMg:∀ z:ℝ×H,Mg z=realCentered (fun t=>G (t,z.2)) z.1:=by
    rintro ⟨x,z⟩;exact chartSplit_line u hu g x z
  have hMf:∀ z:ℝ×H,Mf z=realCentered (fun t=>F (t,z.2)) z.1:=by
    rintro ⟨x,z⟩;exact chartSplit_line u hu f x z
  have hmfg:Mf=ᵐ[ρ]Mg:=by
    have hz:∀ᵐ z:ℝ×H ∂ρ,(fun t=>F (t,z.2))=ᵐ[volume](fun t=>G (t,z.2)):=
      Measure.quasiMeasurePreserving_snd.tendsto_ae hslice
    filter_upwards [hz] with z hz
    rw [hMf,hMg,realCentered_ae_invariant hz]
  have hmfg':Mf=ᵐ[μ']Mg:=by
    rw [he];exact (Measure.ae_smul_measure_iff hc.ne').mpr hmfg
  have hmfgV:lineMax {u} f=ᵐ[μ]lineMax {u} g:=by
    have H:=e.measurableEmbedding.ae_map_iff.mp hmfg'
    change ∀ᵐ x ∂μ,lineMax {u} f (T.symm (T x))=lineMax {u} g (T.symm (T x)) at H
    filter_upwards [H] with x hx
    rw [LinearEquiv.symm_apply_apply] at hx
    exact hx
  refine ⟨(actual_lineMax_singleton_measurable hg u).aemeasurable.congr hmfgV.symm,?_⟩
  have hE1:(∫⁻ x,lineMax {u} f x^p ∂μ)=(∫⁻ x,lineMax {u} g x^p ∂μ):=lintegral_congr_ae (hmfgV.fun_comp (fun t=>t^p))
  have hE2:(∫⁻ x,f x^p ∂μ)=(∫⁻ x,g x^p ∂μ):=lintegral_congr_ae (hf.ae_eq_mk.fun_comp (fun t=>t^p))
  rw [hE1,hE2]
  let A:=ENNReal.ofReal ((realStrongC p)^p)
  have hE: (∫⁻ z,Mg z^p ∂ρ)≤ A*(∫⁻ z,G z^p ∂ρ):=by
    have hm1:Measurable (fun z=>Mg z^p):=ENNReal.continuous_rpow_const.measurable.comp hM
    have hm2:Measurable (fun z=>G z^p):=ENNReal.continuous_rpow_const.measurable.comp hG
    rw [show ρ=volume.prod ν from rfl,
      lintegral_prod_symm' (fun z=>Mg z^p) hm1,
      lintegral_prod_symm' (fun z=>G z^p) hm2,
      ←lintegral_const_mul' _ _]
    · apply lintegral_mono
      intro z
      simp_rw [hMg]
      exact actual_realCentered_strong _ (hG.comp (measurable_id.prodMk measurable_const)) hp
    · exact ENNReal.ofReal_ne_top
  have hm (G0:V→ℝ≥0∞):(∫⁻ x,G0 x ∂μ)=c*(∫⁻ z,G0 (T.symm z) ∂ρ):=by
    have H:=hmap (fun z=>G0 (T.symm z))
    simp only [LinearEquiv.symm_apply_apply] at H
    rw [←H,he,lintegral_smul_measure]
    rfl
  rw [hm (fun x=>lineMax {u} g x^p),hm (fun x=>g x^p)]
  change (c:ℝ≥0∞)*(∫⁻ z,Mg z^p ∂ρ) ≤ A*((c:ℝ≥0∞)*(∫⁻ z,G z^p ∂ρ))
  rw [←mul_assoc,mul_comm A (c:ℝ≥0∞),mul_assoc]
  exact mul_le_mul_right hE _
end
end Directional

end

/-! ## Directional.ActualAxisAE -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

/-- Equality on almost all ambient points gives equality of all
real-radius maximal averages on almost all parallel lines. -/
theorem actual_single_axis_ae_invariant (μ:Measure V) [μ.IsAddHaarMeasure]
    (u:V) {f g:V→ℝ≥0∞} (hfg:f=ᵐ[μ]g):
    lineMax {u} f=ᵐ[μ]lineMax {u} g:=by
  by_cases hu:u=0
  · subst u
    simpa only [funext (lineMax_singleton_zero f),funext (lineMax_singleton_zero g)] using hfg
  let H:=LinearMap.ker (axialForm u)
  let ν:Measure H:=Measure.addHaar
  let ρ:Measure (ℝ×H):=volume.prod ν
  letI : ν.IsAddHaarMeasure:=by dsimp [ν];infer_instance
  letI : ρ.IsAddHaarMeasure:=Measure.prod.instIsAddHaarMeasure _ _
  let T:=chartSplit (axialForm u) u (axialForm_self hu)
  let L:=T.toContinuousLinearEquiv
  let μ':Measure (ℝ×H):=μ.map L
  letI : μ'.IsAddHaarMeasure:=ContinuousLinearEquiv.isAddHaarMeasure_map L μ
  let c:=Measure.addHaarScalarFactor μ' ρ
  have hc:0<c:=Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ' ρ
  have he:μ'=c•ρ:=Measure.isAddLeftInvariant_eq_smul μ' ρ
  let e := L.toHomeomorph.toMeasurableEquiv
  let F:ℝ×H→ℝ≥0∞:=fun z=>f (T.symm z)
  let G:ℝ×H→ℝ≥0∞:=fun z=>g (T.symm z)
  have hFG':F=ᵐ[μ']G:=by
    apply e.measurableEmbedding.ae_map_iff.mpr
    change ∀ᵐ x ∂μ,f (T.symm (T x))=g (T.symm (T x))
    filter_upwards [hfg] with x hx
    rw [LinearEquiv.symm_apply_apply]
    exact hx
  have hFG:F=ᵐ[ρ]G:=by rw [he] at hFG';exact (Measure.ae_smul_measure_iff hc.ne').mp hFG'
  have hFGswap:(fun z:H×ℝ=>F (z.2,z.1))=ᵐ[ν.prod volume](fun z=>G (z.2,z.1)):=
    hFG.comp_tendsto Measure.measurePreserving_swap.quasiMeasurePreserving.tendsto_ae
  have hslice:∀ᵐ z ∂ν, (fun t=>F (t,z))=ᵐ[volume](fun t=>G (t,z)):=
    Measure.ae_ae_of_ae_prod hFGswap
  have hz:∀ᵐ z:ℝ×H ∂ρ,(fun t=>F (t,z.2))=ᵐ[volume](fun t=>G (t,z.2)):=
    Measure.quasiMeasurePreserving_snd.tendsto_ae hslice
  have hM:∀ᵐ z:ℝ×H ∂ρ,lineMax {u} f (T.symm z)=lineMax {u} g (T.symm z):=by
    filter_upwards [hz] with z hz
    rcases z with ⟨x,z⟩
    rw [chartSplit_line u hu f x z,chartSplit_line u hu g x z,realCentered_ae_invariant hz]
  have hM':∀ᵐ z:ℝ×H ∂μ',lineMax {u} f (T.symm z)=lineMax {u} g (T.symm z):=by
    rw [he];exact (Measure.ae_smul_measure_iff hc.ne').mpr hM
  have H0:=e.measurableEmbedding.ae_map_iff.mp hM'
  change ∀ᵐ x ∂μ,lineMax {u} f (T.symm (T x))=lineMax {u} g (T.symm (T x)) at H0
  filter_upwards [H0] with x hx
  rw [LinearEquiv.symm_apply_apply] at hx
  exact hx

lemma lineMax_as_singletons (S:Set V) (f:V→ℝ≥0∞) (x:V):
    lineMax S f x=⨆ u:S,lineMax {u.val} f x:=by simp_rw [lineMax_singleton];rfl

theorem actual_countable_axis_ae_invariant (μ:Measure V) [μ.IsAddHaarMeasure]
    {S:Set V} (hS:S.Countable) {f g:V→ℝ≥0∞} (hfg:f=ᵐ[μ]g):
    lineMax S f=ᵐ[μ]lineMax S g:=by
  letI :Countable S:=hS
  have H:∀ u:S,lineMax {u.val} f=ᵐ[μ]lineMax {u.val} g:=
    fun u=>actual_single_axis_ae_invariant μ u.val hfg
  filter_upwards [ae_all_iff.mpr H] with x hx
  rw [lineMax_as_singletons,lineMax_as_singletons]
  exact iSup_congr hx

theorem actual_lineMax_countable_aeMeasurable (μ:Measure V) [μ.IsAddHaarMeasure]
    {S:Set V} (hS:S.Countable) {f:V→ℝ≥0∞} (hf:AEMeasurable f μ):
    AEMeasurable (lineMax S f) μ:=by
  exact (actual_lineMax_countable_measurable S hS hf.measurable_mk).aemeasurable.congr
    (actual_countable_axis_ae_invariant μ hS hf.ae_eq_mk).symm

lemma lineMax_as_finite (S:Set V) (f:V→ℝ≥0∞) (x:V):
    lineMax S f x=⨆ W:Finset S,lineMax (↑(finiteAxes W):Set V) f x:=by
  classical
  apply le_antisymm
  · unfold lineMax
    apply iSup_le
    intro u
    apply iSup_le
    intro t
    let W:Finset S:={u}
    have hm:u.val∈finiteAxes W:=Finset.mem_map.mpr ⟨u,Finset.mem_singleton_self _,rfl⟩
    exact (lineAverage_le _ f x hm t.property).trans (le_iSup (fun W:Finset S=>lineMax (↑(finiteAxes W):Set V) f x) W)
  · exact iSup_le (fun W=>lineMax_mono (finiteAxes_subset W) _ _)

lemma ennreal_rpow_isup {I:Type*} (a:I→ℝ≥0∞) {p:ℝ} (hp:0<p):
    (⨆ i,a i)^p=⨆ i,(a i)^p:=by
  apply le_antisymm
  · let b:=⨆ i,a i^p
    have hi:∀ i,a i≤ b^p⁻¹:=by
      intro i
      exact (ENNReal.le_rpow_inv_iff hp).mpr (le_iSup (fun i=>a i^p) i)
    exact (ENNReal.le_rpow_inv_iff hp).mp (iSup_le hi)
  · exact iSup_le (fun i=>ENNReal.rpow_le_rpow (le_iSup a i) hp.le)

theorem actual_countable_strong_line (μ:Measure V) [μ.IsAddHaarMeasure]
    {S:Set V} (hS:S.Countable) {p C:ℝ}(hp:0<p) (hw:UniformStrongLine μ S p C):
    StrongEnergy (lineMax S) μ p C:=by
  classical
  letI :Countable S:=hS
  intro f hf hfE
  refine ⟨actual_lineMax_countable_aeMeasurable μ hS hf,?_⟩
  let F:Finset S→V→ℝ≥0∞:=fun W x=>lineMax (↑(finiteAxes W):Set V) f x^p
  have hF:∀ W,AEMeasurable (F W) μ:=fun W=>ENNReal.continuous_rpow_const.measurable.comp_aemeasurable
    (hw (finiteAxes W) (finiteAxes_subset W) f hf hfE).1
  have hD:Directed (·≤·) F:=by
    intro W Z
    exact ⟨W∪Z,fun x=>ENNReal.rpow_le_rpow (lineMax_mono (finiteAxes_mono Finset.subset_union_left) _ _) hp.le,
      fun x=>ENNReal.rpow_le_rpow (lineMax_mono (finiteAxes_mono Finset.subset_union_right) _ _) hp.le⟩
  have hEq:(fun x=>lineMax S f x^p)=(fun x=>⨆ W,F W x):=by
    funext x;rw [lineMax_as_finite,ennreal_rpow_isup _ hp]
  rw [hEq,lintegral_iSup_directed hF hD]
  exact iSup_le (fun W=>(hw (finiteAxes W) (finiteAxes_subset W) f hf hfE).2)
end
end Directional

end

/-! ## Directional.ActualAxisConjugation -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1800000
variable {V W:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [MeasurableSpace W] [BorelSpace W] [FiniteDimensional ℝ W]

theorem actual_lineAverage_conjugation (T:V≃ₗ[ℝ]W) (f:W→ℝ≥0∞) (x u:V) (t:ℝ):
    lineAverage (f∘T) x u t=lineAverage f (T x) (T u) t:=by
  unfold lineAverage
  simp only [Function.comp_apply,map_add,map_smul]

theorem actual_lineMax_conjugation (T:V≃ₗ[ℝ]W) (S:Set V) (f:W→ℝ≥0∞) (x:V):
    lineMax S (f∘T) x=lineMax (T '' S) f (T x):=by
  apply le_antisymm
  · apply iSup_le
    intro u
    apply iSup_le
    intro t
    rw [actual_lineAverage_conjugation]
    have hmem:T u.val∈Set.image (fun v=>T v) S:=⟨u.val,u.property,rfl⟩
    exact lineAverage_le _ _ _ hmem t.property
  · apply iSup_le
    intro u
    apply iSup_le
    intro t
    obtain ⟨v,hv,he⟩:=u.property
    rw [←he,←actual_lineAverage_conjugation]
    exact lineAverage_le _ _ _ hv t.property

/-- Under a general invertible linear coordinate change, the exact
centered line maximal energy inequality holds with precisely the same
constant; changes of Haar normalization cancel. -/
theorem actual_strong_line_conjugation
    (T:V≃ₗ[ℝ]W) (S:Set V) (μ:Measure V) (ν:Measure W)
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] {p C:ℝ}
    (h:StrongEnergy (lineMax (T '' S)) ν p C):
    StrongEnergy (lineMax S) μ p C:=by
  intro f hf hfE
  let L:=T.toContinuousLinearEquiv
  let e:=L.toHomeomorph.toMeasurableEquiv
  let ρ:Measure W:=μ.map L
  letI :ρ.IsAddHaarMeasure:=ContinuousLinearEquiv.isAddHaarMeasure_map L μ
  let c:=Measure.addHaarScalarFactor ρ ν
  have hc:0<c:=Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ρ ν
  have he:ρ=c•ν:=Measure.isAddLeftInvariant_eq_smul ρ ν
  let F:W→ℝ≥0∞:=fun y=>f (T.symm y)
  have hF':AEMeasurable F ρ:=by
    let G:W→ℝ≥0∞:=fun y=>hf.mk f (T.symm y)
    refine ⟨G,hf.measurable_mk.comp L.symm.continuous.measurable,?_⟩
    apply e.measurableEmbedding.ae_map_iff.mpr
    change ∀ᵐ x ∂μ,f (T.symm (T x))=hf.mk f (T.symm (T x))
    filter_upwards [hf.ae_eq_mk] with x hx
    rw [LinearEquiv.symm_apply_apply]
    exact hx
  have hF:AEMeasurable F ν:=by
    rw [he] at hF'
    exact (aemeasurable_smul_measure_iff (ENNReal.coe_ne_zero.mpr hc.ne')).mp hF'
  have hI (g:W→ℝ≥0∞):(∫⁻ y,g (T y) ∂μ)=(c:ℝ≥0∞)*(∫⁻ z,g z ∂ν):=by
    have H:=e.measurableEmbedding.lintegral_map (μ:=μ) g
    change (∫⁻ z,g z ∂ρ)=(∫⁻ y,g (T y) ∂μ) at H
    rw [he,lintegral_smul_measure] at H
    exact H.symm
  have hInt:(∫⁻ x,f x^p ∂μ)=(c:ℝ≥0∞)*(∫⁻ z,F z^p ∂ν):=by
    simpa only [F,LinearEquiv.symm_apply_apply] using (hI (fun z=>F z^p))
  have hFE:(∫⁻ z,F z^p ∂ν)≠⊤:=by
    intro hn
    apply hfE
    rw [hInt,hn,ENNReal.mul_top]
    exact ENNReal.coe_ne_zero.mpr hc.ne'
  obtain ⟨hM,hME⟩:=h F hF hFE
  let M:=lineMax (T '' S) F
  have hMF:lineMax S f=M∘T:=by
    have hId:F∘T=f:=funext (fun x=>by simp [F])
    funext x
    rw [←hId,actual_lineMax_conjugation]
    rfl
  have hMρ:AEMeasurable M ρ:=by
    rw [he];exact (aemeasurable_smul_measure_iff (ENNReal.coe_ne_zero.mpr hc.ne')).mpr hM
  refine ⟨?_,?_⟩
  · rw [hMF]
    exact hMρ.comp_measurable L.continuous.measurable
  · have hMI:(∫⁻ x,lineMax S f x^p ∂μ)=(c:ℝ≥0∞)*(∫⁻ z,M z^p ∂ν):=by
      simpa only [hMF,Function.comp_apply] using hI (fun z=>M z^p)
    rw [hMI,hInt]
    let A:=ENNReal.ofReal (C^p)
    change (c:ℝ≥0∞)*(∫⁻ z,M z^p ∂ν) ≤ A*((c:ℝ≥0∞)*(∫⁻ z,F z^p ∂ν))
    rw [←mul_assoc,mul_comm A (c:ℝ≥0∞),mul_assoc]
    exact mul_le_mul_right hME _
end
end Directional

end

/-! ## Directional.ActualTubeGeometry -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Metric Bornology Real
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise
noncomputable section
set_option maxHeartbeats 1800000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

lemma axialParam_abs_mul_norm_le {v:V} (hv:v≠0) (x:V):
    |axialParam v x| *‖v‖≤‖x‖:=by
  have h:=norm_pos_iff.mpr hv
  unfold axialParam
  rw [abs_div,abs_of_nonneg (sq_nonneg ‖v‖),div_mul_eq_mul_div,
    mul_div_assoc,show ‖v‖/‖v‖^2=‖v‖⁻¹ by field_simp <;> ring]
  rw [←div_eq_mul_inv,div_le_iff₀ h]
  exact (abs_real_inner_le_norm _ _).trans_eq (mul_comm _ _)

lemma transversePart_norm_le_twice {v:V} (hv:v≠0) (x:V):
    ‖transversePart v x‖≤2*‖x‖:=by
  unfold transversePart
  calc
    ‖x-axialParam v x•v‖ ≤ ‖x‖+‖axialParam v x•v‖:=norm_sub_le _ _
    _ ≤ ‖x‖+‖x‖:=by rw [norm_smul,Real.norm_eq_abs];gcongr;exact axialParam_abs_mul_norm_le hv x
    _=_:=by ring

lemma axialParam_scale_axis {v:V} {k:ℝ}(hk:0<k)(x:V):
    axialParam (k•v) x=axialParam v x/k:=by
  by_cases hv:v=0
  · simp [hv,axialParam]
  · unfold axialParam
    rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    field_simp [hk.ne',norm_ne_zero_iff.mpr hv] <;> ring

lemma transversePart_scale_axis {v:V} {k:ℝ}(hk:0<k)(x:V):
    transversePart (k•v) x=transversePart v x:=by
  unfold transversePart
  rw [axialParam_scale_axis hk,smul_smul,div_mul_cancel₀ _ hk.ne']

lemma axialParam_scale_input (v x:V) (k:ℝ):
    axialParam v (k•x)=k*axialParam v x:=by
  unfold axialParam
  rw [real_inner_smul_right]
  ring

lemma transversePart_scale_input (v x:V) (k:ℝ):
    transversePart v (k•x)=k•transversePart v x:=by
  unfold transversePart
  rw [axialParam_scale_input,smul_sub,smul_smul]

lemma tube_dilate_axis_set (c v:V) (r:ℝ) {k:ℝ}(hk:0<k):
    circularTube c (k•v) (k*r) 1=circularTube c v (k*r) k:=by
  ext x
  change (|axialParam (k•v) (x-c)|≤1/2∧‖transversePart (k•v) (x-c)‖≤ k*r)↔
    (|axialParam v (x-c)|≤ k/2∧‖transversePart v (x-c)‖≤ k*r)
  rw [axialParam_scale_axis hk,transversePart_scale_axis hk,abs_div,abs_of_pos hk,div_le_iff₀ hk]
  ring_nf

lemma tube_dilate_center_zero (v:V) (r:ℝ) {k:ℝ}(hk:0<k):
    circularTube (0:V) (k•v) (k*r) 1=k•circularTube (0:V) v r 1:=by
  ext x
  constructor
  · intro hx
    rw [tube_dilate_axis_set _ _ _ hk] at hx
    change |axialParam v (x-0)|≤ k/2∧‖transversePart v (x-0)‖≤ k*r at hx
    simp only [sub_zero] at hx
    refine Set.mem_smul_set.mpr ⟨k⁻¹•x,?_,?_⟩
    · change |axialParam v (k⁻¹•x-0)|≤1/2∧‖transversePart v (k⁻¹•x-0)‖≤ r
      have hxi:0<k⁻¹:=inv_pos.mpr hk
      rw [sub_zero,axialParam_scale_input,transversePart_scale_input,abs_mul,abs_of_pos hxi,
        norm_smul,Real.norm_eq_abs,abs_of_pos hxi]
      constructor
      · apply le_trans (mul_le_mul_of_nonneg_left hx.1 hxi.le)
        field_simp [hk.ne'] <;> norm_num
      · apply le_trans (mul_le_mul_of_nonneg_left hx.2 hxi.le)
        field_simp [hk.ne'] <;> norm_num
    · rw [smul_smul,mul_inv_cancel₀ hk.ne',one_smul]
  · intro hx
    obtain ⟨y,hy,rfl⟩:=Set.mem_smul_set.mp hx
    change |axialParam v (y-0)|≤1/2∧‖transversePart v (y-0)‖≤ r at hy
    simp only [sub_zero] at hy
    rw [tube_dilate_axis_set _ _ _ hk]
    change |axialParam v (k•y-0)|≤ k/2∧‖transversePart v (k•y-0)‖≤ k*r
    rw [sub_zero,axialParam_scale_input,transversePart_scale_input,abs_mul,abs_of_pos hk,
      norm_smul,Real.norm_eq_abs,abs_of_pos hk]
    exact ⟨(mul_le_mul_of_nonneg_left hy.1 hk.le).trans_eq (by ring),
      mul_le_mul_of_nonneg_left hy.2 hk.le⟩

theorem tube_dilate_volume (μ:Measure V) [μ.IsAddHaarMeasure] (c v:V) (r:ℝ)
    {k:ℝ}(hk:0<k):
    μ (circularTube c (k•v) (k*r) 1)=ENNReal.ofReal (k^Module.finrank ℝ V)*μ (circularTube c v r 1):=by
  rw [tube_center_measure μ c,tube_center_measure μ c,tube_dilate_center_zero v r hk,
    Measure.addHaar_smul_of_nonneg μ hk.le]

lemma ball_subset_axial_tube {c v:V}(hv:v≠0){r:ℝ}(hr:0<r):
    ball c (r/2)⊆circularTube c v r (r/‖v‖):=by
  intro x hx
  have h:=norm_pos_iff.mpr hv
  rw [mem_ball,dist_eq_norm] at hx
  refine ⟨?_,?_⟩
  · -- axial component is at most norm of the displacement
    have hA:=axialParam_abs_mul_norm_le hv (x-c)
    have hR: r / ‖v‖ / 2 * ‖v‖=r/2:=by field_simp <;> ring
    exact (mul_le_mul_iff_of_pos_right h).mp (hA.trans (hx.le.trans_eq hR.symm))
  · linarith [transversePart_norm_le_twice hv (x-c)]

lemma tube_proper_volume_nonzero (μ:Measure V)[μ.IsAddHaarMeasure] {P:ActualTube V}(hP:tubeProper P):
    μ (P.set 1)≠0:=by
  have hv:norm (P.displacement)≠0:=hP.1.ne'
  have hb:=ball_subset_axial_tube (c:=P.center) (norm_ne_zero_iff.mp hv) hP.2.1
  have hsub:circularTube P.center P.displacement P.radius (P.radius/‖P.displacement‖)⊆P.set 1:=by
    intro x hx
    exact ⟨hx.1.trans (div_le_div_of_nonneg_right ((div_le_iff₀ hP.1).mpr (by simpa using hP.2.2)) (by norm_num)),hx.2⟩
  have hball:0<μ (ball P.center (P.radius/2)):=measure_ball_pos μ _ (by linarith [hP.2.1])
  exact (hball.trans_le (measure_mono (hb.trans hsub))).ne'

lemma tube_proper_volume_finite (μ:Measure V)[μ.IsAddHaarMeasure] (P:ActualTube V):
    μ (P.set 1)≠⊤:=((circularTube_bounded _ _ _ _).measure_lt_top (μ:=μ)).ne

end
end Directional

end

/-! ## Directional.ActualTubeMeasurable -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

lemma tubeAvg_mul_vol (μ:Measure V)[μ.IsAddHaarMeasure] (f:V→ℝ≥0∞)
    {P:ActualTube V}(hP:tubeProper P):
    tubeAverage μ f P*μ (P.set 1)=∫⁻ y in P.set 1,f y ∂μ:=by
  unfold tubeAverage
  rw [←ENNReal.div_eq_inv_mul]
  exact ENNReal.div_mul_cancel (tube_proper_volume_nonzero μ hP) (tube_proper_volume_finite μ P)

lemma lt_tubeAverage_iff (μ:Measure V)[μ.IsAddHaarMeasure] (f:V→ℝ≥0∞)
    {P:ActualTube V}(hP:tubeProper P){a:ℝ≥0∞}:
    a<tubeAverage μ f P↔a*μ (P.set 1)<∫⁻ y in P.set 1,f y ∂μ:=by
  rw [←tubeAvg_mul_vol μ f hP]
  exact (ENNReal.mul_lt_mul_iff_left (tube_proper_volume_nonzero μ hP) (tube_proper_volume_finite μ P)).symm

def expandedTube (P:ActualTube V) (k:ℝ):ActualTube V:=⟨P.center,k•P.displacement,k*P.radius⟩
lemma expandedTube_proper {P:ActualTube V}(hP:tubeProper P){k:ℝ}(hk:0<k):
    tubeProper (expandedTube P k):=by
  unfold tubeProper expandedTube
  simp only [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
  exact ⟨mul_pos hk hP.1,mul_pos hk hP.2.1,mul_le_mul_of_nonneg_left hP.2.2 hk.le⟩

lemma expandedTube_strict {P:ActualTube V}(hP:tubeProper P){k:ℝ}(hk:1<k):
    P.set 1⊆strictTube P.center (k•P.displacement) (k*P.radius) 1:=by
  intro x hx
  have hk0:0<k:=by linarith
  change |axialParam (k•P.displacement) (x-P.center)|<1/2 ∧
    ‖transversePart (k•P.displacement) (x-P.center)‖<k*P.radius
  rw [axialParam_scale_axis hk0,transversePart_scale_axis hk0,abs_div,abs_of_pos hk0,div_lt_iff₀ hk0]
  exact ⟨hx.1.trans_lt (by linarith),hx.2.trans_lt (by nlinarith [hP.2.1])⟩

/-- All superlevel sets are open: enlargement preserves actual tubes and axes,
and its exact volume factor tends to one. Valid even for arbitrary
nonnegative inputs with infinite local integrals. -/
theorem actual_tubeMax_lowerSemicontinuous (μ:Measure V)[μ.IsAddHaarMeasure]
    (S:Set V) (f:V→ℝ≥0∞):LowerSemicontinuous (tubeMax μ S f):=by
  intro x a hx
  obtain ⟨P,hL⟩:=lt_iSup_iff.mp hx
  have hP:tubeProper P.val:=P.property.1
  have hB:= (lt_tubeAverage_iff μ f hP).mp hL
  have hAfin:a≠⊤:=ne_top_of_lt hL
  let C:=μ (P.val.set 1)
  have hCfin:C≠⊤:=tube_proper_volume_finite μ P.val
  have hcont:ContinuousAt (fun k:ℝ=>a*(ENNReal.ofReal (k^Module.finrank ℝ V)*C)) 1:=by
    exact (ENNReal.continuous_const_mul hAfin).continuousAt.comp
      ((ENNReal.continuous_mul_const hCfin).continuousAt.comp
        (ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_id.pow _)))
  have hV:a*(ENNReal.ofReal ((1:ℝ)^Module.finrank ℝ V)*C)<∫⁻ y in P.val.set 1,f y ∂μ:=by
    simpa only [one_pow,ENNReal.ofReal_one,one_mul] using hB
  have he:∀ᶠ k:ℝ in 𝓝 1,a*(ENNReal.ofReal (k^Module.finrank ℝ V)*C)<∫⁻ y in P.val.set 1,f y ∂μ:=
    hcont.eventually (Iio_mem_nhds hV)
  obtain ⟨k,hkV,hk⟩:=((he.filter_mono (nhdsWithin_le_nhds:𝓝[>] (1:ℝ)≤𝓝 1)).and
    (self_mem_nhdsWithin:∀ᶠ k:ℝ in 𝓝[>] 1,1<k)).exists
  have hk0:0<k:=by linarith
  let Q:=expandedTube P.val k
  have hQ:tubeProper Q:=expandedTube_proper hP hk0
  have hsub:P.val.set 1⊆Q.set 1:=(expandedTube_strict hP hk).trans (strictTube_subset _ _ _ _)
  have hA:axisAllowed S Q.displacement:=by
    obtain ⟨u,hu,b,hb,hbe⟩:=P.property.2.1
    exact ⟨u,hu,k*b,mul_ne_zero hk0.ne' hb,by change k•P.val.displacement=(k*b)•u;rw [hbe,smul_smul]⟩
  have hQV:μ (Q.set 1)=ENNReal.ofReal (k^Module.finrank ℝ V)*C:=
    tube_dilate_volume μ _ _ _ hk0
  have hQt:a<tubeAverage μ f Q:=
    (lt_tubeAverage_iff μ f hQ).mpr ((hQV.symm ▸ hkV).trans_le (lintegral_mono_set hsub))
  have hN:strictTube Q.center Q.displacement Q.radius 1∈𝓝 x:=
    (strictTube_open _ _ _ _).mem_nhds (expandedTube_strict hP hk P.property.2.2)
  filter_upwards [hN] with y hy
  let T:{R:ActualTube V//tubeProper R ∧ axisAllowed S R.displacement ∧ y∈R.set 1}:=
    ⟨Q,hQ,hA,strictTube_subset _ _ _ _ hy⟩
  exact hQt.trans_le (le_iSup (fun R:{R:ActualTube V//tubeProper R ∧ axisAllowed S R.displacement ∧ y∈R.set 1}=>tubeAverage μ f R.val) T)

theorem actual_tubeMax_measurable (μ:Measure V)[μ.IsAddHaarMeasure] (S:Set V) (f:V→ℝ≥0∞):
    Measurable (tubeMax μ S f):=(actual_tubeMax_lowerSemicontinuous μ S f).measurable

theorem actual_tubeMax_ae_invariant (μ:Measure V) (S:Set V) {f g:V→ℝ≥0∞}(hfg:f=ᵐ[μ]g):
    tubeMax μ S f=tubeMax μ S g:=by
  funext x;unfold tubeMax
  apply iSup_congr
  intro P
  unfold tubeAverage
  rw [lintegral_congr_ae (ae_restrict_of_ae hfg)]

theorem actual_ballMax_ae_invariant {d:ℕ}(f g:EVec d→ℝ≥0∞)(hfg:f=ᵐ[volume]g):
    R136.posMax 0 f=R136.posMax 0 g:=by
  funext x
  unfold R136.posMax R136.posApertureAvg
  apply iSup_congr;intro r
  apply iSup_congr;intro y
  split_ifs
  · unfold R136.posBallAvg
    rw [lintegral_congr_ae (ae_restrict_of_ae hfg)]
  · rfl

theorem actual_ball_strong_ae {d:ℕ}[Nonempty (Fin d)] (f:EVec d→ℝ≥0∞)
    (hf:AEMeasurable f volume){p:ℝ}(hp:1<p):
    (∫⁻ x,(R136.posMax 0 f x)^p)≤ ballStrongC d 0 p*(∫⁻ x,f x^p):=by
  rw [actual_ballMax_ae_invariant f (hf.mk f) hf.ae_eq_mk]
  have hI:(∫⁻ x,f x^p)=(∫⁻ x,hf.mk f x^p):=lintegral_congr_ae (hf.ae_eq_mk.fun_comp (fun t=>t^p))
  rw [hI]
  exact actual_ball_strong_measurable _ hf.measurable_mk (by norm_num) hp
end
end Directional

end

/-! ## Directional.ActualTubeSlices -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

def tubeSliceCenter (P:ActualTube V) (x y:V) (b:ℝ):ℝ:=
  b*(axialParam P.displacement (y-P.center)-axialParam P.displacement (x-P.center))
def tubeSliceRadius (P:ActualTube V) (b:ℝ):ℝ:=|b| * P.radius/‖P.displacement‖
def tubeSlice (P:ActualTube V) (x y:V) (b:ℝ):Set ℝ:=
  Icc (tubeSliceCenter P x y b-tubeSliceRadius P b) (tubeSliceCenter P x y b+tubeSliceRadius P b)

lemma tubeSliceRadius_pos {P:ActualTube V}(hP:tubeProper P){b:ℝ}(hb:b≠0):0<tubeSliceRadius P b:=
  div_pos (mul_pos (abs_pos.mpr hb) hP.2.1) hP.1

lemma tubeSliceRadius_le {P:ActualTube V}(hP:tubeProper P)(b:ℝ):
    tubeSliceRadius P b≤|b|:=by
  unfold tubeSliceRadius
  exact (div_le_iff₀ hP.1).mpr (mul_le_mul_of_nonneg_left hP.2.2 (abs_nonneg b))

lemma tubeSliceCenter_le {P:ActualTube V}{x y:V}(hx:x∈P.set 1)(hy:y∈P.set 1)(b:ℝ):
    |tubeSliceCenter P x y b|≤|b|:=by
  unfold tubeSliceCenter
  rw [abs_mul]
  have h1:=abs_sub (axialParam P.displacement (y-P.center)) (axialParam P.displacement (x-P.center))
  have h2:|axialParam P.displacement (y-P.center)|+|axialParam P.displacement (x-P.center)|≤1:=by
    linarith [hx.1,hy.1]
  calc
    _≤|b| * 1:=mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg b)
    _=_:=mul_one _

lemma tubeSlice_subset_time {P:ActualTube V}(hP:tubeProper P){x y:V}(hx:x∈P.set 1)(hy:y∈P.set 1)(b:ℝ):
    tubeSlice P x y b⊆Icc (-(2*|b|)) (2*|b|):=by
  intro s hs
  have hc:=abs_le.mp (tubeSliceCenter_le hx hy b)
  have hr:=tubeSliceRadius_le hP b
  change tubeSliceCenter P x y b-tubeSliceRadius P b≤ s∧s≤ tubeSliceCenter P x y b+tubeSliceRadius P b at hs
  exact ⟨by linarith [hc.1,hr,hs.1],by linarith [hc.2,hr,hs.2]⟩

lemma tubeSlice_volume {P:ActualTube V}(hP:tubeProper P){b:ℝ}(hb:b≠0)(x y:V):
    (volume:Measure ℝ) (tubeSlice P x y b)=ENNReal.ofReal (2*tubeSliceRadius P b):=by
  unfold tubeSlice
  rw [Real.volume_Icc]
  congr 1
  ring

/-- The actual balls covering a given point of a circular tube include
all times in the true interval of length 2b*r/L. -/
lemma tubeSlice_ball {P:ActualTube V}(hP:tubeProper P){x y u:V}(hx:x∈P.set 1)(hy:y∈P.set 1)
    {b:ℝ}(hb:b≠0)(hbv:P.displacement=b•u){s:ℝ}(hs:s∈tubeSlice P x y b):
    y∈ball (x+s•u) (4*P.radius):=by
  let v:=P.displacement
  let a:=axialParam v (y-P.center)-axialParam v (x-P.center)
  have hA:|s-b*a|≤ tubeSliceRadius P b:=by
    change b*a-tubeSliceRadius P b≤ s∧s≤ b*a+tubeSliceRadius P b at hs
    exact abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have hB:|a-s/b| *‖v‖≤ P.radius:=by
    have hL:0<‖v‖:=hP.1
    have hbA:0 < |b| :=abs_pos.mpr hb
    have he:a-s/b=-(s-b*a)/b:=by field_simp <;> ring
    rw [he,abs_div,abs_neg]
    calc
      _≤(tubeSliceRadius P b/|b|)*‖v‖:=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA hbA.le) hL.le
      _=P.radius:=by unfold tubeSliceRadius v;field_simp [hP.1.ne',hbA.ne'] <;> ring
  have hsV:s•u=(s/b)•v:=by
    change s•u=(s/b)•P.displacement
    rw [hbv,smul_smul,div_mul_cancel₀ _ hb]
  have hdiff:y-(x+s•u)=(a-s/b)•v+(transversePart v (y-P.center)-transversePart v (x-P.center)):=by
    rw [hsV]
    unfold transversePart a
    rw [sub_smul,sub_smul]
    abel
  rw [mem_ball,dist_eq_norm,hdiff]
  have htrans:‖transversePart v (y-P.center)-transversePart v (x-P.center)‖≤2*P.radius:=
    (norm_sub_le _ _).trans (by linarith [hx.2,hy.2])
  have hnorm:=norm_add_le ((a-s/b)•v) (transversePart v (y-P.center)-transversePart v (x-P.center))
  rw [norm_smul,Real.norm_eq_abs] at hnorm
  exact hnorm.trans_lt (by linarith [hB,htrans,hP.2.1])

lemma tube_volume_bound {d:ℕ}(P:ActualTube (EVec d))(hP:tubeProper P):
    ENNReal.ofReal (P.radius/‖P.displacement‖)*volume (P.set 1)≥volume (ball P.center (P.radius/2)):=by
  have hsub:=ball_subset_axial_tube (c:=P.center) (norm_ne_zero_iff.mp hP.1.ne') hP.2.1
  have h:=measure_mono (μ:=volume) hsub
  rwa [actual_tube_volume_scaling volume (norm_ne_zero_iff.mp hP.1.ne') P.radius
      (div_nonneg hP.2.1.le hP.1.le)] at h
end
end Directional

end

/-! ## Directional.ActualTubeComparison -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000

/-- Tonelli on the actual time and physical space, rather than a
sample discretization of the cylinder. -/
lemma tube_time_energy {d:ℕ} (P:ActualTube (EVec d))(hP:tubeProper P)
    (f:EVec d→ℝ≥0∞)(hf:Measurable f) {x u:EVec d}(hx:x∈P.set 1)
    {b:ℝ}(hb:b≠0)(hbv:P.displacement=b•u):
    ENNReal.ofReal (2*tubeSliceRadius P b)*(∫⁻ y in P.set 1,f y)≤
      volume (ball P.center (4*P.radius))*(∫⁻ s in Icc (-(2*|b|)) (2*|b|),R136.posMax 0 f (x+s•u)):=by
  classical
  let I:=Icc (-(2*|b|)) (2*|b|)
  let Q:=P.set 1
  let μ:Measure ℝ:=volume.restrict I
  let ν:Measure (EVec d):=volume.restrict Q
  let R:=4*P.radius
  have hR:0<R:=by dsimp [R];linarith [hP.2.1]
  let B:ℝ≥0∞:=volume (ball P.center R)
  let K:ℝ×EVec d→ℝ≥0∞:=fun z=> if z.2∈ball (x+z.1•u) R then f z.2 else 0
  have hK:Measurable K:=by
    have hm:MeasurableSet {z:ℝ×EVec d|z.2∈ball (x+z.1•u) R}:=
      (isOpen_lt (continuous_snd.dist (continuous_const.add (continuous_fst.smul continuous_const))) continuous_const).measurableSet
    change Measurable ({z:ℝ×EVec d|z.2∈ball (x+z.1•u) R}.indicator (f∘Prod.snd))
    exact (hf.comp measurable_snd).indicator hm
  have hSlice (y:EVec d)(hy:y∈Q):
      ENNReal.ofReal (2*tubeSliceRadius P b)*f y≤∫⁻ s,K (s,y) ∂μ:=by
    have hsub:=tubeSlice_subset_time hP hx hy b
    -- integrate a constant on this genuine interval
    have hE:(∫⁻ s in tubeSlice P x y b,K (s,y))=f y*volume (tubeSlice P x y b):=by
      calc
        _=∫⁻ s in tubeSlice P x y b,f y:=by
          apply lintegral_congr_ae
          filter_upwards [ae_restrict_mem (measurableSet_Icc:MeasurableSet (tubeSlice P x y b))] with s hs
          exact if_pos (tubeSlice_ball hP hx hy hb hbv hs)
        _=_:=by rw [lintegral_const,Measure.restrict_apply_univ]
    calc
      _=∫⁻ s in tubeSlice P x y b,K (s,y):=by rw [hE,tubeSlice_volume hP hb,mul_comm]
      _≤_:=lintegral_mono_set hsub
  have hX:(∫⁻ y,ENNReal.ofReal (2*tubeSliceRadius P b)*f y ∂ν)≤
      ∫⁻ y,∫⁻ s,K (s,y) ∂μ ∂ν:=by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet Q from (circularTube_closed _ _ _ _).measurableSet)] with y hy
    exact hSlice y hy
  rw [lintegral_const_mul _ hf] at hX
  have hSwap:(∫⁻ y,∫⁻ s,K (s,y) ∂μ ∂ν)=(∫⁻ s,∫⁻ y,K (s,y) ∂ν ∂μ):=by
    rw [←lintegral_prod_symm' K hK,lintegral_prod _ hK.aemeasurable]
  rw [hSwap] at hX
  have hU (s:ℝ):(∫⁻ y,K (s,y) ∂ν)≤ B*R136.posMax 0 f (x+s•u):=by
    let z:=x+s•u
    have hvol:volume (ball z R)=B:=by
      change volume (ball z R)=volume (ball P.center R)
      rw [Measure.addHaar_ball_center volume z,Measure.addHaar_ball_center volume P.center]
    have hYZ:(∫⁻ y,K (s,y) ∂ν)≤∫⁻ y in ball z R,f y:=by
      change (∫⁻ y in Q,(ball z R).indicator f y)≤_
      rw [←lintegral_indicator (measurableSet_ball:MeasurableSet (ball z R))]
      exact lintegral_mono' Measure.restrict_le_self le_rfl
    calc
      _≤∫⁻ y in ball z R,f y:=hYZ
      _=B*R136.posBallAvg f z R:=by rw [←hvol,mul_comm,R136.posAvg_mul_vol f z hR]
      _≤_:=mul_le_mul_right (R136.posAvg_le_max hR (by change dist z z≤0*R; simp)) _
  have hI:(∫⁻ s,∫⁻ y,K (s,y) ∂ν ∂μ)≤∫⁻ s,B*R136.posMax 0 f (x+s•u) ∂μ:=
    lintegral_mono hU
  have hd:0<d:=by
    by_contra hd
    have he:d=0:=Nat.eq_zero_of_not_pos hd
    subst d
    exact (norm_ne_zero_iff.mp hP.1.ne') (Subsingleton.elim _ _)
  letI :Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  have hMm:Measurable (fun s:ℝ=>R136.posMax 0 f (x+s•u)):=
    (R136.posMax_measurable (by norm_num:0≤(0:ℝ)) f).comp
      (continuous_const.add (continuous_id.smul continuous_const)).measurable
  rw [lintegral_const_mul _ hMm] at hI
  exact hX.trans hI

def tubeComparisonC (d:ℕ):ℝ≥0∞:=ENNReal.ofReal (2*(8:ℝ)^d)

lemma tube_average_compare {d:ℕ} (P:ActualTube (EVec d))(hP:tubeProper P)
    (f:EVec d→ℝ≥0∞)(hf:Measurable f) {x u:EVec d}(hx:x∈P.set 1)
    {b:ℝ}(hb:b≠0)(hbv:P.displacement=b•u):
    tubeAverage volume f P≤ tubeComparisonC d*lineAverage (R136.posMax 0 f) x u (2*|b|):=by
  let T:=volume (P.set 1)
  have hT0:T≠0:=tube_proper_volume_nonzero volume hP
  have hTf:T≠⊤:=tube_proper_volume_finite volume P
  let E:=ENNReal.ofReal (2*tubeSliceRadius P b)
  have hE0:E≠0:=(ENNReal.ofReal_pos.mpr (by linarith [tubeSliceRadius_pos hP hb])).ne'
  have hEf:E≠⊤:=ENNReal.ofReal_ne_top
  let A:=ENNReal.ofReal (4*|b|)
  let B:=ENNReal.ofReal ((8:ℝ)^d)
  let α:=ENNReal.ofReal (P.radius/‖P.displacement‖)
  let M:=lineAverage (R136.posMax 0 f) x u (2*|b|)
  have hBvol:volume (ball P.center (4*P.radius))≤ B*α*T:=by
    have hf:=Measure.addHaar_ball_mul_of_pos volume P.center (by norm_num:0<(8:ℝ)) (P.radius/2)
    rw [show (8:ℝ)*(P.radius/2)=4*P.radius by ring,
      finrank_euclideanSpace_fin] at hf
    rw [hf,mul_assoc,←Measure.addHaar_ball_center volume P.center]
    exact mul_le_mul_right (tube_volume_bound P hP) B
  have hM:M*A=∫⁻ s in Icc (-(2*|b|)) (2*|b|),R136.posMax 0 f (x+s•u):=by
    unfold M lineAverage
    rw [show (2:ℝ)*(2*|b|)=4*|b| by ring,←ENNReal.div_eq_inv_mul]
    exact ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (mul_pos (by norm_num) (abs_pos.mpr hb))).ne' ENNReal.ofReal_ne_top
  have hEA:E*tubeComparisonC d=B*α*A:=by
    have hpos:0≤2*tubeSliceRadius P b:=mul_nonneg (by norm_num) (tubeSliceRadius_pos hP hb).le
    have hα:0≤ P.radius/‖P.displacement‖:=div_nonneg hP.2.1.le hP.1.le
    unfold E tubeComparisonC B α A
    rw [←ENNReal.ofReal_mul hpos,←ENNReal.ofReal_mul (by positivity:(0:ℝ)≤8^d),
      ←ENNReal.ofReal_mul (mul_nonneg (by positivity:(0:ℝ)≤8^d) hα)]
    unfold tubeSliceRadius
    congr 1
    ring
  have H:=tube_time_energy P hP f hf hx hb hbv
  change E*(∫⁻ y in P.set 1,f y)≤_ at H
  rw [←tubeAvg_mul_vol volume f hP,←hM] at H
  have hcalc:E*(tubeAverage volume f P*T)≤(B*α*T)*(M*A):=
    H.trans (mul_le_mul_left hBvol _)
  have h1:(E*T)*tubeAverage volume f P=E*(tubeAverage volume f P*T):=by ac_rfl
  have h2:(B*α*T)*(M*A)=(E*T)*(tubeComparisonC d*M):=by
    calc
      _=(B*α*A)*(T*M):=by ac_rfl
      _=_:=by rw [←hEA];ac_rfl
  rw [←h1,h2] at hcalc
  exact (ENNReal.mul_le_mul_iff_right (mul_ne_zero hE0 hT0) (ENNReal.mul_ne_top hEf hTf)).mp hcalc

/-- Literal line-to-cylinder lemma on true circular tubes with a
dimension-only finite constant, for all nonnegative data. -/
theorem actual_line_to_tube {d:ℕ} (S:Set (EVec d)) (f:EVec d→ℝ≥0∞)(hf:AEMeasurable f volume):
    ∀ x,tubeMax volume S f x≤ tubeComparisonC d*lineMax S (R136.posMax 0 f) x:=by
  let g:=hf.mk f
  rw [actual_tubeMax_ae_invariant volume S hf.ae_eq_mk,
    actual_ballMax_ae_invariant f g hf.ae_eq_mk]
  intro x
  apply iSup_le
  intro P
  obtain ⟨u,hu,b,hb,hbv⟩:=P.property.2.1
  exact (tube_average_compare P.val P.property.1 g hf.measurable_mk P.property.2.2 hb hbv).trans
    (mul_le_mul_right (lineAverage_le S _ x hu (mul_pos (by norm_num) (abs_pos.mpr hb))) _)
end
end Directional

end

/-! ## Directional.ActualTubeStrong -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter Metric Real
open scoped ENNReal NNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000

def tubeStrongC (d:ℕ)(p C:ℝ):ℝ:=(2*(8:ℝ)^d)*C*((ballStrongC d 0 p).toReal)^(p⁻¹)

lemma ballStrongC_finite (d:ℕ)(p:ℝ):ballStrongC d 0 p≠⊤:=ENNReal.ofReal_ne_top

lemma tubeStrongC_power {d:ℕ}{p C:ℝ}(hp:0<p)(hC:0≤ C):
    ENNReal.ofReal ((tubeStrongC d p C)^p)=
      (tubeComparisonC d)^p * ENNReal.ofReal (C^p)*ballStrongC d 0 p:=by
  unfold tubeStrongC tubeComparisonC
  rw [Real.mul_rpow (mul_nonneg (by positivity) hC) (Real.rpow_nonneg ENNReal.toReal_nonneg _),
    Real.mul_rpow (by positivity) hC,
    Real.rpow_inv_rpow ENNReal.toReal_nonneg hp.ne',
    ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hC _)),
    ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
    ENNReal.ofReal_toReal (ballStrongC_finite d p),
    ←ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le]

/-- The actual strong line bound gives the actual uncentered circular
tube bound for each p>1, on all AE measurable inputs. -/
theorem actual_strong_tube_of_line {d:ℕ}[Nonempty (Fin d)] (S:Set (EVec d))
    {p C:ℝ}(hp:1<p)(hC:0≤ C)(hs:StrongEnergy (lineMax S) volume p C):
    StrongEnergy (tubeMax volume S) volume p (tubeStrongC d p C):=by
  intro f hf hfE
  let g:=R136.posMax 0 f
  have hg:Measurable g:=R136.posMax_measurable (by norm_num) f
  have hgE:(∫⁻ x,g x^p)≤ ballStrongC d 0 p*(∫⁻ x,f x^p):=actual_ball_strong_ae f hf hp
  have hgfin:(∫⁻ x,g x^p)≠⊤:=
    (hgE.trans_lt (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ballStrongC_finite d p)) (lt_top_iff_ne_top.mpr hfE))).ne
  obtain ⟨hM,hME⟩:=hs g hg.aemeasurable hgfin
  refine ⟨(actual_tubeMax_measurable volume S f).aemeasurable,?_⟩
  have hp0:0<p:=by linarith
  have hT:=actual_line_to_tube S f hf
  have hpow:∀ x,(tubeMax volume S f x)^p ≤ (tubeComparisonC d)^p * (lineMax S g x)^p:=by
    intro x
    rw [←ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact ENNReal.rpow_le_rpow (hT x) hp0.le
  rw [tubeStrongC_power hp0 hC]
  calc
    _≤∫⁻ x,(tubeComparisonC d)^p * (lineMax S g x)^p:=lintegral_mono hpow
    _=(tubeComparisonC d)^p * (∫⁻ x,(lineMax S g x)^p):=
      lintegral_const_mul'' _ (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hM)
    _≤(tubeComparisonC d)^p*(ENNReal.ofReal (C^p)*(∫⁻ x,g x^p)):=
      mul_le_mul_right hME _
    _≤(tubeComparisonC d)^p*(ENNReal.ofReal (C^p)*(ballStrongC d 0 p*(∫⁻ x,f x^p))):=
      mul_le_mul_right (mul_le_mul_right hgE _) _
    _=_:=by ac_rfl
end
end Directional

end

/-! ## Directional.ScalarTree -/

@[expose] public section
namespace Directional
open Set
open scoped BigOperators ENNReal
noncomputable section
set_option maxHeartbeats 1800000

def scalarBand (a b η i:ℝ) (S:Set ℝ):Set ℝ:=
  {u|u∈S ∧ |a*u+b-i| ≤ η}
def ScalarTree (η:ℝ):ℕ→Set ℝ→Prop
  | 0,S =>S.Nonempty
  | n+1,S =>∃ a b:ℝ,ScalarTree η n (scalarBand a b η 0 S) ∧ ScalarTree η n (scalarBand a b η 1 S)

def scalarLift (S:Set ℝ):Set (ℝ×ℝ):=(fun x:ℝ=>((1:ℝ),x)) '' S
def scalarH:Form (ℝ×ℝ):=LinearMap.fst ℝ ℝ ℝ
def scalarL:Form (ℝ×ℝ):=LinearMap.snd ℝ ℝ ℝ

lemma scalarForm_eval (l:Form (ℝ×ℝ)) (u:ℝ):l (1,u)=l (0,1)*u+l (1,0):=by
  have h:(1,u)=u•((0:ℝ),(1:ℝ))+((1:ℝ),(0:ℝ)):=by ext <;> simp
  rw [h,map_add,map_smul,smul_eq_mul,mul_comm]
lemma lift_band (l:Form (ℝ×ℝ)) (η i:ℝ) (S:Set ℝ):
    band scalarH l η i (scalarLift S)=scalarLift (scalarBand (l (0,1)) (l (1,0)) η i S):=by
  ext v;constructor
  · rintro ⟨⟨u,hu,rfl⟩,hH,hl⟩
    refine ⟨u,⟨hu,?_⟩,rfl⟩
    change |l (1,u)/1-i| ≤ η at hl
    rw [div_one,scalarForm_eval] at hl
    exact hl
  · rintro ⟨u,hu,rfl⟩
    refine ⟨⟨u,hu.1,rfl⟩,one_ne_zero,?_⟩
    change |l (1,u)/1-i| ≤ η
    rw [div_one,scalarForm_eval]
    exact hu.2

/-- Exact scalar fixed-observation tree is the true affine chart tree
on (1,u), without restricting the numerator from vertex to vertex. -/
theorem scalarTree_iff_projective (η:ℝ) (n:ℕ) (S:Set ℝ):
    ScalarTree η n S↔HasTree scalarH η n (scalarLift S):=by
  induction n generalizing S with
  |zero=>
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨(1,u),⟨u,hu,rfl⟩,one_ne_zero⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,_⟩
      exact ⟨u,hu⟩
  |succ n ih=>
    constructor
    · rintro ⟨a,b,ha,hb⟩
      let l:=a•scalarL+b•scalarH
      have h1:l (0,1)=a:=by simp [l,scalarL,scalarH]
      have h0:l (1,0)=b:=by simp [l,scalarL,scalarH]
      refine ⟨l,?_,?_⟩
      · rw [lift_band,h1,h0];exact (ih _).mp ha
      · rw [lift_band,h1,h0];exact (ih _).mp hb
    · rintro ⟨l,ha,hb⟩
      rw [lift_band] at ha hb
      exact ⟨l (0,1),l (1,0),(ih _).mpr ha,(ih _).mpr hb⟩

def scalarWeight (η:ℝ) (S:Set ℝ):ℕ∞:=treeWeight scalarH η (scalarLift S)
theorem scalarWeight_le_iff {η:ℝ} {S:Set ℝ} {k:ℕ}:
    scalarWeight η S ≤ (k:ℕ∞)↔¬ScalarTree η k S:=by
  rw [scalarWeight,treeWeight_le_iff,scalarTree_iff_projective]

theorem scalarWeight_mono {η:ℝ} {S T:Set ℝ} (h:S⊆T):scalarWeight η S ≤ scalarWeight η T:=
  treeWeight_mono (image_mono h)
theorem scalarWeight_union (η:ℝ) (S T:Set ℝ):
    scalarWeight η (S∪T) ≤ scalarWeight η S+scalarWeight η T:=by
  unfold scalarWeight scalarLift
  rw [image_union]
  exact actual_weight_union scalarH η _ _

lemma scalarWeight_empty (η:ℝ):scalarWeight η ∅=0:=by
  apply le_antisymm ?_ (zero_le)
  exact scalarWeight_le_iff.mpr (fun h=>not_nonempty_empty h)
lemma scalarWeight_singleton {η a:ℝ} (hη:η<1/2):
    scalarWeight η {a} ≤ (1:ℕ∞):=by
  apply scalarWeight_le_iff.mpr
  rintro ⟨A,B,⟨u,hu⟩,⟨v,hv⟩⟩
  have hu':u=a:=hu.1
  have hv':v=a:=hv.1
  have H1:=abs_le.mp hu.2
  have H2:=abs_le.mp hv.2
  rw [hu'] at H1
  rw [hv'] at H2
  linarith [H1.2,H2.1]

lemma scalarWeight_finite {η:ℝ} (hη:η<1/2) {S:Set ℝ} (hS:S.Finite):
    scalarWeight η S ≤ S.encard:=by
  induction S, hS using Set.Finite.induction_on with
  |empty=>simp [scalarWeight_empty]
  |@insert a S ha hf ih=>
    rw [Set.insert_eq,encard_union_eq (by simpa using ha),encard_singleton]
    exact (scalarWeight_union η {a} S).trans (add_le_add (scalarWeight_singleton hη) ih)

lemma scalarWeight_finiteUnion (η:ℝ) (K M:ℕ) (F:Fin M→Set ℝ)
    (hF:∀ i,scalarWeight η (F i) ≤ (K:ℕ∞)):
    scalarWeight η (⋃ i,F i) ≤ ((M*K:ℕ):ℕ∞):=by
  induction M with
  |zero=>simp [scalarWeight_empty]
  |succ M ih=>
    have he:(⋃ i,F i)=F 0∪⋃ i:Fin M,F i.succ:=by
      ext x;constructor
      · rintro hx
        obtain ⟨i,hi⟩:=mem_iUnion.mp hx
        exact Fin.cases (fun h=>Or.inl h) (fun i h=>Or.inr (mem_iUnion.mpr ⟨i,h⟩)) i hi
      · rintro (hx|hx)
        · exact mem_iUnion.mpr ⟨0,hx⟩
        · obtain ⟨i,hi⟩:=mem_iUnion.mp hx;exact mem_iUnion.mpr ⟨i.succ,hi⟩
    rw [he,show (M+1)*K=K+M*K by rw [Nat.add_mul,Nat.one_mul,Nat.add_comm],ENat.coe_add]
    exact (scalarWeight_union η _ _).trans (add_le_add (hF 0) (ih (fun i=>F i.succ) (fun i=>hF i.succ)))

/-- Fixed-observation weight is bounded above by actual adaptive
projective weight. Every scalar leaf lifts disjointly to an
actual eligible source leaf; each affine test lifts as aL+bH. -/
theorem scalarTree_lift {V:Type*} [AddCommGroup V] [Module ℝ V]
    (L H:Form V) (η:ℝ) (n:ℕ) (S:Set V)
    (Q:Set ℝ) (hQ:∀ x∈Q,∃ u∈S,H u≠0∧x=L u/H u)
    (ht:ScalarTree η n Q):HasTree H η n S:=by
  induction n generalizing Q S with
  |zero=>obtain ⟨x,hx⟩:=ht;obtain ⟨u,hu,hne,_⟩:=hQ x hx;exact ⟨u,hu,hne⟩
  |succ n ih=>
    obtain ⟨a,b,hA,hB⟩:=ht
    let l:=a•L+b•H
    have hh (i:ℝ) : ∀ x∈scalarBand a b η i Q,∃ u∈band H l η i S,H u≠0∧x=L u/H u:=by
      intro x hx
      obtain ⟨u,hu,hun,he⟩:=hQ x hx.1
      refine ⟨u,⟨hu,hun,?_⟩,hun,he⟩
      have hl:l u/H u=a*x+b:=by
        simp only [l,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
        rw [he]
        field_simp [hun] <;> ring
      rw [hl]
      exact hx.2
    exact ⟨l,ih _ _ (hh 0) hA,ih _ _ (hh 1) hB⟩

def fixedWeight {V:Type*} [AddCommGroup V] [Module ℝ V] (η:ℝ) (S:Set V):ℕ∞:=
  ⨆ L:Form V,⨆ H:Form V,scalarWeight η {x|∃ u∈S,H u≠0∧x=L u/H u}

theorem fixedWeight_le_adaptive {V:Type*} [AddCommGroup V] [Module ℝ V] (η:ℝ) (S:Set V):
    fixedWeight η S ≤ adaptiveWeight η S:=by
  by_cases h:adaptiveWeight η S=⊤
  · rw [h];exact le_top
  · obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp h
    rw [←hk]
    refine iSup_le (fun L=>iSup_le (fun H=>?_))
    apply scalarWeight_le_iff.mpr
    intro ht
    have hh:=scalarTree_lift L H η k S _ (fun _ h=>h) ht
    exact (adaptiveWeight_le_iff.mp hk.ge H) hh

end
end Directional

end

/-! ## Directional.ActualComplexity -/

@[expose] public section
namespace Directional
open Set
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1700000

def coordinateZero {d k:ℕ} (h:Fin k→Form (EVec d)) (i:Fin k) (S:Set (EVec d)):Set (EVec d):=
  {u∈S|h i u=0}
def ratioAnnulus {d:ℕ} (H G:Form (EVec d))(r:ℝ)(S:Set (EVec d)):Set (EVec d):=
  {u∈S|H u≠0∧r ≤ |G u/H u|∧ |G u/H u| ≤2*r}
def ratioSlice {d:ℕ} (H G:Form (EVec d))(l:ℤ)(S:Set (EVec d)):Set (EVec d):=
  {u∈S|H u≠0∧(2:ℝ)^l < |G u/H u|∧ |G u/H u| ≤2^(l+1)}

/-- Exact finite complexity proof trees. The linear image constructor
does not add cost: it records the same containing-subspace construction
after choosing coordinates on that subspace. The slice constructor uses
one invertible coordinate system for *every* pair and every dyadic scale. -/
inductive Complexity : (d:ℕ)→ℕ→Set (EVec d)→Prop
  | axis {d b:ℕ} (S:Set (EVec d)) (v:EVec d)
      (h:∀ u∈S,∃ a:ℝ,u=a•v):Complexity d b S
  | widen {d b:ℕ} {S:Set (EVec d)} (h:Complexity d b S):Complexity d (b+1) S
  | union {d b:ℕ} {S T:Set (EVec d)}
      (hS:Complexity d b S)(hT:Complexity d b T):Complexity d (b+1) (S∪T)
  | linearImage {d m b:ℕ} (A:EVec m→ₗ[ℝ] EVec d)
      (hA:Function.Injective A) (S:Set (EVec m)) (hS:Complexity m b S):
      Complexity d b (A '' S)
  | slice {d b:ℕ} (hd:2≤ d) (U:EVec d≃ₗ[ℝ] EVec d) (S:Set (EVec d))
      (hzero:∀ i:Fin d,Complexity d b (coordinateZero (fun j=>(coordForm j).comp U.toLinearMap) i S))
      (hslice:∀ i j:Fin d,i<j→∀ l:ℤ,Complexity d b
        (ratioSlice ((coordForm i).comp U.toLinearMap) ((coordForm j).comp U.toLinearMap) l S)):
      Complexity d (b+1) S

lemma complexity_empty (d b:ℕ):Complexity d b ∅:=Complexity.axis _ 0 (fun u hu=>False.elim (Set.notMem_empty u hu))

theorem complexity_mono_cost {d b c:ℕ}{S:Set (EVec d)}(h:Complexity d b S)(hbc:b≤ c):
    Complexity d c S:=by
  induction c,hbc using Nat.le_induction with
  |base=>exact h
  |succ c hc ih=>exact Complexity.widen ih

theorem complexity_hereditary {d b:ℕ}{S:Set (EVec d)} (h:Complexity d b S)
    {T:Set (EVec d)}(hT:T⊆S):Complexity d b T:=by
  induction h with
  |axis S v h=>exact Complexity.axis T v (fun u hu=>h u (hT hu))
  |widen h ih=>exact Complexity.widen (ih hT)
  |@union d b S1 S2 h1 h2 ih1 ih2=>
    have he:T=(T∩S1)∪(T∩S2):=by
      ext x;constructor
      · intro hx;exact (hT hx).elim (fun h=>Or.inl ⟨hx,h⟩) (fun h=>Or.inr ⟨hx,h⟩)
      · rintro (h|h);exact h.1;exact h.1
    rw [he]
    exact Complexity.union (ih1 inter_subset_right) (ih2 inter_subset_right)
  |@linearImage d m b A hA S hS ih=>
    let W:=S∩A ⁻¹' T
    have hW:W⊆S:=inter_subset_left
    have he:A '' W=T:=by
      ext x;constructor
      · rintro ⟨y,hy,rfl⟩;exact hy.2
      · intro hx
        obtain ⟨y,hy,rfl⟩:=hT hx
        exact ⟨y,⟨hy,hx⟩,rfl⟩
    rw [←he]
    exact Complexity.linearImage A hA W (ih hW)
  |@slice d b hd U S hzero hslice ihz ihs=>
    exact Complexity.slice hd U T
      (fun i=>ihz i (fun _ h=>⟨hT h.1,h.2⟩))
      (fun i j hij l=>ihs i j hij l (fun _ h=>⟨hT h.1,h.2⟩))

lemma complexity_finite_union {d b:ℕ}(n:ℕ)(F:Fin n→Set (EVec d))(hF:∀ i,Complexity d b (F i)):
    Complexity d (b+n) (⋃ i,F i):=by
  induction n with
  |zero=>simpa using complexity_empty d b
  |succ n ih=>
    have he:(⋃ i,F i)=F 0∪⋃ i:Fin n,F i.succ:=by
      ext x;constructor
      · intro hx
        obtain ⟨i,hi⟩:=mem_iUnion.mp hx
        exact Fin.cases (fun h=>Or.inl h) (fun i h=>Or.inr (mem_iUnion.mpr ⟨i,h⟩)) i hi
      · rintro (hx|hx)
        · exact mem_iUnion.mpr ⟨0,hx⟩
        · obtain ⟨i,hi⟩:=mem_iUnion.mp hx;exact mem_iUnion.mpr ⟨i.succ,hi⟩
    rw [he]
    exact Complexity.union (complexity_mono_cost (hF 0) (Nat.le_add_right b n)) (ih _ (fun i=>hF i.succ))

lemma complexity_finite_cover {d b:ℕ}{S:Set (EVec d)}(n:ℕ)(F:Fin n→Set (EVec d))
    (hF:∀ i,Complexity d b (F i))(hS:S⊆⋃ i,F i):
    Complexity d (b+n) S:=complexity_hereditary (complexity_finite_union n F hF) hS

lemma complexity_finset_union {d b:ℕ}{I:Type*}(K:Finset I)(F:I→Set (EVec d))
    (hF:∀ i∈K,Complexity d b (F i)):
    Complexity d (b+K.card) (⋃ i∈K,F i):=by
  classical
  induction K using Finset.induction_on with
  |empty=>simpa using complexity_empty d b
  |insert a K ha ih=>
    have he:(⋃ i∈insert a K,F i)=F a∪⋃ i∈K,F i:=by
      ext x;simp [Finset.mem_insert,or_and_right,exists_or]
    rw [he,Finset.card_insert_of_notMem ha]
    exact Complexity.union (complexity_mono_cost (hF _ (Finset.mem_insert_self ..)) (Nat.le_add_right b K.card))
      (ih (fun i hi=>hF i (Finset.mem_insert_of_mem hi)))

/-- A fixed finite rank is inherited under actual injective coordinate
maps, via extension of linear tests from their genuine range. -/
lemma extend_form_linear_injection {d m:ℕ}(A:EVec m→ₗ[ℝ] EVec d)(hA:Function.Injective A)(h:Form (EVec m)):
    ∃ g:Form (EVec d),g.comp A=h:=by
  let T:=LinearEquiv.ofInjective A hA
  obtain ⟨g,hg⟩:=LinearMap.exists_extend (h.comp T.symm.toLinearMap)
  refine ⟨g,?_⟩
  ext x
  have H:=LinearMap.congr_fun hg (T x)
  change g (A x)=h (T.symm (T x)) at H
  rw [LinearEquiv.symm_apply_apply] at H
  exact H

theorem hasTree_image_injective {d m:ℕ}(A:EVec m→ₗ[ℝ] EVec d)(hA:Function.Injective A)
    (h:Form (EVec m))(g:Form (EVec d))(hg:g.comp A=h)
    (η:ℝ)(n:ℕ)(S:Set (EVec m))(ht:HasTree h η n S):
    HasTree g η n (A '' S):=by
  have hG:∀ u,g (A u)=h u:=LinearMap.congr_fun hg
  induction n generalizing S with
  |zero=>
    obtain ⟨u,hu,hun⟩:=ht
    exact ⟨A u,⟨u,hu,rfl⟩,by rw [hG];exact hun⟩
  |succ n ih=>
    obtain ⟨l,h0,h1⟩:=ht
    obtain ⟨L,hL⟩:=extend_form_linear_injection A hA l
    have he:∀ i:ℝ,A '' band h l η i S⊆band g L η i (A '' S):=by
      intro i v hv
      obtain ⟨u,hu,rfl⟩:=hv
      refine ⟨⟨u,hu.1,rfl⟩,by rw [hG];exact hu.2.1,?_⟩
      change |L (A u)/g (A u)-i| ≤η
      have hLu:L (A u)=l u:=LinearMap.congr_fun hL u
      rw [hG,hLu]
      exact hu.2.2
    exact ⟨L,(ih _ h0).mono (he 0),(ih _ h1).mono (he 1)⟩

theorem rank_bound_preimage {d m R:ℕ}(η:ℝ)(A:EVec m→ₗ[ℝ] EVec d)(hA:Function.Injective A)
    {S:Set (EVec d)}(hS:adaptiveWeight η S≤(R:ℕ∞)):
    adaptiveWeight η (A ⁻¹' S)≤(R:ℕ∞):=by
  apply adaptiveWeight_le_iff.mpr
  intro h ht
  obtain ⟨g,hg⟩:=extend_form_linear_injection A hA h
  have H:=hasTree_image_injective A hA h g hg η R (A ⁻¹' S) ht
  exact (adaptiveWeight_le_iff.mp hS g) (H.mono (image_preimage_subset A S))

end
end Directional

end

/-! ## Directional.ActualRankWitness -/

@[expose] public section
namespace Directional
open Set
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1600000
variable {V:Type*}[AddCommGroup V][Module ℝ V]

/-- Every literal depth witness has finite leaves carrying exactly the
same denominator and all path tests. -/
theorem actual_tree_finite_witness (h:Form V)(η:ℝ)(n:ℕ)(S:Set V)(ht:HasTree h η n S):
    ∃ T:Finset V,(↑T:Set V)⊆S∧HasTree h η n (↑T:Set V):=by
  classical
  induction n generalizing S with
  |zero=>
    obtain ⟨u,hu,hun⟩:=ht
    exact ⟨{u},by simpa using hu,⟨u,by simp,hun⟩⟩
  |succ n ih=>
    obtain ⟨l,h0,h1⟩:=ht
    obtain ⟨T0,hs0,ht0⟩:=ih _ h0
    obtain ⟨T1,hs1,ht1⟩:=ih _ h1
    refine ⟨T0∪T1,?_ ,⟨l,?_,?_⟩⟩
    · intro u hu
      rcases Finset.mem_union.mp hu with hu|hu
      · exact (hs0 hu).1
      · exact (hs1 hu).1
    · apply ht0.mono
      intro u hu
      exact ⟨Finset.mem_union_left _ hu,(hs0 hu).2⟩
    · apply ht1.mono
      intro u hu
      exact ⟨Finset.mem_union_right _ hu,(hs1 hu).2⟩
 
theorem actual_weight_finite_witness (h:Form V)(η:ℝ)(S:Set V)(k:ℕ)
    (hk:treeWeight h η S=(k:ℕ∞)):
    ∃ T:Finset V,(↑T:Set V)⊆S∧treeWeight h η (↑T:Set V)=treeWeight h η S:=by
  classical
  cases k with
  |zero=>
    refine ⟨∅,by simp,?_⟩
    rw [hk]
    exact le_antisymm ((treeWeight_mono (show (↑(∅:Finset V):Set V)⊆S by simp)).trans hk.le) (zero_le)
  |succ k=>
    have ht:HasTree h η k S:=by
      by_contra hn
      have H:=treeWeight_le_iff.mpr hn
      rw [hk,ENat.coe_le_coe] at H
      omega
    obtain ⟨T,hT,hTree⟩:=actual_tree_finite_witness h η k S ht
    exact ⟨T,hT,le_antisymm (treeWeight_mono hT) (hk ▸ depth_le_weight hTree)⟩

variable [FiniteDimensional ℝ V]

/-- A finite subset simultaneously retains the whole span and every
member of any prescribed finite list of finite actual ranks. -/
theorem actual_simultaneous_finite_witness {k:ℕ}(h:Fin k→Form V)(η:ℝ)(S:Set V)
    (hr:∀ i,treeWeight (h i) η S≠⊤):
    ∃ T:Finset V,(↑T:Set V)⊆S ∧ Submodule.span ℝ (↑T:Set V)=Submodule.span ℝ S ∧
      ∀ i,treeWeight (h i) η (↑T:Set V)=treeWeight (h i) η S:=by
  classical
  obtain ⟨B,hB,_,hspan,_⟩:=Submodule.exists_finset_span_eq_linearIndepOn ℝ S
  have hE:∀ i,∃ T:Finset V,(↑T:Set V)⊆S ∧ treeWeight (h i) η (↑T:Set V)=treeWeight (h i) η S:=by
    intro i
    obtain ⟨r,hr⟩:=ENat.ne_top_iff_exists.mp (hr i)
    exact actual_weight_finite_witness (h i) η S r hr.symm
  choose T hT hTr using hE
  let U:=B∪Finset.univ.biUnion T
  have hU:(↑U:Set V)⊆S:=by
    intro u hu
    rcases Finset.mem_union.mp hu with h|h
    · exact hB h
    · obtain ⟨i,_,hi⟩:=Finset.mem_biUnion.mp h
      exact hT i hi
  refine ⟨U,hU,le_antisymm (Submodule.span_mono hU) (hspan ▸ Submodule.span_mono ?_),?_⟩
  · intro u hu
    exact Finset.mem_union_left _ hu
  · intro i
    refine le_antisymm (treeWeight_mono hU) ?_
    rw [←hTr i]
    exact treeWeight_mono (fun u hu=>Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hu⟩))

/-- Joining two finite full-rank witnesses under one new test is
impossible. This is the precise separation hypothesis used by selection,
not merely an absence of numerically observed separation. -/
theorem actual_rank_witness_no_separation {k:ℕ}(h:Fin k→Form V)(η:ℝ)(S:Set V)
    (hr:∀ i,treeWeight (h i) η S≠⊤)
    (hn:∀ i u,u∈S→h i u≠0)(hSn:S.Nonempty)
    (i:Fin k){T0 T1:Finset V}
    (h0:(↑T0:Set V)⊆S)(h1:(↑T1:Set V)⊆S)
    (he0:treeWeight (h i) η (↑T0:Set V)=treeWeight (h i) η S)
    (he1:treeWeight (h i) η (↑T1:Set V)=treeWeight (h i) η S)
    (l:Form V)
    (hL0:∀ u∈T0,|l u/h i u-0| ≤ η)
    (hL1:∀ u∈T1,|l u/h i u-1| ≤ η):False:=by
  classical
  obtain ⟨r,hr⟩:=ENat.ne_top_iff_exists.mp (hr i)
  have hN:HasTree (h i) η 0 S:=by
    obtain ⟨u,hu⟩:=hSn
    exact ⟨u,hu,hn i u hu⟩
  have hpos:(1:ℕ∞)≤(r:ℕ∞):=hr ▸ depth_le_weight hN
  have hrpos:1≤ r:=by exact_mod_cast hpos
  let n:=r-1
  have hnr:n+1=r:=by dsimp [n];omega
  have hT0:HasTree (h i) η n (↑T0:Set V):=by
    by_contra H
    have H0:=treeWeight_le_iff.mpr H
    rw [he0,←hr,ENat.coe_le_coe] at H0
    omega
  have hT1:HasTree (h i) η n (↑T1:Set V):=by
    by_contra H
    have H0:=treeWeight_le_iff.mpr H
    rw [he1,←hr,ENat.coe_le_coe] at H0
    omega
  have hB0:(↑T0:Set V)⊆band (h i) l η 0 S:=fun u hu=>⟨h0 hu,hn i u (h0 hu),hL0 u hu⟩
  have hB1:(↑T1:Set V)⊆band (h i) l η 1 S:=fun u hu=>⟨h1 hu,hn i u (h1 hu),hL1 u hu⟩
  have H:HasTree (h i) η (n+1) S:=⟨l,hT0.mono hB0,hT1.mono hB1⟩
  rw [hnr] at H
  exact (treeWeight_le_iff.mp hr.symm.le) H

end
end Directional

end

/-! ## Directional.ActualSelectionMean -/

@[expose] public section
namespace Directional
open Set Filter Metric
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1700000
variable {d n:ℕ}

def quotientBy (h:Form (EVec d)) (v u:EVec d):ℝ:=⟪v,u⟫_ℝ/h u
structure SelectionFamily (d n:ℕ) where
  witnesses:Fin n→Finset (EVec d)
  nonempty:∀ i,(witnesses i).Nonempty
  spans:∀ i,Submodule.span ℝ (↑(witnesses i):Set (EVec d))=⊤

namespace SelectionFamily
variable (A:SelectionFamily d n) (h:Form (EVec d))
def qlo (i:Fin n) (v:EVec d):ℝ:=(A.witnesses i).inf' (A.nonempty i) (quotientBy h v)
def qhi (i:Fin n) (v:EVec d):ℝ:=(A.witnesses i).sup' (A.nonempty i) (quotientBy h v)
def qmid (i:Fin n) (v:EVec d):ℝ:=(A.qlo h i v+A.qhi h i v)/2
def qwidth (i:Fin n) (v:EVec d):ℝ:=A.qhi h i v-A.qlo h i v

lemma qlo_le (i:Fin n)(v u:EVec d)(hu:u∈A.witnesses i):A.qlo h i v≤ quotientBy h v u:=
  Finset.inf'_le _ hu
lemma le_qhi (i:Fin n)(v u:EVec d)(hu:u∈A.witnesses i):quotientBy h v u≤ A.qhi h i v:=
  Finset.le_sup' _ hu
lemma qlo_le_qhi (i:Fin n)(v:EVec d):A.qlo h i v≤ A.qhi h i v:=by
  obtain ⟨u,hu⟩:=A.nonempty i
  exact (A.qlo_le h i v u hu).trans (A.le_qhi h i v u hu)
lemma qwidth_nonneg (i:Fin n)(v:EVec d):0≤ A.qwidth h i v:=sub_nonneg.mpr (A.qlo_le_qhi h i v)
lemma qmid_error (i:Fin n)(v u:EVec d)(hu:u∈A.witnesses i):
    |quotientBy h v u-A.qmid h i v| ≤ A.qwidth h i v/2:=by
  unfold qmid qwidth
  exact abs_le.mpr ⟨by linarith [A.qlo_le h i v u hu],by linarith [A.le_qhi h i v u hu]⟩

lemma qlo_continuous (i:Fin n):Continuous (A.qlo h i):=
  Continuous.finset_inf'_apply _ (fun u _=>continuous_id.inner continuous_const |>.div_const _)
lemma qhi_continuous (i:Fin n):Continuous (A.qhi h i):=
  Continuous.finset_sup'_apply _ (fun u _=>continuous_id.inner continuous_const |>.div_const _)
lemma qmid_continuous (i:Fin n):Continuous (A.qmid h i):=
  ((A.qlo_continuous h i).add (A.qhi_continuous h i)).div_const _
lemma qwidth_continuous (i:Fin n):Continuous (A.qwidth h i):=
  (A.qhi_continuous h i).sub (A.qlo_continuous h i)

lemma quotientBy_neg (v u:EVec d):quotientBy h (-v) u= -quotientBy h v u:=by unfold quotientBy;rw [inner_neg_left,neg_div]
lemma qlo_neg (i:Fin n)(v:EVec d):A.qlo h i (-v)= -A.qhi h i v:=by
  apply le_antisymm
  · obtain ⟨u,hu,he⟩:=Finset.exists_mem_eq_sup' (A.nonempty i) (quotientBy h v)
    rw [show A.qhi h i v=quotientBy h v u from he,←quotientBy_neg h v u]
    exact A.qlo_le h i (-v) u hu
  · unfold qlo
    apply Finset.le_inf'
    intro u hu
    rw [quotientBy_neg h]
    exact neg_le_neg (A.le_qhi h i v u hu)
lemma qhi_neg (i:Fin n)(v:EVec d):A.qhi h i (-v)= -A.qlo h i v:=by
  have H:=A.qlo_neg h i (-v)
  rw [neg_neg] at H
  linarith
lemma qmid_neg (i:Fin n)(v:EVec d):A.qmid h i (-v)= -A.qmid h i v:=by
  unfold qmid
  rw [A.qlo_neg,A.qhi_neg]
  ring
lemma qwidth_neg (i:Fin n)(v:EVec d):A.qwidth h i (-v)=A.qwidth h i v:=by
  unfold qwidth
  rw [A.qlo_neg,A.qhi_neg]
  ring

lemma qwidth_zero_constant (hn:∀ i u,u∈A.witnesses i→h u≠0) (i:Fin n)(v:EVec d)
    (hz:A.qwidth h i v=0):
    (innerSL ℝ v).toLinearMap=A.qmid h i v•h:=by
  let b:=A.qmid h i v
  let D:Form (EVec d):=(innerSL ℝ v).toLinearMap-b•h
  have hD:∀ u∈A.witnesses i,D u=0:=by
    intro u hu
    have H:=A.qmid_error h i v u hu
    rw [hz,zero_div] at H
    have HH:|quotientBy h v u-A.qmid h i v|=0:=le_antisymm H (abs_nonneg _)
    rw [abs_eq_zero,sub_eq_zero] at HH
    change ⟪v,u⟫_ℝ/h u=b at HH
    have H0:⟪v,u⟫_ℝ=b*h u:=(div_eq_iff (hn i u hu)).mp HH
    simp only [D,LinearMap.sub_apply,ContinuousLinearMap.coe_coe,innerSL_apply_apply,LinearMap.smul_apply,smul_eq_mul,H0,sub_self]
  have hS:Submodule.span ℝ (↑(A.witnesses i):Set (EVec d))≤ LinearMap.ker D:=
    Submodule.span_le.mpr (fun u hu=>LinearMap.mem_ker.mpr (hD u hu))
  rw [A.spans i] at hS
  ext u
  have h0:=LinearMap.mem_ker.mp (hS (Submodule.mem_top (R:=ℝ) (x:=u)))
  change ((innerSL ℝ v).toLinearMap-b•h) u=0 at h0
  exact sub_eq_zero.mp h0

lemma qmid_of_form_constant (hn:∀ i u,u∈A.witnesses i→h u≠0) (v:EVec d)(b:ℝ)
    (he:(innerSL ℝ v).toLinearMap=b•h) (i:Fin n):
    A.qmid h i v=b:=by
  have hQ:∀ u∈A.witnesses i,quotientBy h v u=b:=by
    intro u hu
    have H:=LinearMap.congr_fun he u
    change ⟪v,u⟫_ℝ=b*h u at H
    exact (div_eq_iff (hn i u hu)).mpr H
  have hlo:A.qlo h i v=b:=by
    apply le_antisymm
    · obtain ⟨u,hu⟩:=A.nonempty i
      exact (A.qlo_le h i v u hu).trans_eq (hQ u hu)
    · exact Finset.le_inf' _ _ (fun u hu=>(hQ u hu).ge)
  have hhi:A.qhi h i v=b:=by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun u hu=>(hQ u hu).le)
    · obtain ⟨u,hu⟩:=A.nonempty i
      exact (hQ u hu).symm.le.trans (A.le_qhi h i v u hu)
  unfold qmid
  rw [hlo,hhi]
  ring

variable (hn:0<n)
def minWidth (v:EVec d):ℝ:=Finset.univ.inf' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun i=>A.qwidth h i v)
def admitted (i:Fin n)(v:EVec d):ℝ:=max 0 (2*A.minWidth h hn v-A.qwidth h i v)
def totalAdmitted (v:EVec d):ℝ:=∑ i:Fin n,A.admitted h hn i v
def numerator (v:EVec d):ℝ:=∑ i:Fin n,A.admitted h hn i v*A.qmid h i v
def mean (v:EVec d):ℝ:=if A.minWidth h hn v=0 then A.qmid h ⟨0,hn⟩ v else
  A.numerator h hn v/A.totalAdmitted h hn v

lemma minWidth_le (v:EVec d)(i:Fin n):A.minWidth h hn v≤ A.qwidth h i v:=
  Finset.inf'_le _ (Finset.mem_univ i)
lemma minWidth_attains (v:EVec d):∃ i:Fin n,A.minWidth h hn v=A.qwidth h i v:=by
  obtain ⟨i,_,hi⟩:=Finset.exists_mem_eq_inf' (show (Finset.univ:Finset (Fin n)).Nonempty from ⟨⟨0,hn⟩,Finset.mem_univ _⟩) (fun i=>A.qwidth h i v)
  exact ⟨i,hi⟩
lemma minWidth_nonneg (v:EVec d):0≤ A.minWidth h hn v:=by
  obtain ⟨i,hi⟩:=A.minWidth_attains h hn v
  rw [hi];exact A.qwidth_nonneg h i v
lemma admitted_nonneg (i:Fin n)(v:EVec d):0≤ A.admitted h hn i v:=le_max_left _ _
lemma totalAdmitted_pos (v:EVec d)(hp:0<A.minWidth h hn v):0<A.totalAdmitted h hn v:=by
  obtain ⟨i,hi⟩:=A.minWidth_attains h hn v
  have hA:A.admitted h hn i v=A.minWidth h hn v:=by
    unfold admitted
    rw [←hi,show 2*A.minWidth h hn v-A.minWidth h hn v=A.minWidth h hn v by ring,max_eq_right hp.le]
  exact hp.trans_le (hA.symm ▸ Finset.single_le_sum (fun j _=>A.admitted_nonneg h hn j v) (Finset.mem_univ i))

lemma minWidth_continuous:Continuous (A.minWidth h hn):=Continuous.finset_inf'_apply _ (fun i _=>A.qwidth_continuous h i)
lemma admitted_continuous (i:Fin n):Continuous (A.admitted h hn i):=
  continuous_const.max ((continuous_const.mul (A.minWidth_continuous h hn)).sub (A.qwidth_continuous h i))
lemma totalAdmitted_continuous:Continuous (A.totalAdmitted h hn):=continuous_finsetSum _ (fun i _=>A.admitted_continuous h hn i)
lemma numerator_continuous:Continuous (A.numerator h hn):=
  continuous_finsetSum _ (fun i _=>(A.admitted_continuous h hn i).mul (A.qmid_continuous h i))

lemma minWidth_neg (v:EVec d):A.minWidth h hn (-v)=A.minWidth h hn v:=by
  unfold minWidth
  simp_rw [A.qwidth_neg]
lemma admitted_neg (i:Fin n)(v:EVec d):A.admitted h hn i (-v)=A.admitted h hn i v:=by
  unfold admitted;rw [A.minWidth_neg,A.qwidth_neg]
lemma totalAdmitted_neg (v:EVec d):A.totalAdmitted h hn (-v)=A.totalAdmitted h hn v:=by
  unfold totalAdmitted;simp_rw [A.admitted_neg]
lemma numerator_neg (v:EVec d):A.numerator h hn (-v)= -A.numerator h hn v:=by
  unfold numerator
  simp_rw [A.admitted_neg,A.qmid_neg,mul_neg,Finset.sum_neg_distrib]
theorem mean_odd (v:EVec d):A.mean h hn (-v)= -A.mean h hn v:=by
  unfold mean
  rw [A.minWidth_neg,A.qmid_neg,A.numerator_neg,A.totalAdmitted_neg]
  split_ifs <;> first | rfl | rw [neg_div]

lemma mean_between (v:EVec d)(L U:ℝ)(hL:∀ i,L≤ A.qmid h i v)(hU:∀ i,A.qmid h i v≤ U):
    L≤ A.mean h hn v ∧ A.mean h hn v≤ U:=by
  unfold mean
  split_ifs with hm
  · exact ⟨hL _,hU _⟩
  · have hw:0<A.minWidth h hn v:=lt_of_le_of_ne (A.minWidth_nonneg h hn v) (Ne.symm hm)
    have hT:=A.totalAdmitted_pos h hn v hw
    constructor
    · apply (le_div_iff₀ hT).mpr
      unfold totalAdmitted numerator
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _=>by rw [mul_comm L];exact mul_le_mul_of_nonneg_left (hL i) (A.admitted_nonneg h hn i v))
    · apply (div_le_iff₀ hT).mpr
      unfold totalAdmitted numerator
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _=>by rw [mul_comm U];exact mul_le_mul_of_nonneg_left (hU i) (A.admitted_nonneg h hn i v))

/-- The weighted minimum-window mean is a continuous odd function on the
whole actual Euclidean dual coordinate space, including all zero widths. -/
theorem mean_continuous (hh:∀ i u,u∈A.witnesses i→h u≠0):Continuous (A.mean h hn):=by
  apply continuous_iff_continuousAt.mpr
  intro v
  by_cases hv:A.minWidth h hn v=0
  · obtain ⟨i,hi⟩:=A.minWidth_attains h hn v
    have h0:A.qwidth h i v=0:=hi.symm.trans hv
    let b:=A.qmid h i v
    have he:=A.qwidth_zero_constant h hh i v h0
    have hmid:∀ j,A.qmid h j v=b:=A.qmid_of_form_constant h hh v b he
    have hMean:A.mean h hn v=b:=by unfold mean;rw [if_pos hv];exact hmid _
    let L:=fun w:EVec d=>Finset.univ.inf' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun i=>A.qmid h i w)
    let U:=fun w:EVec d=>Finset.univ.sup' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun i=>A.qmid h i w)
    have hLc:Continuous L:=Continuous.finset_inf'_apply _ (fun j _=>A.qmid_continuous h j)
    have hUc:Continuous U:=Continuous.finset_sup'_apply _ (fun j _=>A.qmid_continuous h j)
    have hLv:L v=b:=by
      unfold L
      exact Finset.inf'_eq_of_forall _ _ (fun i _=>hmid i)
    have hUv:U v=b:=by
      unfold U
      exact Finset.sup'_eq_of_forall _ _ (fun i _=>hmid i)
    change Tendsto (A.mean h hn) (𝓝 v) (𝓝 (A.mean h hn v))
    rw [hMean]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le (show Tendsto L (𝓝 v) (𝓝 b) from hLv ▸ hLc.continuousAt)
      (show Tendsto U (𝓝 v) (𝓝 b) from hUv ▸ hUc.continuousAt)
    · intro w;exact (A.mean_between h hn w (L w) (U w) (fun i=>Finset.inf'_le _ (Finset.mem_univ i)) (fun i=>show A.qmid h i w≤ Finset.univ.sup' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun j=>A.qmid h j w) from Finset.le_sup' (fun j:Fin n=>A.qmid h j w) (Finset.mem_univ i))).1
    · intro w;exact (A.mean_between h hn w (L w) (U w) (fun i=>Finset.inf'_le _ (Finset.mem_univ i)) (fun i=>show A.qmid h i w≤ Finset.univ.sup' ⟨⟨0,hn⟩,Finset.mem_univ _⟩ (fun j=>A.qmid h j w) from Finset.le_sup' (fun j:Fin n=>A.qmid h j w) (Finset.mem_univ i))).2
  · have hp:0<A.minWidth h hn v:=lt_of_le_of_ne (A.minWidth_nonneg h hn v) (Ne.symm hv)
    have hD:=((A.numerator_continuous h hn).continuousAt.div (A.totalAdmitted_continuous h hn).continuousAt
      (A.totalAdmitted_pos h hn v hp).ne')
    have hN:∀ᶠ w in 𝓝 v,0<A.minWidth h hn w:=(A.minWidth_continuous h hn).continuousAt.eventually (Ioi_mem_nhds hp)
    have hEq:A.mean h hn=ᶠ[𝓝 v](fun w=>A.numerator h hn w/A.totalAdmitted h hn w):=by
      filter_upwards [hN] with w hw;unfold mean;rw [if_neg hw.ne']
    exact hD.congr hEq.symm
end SelectionFamily
end
end Directional

end

/-! ## Directional.ActualSelectionSeparation -/

@[expose] public section
namespace Directional
open Set Filter Metric
open scoped ENNReal BigOperators Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {d n:ℕ}
namespace SelectionFamily
variable (A:SelectionFamily d n)(h:Form (EVec d))(hn:0<n)

lemma mean_zero_minWidth_pos (hh:∀ i u,u∈A.witnesses i→h u≠0) (v:EVec d)(hv:v≠0)
    (hz:A.mean h hn v=0):0<A.minWidth h hn v:=by
  apply lt_of_le_of_ne (A.minWidth_nonneg h hn v)
  intro he
  obtain ⟨i,hi⟩:=A.minWidth_attains h hn v
  have h0:A.qwidth h i v=0:=hi.symm.trans he.symm
  let b:=A.qmid h i v
  have hform:=A.qwidth_zero_constant h hh i v h0
  have hmid:∀ j,A.qmid h j v=b:=A.qmid_of_form_constant h hh v b hform
  have hb:b=0:=by unfold mean at hz;rw [if_pos he.symm,hmid] at hz;exact hz
  rw [show A.qmid h i v=0 from hb,zero_smul] at hform
  have H:=LinearMap.congr_fun hform v
  change ⟪v,v⟫_ℝ=0 at H
  rw [real_inner_self_eq_norm_sq] at H
  exact hv (norm_eq_zero.mp (by nlinarith))

lemma minWidth_small_of_window (i:Fin n) (v:EVec d) (a δ:ℝ)
    (hδ:∀ u∈A.witnesses i,|quotientBy h v u-a|<δ):
    A.minWidth h hn v<2*δ:=by
  obtain ⟨u,hu,huv⟩:=Finset.exists_mem_eq_sup' (A.nonempty i) (quotientBy h v)
  obtain ⟨w,hw,hwv⟩:=Finset.exists_mem_eq_inf' (A.nonempty i) (quotientBy h v)
  have H1:=abs_lt.mp (hδ u hu)
  have H2:=abs_lt.mp (hδ w hw)
  have he:A.qwidth h i v=quotientBy h v u-quotientBy h v w:=congrArg₂ (·-·) huv hwv
  have H:A.qwidth h i v<2*δ:=by rw [he];linarith
  exact (A.minWidth_le h hn v i).trans_lt H

lemma mean_zero_opposite (v:EVec d)(a:ℝ)
    (hp:0<A.minWidth h hn v)(hz:A.mean h hn v=0):
    ∃ j:Fin n,0<A.admitted h hn j v ∧ a*A.qmid h j v≤0:=by
  classical
  by_contra! hcontra
  have hD:=A.totalAdmitted_pos h hn v hp
  have hN:A.numerator h hn v=0:=by
    unfold mean at hz
    rw [if_neg hp.ne'] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hD.ne'
  have hP:∀ i:Fin n,0≤ A.admitted h hn i v*(a*A.qmid h i v):=by
    intro i
    by_cases hi:0<A.admitted h hn i v
    · exact mul_nonneg hi.le (hcontra i hi).le
    · have H:A.admitted h hn i v=0:=le_antisymm (le_of_not_gt hi) (A.admitted_nonneg h hn i v)
      rw [H,zero_mul]
  obtain ⟨i,hi⟩:=A.minWidth_attains h hn v
  have hAi:0<A.admitted h hn i v:=by
    unfold admitted;rw [←hi]
    exact lt_of_lt_of_le (by linarith :0<2*A.minWidth h hn v-A.minWidth h hn v) (le_max_right _ _)
  have hPos:0<∑ j:Fin n,A.admitted h hn j v*(a*A.qmid h j v):=
    (mul_pos hAi (hcontra i hAi)).trans_le (Finset.single_le_sum (fun j _=>hP j) (Finset.mem_univ i))
  have hEq:(∑ j:Fin n,A.admitted h hn j v*(a*A.qmid h j v))=a*A.numerator h hn v:=by
    unfold numerator
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _=>by ring)
  rw [hEq,hN,mul_zero] at hPos
  exact (lt_irrefl _ hPos)

lemma admitted_width_bound (i:Fin n)(v:EVec d)(hi:0<A.admitted h hn i v):
    A.qwidth h i v<2*A.minWidth h hn v:=by
  unfold admitted at hi
  have H:=lt_max_iff.mp hi
  rcases H with H|H
  · exact False.elim (lt_irrefl _ H)
  · linarith

/-- The exact narrow-band exclusion from a zero of the continuous odd
mean, by explicit affine recalibration of a separating numerator. -/
theorem mean_zero_avoids (hh:∀ i u,u∈A.witnesses i→h u≠0) {η:ℝ}(hη:0<η)
    (hNo:∀ i j:Fin n,∀ l:Form (EVec d),
      (∀ u∈A.witnesses i,|l u/h u-0| ≤ η)→(∀ u∈A.witnesses j,|l u/h u-1| ≤ η)→False)
    (v:EVec d)(hv:v≠0)(hz:A.mean h hn v=0) (i:Fin n)(a:ℝ)(ha:a≠0):
    ∃ u∈A.witnesses i,η*|a|/16 ≤ |quotientBy h v u-a|:=by
  by_contra! hcontra
  let δ:=η*|a|/16
  have ha0:0 < |a| :=abs_pos.mpr ha
  have hδ:0<δ:=by dsimp [δ];positivity
  have hp:=A.mean_zero_minWidth_pos h hn hh v hv hz
  have hW:=A.minWidth_small_of_window h hn i v a δ hcontra
  obtain ⟨j,hj,hjopp⟩:=A.mean_zero_opposite h hn v a hp hz
  let z:=A.qmid h j v
  have hD:|a| ≤|z-a|:=by
    by_cases hapos:0<a
    · have hzneg:z≤0:=by
        by_contra! H
        exact (not_lt_of_ge hjopp) (mul_pos hapos H)
      rw [abs_of_pos hapos,abs_of_nonpos (by linarith :z-a≤0)]
      linarith
    · have haneg:a<0:=(lt_of_le_of_ne (le_of_not_gt hapos) ha)
      have hzpos:0≤ z:=by
        by_contra! H
        exact (not_lt_of_ge hjopp) (mul_pos_of_neg_of_neg haneg H)
      rw [abs_of_neg haneg,abs_of_nonneg (by linarith :0≤ z-a)]
      linarith
  have hnD:z-a≠0:=abs_pos.mp (ha0.trans_le hD)
  let l:=newNumerator h (innerSL ℝ v).toLinearMap a z
  have hQ:∀ t:EVec d,h t≠0→l t/h t=(quotientBy h v t-a)/(z-a):=by
    intro t ht
    exact newNumerator_quot h (innerSL ℝ v).toLinearMap a z ht hnD
  have hZ:∀ t∈A.witnesses j,|quotientBy h v t-z|≤ A.qwidth h j v/2:=A.qmid_error h j v
  have hWj:=A.admitted_width_bound h hn j v hj
  apply hNo i j l
  · intro t ht
    rw [hQ t (hh i t ht),sub_zero,abs_div,div_le_iff₀ (ha0.trans_le hD)]
    calc
      _≤δ:=(hcontra t ht).le
      _≤η*|a|:=by dsimp [δ];nlinarith
      _≤_:=mul_le_mul_of_nonneg_left hD hη.le
  · intro t ht
    rw [hQ t (hh j t ht),
      show (quotientBy h v t-a)/(z-a)-1=(quotientBy h v t-z)/(z-a) by field_simp [hnD] <;> ring,
      abs_div,div_le_iff₀ (ha0.trans_le hD)]
    calc
      _≤ A.qwidth h j v/2:=hZ t ht
      _≤2*δ:=by linarith
      _≤η*|a|:=by dsimp [δ];nlinarith
      _≤_:=mul_le_mul_of_nonneg_left hD hη.le
end SelectionFamily

/-- Exact Euclidean odd-sphere zero interface. No proof of this interface
is assumed by or exported as an unconditional selection theorem. -/
def OddSphereZero (d k:ℕ):Prop:=
  ∀ F:EVec d→(Fin k→ℝ),Continuous F→(∀ v,F (-v)= -F v)→
    ∃ v:EVec d,‖v‖=1 ∧ F v=0

theorem finite_simultaneous_selection_of_oddZero {k:ℕ}(A:SelectionFamily d n)(hn:0<n)
    (h:Fin k→Form (EVec d))(hh:∀ i j u,u∈A.witnesses j→h i u≠0)
    {η:ℝ}(hη:0<η)
    (hNo:∀ i:Fin k,∀ j l:Fin n,∀ g:Form (EVec d),
      (∀ u∈A.witnesses j,|g u/h i u-0| ≤ η)→(∀ u∈A.witnesses l,|g u/h i u-1| ≤ η)→False)
    (hBU:OddSphereZero d k):
    ∃ v:EVec d,‖v‖=1 ∧ ∀ (i:Fin k)(j:Fin n)(a:ℝ),a≠0→
      ∃ u∈A.witnesses j,η*|a|/16 ≤ |quotientBy (h i) v u-a|:=by
  let F:EVec d→(Fin k→ℝ):=fun v i=>A.mean (h i) hn v
  have hc:Continuous F:=continuous_pi (fun i=>A.mean_continuous (h i) hn (hh i))
  have ho:∀ v,F (-v)= -F v:=fun v=>funext (fun i=>A.mean_odd (h i) hn v)
  obtain ⟨v,hv,hF⟩:=hBU F hc ho
  have hv0:v≠0:=by intro he;rw [he,norm_zero] at hv;norm_num at hv
  exact ⟨v,hv,fun i j a ha=>A.mean_zero_avoids (h i) hn (hh i) hη (hNo i) v hv0 (congrFun hF i) j a ha⟩
end
end Directional

end
