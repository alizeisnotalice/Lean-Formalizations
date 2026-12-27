module

public import Directional.TubeScaling
public import Directional.BoxFourier
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! ## Directional.GeometricRealization -/

@[expose] public section
namespace Directional
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2000000

/-- Exact physical realization conclusion of the public Theorem C:
actual finite circular tubes and at most 2^n actual input axes. -/
def GeometricTubeWitness {D:ℕ} (S:Set (EVec D)) (n:ℕ) (δ:ℝ):Prop :=
  ∃ W:Finset (EVec D), (↑W:Set (EVec D))⊆S ∧ W.card≤2^n ∧
    ∃ tubes:Finset (ActualTube (EVec D)),tubes.Nonempty ∧
      (∀ P∈tubes,P.admissible δ ∧ ∃ u∈W,∃ b:ℝ,b≠0∧P.displacement=b•u) ∧
      0<volume.real (tubeUnion tubes 1) ∧
      Real.log (n+1:ℝ)/256≤volume.real (tubeUnion tubes 12)/volume.real (tubeUnion tubes 1)

lemma arcMargin_quarter {n:ℕ} (hn:2≤n):
    (1/(400*(n:ℝ)))=arcMargin n/4:=by
  have h:(n:ℝ)≠0:=by exact_mod_cast (show n≠0 by omega)
  unfold arcMargin
  field_simp [h] <;> ring

theorem actual_geometric_realization_precise {D n:ℕ} (hD:2≤D) (hn:2≤n)
    (S:Set (EVec D)) (h:Form (EVec D)) {δ:ℝ} (hδ:0<δ)
    (ht:HasTree h (1/(400*(n:ℝ))) n S):
    GeometricTubeWitness S n δ:=by
  classical
  obtain ⟨t,htv⟩:=(actual_tree_iff h (1/(400*(n:ℝ))) n S).mp ht
  obtain ⟨u,hu,hne⟩:=ht.truncate (show 0≤n by omega)
  let u0:=normalizeChart h u
  have hu0:h u0=1:=normalizeChart_h h hne
  let T:=chartCoordinates h u0 hu0
  let w:=leafVelocity t T h
  let a:=fun v=>timeCoeff (transportedForm t T v)
  let ξ0:=fun v=>transverseCoeff (transportedForm t T v)
  let e:=1/(400*(n:ℝ))
  have hn':0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have he:0<e:=by dsimp [e];positivity
  have hspeed:∀ s,pathSpeed n e (phaseSpeed a ξ0 (w s)) s:=
    fun s=>chart_tree_speeds t T htv (chartCoordinates_fst h u0 hu0) s
  obtain ⟨ξ,hξ,hspeed'⟩:=actual_perturb_tree_speeds (show 0<D-1 by omega) he a ξ0 w hspeed
  have hspeed'':∀ s,pathSpeed n (arcMargin n) (phaseSpeed a ξ (w s)) s:=by
    intro s
    apply pathSpeed_mono (hspeed' s)
    change 2*(1/(400*(n:ℝ)))≤arcMargin n
    rw [arcMargin_quarter hn]
    linarith [arcMargin_nonneg n]
  let C:=velocityBound w
  obtain ⟨R,hR,hEpos,hgain,hEo,hFo,hEb,hFb⟩:=actual_physical_window_gain hn a ξ hξ (velocityBound_pos w).le
  let E:=lateWindow a ξ R C
  let F:=earlyWindow a ξ R
  have hFp:0<volume.real F:=by
    have hp:0<Real.log (n+1:ℝ)/128:=div_pos (Real.log_pos (by linarith)) (by norm_num)
    have H:0<volume.real F/volume.real E:=hp.trans_le hgain
    exact (div_pos_iff.mp H).elim (fun h=>h.1) (fun h=>False.elim ((not_lt_of_ge hEpos.le) h.2))
  have hseg:∀ z∈F,∃ s:LeafIndex n,∃ c,centeredSegment c (chartDisplacement w s)⊆E ∧
      ∃ t:ℝ,|t|<12/2 ∧ z=c+t•chartDisplacement w s:=by
    intro z hz
    obtain ⟨s,hs,t',ht',heq⟩:=actual_segment_preservation hR a ξ w hspeed'' hz
    exact ⟨s,chartMidpoint w z s,hs,t',by norm_num;exact ht',heq⟩
  have hdispl:∀ s:LeafIndex n,chartDisplacement w s≠0:=by
    intro s hc
    have H:=congrArg Prod.fst hc
    norm_num [chartDisplacement] at H
  letI : (volume:Measure (ℝ×(Fin (D-1)→ℝ))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨b,hb,tubes,htne,hta,htpos,htgain⟩:=actual_thickening_transport
    (volume:Measure (ℝ×(Fin (D-1)→ℝ))) (volume:Measure (EVec D))
    T.symm (chartDisplacement w) hdispl hEo hFo hEb hFb hEpos hFp
    (by norm_num:1≤(12:ℝ)) hδ (by norm_num:0<(1/2:ℝ)) (by norm_num:(1/2:ℝ)<1) hseg
  let W:=Finset.univ.image (leafAt t)
  have hW:S⊇(↑W:Set (EVec D)):=by
    intro u hu
    obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp hu
    exact (valid_leaf_eligible htv s).1
  have hWcard:W.card≤2^n:=by
    exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ,leafIndex_card])
  refine ⟨W,hW,hWcard,tubes,htne,?_,htpos,?_⟩
  · intro P hP
    obtain ⟨hadm,s,hdis⟩:=hta P hP
    refine ⟨hadm,leafAt t s,Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩,
      b*(1/16)*(h (leafAt t s))⁻¹,?_⟩
    have hleaf: h (leafAt t s)≠0:=(valid_leaf_eligible htv s).2
    refine ⟨mul_ne_zero (mul_ne_zero hb.ne' (by norm_num)) (inv_ne_zero hleaf),?_⟩
    have hz:T (normalizeChart h (leafAt t s))=(1,w s):=
      Prod.ext (chartCoordinates_chart h u0 hu0 hleaf) rfl
    have heq:chartDisplacement w s=(1/16:ℝ)•T (normalizeChart h (leafAt t s)):=by
      rw [hz]
      simp [chartDisplacement]
    rw [hdis,heq,map_smul,T.symm_apply_apply,normalizeChart,smul_smul,smul_smul]
    try ring
  · have h:=mul_le_mul_of_nonneg_left hgain (show 0≤1-(1/2:ℝ) by norm_num)
    have H:=h.trans htgain
    linarith

/-- Theorem C at the paper's arbitrary η and exact sufficient depth
H_n (defined using B=max(1,ceil(800 n η/(1−2η)))). -/
theorem actual_geometric_realization {D n:ℕ} (hD:2≤D) (hn:2≤n)
    (S:Set (EVec D)) {η δ:ℝ} (hη:0<η) (hη1:η<1/2) (hδ:0<δ)
    (hRank:((preciseDepth (max 1 ⌈800*(n:ℝ)*η/(1-2*η)⌉₊) n+1:ℕ):ℕ∞)≤adaptiveWeight η S):
    GeometricTubeWitness S n δ:=by
  let k:=preciseDepth (max 1 ⌈800*(n:ℝ)*η/(1-2*η)⌉₊) n
  have hex:∃ h:Form (EVec D),HasTree h η k S:=by
    by_contra! H
    have hh:adaptiveWeight η S≤(k:ℕ∞):=adaptiveWeight_le_iff.mpr H
    have hbad: k+1≤k:=ENat.coe_le_coe.mp (hRank.trans hh)
    omega
  obtain ⟨h,ht⟩:=hex
  obtain ⟨W,hW,hcard,hprec⟩:=actual_precision_geometric h hη hη1 hn S ht
  exact actual_geometric_realization_precise hD hn S h hδ (hprec.mono hW)

end
end Directional

end

/-! ## Directional.ActualIndicator -/

@[expose] public section
namespace Directional
open MeasureTheory Set Metric Bornology
open scoped ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1800000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def lineAverage (f:V→ℝ≥0∞) (x u:V) (t:ℝ):ℝ≥0∞:=
  (ENNReal.ofReal (2*t))⁻¹ * ∫⁻ s in Icc (-t) t, f (x+s•u)

def lineMax (S:Set V) (f:V→ℝ≥0∞) (x:V):ℝ≥0∞ :=
  ⨆ u:S, ⨆ t:{t:ℝ // 0<t}, lineAverage f x u.val t.val

def axisAllowed (S:Set V) (v:V):Prop:=
  ∃ u∈S,∃ b:ℝ,b≠0∧v=b•u

def tubeProper (P:ActualTube V):Prop:=
  0<‖P.displacement‖ ∧ 0<P.radius ∧ P.radius≤‖P.displacement‖

def tubeAverage (μ:Measure V) (f:V→ℝ≥0∞) (P:ActualTube V):ℝ≥0∞:=
  (μ (P.set 1))⁻¹ * ∫⁻ y in P.set 1, f y ∂μ

def tubeMax (μ:Measure V) (S:Set V) (f:V→ℝ≥0∞) (x:V):ℝ≥0∞:=
  ⨆ P:{P:ActualTube V // tubeProper P ∧ axisAllowed S P.displacement ∧ x∈P.set 1},
    tubeAverage μ f P.val

def ind (E:Set V):V→ℝ≥0∞:=E.indicator (fun _=>1)

lemma ind_of_mem {E:Set V} {x:V} (hx:x∈E):ind E x=1:=by
  classical
  exact indicator_of_mem hx _

lemma ind_ge (E:Set V) (x:V): 0 ≤ ind E x := zero_le

lemma lineAverage_le (S:Set V) (f:V→ℝ≥0∞) (x:V) {u:V} (hu:u∈S)
    {t:ℝ} (ht:0<t):lineAverage f x u t≤lineMax S f x:=
  (le_iSup (fun t:{t:ℝ // 0<t}=>lineAverage f x u t.val) ⟨t,ht⟩).trans
    (le_iSup (fun u:S=>⨆ t:{t:ℝ // 0<t},lineAverage f x u.val t.val) ⟨u,hu⟩)

lemma actual_line_indicator_tube {S E:Set V} {x:V} {P:ActualTube V}
    {A:ℝ} (hA:1≤A) (hP:tubeProper P) (haxis:axisAllowed S P.displacement)
    (hx:x∈P.set A) (hPE:P.set 1⊆E):
    ENNReal.ofReal (1/(A+1))≤lineMax S (ind E) x:=by
  obtain ⟨u,hu,b,hb,hbv⟩:=haxis
  let v:=P.displacement
  have hv:v≠0:=norm_ne_zero_iff.mp hP.1.ne'
  let a:=axialParam v (x-P.center)
  have ha:|a|≤A/2:=hx.1
  let r:ℝ:=(A+1)*|b| /2
  have hbabs : 0 < |b| :=abs_pos.mpr hb
  have hr:0<r:=by dsimp [r];positivity
  let l:ℝ:= -b*a-|b| /2
  let t:ℝ:= -b*a+|b| /2
  have hI:Icc l t⊆Icc (-r) r:=by
    intro s hs
    have hsabs:|s+b*a| ≤|b| /2:=abs_le.mpr (by dsimp [l,t] at hs;constructor <;> linarith [hs.1,hs.2])
    have hbnd:|s| ≤|b| /2+|b| *(A/2):=by
      have H:=abs_sub (s+b*a) (b*a)
      rw [add_sub_cancel_right,abs_mul] at H
      exact H.trans (add_le_add hsabs (mul_le_mul_of_nonneg_left ha (abs_nonneg _)))
    exact abs_le.mp (hbnd.trans (by dsimp [r];ring_nf;exact le_rfl))
  have hcont:∀ s∈Icc l t,x+s•u∈E:=by
    intro s hs
    apply hPE
    change |axialParam v (x+s•u-P.center)|≤1/2 ∧ ‖transversePart v (x+s•u-P.center)‖≤P.radius
    have he:x+s•u-P.center=(x-P.center)+(s/b)•v:=by
      change _=(x-P.center)+(s/b)•P.displacement
      rw [hbv,smul_smul,div_mul_cancel₀ _ hb]
      abel
    rw [he,axialParam_add_smul hv,transversePart_add_smul hv]
    refine ⟨?_,hx.2⟩
    change |a+s/b| ≤1/2
    have hsabs:|s+b*a| ≤|b| /2:=abs_le.mpr (by dsimp [l,t] at hs;constructor <;> linarith [hs.1,hs.2])
    rw [show a+s/b=(s+b*a)/b by field_simp [hb] <;> ring,abs_div]
    exact (div_le_iff₀ hbabs).mpr (by linarith)
  have hmono:volume (Icc l t)≤∫⁻ s in Icc (-r) r,ind E (x+s•u):=by
    calc
      volume (Icc l t)=∫⁻ s in Icc l t,(1:ℝ≥0∞):=by simp [setLIntegral_const]
      _=∫⁻ s in Icc l t, ind E (x+s•u):=by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (measurableSet_Icc:MeasurableSet (Icc l t))] with s hs
        rw [ind_of_mem (hcont s hs)]
      _≤_:=lintegral_mono_set hI
  rw [Real.volume_Icc,show t-l=|b| by dsimp [t,l];ring] at hmono
  refine le_trans ?_ (lineAverage_le S (ind E) x hu hr)
  unfold lineAverage
  have H:=mul_le_mul_right hmono (ENNReal.ofReal (2*r))⁻¹
  have he:ENNReal.ofReal (1/(A+1))=(ENNReal.ofReal (2*r))⁻¹*ENNReal.ofReal |b|:=by
    rw [←ENNReal.div_eq_inv_mul,←ENNReal.ofReal_div_of_pos (by positivity:0<2*r)]
    congr 1
    dsimp [r]
    field_simp [hbabs.ne',show A+1≠0 by linarith]
    <;> ring
  rw [he]
  exact H

def extendTube (P:ActualTube V) (A:ℝ):ActualTube V:=
  ⟨P.center,A•P.displacement,P.radius⟩

lemma extendTube_set {P:ActualTube V} {A:ℝ} (hA:0<A): (extendTube P A).set 1=P.set A:=by
  have hf (w:V):axialParam (A•P.displacement) w=(axialParam P.displacement w)/A:=by
    unfold axialParam
    rw [real_inner_smul_left,norm_smul,Real.norm_eq_abs,abs_of_pos hA]
    by_cases hv:‖P.displacement‖=0
    · simp [hv]
    · field_simp [hA.ne',hv] <;> ring
  have ht (w:V):transversePart (A•P.displacement) w=transversePart P.displacement w:=by
    simp only [transversePart,hf,smul_smul,div_mul_cancel₀ _ hA.ne']
  ext x
  change (|axialParam (A•P.displacement) (x-P.center)|≤1/2 ∧
    ‖transversePart (A•P.displacement) (x-P.center)‖≤P.radius)↔_
  rw [hf,ht,abs_div,abs_of_pos hA]
  change (|axialParam P.displacement (x-P.center)|/A≤1/2 ∧ _)↔
    (|axialParam P.displacement (x-P.center)|≤A/2 ∧ _)
  rw [div_le_iff₀ hA, show (1:ℝ)/2*A=A/2 by ring]

lemma extendTube_proper {P:ActualTube V} {A:ℝ} (hA:1≤A) (hP:tubeProper P):tubeProper (extendTube P A):=by
  have hpos:0<A:=by linarith
  change 0<‖A•P.displacement‖ ∧ 0<P.radius ∧ P.radius≤‖A•P.displacement‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hpos]
  exact ⟨mul_pos hpos hP.1,hP.2.1,hP.2.2.trans (le_mul_of_one_le_left hP.1.le hA)⟩

lemma extendTube_axis {S:Set V} {P:ActualTube V} {A:ℝ} (hA:1≤A) (hP:axisAllowed S P.displacement):
    axisAllowed S (extendTube P A).displacement:=by
  obtain ⟨u,hu,b,hb,he⟩:=hP
  refine ⟨u,hu,A*b,mul_ne_zero (by linarith) hb,?_⟩
  change A•P.displacement=(A*b)•u
  rw [he,smul_smul]

lemma actual_tube_indicator_tube (μ:Measure V) [μ.IsAddHaarMeasure] {S E:Set V} {x:V}
    {P:ActualTube V} {A:ℝ} (hA:1≤A) (hP:tubeProper P) (haxis:axisAllowed S P.displacement)
    (hx:x∈P.set A) (hPE:P.set 1⊆E):
    ENNReal.ofReal (1/A)≤tubeMax μ S (ind E) x:=by
  have hA':0<A:=by linarith
  have hv:P.displacement≠0:=norm_ne_zero_iff.mp hP.1.ne'
  let Q:=extendTube P A
  have hQ:Q.set 1=P.set A:=extendTube_set hA'
  have hpos:0<μ.real (P.set 1):=by
    let P' :ActualTube V:=P
    -- Positivity requires nonzero length rather than the optional length-one floor.
    have hcore:(strictTube P.center P.displacement P.radius 1).Nonempty:=by
      refine ⟨P.center,?_⟩
      have H:=extended_segment_strict (c:=P.center) hv hP.2.1 (show |(0:ℝ)|<1/2 by norm_num)
      simpa using H
    have hμp:0<μ (strictTube P.center P.displacement P.radius 1):=
      (strictTube_open _ _ _ _).measure_pos μ hcore
    exact ENNReal.toReal_pos (hμp.trans_le (measure_mono (strictTube_subset _ _ _ _))).ne'
      ((circularTube_bounded _ _ _ _).measure_lt_top (μ:=μ)).ne
  have hpfin:μ (P.set 1)≠⊤:=((circularTube_bounded _ _ _ _).measure_lt_top (μ:=μ)).ne
  have hpnz:μ (P.set 1)≠0:=by intro h;change 0<(μ (P.set 1)).toReal at hpos;rw [h,ENNReal.toReal_zero] at hpos;exact (lt_irrefl _ hpos)
  have hPQ:P.set 1⊆Q.set 1:=by
    rw [hQ]
    intro z hz
    exact ⟨hz.1.trans (by linarith),hz.2⟩
  have H:μ (P.set 1)≤∫⁻ y in Q.set 1,ind E y ∂μ:=by
    calc
      μ (P.set 1)=∫⁻ y in P.set 1,(1:ℝ≥0∞) ∂μ:=by simp [setLIntegral_const]
      _=∫⁻ y in P.set 1,ind E y ∂μ:=by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem (circularTube_closed _ _ _ _).measurableSet] with y hy
        rw [ind_of_mem (hPE hy)]
      _≤_:=lintegral_mono_set hPQ
  have hQP:μ (Q.set 1)=ENNReal.ofReal A*μ (P.set 1):=by
    rw [hQ]
    exact actual_tube_volume_scaling μ hv _ hA'.le
  have hQA:ENNReal.ofReal (1/A)=(μ (Q.set 1))⁻¹*μ (P.set 1):=by
    rw [hQP,ENNReal.mul_inv, mul_assoc, ENNReal.inv_mul_cancel hpnz hpfin,mul_one,
      ENNReal.ofReal_div_of_pos hA',ENNReal.ofReal_one,one_div]
    · exact Or.inr hpfin
    · exact Or.inl ENNReal.ofReal_ne_top
  refine (hQA.le.trans (mul_le_mul_right H _)).trans ?_
  exact le_iSup (fun P:{P:ActualTube V // tubeProper P ∧ axisAllowed S P.displacement ∧ x∈P.set 1}=>tubeAverage μ (ind E) P.val)
    ⟨Q,extendTube_proper hA hP,extendTube_axis hA haxis,by rw [hQ];exact hx⟩
end
end Directional

end

/-! ## Directional.ActualWeakObstruction -/

@[expose] public section
namespace Directional
open MeasureTheory Set Metric Bornology Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1600000

variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def allTubeUnion (T:Set (ActualTube V)) (A:ℝ):Set V:=⋃ P∈T,P.set A

lemma finiteTubeUnion_eq (T:Finset (ActualTube V)) (A:ℝ):
    allTubeUnion (↑T:Set (ActualTube V)) A=tubeUnion T A:=rfl

/-- The two genuine physical indicator tests, for arbitrary tube
families, without restriction to a common axis or equal lengths. -/
theorem actual_family_indicator_tests (μ:Measure V) [μ.IsAddHaarMeasure]
    (S:Set V) (T:Set (ActualTube V)) {A:ℝ} (hA:1≤A)
    (hT:∀ P∈T,tubeProper P ∧ axisAllowed S P.displacement)
    {x:V} (hx:x∈allTubeUnion T A):
    ENNReal.ofReal (1/(A+1))≤lineMax S (ind (allTubeUnion T 1)) x ∧
    ENNReal.ofReal (1/A)≤tubeMax μ S (ind (allTubeUnion T 1)) x:=by
  obtain ⟨P,hP,hxP⟩:=mem_iUnion.mp hx |>.imp (fun _ H=>mem_iUnion.mp H)
  have hE:P.set 1⊆allTubeUnion T 1:=fun _ hy=>mem_iUnion.mpr ⟨P,mem_iUnion.mpr ⟨hP,hy⟩⟩
  exact ⟨actual_line_indicator_tube hA (hT P hP).1 (hT P hP).2 hxP hE,
    actual_tube_indicator_tube μ hA (hT P hP).1 (hT P hP).2 hxP hE⟩

def distribution (T:(V→ℝ≥0∞)→V→ℝ≥0∞) (μ:Measure V)
    (E:Set V) (α:ℝ):ℝ≥0∞:=μ {x|ENNReal.ofReal α<T (ind E) x}

def WeakIndicator (T:(V→ℝ≥0∞)→V→ℝ≥0∞) (μ:Measure V) (p C:ℝ):Prop:=
  ∀ E:Set V,NullMeasurableSet E μ→0<μ E→μ E≠⊤→∀ α:ℝ,0<α→
    distribution T μ E α≤ENNReal.ofReal ((C/α)^p)*μ E

def UniformWeakLine (μ:Measure V) (S:Set V) (p C:ℝ):Prop:=
  ∀ W:Finset V,(↑W:Set V)⊆S→WeakIndicator (lineMax (↑W:Set V)) μ p C

def UniformWeakTube (μ:Measure V) (S:Set V) (p C:ℝ):Prop:=
  ∀ W:Finset V,(↑W:Set V)⊆S→WeakIndicator (tubeMax μ (↑W:Set V)) μ p C

lemma actual_weak_gain_ennreal (μ:Measure V) [μ.IsAddHaarMeasure]
    (S:Set V) (T:Set (ActualTube V)) {A p C:ℝ} (hA:1≤A) (hC:0≤C)
    (hT:∀ P∈T,tubeProper P ∧ axisAllowed S P.displacement)
    (hE:NullMeasurableSet (allTubeUnion T 1) μ) (hEp:0<μ (allTubeUnion T 1))
    (hEf:μ (allTubeUnion T 1)≠⊤)
    (hweak:WeakIndicator (lineMax S) μ p C ∨ WeakIndicator (tubeMax μ S) μ p C):
    μ (allTubeUnion T A)≤ENNReal.ofReal (((A+2)*C)^p)*μ (allTubeUnion T 1):=by
  let α:ℝ:=1/(A+2)
  have hα:0<α:=by dsimp [α];positivity
  have hαl:ENNReal.ofReal α<ENNReal.ofReal (1/(A+1)):=by
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    dsimp [α]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hαt:ENNReal.ofReal α<ENNReal.ofReal (1/A):=by
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    dsimp [α]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  have hconst:C/α=(A+2)*C:=by dsimp [α];field_simp [show A+2≠0 by linarith] <;> ring
  rcases hweak with hl|ht
  · have hs:allTubeUnion T A⊆{x|ENNReal.ofReal α<lineMax S (ind (allTubeUnion T 1)) x}:=
      fun _ hx=>hαl.trans_le (actual_family_indicator_tests μ S T hA hT hx).1
    exact (measure_mono hs).trans (by simpa only [distribution,hconst] using hl _ hE hEp hEf α hα)
  · have hs:allTubeUnion T A⊆{x|ENNReal.ofReal α<tubeMax μ S (ind (allTubeUnion T 1)) x}:=
      fun _ hx=>hαt.trans_le (actual_family_indicator_tests μ S T hA hT hx).2
    exact (measure_mono hs).trans (by simpa only [distribution,hconst] using ht _ hE hEp hEf α hα)

theorem actual_weak_gain_bound (μ:Measure V) [μ.IsAddHaarMeasure]
    (S:Set V) (T:Set (ActualTube V)) {A p C:ℝ} (hA:1≤A) (hp:1≤p) (hC:0≤C)
    (hT:∀ P∈T,tubeProper P ∧ axisAllowed S P.displacement)
    (hE:NullMeasurableSet (allTubeUnion T 1) μ) (hEp:0<μ (allTubeUnion T 1))
    (hEf:μ (allTubeUnion T 1)≠⊤)
    (hweak:WeakIndicator (lineMax S) μ p C ∨ WeakIndicator (tubeMax μ S) μ p C):
    (μ (allTubeUnion T A))≠⊤ ∧
    μ.real (allTubeUnion T A)/μ.real (allTubeUnion T 1)≤((A+2)*C)^p:=by
  have H:=actual_weak_gain_ennreal μ S T hA hC hT hE hEp hEf hweak
  have hfin:(ENNReal.ofReal (((A+2)*C)^p)*μ (allTubeUnion T 1))≠⊤:=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hEf
  have hF:μ (allTubeUnion T A)≠⊤:=ne_top_of_le_ne_top hfin H
  refine ⟨hF,?_⟩
  have H':=(ENNReal.toReal_mono hfin H)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)] at H'
  exact (div_le_iff₀ (ENNReal.toReal_pos hEp.ne' hEf)).mpr H'

lemma log_gain_tendsto: Tendsto (fun n:ℕ=>Real.log ((n:ℝ)+1)/256) atTop atTop:=
  (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (1:ℝ)
    tendsto_natCast_atTop_atTop)).atTop_div_const (by norm_num)

/-- Actual finite-axis uniform restricted weak obstruction, all finite
real exponents p≥1. No unformalized maximal-operator implication. -/
theorem actual_infinite_rank_no_weak {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    {η p C:ℝ} (hη:0<η) (hη1:η<1/2) (hp:1≤p) (hC:0≤C)
    (hR:adaptiveWeight η S=⊤):
    ¬UniformWeakLine volume S p C ∧ ¬UniformWeakTube volume S p C:=by
  have hE:∀ᶠ n:ℕ in atTop, (14*C)^p<Real.log ((n:ℝ)+1)/256:=
    log_gain_tendsto.eventually (eventually_gt_atTop _)
  obtain ⟨n,hgain,hn⟩:=(hE.and (eventually_ge_atTop (2:ℕ))).exists
  obtain ⟨W,hW,hcard,T,hTne,hT,htpos,htgain⟩:=
    actual_geometric_realization hD hn S hη hη1 (by norm_num:0<(1:ℝ))
      (by rw [hR];exact le_top)
  have hf:(volume:Measure (EVec D)) (tubeUnion T 1)≠⊤:=
    ((tubeUnion_bounded T 1).measure_lt_top (μ:=volume)).ne
  have hTp:∀ P∈(↑T:Set (ActualTube (EVec D))),
      tubeProper P∧axisAllowed (↑W:Set (EVec D)) P.displacement:=by
    intro P hP
    obtain ⟨hA,hax⟩:=hT P hP
    exact ⟨⟨by linarith [hA.1],hA.2.1,hA.2.2.2⟩,hax⟩
  have hbad:¬(WeakIndicator (lineMax (↑W:Set (EVec D))) volume p C ∨
      WeakIndicator (tubeMax volume (↑W:Set (EVec D))) volume p C):=by
    intro hw
    obtain ⟨_,hb⟩:=actual_weak_gain_bound volume (↑W:Set (EVec D))
      (↑T:Set (ActualTube (EVec D))) (by norm_num:1≤(12:ℝ)) hp hC hTp
      ((tubeUnion_measurable T 1).nullMeasurableSet)
      (by exact ENNReal.toReal_pos_iff.mp htpos |>.1) hf hw
    change volume.real (tubeUnion T 12)/volume.real (tubeUnion T 1)≤((12+2)*C)^p at hb
    norm_num at hb
    exact (not_lt_of_ge (htgain.trans hb)) hgain
  constructor
  · intro h;exact hbad (Or.inl (h W hW))
  · intro h;exact hbad (Or.inr (h W hW))

/-- Exact finite family Kakeya witnesses for every n≥2 with prescribed
dyadic radii, and the fixed extension 12. The log gain diverges. -/
theorem actual_infinite_rank_dyadic {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    {η:ℝ} (hη:0<η) (hη1:η<1/2) (hR:adaptiveWeight η S=⊤):
    ∀ n:ℕ,2≤n→GeometricTubeWitness S n ((1/2:ℝ)^n):=by
  intro n hn
  exact actual_geometric_realization hD hn S hη hη1 (by positivity)
    (by rw [hR];exact le_top)

/-- Real finite-family gain tending to infinity with shrinking
dyadic radius. All indices, tubes, and volumes are actual. -/
theorem actual_infinite_rank_Kakeya {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    {η:ℝ} (hη:0<η) (hη1:η<1/2) (hR:adaptiveWeight η S=⊤):
    ∃ T:ℕ→Finset (ActualTube (EVec D)),
      (∀ n,(T n).Nonempty ∧ ∀ P∈T n,P.admissible ((1/2:ℝ)^(n+2)) ∧ axisAllowed S P.displacement) ∧
      (∀ n,0<volume.real (tubeUnion (T n) 1)) ∧
      Tendsto (fun n=>volume.real (tubeUnion (T n) 12)/volume.real (tubeUnion (T n) 1)) atTop atTop:=by
  classical
  have he (n:ℕ): ∃ T:Finset (ActualTube (EVec D)),T.Nonempty ∧
      (∀ P∈T,P.admissible ((1/2:ℝ)^(n+2)) ∧ axisAllowed S P.displacement) ∧
      0<volume.real (tubeUnion T 1) ∧
      Real.log ((n+2:ℕ)+1:ℝ)/256≤volume.real (tubeUnion T 12)/volume.real (tubeUnion T 1):=by
    obtain ⟨W,hW,_,T,hT,hTa,hTp,hg⟩:=actual_infinite_rank_dyadic hD S hη hη1 hR (n+2) (by omega)
    refine ⟨T,hT,?_,hTp,hg⟩
    intro P hP
    obtain ⟨ha,u,hu,b,hb,hdis⟩:=hTa P hP
    exact ⟨ha,u,hW hu,b,hb,hdis⟩
  choose T hT hA hP hG using he
  refine ⟨T,fun n=>⟨hT n,hA n⟩,hP,?_⟩
  exact tendsto_atTop_mono (fun n=>hG n) (log_gain_tendsto.comp (tendsto_add_atTop_nat 2))

end
end Directional

end

/-! ## Directional.ActualCountableWeak -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1300000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

lemma lineMax_mono {S T:Set V} (hST:S⊆T) (f:V→ℝ≥0∞) (x:V):
    lineMax S f x≤lineMax T f x:=by
  refine iSup_le (fun u=>iSup_le (fun t=>?_))
  exact lineAverage_le T f x (hST u.property) t.property

lemma tubeMax_mono (μ:Measure V) {S T:Set V} (hST:S⊆T) (f:V→ℝ≥0∞) (x:V):
    tubeMax μ S f x≤tubeMax μ T f x:=by
  refine iSup_le (fun P=>?_ )
  obtain ⟨u,hu,b,hb,he⟩:=P.property.2.1
  let Q:{P:ActualTube V // tubeProper P ∧ axisAllowed T P.displacement ∧ x∈P.set 1}:=
    ⟨P.val,P.property.1,⟨u,hST hu,b,hb,he⟩,P.property.2.2⟩
  exact le_iSup (fun Q:{P:ActualTube V // tubeProper P ∧ axisAllowed T P.displacement ∧ x∈P.set 1}=>
    tubeAverage μ f Q.val) Q

def finiteAxes {S:Set V} (W:Finset S):Finset V:=W.map ⟨Subtype.val,Subtype.val_injective⟩
lemma finiteAxes_subset {S:Set V} (W:Finset S):(↑(finiteAxes W):Set V)⊆S:=by
  intro u hu
  obtain ⟨s,hs,rfl⟩:=Finset.mem_map.mp hu
  exact s.property
lemma finiteAxes_mono {S:Set V} {U W:Finset S} (h:U⊆W):
    (↑(finiteAxes U):Set V)⊆↑(finiteAxes W):=Finset.map_subset_map.mpr h

/-- Level sets are exactly the directed union of the finite-axis level
sets. The argument covers all nonnegative inputs and all thresholds,
without assuming measurability or a maximizing direction. -/
theorem lineMax_level_finite (S:Set V) (f:V→ℝ≥0∞) (α:ℝ≥0∞):
    {x|α<lineMax S f x}=⋃ W:Finset S,{x|α<lineMax (↑(finiteAxes W):Set V) f x}:=by
  classical
  ext x
  constructor
  · intro hx
    change α < lineMax S f x at hx
    unfold lineMax at hx
    obtain ⟨u,hu⟩:=lt_iSup_iff.mp hx
    obtain ⟨t,ht⟩:=lt_iSup_iff.mp hu
    let W:Finset S:={u}
    have hu:u.val∈finiteAxes W:=Finset.mem_map.mpr ⟨u,Finset.mem_singleton_self _,rfl⟩
    exact mem_iUnion.mpr ⟨W,ht.trans_le (lineAverage_le _ f x hu t.property)⟩
  · rintro hx
    obtain ⟨W,hw⟩:=mem_iUnion.mp hx
    exact (show α<lineMax (↑(finiteAxes W):Set V) f x from hw).trans_le
      (lineMax_mono (finiteAxes_subset W) f x)

theorem tubeMax_level_finite (μ:Measure V) (S:Set V) (f:V→ℝ≥0∞) (α:ℝ≥0∞):
    {x|α<tubeMax μ S f x}=⋃ W:Finset S,{x|α<tubeMax μ (↑(finiteAxes W):Set V) f x}:=by
  classical
  ext x
  constructor
  · intro hx
    change α < tubeMax μ S f x at hx
    unfold tubeMax at hx
    obtain ⟨P,hP⟩:=lt_iSup_iff.mp hx
    obtain ⟨u,hu,b,hb,he⟩:=P.property.2.1
    let W:Finset S:={⟨u,hu⟩}
    have hU:u∈finiteAxes W:=Finset.mem_map.mpr ⟨⟨u,hu⟩,Finset.mem_singleton_self _,rfl⟩
    let Q:{P:ActualTube V // tubeProper P ∧ axisAllowed (↑(finiteAxes W):Set V) P.displacement ∧ x∈P.set 1}:=
      ⟨P.val,P.property.1,⟨u,hU,b,hb,he⟩,P.property.2.2⟩
    refine mem_iUnion.mpr ⟨W,hP.trans_le ?_⟩
    exact le_iSup (fun Q:{P:ActualTube V // tubeProper P ∧ axisAllowed (↑(finiteAxes W):Set V) P.displacement ∧ x∈P.set 1}=>
      tubeAverage μ f Q.val) Q
  · intro hx
    obtain ⟨W,hw⟩:=mem_iUnion.mp hx
    exact (show α<tubeMax μ (↑(finiteAxes W):Set V) f x from hw).trans_le
      (tubeMax_mono μ (finiteAxes_subset W) f x)

/-- Continuity from below of the actual outer measure gives the full
countable directional maximal distribution bound, including arbitrary
Lebesgue-measurable indicators via NullMeasurableSet. -/
theorem actual_countable_weak_line (μ:Measure V) {S:Set V} (hS:S.Countable)
    {p C:ℝ} (hw:UniformWeakLine μ S p C):WeakIndicator (lineMax S) μ p C:=by
  classical
  letI : Countable S:=hS
  intro E hE hEp hEf α hα
  let U:Finset S→Set V:=fun W=>{x|ENNReal.ofReal α<lineMax (↑(finiteAxes W):Set V) (ind E) x}
  have hdir:Directed (·⊆·) U:=by
    intro W Z
    exact ⟨W∪Z,fun _ hx=>hx.trans_le (lineMax_mono (finiteAxes_mono Finset.subset_union_left) _ _),
      fun _ hx=>hx.trans_le (lineMax_mono (finiteAxes_mono Finset.subset_union_right) _ _)⟩
  unfold distribution
  rw [lineMax_level_finite,hdir.measure_iUnion]
  exact iSup_le (fun W=>hw (finiteAxes W) (finiteAxes_subset W) E hE hEp hEf α hα)

theorem actual_countable_weak_tube (μ:Measure V) {S:Set V} (hS:S.Countable)
    {p C:ℝ} (hw:UniformWeakTube μ S p C):WeakIndicator (tubeMax μ S) μ p C:=by
  classical
  letI : Countable S:=hS
  intro E hE hEp hEf α hα
  let U:Finset S→Set V:=fun W=>{x|ENNReal.ofReal α<tubeMax μ (↑(finiteAxes W):Set V) (ind E) x}
  have hdir:Directed (·⊆·) U:=by
    intro W Z
    exact ⟨W∪Z,fun _ hx=>hx.trans_le (tubeMax_mono μ (finiteAxes_mono Finset.subset_union_left) _ _),
      fun _ hx=>hx.trans_le (tubeMax_mono μ (finiteAxes_mono Finset.subset_union_right) _ _)⟩
  unfold distribution
  rw [tubeMax_level_finite,hdir.measure_iUnion]
  exact iSup_le (fun W=>hw (finiteAxes W) (finiteAxes_subset W) E hE hEp hEf α hα)

/-- Full measurable-union part of Corollary 5.1: any countable axis
family with one uniform restricted weak estimate has bounded gain,
even for uncountably many tubes. -/
theorem actual_countable_union_weak_gain (μ:Measure V) [μ.IsAddHaarMeasure]
    {S:Set V} (hS:S.Countable) (T:Set (ActualTube V)) {A p C:ℝ}
    (hA:1≤A) (hp:1≤p) (hC:0≤C)
    (hT:∀ P∈T,tubeProper P ∧ axisAllowed S P.displacement)
    (hE:NullMeasurableSet (allTubeUnion T 1) μ) (hEp:0<μ (allTubeUnion T 1))
    (hEf:μ (allTubeUnion T 1)≠⊤)
    (hw:UniformWeakLine μ S p C∨UniformWeakTube μ S p C):
    μ (allTubeUnion T A)≠⊤ ∧
    μ.real (allTubeUnion T A)/μ.real (allTubeUnion T 1)≤((A+2)*C)^p:=
  actual_weak_gain_bound μ S T hA hp hC hT hE hEp hEf
    (hw.imp (actual_countable_weak_line μ hS) (actual_countable_weak_tube μ hS))

end
end Directional

end

/-! ## Directional.ActualCharacterizationObstruction -/

@[expose] public section
namespace Directional
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1000000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Actual measurable unions, fixed extension A, arbitrary positive
shrinking radii, divergent extended/original Haar-volume ratio. The
extended volume is allowed to be infinite, so this definition does
not discard potentially obstructing infinite families. -/
def HasKakeyaType (μ:Measure V) (S:Set V):Prop:=
  ∃ (A:ℝ) (δ:ℕ→ℝ) (T:ℕ→Set (ActualTube V)),1≤A ∧
    (∀ n,0<δ n) ∧ Antitone δ ∧ Tendsto δ atTop (𝓝 0) ∧
    (∀ n,∀ P∈T n,P.admissible (δ n) ∧ axisAllowed S P.displacement) ∧
    (∀ n,NullMeasurableSet (allTubeUnion (T n) 1) μ ∧
      NullMeasurableSet (allTubeUnion (T n) A) μ ∧
      0<μ (allTubeUnion (T n) 1) ∧ μ (allTubeUnion (T n) 1)≠⊤) ∧
    (∀ K:ℝ,∀ᶠ n in atTop,ENNReal.ofReal K≤μ (allTubeUnion (T n) A)/μ (allTubeUnion (T n) 1))

theorem actual_infinite_rank_hasKakeya {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    {η:ℝ} (hη:0<η) (hη1:η<1/2) (hR:adaptiveWeight η S=⊤):
    HasKakeyaType volume S:=by
  obtain ⟨T,hT,hpos,hlim⟩:=actual_infinite_rank_Kakeya hD S hη hη1 hR
  refine ⟨12,fun n=>(1/2:ℝ)^(n+2),fun n=>↑(T n),by norm_num,
    fun n=>by positivity,?_,?_,fun n=> (hT n).2,?_,?_⟩
  · intro n m hnm
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤(1/2:ℝ)) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
  · intro n
    exact ⟨(tubeUnion_measurable (T n) 1).nullMeasurableSet,
      (tubeUnion_measurable (T n) 12).nullMeasurableSet,
      (ENNReal.toReal_pos_iff.mp (hpos n)).1,((tubeUnion_bounded (T n) 1).measure_lt_top (μ:=volume)).ne⟩
  · intro K
    filter_upwards [hlim.eventually (eventually_ge_atTop K)] with n hn
    rw [finiteTubeUnion_eq,finiteTubeUnion_eq]
    have hEf:volume (tubeUnion (T n) 1)≠⊤:=((tubeUnion_bounded _ _).measure_lt_top (μ:=volume)).ne
    have hFp:volume (tubeUnion (T n) 12)≠⊤:=((tubeUnion_bounded _ _).measure_lt_top (μ:=volume)).ne
    rw [←ENNReal.ofReal_toReal hFp,←ENNReal.ofReal_toReal hEf,
      ←ENNReal.ofReal_div_of_pos (show 0<(volume (tubeUnion (T n) 1)).toReal from hpos n)]
    exact ENNReal.ofReal_le_ofReal hn

/-- Item (2) implies item (1) of the source theorem B in dimensions≥2. -/
theorem actual_weak_implies_finiteRank {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    {η p C:ℝ} (hη:0<η) (hη1:η<1/2) (hp:1≤p) (hC:0≤C)
    (hweak:UniformWeakLine volume S p C∨UniformWeakTube volume S p C):
    HasFiniteRank η S:=by
  intro hR
  obtain ⟨hL,hT⟩:=actual_infinite_rank_no_weak hD S hη hη1 hp hC hR
  exact hweak.elim hL hT

/-- Item (4) implies item (1) of the source theorem B. -/
theorem actual_noKakeya_implies_finiteRank {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    {η:ℝ} (hη:0<η) (hη1:η<1/2) (hK:¬HasKakeyaType volume S):
    HasFiniteRank η S:=
  fun hR=>hK (actual_infinite_rank_hasKakeya hD S hη hη1 hR)

/-- The source (2) implies (4) for genuine countably many axes and
arbitrary measurable unions. Countability is also proven from rank. -/
theorem actual_weak_excludes_Kakeya {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    (hS:∀ u∈S,‖u‖=1) {η p C:ℝ} (hη:0<η) (hη1:η<1/2)
    (hp:1≤p) (hC:0≤C)
    (hweak:UniformWeakLine volume S p C∨UniformWeakTube volume S p C):
    ¬HasKakeyaType volume S:=by
  intro hK
  have hc:=finiteRank_sphere_countable hη S hS (actual_weak_implies_finiteRank hD S hη hη1 hp hC hweak)
  obtain ⟨A,δ,T,hA,hδ,hanti,hzero,hT,hvol,hlim⟩:=hK
  obtain ⟨n,hn⟩:=(hlim (((A+2)*C)^p+1)).exists
  have hP:∀ P∈T n,tubeProper P∧axisAllowed S P.displacement:=by
    intro P hP
    obtain ⟨hadm,hax⟩:=hT n P hP
    exact ⟨⟨by linarith [hadm.1],hadm.2.1,hadm.2.2.2⟩,hax⟩
  obtain ⟨hF,hb⟩:=actual_countable_union_weak_gain volume hc (T n) hA hp hC hP
    (hvol n).1 (hvol n).2.2.1 (hvol n).2.2.2 hweak
  have hEf:volume (allTubeUnion (T n) 1)≠⊤:=(hvol n).2.2.2
  have hEp:0<volume.real (allTubeUnion (T n) 1):=
    ENNReal.toReal_pos (hvol n).2.2.1.ne' hEf
  rw [←ENNReal.ofReal_toReal hF,←ENNReal.ofReal_toReal hEf,←ENNReal.ofReal_div_of_pos (show 0<(volume (allTubeUnion (T n) 1)).toReal from hEp)] at hn
  have hh:0≤((A+2)*C)^p:=Real.rpow_nonneg (by positivity) _
  have H:=hn.trans (ENNReal.ofReal_le_ofReal hb)
  have H':=ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  simp only [ENNReal.toReal_ofReal hh,ENNReal.toReal_ofReal (by linarith:0≤((A+2)*C)^p+1)] at H'
  linarith
end
end Directional

end

/-! ## Directional.ActualStrongToWeak -/

@[expose] public section
namespace Directional
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- For nonnegative data, the actual strong Lp energy inequality plus
AE measurability, equivalent to the norm inequality for p>0. -/
def StrongEnergy (T:(V→ℝ≥0∞)→V→ℝ≥0∞) (μ:Measure V) (p C:ℝ):Prop:=
  ∀ f:V→ℝ≥0∞,AEMeasurable f μ→(∫⁻ x,f x^p ∂μ)≠⊤→
    AEMeasurable (T f) μ ∧
    (∫⁻ x,T f x^p ∂μ)≤ENNReal.ofReal (C^p)*(∫⁻ x,f x^p ∂μ)

def UniformStrongLine (μ:Measure V) (S:Set V) (p C:ℝ):Prop:=
  ∀ W:Finset V,(↑W:Set V)⊆S→StrongEnergy (lineMax (↑W:Set V)) μ p C

def UniformStrongTube (μ:Measure V) (S:Set V) (p C:ℝ):Prop:=
  ∀ W:Finset V,(↑W:Set V)⊆S→StrongEnergy (tubeMax μ (↑W:Set V)) μ p C

theorem actual_strong_implies_weak (T:(V→ℝ≥0∞)→V→ℝ≥0∞) (μ:Measure V)
    {p C:ℝ} (hp:0<p) (hC:0≤C) (hs:StrongEnergy T μ p C):
    WeakIndicator T μ p C:=by
  classical
  intro E hE hEp hEf α hα
  have hf:AEMeasurable (ind E) μ:=aemeasurable_const.indicator₀ hE
  have hpow:(fun x=>ind E x^p)=ind E:=by
    funext x
    by_cases hx:x∈E
    · simp [ind,hx]
    · simp [ind,hx,ENNReal.zero_rpow_of_pos hp]
  have hmass:(∫⁻ x,ind E x^p ∂μ)=μ E:=by
    rw [hpow,ind,lintegral_indicator_const₀ hE,one_mul]
  obtain ⟨hTm,hT⟩:=hs (ind E) hf (by rw [hmass];exact hEf)
  rw [hmass] at hT
  let a:ℝ≥0∞:=ENNReal.ofReal (α^p)
  have ha:0<a:=ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hα _)
  have haf:a≠⊤:=ENNReal.ofReal_ne_top
  have hsub:{x|ENNReal.ofReal α<T (ind E) x}⊆{x|a≤T (ind E) x^p}:=by
    intro x hx
    change ENNReal.ofReal (α^p)≤T (ind E) x^p
    rw [←ENNReal.ofReal_rpow_of_nonneg hα.le hp.le]
    exact ENNReal.rpow_le_rpow hx.le hp.le
  have hmp:AEMeasurable (fun x=>T (ind E) x^p) μ:=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hTm
  have H:μ {x|a≤T (ind E) x^p}≤(∫⁻ x,T (ind E) x^p ∂μ)/a:=
    meas_ge_le_lintegral_div hmp ha.ne' haf
  have hdiv:(ENNReal.ofReal (C^p)*μ E)/a=ENNReal.ofReal ((C/α)^p)*μ E:=by
    rw [Real.div_rpow hC hα.le,ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hα _),
      ENNReal.div_eq_inv_mul,ENNReal.div_eq_inv_mul]
    change a⁻¹*(ENNReal.ofReal (C^p)*μ E)=_
    rw [mul_assoc]
  calc
    distribution T μ E α≤μ {x|a≤T (ind E) x^p}:=measure_mono hsub
    _≤(∫⁻ x,T (ind E) x^p ∂μ)/a:=H
    _≤(ENNReal.ofReal (C^p)*μ E)/a:=by gcongr
    _=_:=hdiv

theorem actual_strongLine_implies_weak (μ:Measure V) (S:Set V) {p C:ℝ}
    (hp:0<p) (hC:0≤C) (hs:UniformStrongLine μ S p C):
    UniformWeakLine μ S p C:=
  fun W hW=>actual_strong_implies_weak _ μ hp hC (hs W hW)

theorem actual_strongTube_implies_weak (μ:Measure V) (S:Set V) {p C:ℝ}
    (hp:0<p) (hC:0≤C) (hs:UniformStrongTube μ S p C):
    UniformWeakTube μ S p C:=
  fun W hW=>actual_strong_implies_weak _ μ hp hC (hs W hW)

/-- Strong estimate for either single exponent p>1 implies the finite
rank obstruction. In particular Theorem B item (3) implies item (2). -/
theorem actual_single_strong_implies_rank {D:ℕ} (hD:2≤D) (S:Set (EVec D))
    {η p C:ℝ} (hη:0<η) (hη1:η<1/2) (hp:1<p) (hC:0≤C)
    (hs:UniformStrongLine volume S p C∨UniformStrongTube volume S p C):
    HasFiniteRank η S:=
  actual_weak_implies_finiteRank hD S hη hη1 hp.le hC
    (hs.imp (actual_strongLine_implies_weak volume S (by linarith) hC)
      (actual_strongTube_implies_weak volume S (by linarith) hC))
end
end Directional

end

/-! ## Directional.ActualAllDimObstruction -/

@[expose] public section
namespace Directional
open MeasureTheory Set
open scoped ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 1200000

lemma rank_one_dim_ratio (h l:Form (EVec 1)) {x y:EVec 1}
    (hx:h x≠0) (hy:h y≠0):l x/h x=l y/h y:=by
  let e:EVec 1:=EuclideanSpace.single 0 1
  have hrepr (z:EVec 1):z=z 0•e:=by
    ext i
    have hi:i=0:=Fin.eq_zero i
    subst i
    simp [e]
  have Hrepr (z:EVec 1):h z=z 0*h e:=by
    calc
      h z=h (z 0•e):=congrArg h (hrepr z)
      _=_:=by simp
  have Lrepr (z:EVec 1):l z=z 0*l e:=by
    calc
      l z=l (z 0•e):=congrArg l (hrepr z)
      _=_:=by simp
  have hE:h e≠0:=by
    intro he
    exact hx (by rw [Hrepr,he,mul_zero])
  have hx0:x 0≠0:=by intro he;exact hx (by rw [Hrepr,he,zero_mul])
  have hy0:y 0≠0:=by intro he;exact hy (by rw [Hrepr,he,zero_mul])
  rw [Hrepr x,Hrepr y,Lrepr x,Lrepr y]
  field_simp [hx0,hy0,hE] <;> ring

/-- There is at most one projective axis in ambient dimensions 0 or 1,
so there cannot be a depth-one tree for disjoint bands. -/
theorem actual_smallDim_rank {D:ℕ} (hD:D<2) (S:Set (EVec D)) {η:ℝ} (hη1:η<1/2):
    adaptiveWeight η S≤(1:ℕ∞):=by
  apply adaptiveWeight_le_iff.mpr
  intro h ht
  obtain ⟨l,⟨x,hx,hxn⟩,⟨y,hy,hyn⟩⟩:=ht
  have he:D=0∨D=1:=by omega
  rcases he with rfl|rfl
  · have hz:x=0:=Subsingleton.elim _ _
    exact hxn (by rw [hz,map_zero])
  · have hq:=rank_one_dim_ratio h l hxn hyn
    have Hx:=abs_le.mp hx.2.2
    have Hy:=abs_le.mp hy.2.2
    linarith [Hx.2,Hy.1]

theorem smallDim_finiteRank {D:ℕ} (hD:D<2) (S:Set (EVec D)) {η:ℝ}
    (hη1:η<1/2):HasFiniteRank η S:=
  ne_top_of_le_ne_top (by norm_num) (actual_smallDim_rank hD S hη1)

/-- Literal implication (2)⇒(1) in every finite ambient dimension. -/
theorem actual_weak_implies_rank_allDim {D:ℕ} (S:Set (EVec D))
    {η p C:ℝ} (hη:0<η) (hη1:η<1/2) (hp:1≤p) (hC:0≤C)
    (hweak:UniformWeakLine volume S p C∨UniformWeakTube volume S p C):
    HasFiniteRank η S:=by
  by_cases hd:2≤D
  · exact actual_weak_implies_finiteRank hd S hη hη1 hp hC hweak
  · exact smallDim_finiteRank (by omega) S hη1

theorem actual_noKakeya_implies_rank_allDim {D:ℕ} (S:Set (EVec D))
    {η:ℝ} (hη:0<η) (hη1:η<1/2) (hK:¬HasKakeyaType volume S):
    HasFiniteRank η S:=by
  by_cases hd:2≤D
  · exact actual_noKakeya_implies_finiteRank hd S hη hη1 hK
  · exact smallDim_finiteRank (by omega) S hη1

theorem actual_weak_excludes_Kakeya_allDim {D:ℕ} (S:Set (EVec D))
    (hS:∀ u∈S,‖u‖=1) {η p C:ℝ} (hη:0<η) (hη1:η<1/2)
    (hp:1≤p) (hC:0≤C)
    (hweak:UniformWeakLine volume S p C∨UniformWeakTube volume S p C):
    ¬HasKakeyaType volume S:=by
  intro hK
  have hc:=finiteRank_sphere_countable hη S hS (actual_weak_implies_rank_allDim S hη hη1 hp hC hweak)
  obtain ⟨A,δ,T,hA,hδ,hanti,hzero,hT,hvol,hlim⟩:=hK
  obtain ⟨n,hn⟩:=(hlim (((A+2)*C)^p+1)).exists
  have hP:∀ P∈T n,tubeProper P∧axisAllowed S P.displacement:=by
    intro P hP
    obtain ⟨hadm,hax⟩:=hT n P hP
    exact ⟨⟨by linarith [hadm.1],hadm.2.1,hadm.2.2.2⟩,hax⟩
  obtain ⟨hF,hb⟩:=actual_countable_union_weak_gain volume hc (T n) hA hp hC hP
    (hvol n).1 (hvol n).2.2.1 (hvol n).2.2.2 hweak
  have hEf:volume (allTubeUnion (T n) 1)≠⊤:=(hvol n).2.2.2
  have hEp:0<volume.real (allTubeUnion (T n) 1):=
    ENNReal.toReal_pos (hvol n).2.2.1.ne' hEf
  rw [←ENNReal.ofReal_toReal hF,←ENNReal.ofReal_toReal hEf,
    ←ENNReal.ofReal_div_of_pos (show 0<(volume (allTubeUnion (T n) 1)).toReal from hEp)] at hn
  have hh:0≤((A+2)*C)^p:=Real.rpow_nonneg (by positivity) _
  have H:=hn.trans (ENNReal.ofReal_le_ofReal hb)
  have H':=ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  simp only [ENNReal.toReal_ofReal hh,ENNReal.toReal_ofReal (by linarith:0≤((A+2)*C)^p+1)] at H'
  linarith

/-- Items (1),(2),(3),(4) of the paper; exactly the implications not
requiring the pending analytic-estimate direction (1)⇒(3). -/
theorem actual_characterization_obstruction_allDim {D:ℕ} (S:Set (EVec D))
    (hS:∀ u∈S,‖u‖=1) {η:ℝ} (hη:0<η) (hη1:η<1/2):
    ((∃ p C:ℝ,1≤p∧0≤C∧(UniformWeakLine volume S p C∨UniformWeakTube volume S p C))→HasFiniteRank η S) ∧
    ((∀ p:ℝ,1<p→∃ C:ℝ,0≤C∧UniformStrongLine volume S p C∧UniformStrongTube volume S p C)→
      (∃ p C:ℝ,1≤p∧0≤C∧(UniformWeakLine volume S p C∨UniformWeakTube volume S p C))) ∧
    ((∃ p C:ℝ,1≤p∧0≤C∧(UniformWeakLine volume S p C∨UniformWeakTube volume S p C))→¬HasKakeyaType volume S) ∧
    ((¬HasKakeyaType volume S)→HasFiniteRank η S):=by
  refine ⟨?_,?_,?_,actual_noKakeya_implies_rank_allDim S hη hη1⟩
  · rintro ⟨p,C,hp,hC,hw⟩
    exact actual_weak_implies_rank_allDim S hη hη1 hp hC hw
  · intro hs
    obtain ⟨C,hC,hL,hT⟩:=hs 2 (by norm_num)
    exact ⟨2,C,by norm_num,hC,Or.inl (actual_strongLine_implies_weak volume S (by norm_num) hC hL)⟩
  · rintro ⟨p,C,hp,hC,hw⟩
    exact actual_weak_excludes_Kakeya_allDim S hS hη hη1 hp hC hw
end
end Directional

end

/-! ## Directional.ExampleScales -/

@[expose] public section
namespace Directional
open Set Filter MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

def q:ℝ:=1/1000000
lemma q_pos:0<q:=by norm_num [q]
lemma q_lt_one:q<1:=by norm_num [q]
lemma q_le_one:q ≤ 1:=q_lt_one.le
lemma q2_lt_one:q^2<1:=by norm_num [q]

def word (n:ℕ):Type:=Fin n→Bool
instance wordFintype (n:ℕ):Fintype (word n):=inferInstanceAs (Fintype (Fin n→Bool))
def wordCode (n:ℕ):word n≃Fin (2^n):=
  (Fintype.equivFin (word n)).trans (finCongr (by change Fintype.card (Fin n→Bool)=2^n; rw [Fintype.card_pi_const,Fintype.card_bool]))
def leafNumber {n:ℕ} (s:word n):ℕ := 2^n-3+(wordCode n s).val
def t {n:ℕ} (s:word n):ℝ:=q^(leafNumber s)
def tau (n:ℕ):ℝ:=q^(2^(n+1)-4)
def sigma (n:ℕ):ℝ:=q^n
def rho (k:ℕ):ℝ:=q^(k+1)

lemma pow2_ge_add_two (n:ℕ) (hn:2 ≤ n):2^n≥n+2:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [pow_succ]
    by_cases h:2 ≤ n
    · have H:=ih h
      omega
    · have h1:n=1:=by omega
      subst n
      norm_num
lemma leafNumber_bounds {n:ℕ} (hn:2 ≤ n) (s:word n):
    n-1 ≤ leafNumber s ∧ leafNumber s ≤ 2^(n+1)-4:=by
  have hp:=pow2_ge_add_two n hn
  have hs: (wordCode n s).val<2^n:=(wordCode n s).isLt
  unfold leafNumber
  rw [pow_succ]
  omega

lemma leafNumber_same_block {n m:ℕ} (hn:2 ≤ n) (hm:2 ≤ m)
    (s:word n) (w:word m) (he : leafNumber s = leafNumber w) : n=m := by
  by_contra! h
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have hp:2^(n+1) ≤ 2^m:=Nat.pow_le_pow_right (by omega) (by omega)
    have hs:leafNumber s ≤ 2^(n+1)-4:=(leafNumber_bounds hn s).2
    have hw:2^m-3 ≤ leafNumber w:=by unfold leafNumber;omega
    have hbase:4 ≤ 2^(n+1):=Nat.pow_le_pow_right (n:=2) (i:=2) (j:=n+1) (by omega) (by omega)
    omega
  · have hp:2^(m+1) ≤ 2^n:=Nat.pow_le_pow_right (by omega) (by omega)
    have hw:leafNumber w ≤ 2^(m+1)-4:=(leafNumber_bounds hm w).2
    have hs:2^n-3 ≤ leafNumber s:=by unfold leafNumber;omega
    have hbase:4 ≤ 2^(m+1):=Nat.pow_le_pow_right (n:=2) (i:=2) (j:=m+1) (by omega) (by omega)
    omega

lemma t_pos {n:ℕ} (s:word n):0<t s:=pow_pos q_pos _
lemma t_le_one {n:ℕ} (s:word n):t s ≤ 1:=pow_le_one₀ q_pos.le q_le_one
lemma tau_pos (n:ℕ):0<tau n:=pow_pos q_pos _
lemma tau_le_one (n:ℕ):tau n ≤ 1:=pow_le_one₀ q_pos.le q_le_one
lemma tau_le_t {n:ℕ} (hn:2 ≤ n) (s:word n):tau n ≤ t s:=
  pow_le_pow_of_le_one q_pos.le q_le_one (leafNumber_bounds hn s).2
lemma t_bound {n:ℕ} (hn:2 ≤ n) (s:word n):t s ≤ q^(n-1):=
  pow_le_pow_of_le_one q_pos.le q_le_one (leafNumber_bounds hn s).1
lemma tau_bound {n:ℕ} (hn:2 ≤ n):tau n ≤ q^(n-1):=(tau_le_t hn (fun _=>false)).trans (t_bound hn _)
lemma rho_pos (k:ℕ):0<rho k:=pow_pos q_pos _
lemma rho_le_q (k:ℕ):rho k ≤ q:=by unfold rho;exact (pow_le_pow_of_le_one q_pos.le q_le_one (show 1 ≤ k+1 by omega)).trans_eq (pow_one _)
lemma rho_le_one (k:ℕ):rho k ≤ 1:=(rho_le_q k).trans q_le_one
lemma sigma_pos (n:ℕ):0<sigma n:=pow_pos q_pos _
lemma sigma_le_one (n:ℕ):sigma n ≤ 1:=pow_le_one₀ q_pos.le q_le_one

/-- Amplitudes exactly as the manuscript for n≥2. Initial dummy indices
0 and 1 are not used as leaves. -/
def amplitude :ℕ→ℝ
  | 0 =>q
  | n+1 =>if n+1 ≤ 2 then q else amplitude n*tau (n+1)*q^2

lemma amplitude_two:amplitude 2=q:=by norm_num [amplitude]
lemma amplitude_step {n:ℕ} (hn:2 ≤ n):
    amplitude (n+1)=amplitude n*tau (n+1)*q^2:=by
  rw [amplitude,if_neg (by omega)]
lemma amplitude_pos (n:ℕ):0<amplitude n:=by
  induction n with
  |zero=>exact q_pos
  |succ n ih=>
    rw [amplitude];split_ifs
    · exact q_pos
    · exact mul_pos (mul_pos ih (tau_pos _)) (pow_pos q_pos _)
lemma amplitude_step_le {n:ℕ} (hn:2 ≤ n):
    amplitude (n+1) ≤ amplitude n*q^2:=by
  rw [amplitude_step hn]
  exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left (tau_le_one (n+1)) (amplitude_pos n).le) (sq_nonneg _)
lemma amplitude_bound (n:ℕ):amplitude (n+2) ≤ q*(q^2)^n:=by
  induction n with
  |zero=>simp [amplitude_two]
  |succ n ih=>
    rw [show n+1+2=n+2+1 by omega,pow_succ,←mul_assoc]
    exact (amplitude_step_le (by omega)).trans (mul_le_mul_of_nonneg_right ih (sq_nonneg _))

/-- Zero-based digit, so delta n 0 is manuscript delta_1. -/
def delta (n:ℕ):ℕ→ℝ
  | 0 =>amplitude n*sigma n*tau n*q^2
  | k+1 =>delta n k*rho k*tau n*q^2

lemma delta_zero (n:ℕ):delta n 0=amplitude n*sigma n*tau n*q^2:=rfl
lemma delta_succ (n k:ℕ):delta n (k+1)=delta n k*rho k*tau n*q^2:=rfl
lemma delta_pos (n k:ℕ):0<delta n k:=by
  induction k with
  |zero=>unfold delta;exact mul_pos (mul_pos (mul_pos (amplitude_pos n) (sigma_pos n)) (tau_pos n)) (sq_pos_of_pos q_pos)
  |succ k ih=>rw [delta_succ];exact mul_pos (mul_pos (mul_pos ih (rho_pos k)) (tau_pos n)) (sq_pos_of_pos q_pos)
lemma delta_succ_le (n k:ℕ):delta n (k+1) ≤ delta n k*q^2:=by
  rw [delta_succ]
  have H:delta n k*rho k*tau n ≤ delta n k:=by
    calc
      _ ≤ delta n k*1*1:=mul_le_mul (mul_le_mul_of_nonneg_left (rho_le_one k) (delta_pos n k).le) (tau_le_one n) (tau_pos n).le (mul_nonneg (delta_pos n k).le zero_le_one)
      _=_:=by ring
  exact mul_le_mul_of_nonneg_right H (sq_nonneg _)
lemma delta_sep (n k:ℕ):delta n (k+1)/tau n ≤ q^2*delta n k:=by
  rw [delta_succ]
  have H:delta n k*rho k*tau n*q^2/tau n=delta n k*rho k*q^2:=by
    field_simp [(tau_pos n).ne'] <;> ring
  rw [H,mul_comm (q^2) (delta n k)]
  exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left (rho_le_one k) (delta_pos n k).le) (sq_nonneg _)
lemma amplitude_sep {n:ℕ} (hn:2 ≤ n):amplitude (n+1)/tau (n+1)=q^2*amplitude n:=by
  rw [amplitude_step hn]
  field_simp [(tau_pos _).ne'] <;> ring
lemma delta_ratio_bound {n k:ℕ}:
    delta n (k+1)/delta n k ≤ q^2*tau n:=by
  rw [delta_succ]
  have e:delta n k*rho k*tau n*q^2/delta n k=rho k*tau n*q^2:=by field_simp [(delta_pos _ _).ne'] <;> ring
  rw [e,show q^2*tau n=1*tau n*q^2 by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rho_le_one k) (tau_pos n).le) (sq_nonneg _)
lemma delta_iter_bound (n k j:ℕ):delta n (k+j) ≤ delta n k*(q^2)^j:=by
  induction j with
  |zero=>simp
  |succ j ih=>
    rw [show k+(j+1)=k+j+1 by omega,pow_succ,←mul_assoc]
    exact (delta_succ_le n (k+j)).trans (mul_le_mul_of_nonneg_right ih (sq_nonneg _))

def digit {n:ℕ} (s:word n) (k:ℕ):ℝ := if h:k<n then bitValue (s ⟨k,h⟩) else 0
lemma digit_nonneg {n:ℕ} (s:word n) (k:ℕ):0 ≤ digit s k:=by
  unfold digit;split_ifs with h
  · unfold bitValue;split_ifs <;> norm_num
  · norm_num
lemma digit_le_one {n:ℕ} (s:word n) (k:ℕ):digit s k ≤ 1:=by
  unfold digit;split_ifs with h
  · unfold bitValue;split_ifs <;> norm_num
  · norm_num

def term {n:ℕ} (s:word n) (k:ℕ):ℝ:=digit s k*delta n k*(1+rho k*t s)
lemma term_nonneg {n:ℕ} (s:word n) (k:ℕ):0 ≤ term s k:=by
  unfold term; exact mul_nonneg (mul_nonneg (digit_nonneg _ _) (delta_pos _ _).le) (add_nonneg zero_le_one (mul_nonneg (rho_pos _).le (t_pos _).le))
lemma term_le {n:ℕ} (s:word n) (k:ℕ):term s k ≤ 2*delta n k:=by
  unfold term
  have ht:rho k*t s ≤ 1:=mul_le_one₀ (rho_le_one _) (t_pos s).le (t_le_one s)
  calc
    _ ≤ 1*delta n k*2:=mul_le_mul (mul_le_mul_of_nonneg_right (digit_le_one s k) (delta_pos n k).le) (by linarith) (add_nonneg zero_le_one (mul_nonneg (rho_pos k).le (t_pos s).le)) (mul_nonneg zero_le_one (delta_pos n k).le)
    _=_:=by ring

def tail {n:ℕ} (s:word n) (k m:ℕ):ℝ:=∑ j∈Finset.range m,term s (k+j)
lemma tail_nonneg {n:ℕ} (s:word n) (k m:ℕ):0 ≤ tail s k m:=
  Finset.sum_nonneg (fun _ _=>term_nonneg _ _)
lemma tail_bound {n:ℕ} (s:word n) (k m:ℕ):tail s k m ≤ 3*delta n k:=by
  have hsum:(∑ j∈Finset.range m,(q^2)^j) ≤ 3/2:=by
    have hG:(∑ j∈Finset.range m,(q^2)^j)*(1-q^2)=1-(q^2)^m:=geom_sum_mul_neg (q^2) m
    have hp:0 ≤ (q^2)^m:=by positivity
    have H:(∑ j∈Finset.range m,(q^2)^j)*(1-q^2) ≤ 1:=by rw [hG];linarith
    have hq:(1:ℝ)/(1-q^2) ≤ 3/2:=by norm_num [q]
    exact ((le_div_iff₀ (sub_pos.mpr q2_lt_one)).mpr H).trans hq
  unfold tail
  calc
    _ ≤ ∑ j∈Finset.range m, 2*delta n k*(q^2)^j:=
      Finset.sum_le_sum (fun j _=>(term_le s (k+j)).trans (by
        rw [mul_assoc];exact mul_le_mul_of_nonneg_left (delta_iter_bound n k j) (by norm_num)))
    _=2*delta n k*(∑ j∈Finset.range m,(q^2)^j):=by rw [Finset.mul_sum]
    _ ≤ 2*delta n k*(3/2):=mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) (delta_pos _ _).le)
    _=_:=by ring

def z {n:ℕ} (s:word n):ℝ:=amplitude n*(1+sigma n*t s)+tail s 0 n
lemma z_lower {n:ℕ} (s:word n):amplitude n ≤ z s:=by
  unfold z
  have ht:0 ≤ sigma n*t s:=mul_nonneg (sigma_pos _).le (t_pos _).le
  have hx:=mul_le_mul_of_nonneg_left (show 1 ≤ 1+sigma n*t s by linarith) (amplitude_pos n).le
  linarith [tail_nonneg s 0 n]
lemma z_upper {n:ℕ} (hn:2 ≤ n) (s:word n):z s ≤ 2*amplitude n:=by
  unfold z
  have hs: sigma n ≤ q^2:=pow_le_pow_of_le_one q_pos.le q_le_one hn
  have hst:sigma n*t s ≤ q^2:=(mul_le_mul_of_nonneg_left (t_le_one s) (sigma_pos n).le).trans_eq (mul_one _) |>.trans hs
  have hd:delta n 0 ≤ amplitude n*q^2:=by
    rw [delta_zero]
    have H:amplitude n*sigma n*tau n ≤ amplitude n*1*1:=by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (sigma_le_one n) (amplitude_pos n).le) (tau_le_one n) (tau_pos n).le (mul_nonneg (amplitude_pos n).le zero_le_one)
    simp only [mul_one] at H
    exact mul_le_mul_of_nonneg_right H (sq_nonneg _)
  have hh:=mul_le_mul_of_nonneg_left (add_le_add_right hst 1) (amplitude_pos n).le
  have ht:tail s 0 n ≤ 3*(amplitude n*q^2):=(tail_bound s 0 n).trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  have ha:amplitude n*(1+q^2)+3*(amplitude n*q^2) ≤ 2*amplitude n:=by
    calc
      _=amplitude n*(1+4*q^2):=by ring
      _ ≤ amplitude n*2:=mul_le_mul_of_nonneg_left (by norm_num [q]) (amplitude_pos n).le
      _=_:=by ring
  exact (add_le_add hh ht).trans ha
end Example
end
end Directional

end

/-! ## Directional.ExampleDigits -/

@[expose] public section
namespace Directional
open Set Filter MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1700000
namespace Example

def prefixC {n:ℕ} (a:word n) (k:ℕ):ℝ:=
  amplitude n+∑ j∈Finset.range k,digit a j*delta n j
def prefixD {n:ℕ} (a:word n) (k:ℕ):ℝ:=
  amplitude n*sigma n+∑ j∈Finset.range k,digit a j*delta n j*rho j

def PrefixEq {n:ℕ} (a s:word n) (k:ℕ):Prop:=
  ∀ j:Fin n,j.val<k→a j=s j
lemma digit_eq_of_prefix {n:ℕ} {a s:word n} {k j:ℕ} (h:PrefixEq a s k) (hj:j<k):
    digit a j=digit s j:=by
  unfold digit
  split_ifs with hi
  · rw [h ⟨j,hi⟩ hj]
  · rfl

lemma tail_split {n:ℕ} (s:word n) (k m:ℕ):
    tail s 0 (k+m)=tail s 0 k+tail s k m:=by
  unfold tail
  rw [Finset.sum_range_add]
  simp [Nat.zero_add]
lemma tail_head {n:ℕ} (s:word n) (k m:ℕ):
    tail s k (m+1)=term s k+tail s (k+1) m:=by
  unfold tail
  rw [show m+1=1+m by omega,Finset.sum_range_add]
  simp [Nat.add_assoc]
lemma prefix_decompose {n:ℕ} {a s:word n} {k:ℕ} (hp:PrefixEq a s k):
    prefixC a k+prefixD a k*t s=
      amplitude n*(1+sigma n*t s)+tail s 0 k:=by
  unfold prefixC prefixD tail
  rw [add_mul,Finset.sum_mul]
  simp only [Nat.zero_add]
  have H: (∑ j∈Finset.range k,digit a j*delta n j) +
        ∑ j∈Finset.range k,digit a j*delta n j*rho j*t s=
      ∑ j∈Finset.range k,term s j:=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [digit_eq_of_prefix hp (Finset.mem_range.mp hj)]
    unfold term
    ring
  linarith [H]
lemma z_digit_identity {n:ℕ} {a s:word n} {k:ℕ} (hk:k<n) (h:PrefixEq a s k):
    (z s-prefixC a k-prefixD a k*t s)/delta n k=
      digit s k*(1+rho k*t s)+tail s (k+1) (n-k-1)/delta n k:=by
  have H:=prefix_decompose h
  have ht:tail s 0 n=tail s 0 k+term s k+tail s (k+1) (n-k-1):=by
    calc
      _=tail s 0 (k+((n-k-1)+1)):=by congr 1;omega
      _=tail s 0 k+tail s k ((n-k-1)+1):=tail_split s _ _
      _=_:=by rw [tail_head];ring
  unfold z
  rw [ht]
  have hz:amplitude n*(1+sigma n*t s)+(tail s 0 k+term s k+tail s (k+1) (n-k-1))-
      prefixC a k-prefixD a k*t s=term s k+tail s (k+1) (n-k-1):=by linarith
  rw [hz,add_div,term]
  field_simp [(delta_pos n k).ne'] <;> ring

lemma n_q_decay (n:ℕ) (hn:2≤n):(n:ℝ)*q^n≤2*q^2:=by
  induction n with
  |zero=>omega
  |succ n ih=>
    by_cases h:2≤n
    · have H:=ih h
      have hnr:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
      have Hq:((n:ℝ)+1)*q≤n:=by
        have hh:((n:ℝ)+1)*q≤((n:ℝ)+1)*(1/2):=
          mul_le_mul_of_nonneg_left (by norm_num [q]) (by linarith)
        linarith
      rw [Nat.cast_succ,pow_succ,show ((n:ℝ)+1)*(q^n*q)=(((n:ℝ)+1)*q)*q^n by ring]
      exact (mul_le_mul_of_nonneg_right Hq (pow_nonneg q_pos.le _)).trans H
    · have he:n=1:=by omega
      subst n
      norm_num
lemma precise_error {n:ℕ} (hn:2≤n):
    (1+3*q^2)*q^n≤1/(400*(n:ℝ)):=by
  have hnR:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  apply (le_div_iff₀ (by positivity:0<400*(n:ℝ))).mpr
  calc
    _=400*(1+3*q^2)*((n:ℝ)*q^n):=by ring
    _≤400*(1+3*q^2)*(2*q^2):=
      mul_le_mul_of_nonneg_left (n_q_decay n hn) (by nlinarith [sq_nonneg q])
    _≤1:=by norm_num [q]

lemma actual_digit_error {n:ℕ} (hn:2≤n) {a s:word n} {k:ℕ} (hk:k<n)
    (h:PrefixEq a s k):
    |(z s-prefixC a k-prefixD a k*t s)/delta n k-digit s k|≤1/(400*(n:ℝ)):=by
  rw [z_digit_identity hk h]
  have hrw:digit s k*(1+rho k*t s)+tail s (k+1) (n-k-1)/delta n k-digit s k=
    digit s k*rho k*t s+tail s (k+1) (n-k-1)/delta n k:=by ring
  rw [hrw,abs_of_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (digit_nonneg _ _) (rho_pos _).le) (t_pos _).le)
    (div_nonneg (tail_nonneg _ _ _) (delta_pos _ _).le))]
  have hfirst:digit s k*rho k*t s≤q^n:=by
    calc
      _≤1*q*(q^(n-1)):=mul_le_mul (mul_le_mul (digit_le_one _ _) (rho_le_q _) (rho_pos _).le zero_le_one)
        (t_bound hn s) (t_pos s).le (mul_nonneg zero_le_one q_pos.le)
      _=q^n:=by rw [one_mul,mul_comm,←pow_succ];congr 1;omega
  have hsecond:tail s (k+1) (n-k-1)/delta n k≤3*q^2*q^n:=by
    have hratio:delta n (k+1)/delta n k≤rho k*tau n*q^2:=by
      rw [delta_succ];apply (div_le_iff₀ (delta_pos n k)).mpr;ring_nf;exact le_rfl
    calc
      _≤(3*delta n (k+1))/delta n k:=div_le_div_of_nonneg_right (tail_bound _ _ _) (delta_pos _ _).le
      _=3*(delta n (k+1)/delta n k):=by ring
      _≤3*(rho k*tau n*q^2):=mul_le_mul_of_nonneg_left hratio (by norm_num)
      _≤3*(q*q^(n-1)*q^2):=by
        gcongr <;> first | exact rho_le_q _ | exact tau_bound hn | exact (rho_pos _).le | exact (tau_pos _).le | exact q_pos.le
      _=3*q^2*q^n:=by rw [show q*q^(n-1)=q^n by rw [mul_comm,←pow_succ];congr 1;omega];ring
  exact (add_le_add hfirst hsecond).trans (by rw [show q^n+3*q^2*q^n=(1+3*q^2)*q^n by ring];exact precise_error hn)

end Example
end
end Directional

end

/-! ## Directional.ExampleTree -/

@[expose] public section
namespace Directional
open Set Filter MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

def xIndex {D:ℕ} (hD:3≤D):Fin D:=⟨0,by omega⟩
def yIndex {D:ℕ} (hD:3≤D):Fin D:=⟨1,by omega⟩
def zIndex {D:ℕ} (hD:3≤D):Fin D:=⟨2,by omega⟩
def X {D:ℕ} (hD:3≤D):Form (EVec D):=coordForm (xIndex hD)
def Y {D:ℕ} (hD:3≤D):Form (EVec D):=coordForm (yIndex hD)
def Z {D:ℕ} (hD:3≤D):Form (EVec D):=coordForm (zIndex hD)

def rawVec {D n:ℕ} (s:word n):EVec D:=
  (EuclideanSpace.equiv (Fin D) ℝ).symm (fun i=>if i.val=0 then 1 else if i.val=1 then t s else if i.val=2 then z s else 0)
lemma raw_X {D n:ℕ} (hD:3≤D) (s:word n):X hD (rawVec s)=1:=by
  change (if (0:ℕ)=0 then 1 else if (0:ℕ)=1 then t s else if (0:ℕ)=2 then z s else 0)=1
  simp
lemma raw_Y {D n:ℕ} (hD:3≤D) (s:word n):Y hD (rawVec s)=t s:=by
  change (if (1:ℕ)=0 then 1 else if (1:ℕ)=1 then t s else if (1:ℕ)=2 then z s else 0)=t s
  simp
lemma raw_Z {D n:ℕ} (hD:3≤D) (s:word n):Z hD (rawVec s)=z s:=by
  change (if (2:ℕ)=0 then 1 else if (2:ℕ)=1 then t s else if (2:ℕ)=2 then z s else 0)=z s
  simp

lemma rawVec_ne {D n:ℕ} (hD:3≤D) (s:word n):(rawVec s:EVec D)≠0:=by
  intro h
  have H:=raw_X hD s
  rw [h,map_zero] at H
  norm_num at H

def direction {D n:ℕ} (s:word n):EVec D:=tubeUnitAxis (rawVec s)
lemma direction_norm {D n:ℕ} (hD:3≤D) (s:word n):‖(direction s:EVec D)‖=1:=
  tubeUnitAxis_norm (rawVec_ne hD s)
lemma direction_X_ne {D n:ℕ} (hD:3≤D) (s:word n):X hD (direction s)≠0:=by
  unfold direction tubeUnitAxis
  rw [map_smul,raw_X hD,smul_eq_mul,mul_one]
  exact inv_ne_zero (norm_ne_zero_iff.mpr (rawVec_ne hD s))
lemma direction_ratio {D n:ℕ} (hD:3≤D) (s:word n) (l:Form (EVec D)):
    l (direction s)/X hD (direction s)=l (rawVec s):=by
  unfold direction tubeUnitAxis
  rw [map_smul,map_smul,raw_X hD,smul_eq_mul,smul_eq_mul,mul_one]
  field_simp [norm_ne_zero_iff.mpr (rawVec_ne hD s)]

def readingForm {D n:ℕ} (hD:3≤D) (a:word n) (k:ℕ):Form (EVec D):=
  (delta n k)⁻¹•(Z hD-prefixC a k•X hD-prefixD a k•Y hD)
lemma readingForm_formula {D n:ℕ} (hD:3≤D) (a s:word n) (k:ℕ):
    readingForm hD a k (direction s)/X hD (direction s)=
      (z s-prefixC a k-prefixD a k*t s)/delta n k:=by
  rw [direction_ratio hD]
  simp only [readingForm,LinearMap.smul_apply,LinearMap.sub_apply,raw_X,raw_Y,raw_Z,smul_eq_mul,mul_one]
  ring

def prefixSet {D n:ℕ} (a:word n) (k:ℕ):Set (EVec D):=
  {u|∃ s:word n,PrefixEq a s k ∧ u=direction s}

def directions {D:ℕ} (hD:3≤D):Set (EVec D):=
  ⋃ n:{n:ℕ//2≤n},Set.range (direction (D:=D) (n:=n.val))

lemma directions_countable {D:ℕ} (hD:3≤D):(directions hD).Countable:=
  countable_iUnion (fun _=>countable_range _)
lemma directions_sphere {D:ℕ} (hD:3≤D):∀ u∈directions hD,‖u‖=1:=by
  rintro u hu
  obtain ⟨n,s,rfl⟩:=mem_iUnion.mp hu
  exact direction_norm hD s

lemma prefixSet_subset_directions {D n:ℕ} (hD:3≤D) (hn:2≤n) (a:word n) (k:ℕ):
    prefixSet a k⊆directions hD:=by
  rintro u ⟨s,hs,rfl⟩
  exact mem_iUnion.mpr ⟨⟨n,hn⟩,⟨s,rfl⟩⟩

lemma prefix_child_band {D n:ℕ} (hD:3≤D) (hn:2≤n) (a:word n)
    {k:ℕ} (hk:k<n) (b:Bool):
    prefixSet (Function.update a ⟨k,hk⟩ b) (k+1)⊆
      band (X hD) (readingForm hD a k) (1/(400*(n:ℝ))) (bitValue b) (prefixSet a k):=by
  rintro u ⟨s,hs,rfl⟩
  have hp:PrefixEq a s k:=by
    intro j hj
    have hne:j≠⟨k,hk⟩:=by
      intro h
      have H:=congrArg Fin.val h
      change j.val=k at H
      omega
    have H:=hs j (by omega)
    have hU : Function.update (a:Fin n→Bool) ⟨k,hk⟩ b j = a j := Function.update_of_ne hne b a
    exact hU.symm.trans H
  refine ⟨⟨s,hp,rfl⟩,direction_X_ne hD s,?_⟩
  have hb:s ⟨k,hk⟩=b:=by
    have H:=hs ⟨k,hk⟩ (by change k<k+1;omega)
    have hU : Function.update (a:Fin n→Bool) ⟨k,hk⟩ b ⟨k,hk⟩ = b := Function.update_self ⟨k,hk⟩ b a
    exact H.symm.trans hU
  have hd:digit s k=bitValue b:=by simp [digit,hk,hb]
  rw [readingForm_formula hD,←hd]
  exact actual_digit_error hn hk hp

/-- All genuine prefix tests form a complete adaptive tree in the
original projective directions, at the precise tolerance of Theorem C. -/
theorem actual_example_prefix_tree {D n:ℕ} (hD:3≤D) (hn:2≤n)
    (m k:ℕ) (hkm:k+m=n) (a:word n):
    HasTree (X hD) (1/(400*(n:ℝ))) m (prefixSet a k):=by
  induction m generalizing k a with
  |zero=>
    exact ⟨direction a,⟨a,fun _ _=>rfl,rfl⟩,direction_X_ne hD a⟩
  |succ m ih=>
    have hk:k<n:=by omega
    have hstep:(k+1)+m=n:=by omega
    refine ⟨readingForm hD a k,
      (ih (k+1) hstep (Function.update a ⟨k,hk⟩ false)).mono ?_,
      (ih (k+1) hstep (Function.update a ⟨k,hk⟩ true)).mono ?_⟩
    · simpa [bitValue] using prefix_child_band hD hn a hk false
    · simpa [bitValue] using prefix_child_band hD hn a hk true

theorem actual_example_tree {D n:ℕ} (hD:3≤D) (hn:2≤n):
    HasTree (X hD) (1/(400*(n:ℝ))) n (directions hD):=
  (actual_example_prefix_tree hD hn n 0 (by omega) (fun _=>false)).mono
    (prefixSet_subset_directions hD hn _ _)

theorem actual_example_geometric {D n:ℕ} (hD:3≤D) (hn:2≤n) {δ:ℝ} (hδ:0<δ):
    GeometricTubeWitness (directions hD) n δ:=
  actual_geometric_realization_precise (by omega) hn _ (X hD) hδ (actual_example_tree hD hn)

end Example
end
end Directional

end

/-! ## Directional.ExampleAccumulation -/

@[expose] public section
namespace Directional
open Set Filter Metric MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

def firstAxis {D:ℕ} (hD:3 ≤ D):EVec D:=EuclideanSpace.single (xIndex hD) 1
lemma firstAxis_norm {D:ℕ} (hD:3 ≤ D):‖firstAxis hD‖=1:=by
  simp [firstAxis,EuclideanSpace.single, PiLp.norm_single]
lemma firstAxis_Y {D:ℕ} (hD:3 ≤ D):Y hD (firstAxis hD)=0:=by
  change EuclideanSpace.single (xIndex hD) (1:ℝ) (yIndex hD)=0
  rw [PiLp.ofLp_single,Pi.single_apply]
  exact if_neg (by intro h;have H:=congrArg Fin.val h;change (1:ℕ)=0 at H;omega)

lemma rawVec_decomp {D n:ℕ} (hD:3 ≤ D) (s:word n):
    rawVec s=firstAxis hD+t s•EuclideanSpace.single (yIndex hD) 1+
      z s•EuclideanSpace.single (zIndex hD) 1:=by
  ext i
  change (if i.val=0 then 1 else if i.val=1 then t s else if i.val=2 then z s else 0)=
    (EuclideanSpace.single (xIndex hD) 1 i)+t s*(EuclideanSpace.single (yIndex hD) 1 i)+
      z s*(EuclideanSpace.single (zIndex hD) 1 i)
  simp only [PiLp.ofLp_single,Pi.single_apply,Fin.ext_iff,xIndex,yIndex,zIndex]
  by_cases h0:i.val=0
  · simp [h0]
  · by_cases h1:i.val=1
    · simp [h1]
    · by_cases h2:i.val=2
      · simp [h2]
      · simp [h0,h1,h2]

lemma rawVec_error {D n:ℕ} (hD:3 ≤ D) (s:word n):
    ‖(rawVec s:EVec D)-firstAxis hD‖ ≤ t s+z s:=by
  rw [rawVec_decomp hD s]
  rw [show firstAxis hD+t s•EuclideanSpace.single (yIndex hD) 1+
      z s•EuclideanSpace.single (zIndex hD) 1-firstAxis hD=
      t s•EuclideanSpace.single (yIndex hD) 1+z s•EuclideanSpace.single (zIndex hD) 1 by abel]
  have H:=norm_add_le (t s•EuclideanSpace.single (yIndex hD) (1:ℝ))
    (z s•EuclideanSpace.single (zIndex hD) (1:ℝ))
  rw [norm_smul,norm_smul,PiLp.norm_single,PiLp.norm_single,norm_one,
    mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (t_pos s),
    abs_of_nonneg ((amplitude_pos n).le.trans (z_lower s))] at H
  exact H

lemma normalized_error {D n:ℕ} (hD:3 ≤ D) (s:word n):
    dist (direction s:EVec D) (firstAxis hD) ≤ 2*(t s+z s):=by
  let v:EVec D:=rawVec s
  let e:=firstAxis hD
  have hv:0<‖v‖:=norm_pos_iff.mpr (rawVec_ne hD s)
  have hstep:‖direction s-v‖=|1-‖v‖|:=by
    change ‖‖v‖⁻¹•v-v‖=_
    rw [show ‖v‖⁻¹•v-v=(‖v‖⁻¹-1)•v by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs]
    rw [←abs_of_pos hv,←abs_mul]
    congr 1
    simp only [abs_of_pos hv]
    field_simp [hv.ne'] <;> ring
  have h1:‖direction s-v‖ ≤ ‖v-e‖:=by
    rw [hstep,abs_sub_comm,←firstAxis_norm hD]
    exact abs_norm_sub_norm_le _ _
  rw [dist_eq_norm]
  have H:=norm_add_le (direction s-v) (v-e)
  rw [sub_add_sub_cancel] at H
  have h2:‖v-e‖ ≤ t s+z s:=rawVec_error hD s
  change ‖direction s-e‖ ≤ _
  linarith

lemma direction_not_first {D n:ℕ} (hD:3 ≤ D) (s:word n):
    (direction s:EVec D)≠firstAxis hD:=by
  intro h
  have H:=direction_ratio hD s (Y hD)
  rw [h,firstAxis_Y,zero_div,raw_Y] at H
  exact (t_pos s).ne' H.symm

lemma block_uniform_close {D:ℕ} (hD:3 ≤ D) {ε:ℝ} (hε:0<ε):
    ∃ K:ℕ,∀ n:ℕ,K ≤ n→∀ s:word (n+2),
      dist (direction s:EVec D) (firstAxis hD)<ε:=by
  have ht: Tendsto (fun n:ℕ=>q^(n+1)) atTop (𝓝 0):=
    (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt_one).comp (tendsto_add_atTop_nat 1)
  have hz:Tendsto (fun n:ℕ=>q*(q^2)^n) atTop (𝓝 0):=by
    have H: Tendsto (fun n:ℕ=>q*(q^2)^n) atTop (𝓝 (q*0)):=tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg q) q2_lt_one)
    simpa using H
  have ha:Tendsto (fun n:ℕ=>2*(q^(n+1)+2*(q*(q^2)^n))) atTop (𝓝 0):=by
    have H:Tendsto (fun n:ℕ=>2*(q^(n+1)+2*(q*(q^2)^n))) atTop (𝓝 ((2:ℝ)*(0+2*0))) := tendsto_const_nhds.mul (ht.add (tendsto_const_nhds.mul hz))
    simpa using H
  obtain ⟨K,hK⟩:=eventually_atTop.mp (ha.eventually (eventually_lt_nhds hε))
  refine ⟨K,fun n hn s=>?_⟩
  have hx:t s ≤ q^(n+1):=by
    have H:=t_bound (n:=n+2) (by omega) s
    rw [show n+2-1=n+1 by omega] at H
    exact H
  have hy:z s ≤ 2*(q*(q^2)^n):=(z_upper (by omega) s).trans
    (mul_le_mul_of_nonneg_left (amplitude_bound n) (by norm_num))
  exact (normalized_error hD s).trans_lt ((mul_le_mul_of_nonneg_left (add_le_add hx hy) (by norm_num)).trans_lt (hK n hn))

/-- The original constructed set has exactly one accumulation point,
the first unit coordinate vector, in the actual Euclidean topology. -/
theorem actual_example_unique_accumulation {D:ℕ} (hD:3 ≤ D):
    ∀ x:EVec D,AccPt x (𝓟 (directions hD))↔x=firstAxis hD:=by
  intro x
  constructor
  · intro ha
    by_contra! hx
    let e:=firstAxis hD
    let ε:=dist x e/2
    have hε:0<ε:=div_pos (dist_pos.mpr hx) (by norm_num)
    obtain ⟨K,hK⟩:=block_uniform_close hD hε
    let F:Set (EVec D):=⋃ i:Fin (K+2),Set.range (direction (D:=D) (n:=i.val))
    have hF:F.Finite:=finite_iUnion (fun _=>finite_range _)
    have hsub:directions hD∩ball x ε⊆F:=by
      intro y hy
      obtain ⟨n,s,rfl⟩:=mem_iUnion.mp hy.1
      by_cases hn:n.val<K+2
      · exact mem_iUnion.mpr ⟨⟨n.val,hn⟩,⟨s,rfl⟩⟩
      · have hq:K ≤ n.val-2:=by omega
        have hclose:dist (direction s:EVec D) e<ε:=by
          have he:n.val-2+2=n.val:=by omega
          have H:=hK (n.val-2) hq
          rw [he] at H
          exact H s
        have ht:=dist_triangle x (direction s:EVec D) e
        have hy':dist (direction s:EVec D) x<ε:=hy.2
        rw [dist_comm x (direction s:EVec D)] at ht
        dsimp [ε] at hclose hy'
        linarith
    let U:=ball x ε\(F\{x})
    have hU:IsOpen U:=isOpen_ball.sdiff (hF.diff).isClosed
    have hxU:x∈U:=⟨mem_ball_self hε,by simp⟩
    obtain ⟨y,hy,hne⟩:=accPt_iff_nhds.mp ha U (hU.mem_nhds hxU)
    have hyF:y∈F:=hsub ⟨hy.2,hy.1.1⟩
    exact hy.1.2 ⟨hyF,hne⟩
  · rintro rfl
    apply accPt_iff_nhds.mpr
    intro U hU
    obtain ⟨ε,hε,hUE⟩:=Metric.mem_nhds_iff.mp hU
    obtain ⟨K,hK⟩:=block_uniform_close hD hε
    let s:word (K+2):=fun _=>false
    refine ⟨direction s,⟨hUE (hK K le_rfl s),?_⟩,direction_not_first hD s⟩
    exact mem_iUnion.mpr ⟨⟨K+2,by omega⟩,⟨s,rfl⟩⟩

theorem actual_example_fixed_denominator_infinite {D:ℕ} (hD:3 ≤ D) {η:ℝ} (hη:0<η):
    treeWeight (X hD) η (directions hD)=⊤:=by
  by_contra h
  obtain ⟨k,hk⟩:=ENat.ne_top_iff_exists.mp h
  obtain ⟨n,hn⟩:=exists_nat_gt (1/(400*η))
  let m:=max (max n k) 2
  have hm2:2 ≤ m:=le_max_right _ _
  have hmk:k ≤ m:=(le_max_right n k).trans (le_max_left _ _)
  have hmn:n ≤ m:=(le_max_left n k).trans (le_max_left _ _)
  have hmR:0<(m:ℝ):=by exact_mod_cast (show 0 < m by omega)
  have hmN:(n:ℝ) ≤ m:=by exact_mod_cast hmn
  have hbound:1/(400*(m:ℝ)) ≤ η:=by
    apply (div_le_iff₀ (by positivity:0<400*(m:ℝ))).mpr
    have H:= (div_lt_iff₀ (by positivity:0<400*η)).mp (hn.trans_le hmN)
    nlinarith
  have ht:HasTree (X hD) η k (directions hD):=
    ((actual_example_tree hD hm2).tolerance hbound).truncate hmk
  have hw:(treeWeight (X hD) η (directions hD)) ≤ (k:ℕ∞):=hk.ge
  exact (treeWeight_le_iff.mp hw) ht

theorem actual_example_infinite {D:ℕ} (hD:3 ≤ D) {η:ℝ} (hη:0<η):
    adaptiveWeight η (directions hD)=⊤:=by
  have H:treeWeight (X hD) η (directions hD) ≤ adaptiveWeight η (directions hD):=
    le_iSup (fun h:Form (EVec D)=>treeWeight h η (directions hD)) (X hD)
  rw [actual_example_fixed_denominator_infinite hD hη] at H
  exact top_le_iff.mp H

end Example
end
end Directional

end

/-! ## Directional.AnnularFirstOrder -/

@[expose] public section
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1600000

/-- Literal dyadic distance annulus on the real line. -/
def annulus (a:ℝ) (j:ℤ):Set ℝ:={x|(2:ℝ)^j ≤ |x-a| ∧ |x-a|<(2:ℝ)^(j+1)}
def SimplePart (S:Set ℝ):Prop:=∃ a:ℝ,∀ j:ℤ,(S∩annulus a j).Subsingleton

def SimpleCover (K:ℕ) (S:Set ℝ):Prop:=
  ∃ P:Fin K→Set ℝ,(∀ i,SimplePart (P i)) ∧ S⊆⋃ i,P i
def SecondPart (K:ℕ) (S:Set ℝ):Prop:=
  ∃ a:ℝ,∀ j:ℤ,SimpleCover K (S∩annulus a j)
def SecondCover (K L:ℕ) (S:Set ℝ):Prop:=
  ∃ P:Fin K→Set ℝ,(∀ i,SecondPart L (P i)) ∧ S⊆⋃ i,P i

lemma annulus_upper {a x:ℝ} {j:ℤ} (hx:x∈annulus a j):|x-a|<2*(2:ℝ)^j:=by
  have H:=hx.2
  rwa [zpow_add_one₀ (by norm_num:(2:ℝ)≠0),mul_comm] at H

lemma simplePart_subsingleton {S:Set ℝ} (h:S.Subsingleton):SimplePart S:=
  ⟨0,fun _ _ hx _ hy=>h hx.1 hy.1⟩
lemma simplePart_mono {S T:Set ℝ} (h:SimplePart T) (hST:S⊆T):SimplePart S:=by
  obtain ⟨a,ha⟩:=h
  exact ⟨a,fun j _ hx _ hy=>ha j ⟨hST hx.1,hx.2⟩ ⟨hST hy.1,hy.2⟩⟩

lemma simpleCover_mono {S T:Set ℝ} {K:ℕ} (h:SimpleCover K T) (hST:S⊆T):SimpleCover K S:=by
  obtain ⟨P,hP,hT⟩:=h
  exact ⟨P,hP,hST.trans hT⟩
lemma simpleCover_pad {S:Set ℝ} {K L:ℕ} (h:SimpleCover K S) (hKL:K ≤ L):SimpleCover L S:=by
  obtain ⟨P,hP,hS⟩:=h
  let Q:Fin L→Set ℝ:=fun i=>if hi:i.val<K then P ⟨i.val,hi⟩ else ∅
  refine ⟨Q,fun i=>?_,?_⟩
  · unfold Q;split_ifs
    · exact hP _
    · exact simplePart_subsingleton Set.subsingleton_empty
  · intro x hx
    obtain ⟨i,hi⟩:=mem_iUnion.mp (hS hx)
    exact mem_iUnion.mpr ⟨⟨i.val,lt_of_lt_of_le i.isLt hKL⟩,by simpa [Q,i.isLt] using hi⟩

lemma simpleCover_one {S:Set ℝ} (h:SimplePart S):SimpleCover 1 S:=
  ⟨fun _=>S,fun _=>h,fun _ hx=>mem_iUnion.mpr ⟨0,hx⟩⟩

lemma simpleCover_union {S T:Set ℝ} {K L:ℕ} (hS:SimpleCover K S) (hT:SimpleCover L T):
    SimpleCover (K+L) (S∪T):=by
  obtain ⟨P,hP,hSP⟩:=hS
  obtain ⟨Q,hQ,hTQ⟩:=hT
  let R:Fin (K+L)→Set ℝ:=Fin.addCases P Q
  refine ⟨R,fun i=>Fin.addCases (fun j=>by simpa [R] using hP j)
    (fun j=>by simpa [R] using hQ j) i,?_⟩
  intro x hx
  rcases hx with hs|ht
  · obtain ⟨i,hi⟩:=mem_iUnion.mp (hSP hs)
    exact mem_iUnion.mpr ⟨Fin.castAdd L i,by simpa [R] using hi⟩
  · obtain ⟨i,hi⟩:=mem_iUnion.mp (hTQ ht)
    exact mem_iUnion.mpr ⟨Fin.natAdd K i,by simpa [R] using hi⟩

lemma simplePart_second {S:Set ℝ} {K:ℕ} (hK:1 ≤ K) (h:SimplePart S):SecondPart K S:=by
  obtain ⟨a,ha⟩:=h
  exact ⟨a,fun j=>simpleCover_pad (simpleCover_one (simplePart_subsingleton (ha j))) hK⟩

lemma secondPart_mono {S T:Set ℝ} {K:ℕ} (h:SecondPart K T) (hST:S⊆T):SecondPart K S:=by
  obtain ⟨a,ha⟩:=h
  exact ⟨a,fun j=>simpleCover_mono (ha j) (inter_subset_inter hST subset_rfl)⟩

lemma secondCover_mono {S T:Set ℝ} {K L:ℕ} (h:SecondCover K L T) (hST:S⊆T):SecondCover K L S:=by
  obtain ⟨P,hP,hT⟩:=h
  exact ⟨P,hP,hST.trans hT⟩

lemma secondCover_one {S:Set ℝ} {L:ℕ} (h:SecondPart L S):SecondCover 1 L S:=
  ⟨fun _=>S,fun _=>h,fun _ hx=>mem_iUnion.mpr ⟨0,hx⟩⟩
lemma secondCover_of_simple {S:Set ℝ} {K L:ℕ} (hL:1 ≤ L) (h:SimpleCover K S):SecondCover K L S:=by
  obtain ⟨P,hP,hS⟩:=h
  exact ⟨P,fun i=>simplePart_second hL (hP i),hS⟩

lemma secondCover_union {S T:Set ℝ} {K L M:ℕ} (hS:SecondCover K M S) (hT:SecondCover L M T):
    SecondCover (K+L) M (S∪T):=by
  obtain ⟨P,hP,hSP⟩:=hS
  obtain ⟨Q,hQ,hTQ⟩:=hT
  let R:Fin (K+L)→Set ℝ:=Fin.addCases P Q
  refine ⟨R,fun i=>Fin.addCases (fun j=>by simpa [R] using hP j)
    (fun j=>by simpa [R] using hQ j) i,?_⟩
  intro x hx
  rcases hx with hs|ht
  · obtain ⟨i,hi⟩:=mem_iUnion.mp (hSP hs)
    exact mem_iUnion.mpr ⟨Fin.castAdd L i,by simpa [R] using hi⟩
  · obtain ⟨i,hi⟩:=mem_iUnion.mp (hTQ ht)
    exact mem_iUnion.mpr ⟨Fin.natAdd K i,by simpa [R] using hi⟩

def separated {I:Type*} (T:I→ℝ):Prop:=
  ∀ i j,i≠j→1000000*T i ≤ T j ∨ 1000000*T j ≤ T i

lemma separated_subtype {I:Type*} {T:I→ℝ} (h:separated T) (U:Set I):
    separated (fun i:U=>T i.val):=
  fun i j hij=>h i.val j.val (fun he=>hij (Subtype.ext he))

/-- If each output distance is within fixed factors 1/2 and 5/2
of a common scale times geometrically spaced positive observations,
then every true dyadic annulus contains at most one output. -/
lemma simple_from_distances {I:Type*} (T f:I→ℝ) (a L:ℝ)
    (hL:0<L) (ht:∀ i,0<T i) (hs:separated T)
    (h:∀ i,(1/2)*L*T i ≤ |f i-a| ∧ |f i-a| ≤ (5/2)*L*T i):
    SimplePart (range f):=by
  refine ⟨a,fun j x hx y hy=>?_⟩
  obtain ⟨i,rfl⟩:=hx.1
  obtain ⟨k,rfl⟩:=hy.1
  by_contra! hne
  have hik:i≠k:=fun he=>hne (congrArg f he)
  rcases hs i k hik with hsep|hsep
  · have hi:=hx.2.1
    have hka:=annulus_upper hy.2
    have hi' := (h i).2
    have hk' := (h k).1
    have H:=mul_le_mul_of_nonneg_left hsep (show 0 ≤ (1/2)*L by positivity)
    nlinarith [mul_pos hL (ht i)]
  · have hk:=hy.2.1
    have hia:=annulus_upper hx.2
    have hi' := (h i).1
    have hk' := (h k).2
    have H:=mul_le_mul_of_nonneg_left hsep (show 0 ≤ (1/2)*L by positivity)
    nlinarith [mul_pos hL (ht k)]

lemma separated_inv {I:Type*} {T:I→ℝ} (hT:∀ i,0<T i) (hs:separated T):
    separated (fun i=>(T i)⁻¹):=by
  intro i j hij
  rcases hs i j hij with h|h
  · right
    change _ * (T _)⁻¹ ≤ (T _)⁻¹
    rw [←div_eq_mul_inv,←one_div]
    apply (div_le_div_iff₀ (hT j) (hT i)).mpr
    simpa using h
  · left
    change _ * (T _)⁻¹ ≤ (T _)⁻¹
    rw [←div_eq_mul_inv,←one_div]
    apply (div_le_div_iff₀ (hT i) (hT j)).mpr
    simpa using h

lemma abs_add_bounds {x y s:ℝ} (hs:0<s) (hx:|x|=s) (hy:|y| ≤ s/2):
    s/2 ≤ |x+y| ∧ |x+y| ≤ 3*s/2:=by
  have h1:=abs_add_le x y
  have h2:=abs_sub_abs_le_abs_sub x (-y)
  rw [abs_neg,sub_neg_eq_add] at h2
  constructor <;> linarith

lemma numerator_quarter_bounds {x y:ℝ} (hy:|y| ≤ |x|/4):
    3*|x|/4 ≤ |x+y| ∧ |x+y| ≤ 5*|x|/4:=by
  have h1:=abs_add_le x y
  have h2:=abs_sub_abs_le_abs_sub x (-y)
  rw [abs_neg,sub_neg_eq_add] at h2
  constructor <;> linarith

lemma first_order_region_I {A B c d t e:ℝ} (ht:0<t) (hc:c≠0)
    (hr:2*|d| *t ≤ |c|)
    (he:|e| *max |c| (|d| *t) ≤ |c*B-d*A| *t/4):
    let W:=c*B-d*A
    let u:=(A+B*t+e)/(c+d*t)
    (1/2)*(|W|/|c|^2)*t ≤ |u-A/c| ∧ |u-A/c| ≤ (5/2)*(|W|/|c|^2)*t:=by
  dsimp
  let W:=c*B-d*A
  have hc':0 < |c|:=abs_pos.mpr hc
  have hdt:|d*t| ≤ |c|/2:=by rw [abs_mul,abs_of_pos ht];linarith
  have hden:=abs_add_bounds hc' rfl hdt
  have hn:0 < |c+d*t|:=(half_pos hc').trans_le hden.1
  have hne:c+d*t≠0:=abs_pos.mp hn
  have hmain:|W*t/c|=|W| *t/|c|:=by simp [abs_div,abs_mul,abs_of_pos ht]
  have he':|e| ≤ |W*t/c|/4:=by
    rw [hmain,div_div]
    have H:|e| *|c| ≤ |W| *t/4:=
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)).trans he
    apply (le_div_iff₀ (by positivity:0 < |c| *4)).mpr
    nlinarith
  have hnum:=numerator_quarter_bounds he'
  have hformula:(A+B*t+e)/(c+d*t)-A/c=(W*t/c+e)/(c+d*t):=by
    have H : t*d+c≠0 := by rw [mul_comm t d,add_comm]; exact hne
    dsimp [W];field_simp [hc,hne,H] <;> ring_nf <;> field_simp [H] <;> ring
  rw [hformula,abs_div]
  rw [hmain] at hnum
  have hscale:0 ≤ |W| *t/|c|:=by positivity
  constructor
  · have H: (3*(|W| *t/|c|)/4)/(3*|c|/2) ≤ |W*t/c+e|/|c+d*t|:=
      div_le_div_of_nonneg_left (by positivity) hn hden.2 |>.trans
        (div_le_div_of_nonneg_right hnum.1 hn.le)
    have heq:(1/2)*(|W|/|c|^2)*t=(3*(|W| *t/|c|)/4)/(3*|c|/2):=by field_simp [hc'.ne'] <;> ring_nf <;> rw [sq_abs]
    exact heq.le.trans H
  · have H:|W*t/c+e|/|c+d*t| ≤ (5*(|W| *t/|c|)/4)/(|c|/2):=
      (div_le_div_of_nonneg_right hnum.2 hn.le).trans
        (div_le_div_of_nonneg_left (by positivity) (half_pos hc') hden.1)
    have heq:(5*(|W| *t/|c|)/4)/(|c|/2)=(5/2)*(|W|/|c|^2)*t:=by field_simp [hc'.ne'] <;> ring_nf <;> rw [sq_abs]
    exact H.trans heq.le

end
end Directional

end

/-! ## Directional.AnnularFirstCover -/

@[expose] public section
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1500000
lemma first_order_region_II {A B c d t e:ℝ} (ht:0<t) (hd:d≠0)
    (hr:2*|c| ≤ |d| * t)
    (he:|e| * max |c| (|d| * t) ≤ |c*B-d*A| * t/4):
    let W:=c*B-d*A
    let u:=(A+B*t+e)/(c+d*t)
    (1/2)*(|W| /|d|^2)*t⁻¹ ≤ |u-B/d| ∧ |u-B/d| ≤ (5/2)*(|W| /|d|^2)*t⁻¹:=by
  dsimp
  let W:=c*B-d*A
  have hd':0 < |d|:=abs_pos.mpr hd
  have hdt:|c| ≤ |d*t| /2:=by rw [abs_mul,abs_of_pos ht];linarith
  have hden:=abs_add_bounds (show 0 < |d*t| by rw [abs_mul];positivity) rfl hdt
  rw [add_comm] at hden
  have hn:0 < |c+d*t|:=(half_pos (abs_pos.mpr (mul_ne_zero hd ht.ne'))).trans_le hden.1
  have hne:c+d*t≠0:=abs_pos.mp hn
  have hmain:|-W/d|=|W| /|d|:=by rw [abs_div,abs_neg]
  have he':|e| ≤ |-W/d| /4:=by
    rw [hmain,div_div]
    have H:|e| * (|d| * t) ≤ |W| * t/4:=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)).trans he
    apply (le_div_iff₀ (by positivity:0 < |d| * 4)).mpr
    have H':|e| * |d| ≤ |W| /4:=(mul_le_mul_iff_of_pos_right ht).mp (by linarith)
    linarith
  have hnum:=numerator_quarter_bounds he'
  have hformula:(A+B*t+e)/(c+d*t)-B/d=(-W/d+e)/(c+d*t):=by
    have H : t*d+c≠0 := by rw [mul_comm t d,add_comm]; exact hne
    have H' : d*t+c≠0 := by rw [add_comm]; exact hne
    dsimp [W];field_simp [hd,hne,H,H'] <;> ring_nf <;> field_simp [H,H'] <;> ring
  rw [hformula,abs_div]
  rw [hmain] at hnum
  rw [abs_mul,abs_of_pos ht] at hden
  have hscale:0 ≤ |W| /|d|:=by positivity
  constructor
  · have H:(3*(|W| /|d|)/4)/(3*(|d| * t)/2) ≤ |-W/d+e| /|c+d*t|:=
      (div_le_div_of_nonneg_left (by positivity) hn hden.2).trans
        (div_le_div_of_nonneg_right hnum.1 hn.le)
    have heq:(1/2)*(|W| /|d|^2)*t⁻¹=(3*(|W| /|d|)/4)/(3*(|d| * t)/2):=by
      field_simp [hd'.ne',ht.ne'] <;> ring_nf <;> rw [sq_abs] <;> ring
    exact heq.le.trans H
  · have H:|-W/d+e| /|c+d*t| ≤ (5*(|W| /|d|)/4)/(|d| * t/2):=
      (div_le_div_of_nonneg_right hnum.2 hn.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hden.1)
    have heq:(5*(|W| /|d|)/4)/(|d| * t/2)=(5/2)*(|W| /|d|^2)*t⁻¹:=by
      field_simp [hd'.ne',ht.ne'] <;> ring_nf <;> rw [sq_abs] <;> ring
    exact H.trans heq.le

def regionI {I:Type*} (T:I→ℝ) (c d:ℝ):Set I:={i|2*|d| * T i ≤ |c|}
def regionII {I:Type*} (T:I→ℝ) (c d:ℝ):Set I:={i|2*|c| ≤ |d| * T i}
def regionIII {I:Type*} (T:I→ℝ) (c d:ℝ):Set I:=(regionI T c d∪regionII T c d)ᶜ

lemma regionIII_subsingleton {I:Type*} {T:I→ℝ} (ht:∀ i,0<T i) (hs:separated T) (c d:ℝ):
    (regionIII T c d).Subsingleton:=by
  intro i hi j hj
  by_contra! hne
  have hi1:|c|<2*|d| *T i:=lt_of_not_ge (fun h=>hi (Or.inl h))
  have hi2:|d| * T i<2*|c|:=lt_of_not_ge (fun h=>hi (Or.inr h))
  have hj1:|c|<2*|d| *T j:=lt_of_not_ge (fun h=>hj (Or.inl h))
  have hj2:|d| * T j<2*|c|:=lt_of_not_ge (fun h=>hj (Or.inr h))
  have hd:0 < |d|:=by
    by_contra! h
    have hzero:|d|=0:=le_antisymm h (abs_nonneg _)
    rw [hzero, mul_zero,zero_mul] at hi1
    exact (not_lt_of_ge (abs_nonneg _)) hi1
  rcases hs i j hne with H|H
  · have H':1000000*(|d| *T i) ≤ |d| *T j:=by
      have hh:=mul_le_mul_of_nonneg_left H hd.le
      nlinarith
    nlinarith [mul_pos hd (ht i)]
  · have H':1000000*(|d| *T j) ≤ |d| *T i:=by
      have hh:=mul_le_mul_of_nonneg_left H hd.le
      nlinarith
    nlinarith [mul_pos hd (ht j)]

lemma regionI_c_ne {I:Type*} {T:I→ℝ} (ht:∀ i,0<T i) {c d:ℝ}
    (hcd:c≠0∨d≠0) {i:I} (hi:i∈regionI T c d):c≠0:=by
  intro hc
  obtain hd|hd:=hcd
  · exact hd hc
  · have H:2*|d| * T i ≤ |c|:=hi
    rw [hc,abs_zero] at H
    exact (not_lt_of_ge H) (mul_pos (mul_pos (by norm_num) (abs_pos.mpr hd)) (ht i))

lemma regionII_d_ne {I:Type*} {T:I→ℝ} (ht:∀ i,0<T i) {c d:ℝ}
    (hcd:c≠0∨d≠0) {i:I} (hi:i∈regionII T c d):d≠0:=by
  intro hd
  obtain hc|hc:=hcd
  · have H:2*|c| ≤ |d| * T i:=hi
    rw [hd,abs_zero,zero_mul] at H
    exact (not_lt_of_ge H) (mul_pos (by norm_num) (abs_pos.mpr hc))
  · exact hc hd

/-- Literal first-order estimate: two principal one-point-per-annulus
pieces and at most one exceptional observation, uniformly across
degenerate but nonzero denominators. -/
theorem actual_first_order_cover {I:Type*} (T e:I→ℝ)
    (ht:∀ i,0<T i) (hs:separated T) (A B c d:ℝ)
    (hW:c*B-d*A≠0)
    (he:∀ i,|e i| * max |c| (|d| * T i) ≤ |c*B-d*A| * T i/4):
    SimpleCover 3 (range (fun i=>(A+B*T i+e i)/(c+d*T i))):=by
  let f:=fun i=>(A+B*T i+e i)/(c+d*T i)
  have hcd:c≠0∨d≠0:=by
    by_contra! H;apply hW;rw [H.1,H.2,zero_mul,zero_mul,sub_self]
  have hI:SimplePart (f '' regionI T c d):=by
    by_cases h:(regionI T c d).Nonempty
    · obtain ⟨i,hi⟩:=h
      have hc:=regionI_c_ne ht hcd hi
      let U:=regionI T c d
      have hL:0 < |c*B-d*A| /|c|^2:=div_pos (abs_pos.mpr hW) (pow_pos (abs_pos.mpr hc) _)
      have H:=simple_from_distances (fun i:U=>T i.val) (fun i:U=>f i.val) (A/c)
        (|c*B-d*A| /|c|^2) hL (fun i=>ht i.val) (separated_subtype hs U)
        (fun i=>first_order_region_I (ht i.val) hc i.property (he i.val))
      have hEq:range (fun i:U=>f i.val)=f '' U:=by
        ext x;constructor
        · rintro ⟨i,rfl⟩;exact ⟨i.val,i.property,rfl⟩
        · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
      rw [hEq] at H
      exact H
    · exact simplePart_subsingleton (by rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty];exact subsingleton_empty)
  have hII:SimplePart (f '' regionII T c d):=by
    by_cases h:(regionII T c d).Nonempty
    · obtain ⟨i,hi⟩:=h
      have hd:=regionII_d_ne ht hcd hi
      let U:=regionII T c d
      have hL:0 < |c*B-d*A| /|d|^2:=div_pos (abs_pos.mpr hW) (pow_pos (abs_pos.mpr hd) _)
      have H:=simple_from_distances (fun i:U=>(T i.val)⁻¹) (fun i:U=>f i.val) (B/d)
        (|c*B-d*A| /|d|^2) hL (fun i=>inv_pos.mpr (ht i.val))
        (separated_inv (fun i=>ht i.val) (separated_subtype hs U))
        (fun i=>first_order_region_II (ht i.val) hd i.property (he i.val))
      have hEq:range (fun i:U=>f i.val)=f '' U:=by
        ext x;constructor
        · rintro ⟨i,rfl⟩;exact ⟨i.val,i.property,rfl⟩
        · rintro ⟨i,hi,rfl⟩;exact ⟨⟨i,hi⟩,rfl⟩
      rw [hEq] at H
      exact H
    · exact simplePart_subsingleton (by rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty];exact subsingleton_empty)
  have hIII:SimplePart (f '' regionIII T c d):=
    simplePart_subsingleton ((regionIII_subsingleton ht hs c d).image f)
  apply simpleCover_mono (simpleCover_union (simpleCover_union (simpleCover_one hI) (simpleCover_one hII)) (simpleCover_one hIII))
  rintro x ⟨i,rfl⟩
  by_cases h:i∈regionI T c d
  · exact Or.inl (Or.inl ⟨i,h,rfl⟩)
  by_cases h':i∈regionII T c d
  · exact Or.inl (Or.inr ⟨i,h',rfl⟩)
  exact Or.inr ⟨i,fun H=>H.elim h h',rfl⟩
end
end Directional

end

/-! ## Directional.AnnularCombineCore -/

@[expose] public section
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1300000

def groupSeparated (Δ θ:ℕ→ℝ):Prop:=
  ∀ j k:ℕ,j<k→Δ k/θ k ≤ Δ j/(1000000:ℝ)^2

lemma simpleCover_empty (K:ℕ):SimpleCover K (∅:Set ℝ):=
  ⟨fun _=>∅,fun _=>simplePart_subsingleton subsingleton_empty,empty_subset _⟩

/-- Dyadically separated groups, actual possibly varying within-group
distances. At most one group can contribute to each true annulus. -/
theorem secondPart_from_group_distance {I:Type*} (f:I→ℝ) (g:I→ℕ)
    (Δ θ:ℕ→ℝ) (a L:ℝ) (hL:0<L)
    (hΔ:∀ j,0<Δ j) (hθ:∀ j,0<θ j∧θ j ≤ 1)
    (hsep:groupSeparated Δ θ) (K:ℕ)
    (hGroup:∀ j:ℕ,SimpleCover K (f '' {i|g i=j}))
    (hDist:∀ i, (1/4)*L*Δ (g i) ≤ |f i-a| ∧ |f i-a| ≤ (17/4)*L*(Δ (g i)/θ (g i))):
    SecondPart K (range f):=by
  refine ⟨a,fun m=>?_⟩
  by_cases h:(range f∩annulus a m).Nonempty
  · obtain ⟨x,⟨⟨i,rfl⟩,hi⟩⟩:=h
    apply simpleCover_mono (hGroup (g i))
    rintro y ⟨⟨j,rfl⟩,hj⟩
    refine ⟨j,?_,rfl⟩
    by_contra! Hne
    rcases lt_or_gt_of_ne Hne with hlt|hgt
    · have hS:=hsep (g j) (g i) hlt
      have h1:|f j-a| ≤ (17/4)*L*(Δ (g j)/θ (g j)):=(hDist j).2
      have h2: (1/4)*L*Δ (g j) ≤ |f j-a|:=(hDist j).1
      have h3:|f i-a| ≤ (17/4)*L*(Δ (g i)/θ (g i)):=(hDist i).2
      have h4:=mul_le_mul_of_nonneg_left hS (show 0 ≤ (17/4)*L by positivity)
      have h5:=annulus_upper hj
      have h6:=hi.1
      have h7:=mul_pos hL (hΔ (g j))
      nlinarith
    · have hS:=hsep (g i) (g j) hgt
      have h1: (1/4)*L*Δ (g i) ≤ |f i-a|:=(hDist i).1
      have h2:|f j-a| ≤ (17/4)*L*(Δ (g j)/θ (g j)):=(hDist j).2
      have h3:=mul_le_mul_of_nonneg_left hS (show 0 ≤ (17/4)*L by positivity)
      have h4:=hi.2
      have h5:=hj.1
      have h6:=annulus_upper hi
      nlinarith [mul_pos hL (hΔ (g i))]
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact simpleCover_empty K

/-- The intermediate cancellation window contains at most one group.
This applies uniformly, no matter how close c,d are to degeneracy. -/
theorem simpleCover_intermediate {I:Type*} (f:I→ℝ) (g:I→ℕ)
    (Δ θ:ℕ→ℝ) (B:ℝ) (hΔ:∀ j,0<Δ j)
    (hsep:groupSeparated Δ θ) (K:ℕ)
    (hGroup:∀ j:ℕ,SimpleCover K (f '' {i|g i=j}))
    (hMid:∀ i,Δ (g i)/8 ≤ B ∧ B ≤ 8*Δ (g i)/θ (g i)):
    SimpleCover K (range f):=by
  by_cases h:(range f).Nonempty
  · obtain ⟨x,i,rfl⟩:=h
    apply simpleCover_mono (hGroup (g i))
    rintro y ⟨j,rfl⟩
    refine ⟨j,?_,rfl⟩
    by_contra! hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have H:=mul_le_mul_of_nonneg_left (hsep (g j) (g i) hlt) (show (0:ℝ) ≤ 8 by norm_num)
      have hi: B ≤ 8*(Δ (g i)/θ (g i)):=by simpa [mul_div_assoc] using (hMid i).2
      linarith [(hMid j).1,hΔ (g j)]
    · have H:=mul_le_mul_of_nonneg_left (hsep (g i) (g j) hgt) (show (0:ℝ) ≤ 8 by norm_num)
      have hj: B ≤ 8*(Δ (g j)/θ (g j)):=by simpa [mul_div_assoc] using (hMid j).2
      linarith [(hMid i).1,hΔ (g i)]
  · rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact simpleCover_empty K

lemma abs_add_low_bounds {a b Δ:ℝ}
    (ha:|a| ≤ Δ/8) (hb:Δ/2 ≤ |b|) (hb':|b| ≤ 2*Δ):
    3*Δ/8 ≤ |a+b| ∧ |a+b| ≤ 17*Δ/8:=by
  have h1:=abs_add_le a b
  have h2:=abs_sub_abs_le_abs_sub b (-a)
  rw [abs_neg,sub_neg_eq_add,add_comm b a] at h2
  constructor <;> linarith

lemma low_ratio_bounds {a b d Δ L:ℝ} (hL:0<L) (hΔ:0<Δ)
    (ha:|a| ≤ Δ/8) (hb:Δ/2 ≤ |b|) (hb':|b| ≤ 2*Δ)
    (hd:L/2 ≤ |d|) (hd':|d| ≤ 3*L/2):
    (1/4)*(1/L)*Δ ≤ |(a+b)/d| ∧ |(a+b)/d| ≤ (17/4)*(1/L)*Δ:=by
  have H:=abs_add_low_bounds ha hb hb'
  rw [abs_div]
  have hDp:0 < |d|:=(half_pos hL).trans_le hd
  constructor
  · have HH:(3*Δ/8)/(3*L/2) ≤ |a+b| /|d|:=
      (div_le_div_of_nonneg_left (by positivity) hDp hd').trans
        (div_le_div_of_nonneg_right H.1 hDp.le)
    have hEq:(1/4)*(1/L)*Δ=(3*Δ/8)/(3*L/2):=by field_simp [hL.ne'] <;> ring
    exact hEq.le.trans HH
  · have HH:|a+b| /|d| ≤ (17*Δ/8)/(L/2):=
      (div_le_div_of_nonneg_right H.2 hDp.le).trans
        (div_le_div_of_nonneg_left (by positivity) (half_pos hL) hd)
    have hEq:(17*Δ/8)/(L/2)=(17/4)*(1/L)*Δ:=by field_simp [hL.ne'] <;> ring
    exact HH.trans hEq.le
end
end Directional

end

/-! ## Directional.AnnularCombineRegional -/

@[expose] public section
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000

lemma range_subtype_image {I:Type*} (f:I→ℝ) (U:Set I):
    range (fun i:U=>f i.val)=f '' U:=by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i.val,i.property,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,hi⟩,rfl⟩

lemma restrict_group_cover {I:Type*} (f:I→ℝ) (g:I→ℕ) {K:ℕ}
    (hGroup:∀ j:ℕ,SimpleCover K (f '' {i|g i=j})) (U:Set I) (j:ℕ):
    SimpleCover K ((fun i:U=>f i.val) '' {i:U|g i.val=j}):=by
  apply simpleCover_mono (hGroup j)
  rintro x ⟨i,hi,rfl⟩
  exact ⟨i.val,hi,rfl⟩

lemma secondCover_empty (K L:ℕ):SecondCover K L (∅:Set ℝ):=
  ⟨fun _=>∅,fun _=>⟨0,fun _=>simpleCover_mono (simpleCover_empty L) inter_subset_left⟩,empty_subset _⟩

theorem combine_regional_I {I:Type*} (T e:I→ℝ) (g:I→ℕ)
    (Δ θ:ℕ→ℝ) (A B c d:ℝ) (hc:c≠0) (K:ℕ) (hK:1 ≤ K)
    (ht:∀ i,0<T i) (ht1:∀ i,T i ≤ 1) (hs:separated T)
    (hΔ:∀ j,0<Δ j) (hθ:∀ j,0<θ j∧θ j ≤ 1)
    (hsep:groupSeparated Δ θ) (hθt:∀ i,θ (g i) ≤ T i)
    (hreg:∀ i,2*|d| *T i ≤ |c|)
    (he:∀ i,Δ (g i)/2 ≤ |e i| ∧ |e i| ≤ 2*Δ (g i))
    (hGroup:∀ j,SimpleCover K ((fun i=>(A+B*T i+e i)/(c+d*T i)) '' {i|g i=j})):
    SecondCover (1+1+K) K (range (fun i=>(A+B*T i+e i)/(c+d*T i))):=by
  let f:=fun i=>(A+B*T i+e i)/(c+d*T i)
  let W:=c*B-d*A
  let B0:=|W| /|c|
  let hi:Set I:={i|8*Δ (g i)<B0*T i}
  let lo:Set I:={i|B0*T i<Δ (g i)/8}
  let mid:Set I:=(hi∪lo)ᶜ
  have hc':0 < |c|:=abs_pos.mpr hc
  have hb0:0 ≤ B0:=div_nonneg (abs_nonneg _) hc'.le
  have hHigh:SimplePart (f '' hi):=by
    by_cases h:hi.Nonempty
    · obtain ⟨i,hi'⟩:=h
      have hW:W≠0:=by
        intro hh
        have H:8*Δ (g i)<B0*T i:=hi'
        simp [B0,hh] at H
        exact (not_lt_of_ge (hΔ _).le) (by linarith)
      have hL:0 < |W| /|c|^2:=div_pos (abs_pos.mpr hW) (pow_pos hc' _)
      have htail:∀ j:hi,|e j.val| *max |c| (|d| *T j.val) ≤ |W| *T j.val/4:=by
        intro j
        have hj:8*Δ (g j.val)<B0*T j.val:=j.property
        have hmax:max |c| (|d| *T j.val)=|c|:=max_eq_left (by linarith [hreg j.val,mul_nonneg (abs_nonneg d) (ht j.val).le])
        rw [hmax]
        have H:=mul_lt_mul_of_pos_right hj hc'
        have hB:B0*T j.val*|c|=|W| *T j.val:=by dsimp [B0];field_simp [hc'.ne']
        rw [hB] at H
        have Hb:=mul_le_mul_of_nonneg_right (he j.val).2 hc'.le
        linarith
      have H:=simple_from_distances (fun i:hi=>T i.val) (fun i:hi=>f i.val) (A/c)
        (|W| /|c|^2) hL (fun i=>ht i.val) (separated_subtype hs hi)
        (fun i=>first_order_region_I (ht i.val) hc (hreg i.val) (htail i))
      rwa [range_subtype_image] at H
    · rw [Set.not_nonempty_iff_eq_empty.mp h,image_empty]
      exact simplePart_subsingleton subsingleton_empty
  have hLow:SecondPart K (f '' lo):=by
    have hDist:∀ i:lo,(1/4)*(1/|c|)*Δ (g i.val) ≤ |f i.val-A/c| ∧
      |f i.val-A/c| ≤ (17/4)*(1/|c|)*(Δ (g i.val)/θ (g i.val)):=by
      intro i
      have hdt:|d*T i.val| ≤ |c| /2:=by rw [abs_mul,abs_of_pos (ht _)];linarith [hreg i.val]
      have hd:=abs_add_bounds hc' rfl hdt
      have hn:0 < |c+d*T i.val|:=(half_pos hc').trans_le hd.1
      have hne:c+d*T i.val≠0:=abs_pos.mp hn
      have hmain:|W*T i.val/c|=B0*T i.val:=by dsimp [B0];rw [abs_div,abs_mul,abs_of_pos (ht _)];ring
      have hi':B0*T i.val<Δ (g i.val)/8:=i.property
      have hf:f i.val-A/c=(W*T i.val/c+e i.val)/(c+d*T i.val):=by
        have H : T i.val*d+c≠0 := by rw [mul_comm (T i.val) d,add_comm]; exact hne
        dsimp [f,W];field_simp [hc,hne,H] <;> ring_nf <;> field_simp [H] <;> ring
      rw [hf]
      have H:=low_ratio_bounds hc' (hΔ _) (by rw [hmain];exact hi'.le) (he _).1 (he _).2 hd.1 hd.2
      refine ⟨H.1,H.2.trans ?_⟩
      have H':Δ (g i.val) ≤ Δ (g i.val)/θ (g i.val):=(le_div_iff₀ (hθ _).1).mpr
        (by simpa using mul_le_mul_of_nonneg_left (hθ _).2 (hΔ _).le)
      exact mul_le_mul_of_nonneg_left H' (by positivity)
    have H:=secondPart_from_group_distance (fun i:lo=>f i.val) (fun i:lo=>g i.val)
      Δ θ (A/c) (1/|c|) (by positivity) hΔ hθ hsep K (restrict_group_cover f g hGroup lo) hDist
    rwa [range_subtype_image] at H
  have hMid:SimpleCover K (f '' mid):=by
    have hwin:∀ i:mid,Δ (g i.val)/8 ≤ B0 ∧ B0 ≤ 8*Δ (g i.val)/θ (g i.val):=by
      intro i
      have h1: B0*T i.val ≤ 8*Δ (g i.val):=le_of_not_gt (fun h=>i.property (Or.inl h))
      have h2: Δ (g i.val)/8 ≤ B0*T i.val:=le_of_not_gt (fun h=>i.property (Or.inr h))
      refine ⟨h2.trans (by simpa using mul_le_mul_of_nonneg_left (ht1 _) hb0),?_⟩
      exact (le_div_iff₀ (hθ _).1).mpr ((mul_le_mul_of_nonneg_left (hθt _) hb0).trans h1)
    have H:=simpleCover_intermediate (fun i:mid=>f i.val) (fun i:mid=>g i.val)
      Δ θ B0 hΔ hsep K (restrict_group_cover f g hGroup mid) hwin
    rwa [range_subtype_image] at H
  apply secondCover_mono (secondCover_union (secondCover_union
    (secondCover_one (simplePart_second hK hHigh)) (secondCover_one hLow)) (secondCover_of_simple hK hMid))
  rintro x ⟨i,rfl⟩
  by_cases h:i∈hi
  · exact Or.inl (Or.inl ⟨i,h,rfl⟩)
  by_cases h':i∈lo
  · exact Or.inl (Or.inr ⟨i,h',rfl⟩)
  exact Or.inr ⟨i,fun H=>H.elim h h',rfl⟩

end
end Directional

end
