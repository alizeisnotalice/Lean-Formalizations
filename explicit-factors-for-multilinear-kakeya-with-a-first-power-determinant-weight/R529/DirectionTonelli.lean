module
public import R529.FiberVolume

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

lemma lintegral_fin_prod_separate {α:Type*}[MeasurableSpace α](n:ℕ)(μ:Fin n→Measure α)[∀i,SigmaFinite (μ i)]
    (f:Fin n→α→ℝ≥0∞)(hf:∀i,Measurable (f i)):
    (∫⁻x:Fin n→α,∏i,f i (x i) ∂Measure.pi μ)=∏i,∫⁻t,f i t ∂μ i:=by
  induction n with
  | zero=>simp [Measure.pi_empty_univ]
  | succ n ih=>
    let e:=(MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>α) 0).symm
    have hpres:MeasurePreserving e ((μ 0).prod (Measure.pi fun i:Fin n=>μ i.succ)) (Measure.pi μ):=
      (measurePreserving_piFinSuccAbove μ 0).symm
    have hm:Measurable (fun x:Fin (n+1)→α=>∏i,f i (x i)):=Finset.measurable_fun_prod _ fun i _=>(hf i).comp (measurable_pi_apply i)
    rw [←hpres.lintegral_comp hm]
    have he(p:α×(Fin n→α)):(∏i,f i (e p i))=f 0 p.1*∏i:Fin n,f i.succ (p.2 i):=by
      rw [Fin.prod_univ_succ]
      change f 0 (Fin.cons (α:=fun _:Fin (n+1)=>α) p.1 p.2 0)*∏i:Fin n,f i.succ (Fin.cons (α:=fun _:Fin (n+1)=>α) p.1 p.2 i.succ)=_
      simp only [Fin.cons_zero,Fin.cons_succ]
    simp_rw [he]
    have hm2:Measurable (fun z:Fin n→α=>∏i:Fin n,f i.succ (z i)):=Finset.measurable_fun_prod _ fun i _=>(hf i.succ).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (g:=fun z:Fin n→α=>∏i:Fin n,f i.succ (z i)) (hf 0).aemeasurable hm2.aemeasurable,
      ih (fun i=>μ i.succ) (fun i=>f i.succ) (fun i=>hf i.succ),Fin.prod_univ_succ]

def directionPullback {n:ℕ}(f:DirectionBundle n→ℝ≥0∞)(x:Coord n)(v:UnitDirection n):ℝ≥0∞:=
  f (bundleProjection v (WithLp.toLp 2 x))

lemma directionPullback_joint_measurable {n:ℕ}{f:DirectionBundle n→ℝ≥0∞}(hf:Measurable f):
    Measurable (fun p:Coord n×UnitDirection n=>directionPullback f p.1 p.2):=by
  let e:Coord n×UnitDirection n→UnitDirection n×Space n:=fun p=>(p.2,WithLp.toLp 2 p.1)
  have he:Measurable e:=measurable_snd.prodMk ((PiLp.continuous_toLp 2 (fun _:Fin n=>ℝ)).measurable.comp measurable_fst)
  exact (hf.comp (bundleProjection_measurable n)).comp he

def directionMass {m:ℕ}(σ:Measure (UnitDirection (m+1)))(f:DirectionBundle (m+1)→ℝ≥0∞):ℝ≥0∞:=
  ∫⁻v,fiberLIntegral f v ∂σ

def integratedFactor {n:ℕ}(σ:Measure (UnitDirection n))(f:DirectionBundle n→ℝ≥0∞)
    (G:Coord n×Space n→ℝ≥0∞)(x:Coord n):ℝ≥0∞:=
  ∫⁻v,G (x,v.val)*directionPullback f x v ∂σ

lemma integratedFactor_measurable {n:ℕ}(σ:Measure (UnitDirection n))[SigmaFinite σ]
    {f:DirectionBundle n→ℝ≥0∞}(hf:Measurable f){G:Coord n×Space n→ℝ≥0∞}(hG:Measurable G):
    Measurable (integratedFactor σ f G):=by
  have hm:Measurable (fun p:Coord n×UnitDirection n=>G (p.1,p.2.val)):=
    hG.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))
  exact (hm.mul (directionPullback_joint_measurable hf)).lintegral_prod_right'

lemma direction_fiber_line_integral {m:ℕ}{f:DirectionBundle (m+1)→ℝ≥0∞}(hf:Measurable f)
    {G:Coord (m+1)×Space (m+1)→ℝ≥0∞}(hG:Measurable G)(hL:lineBound G 1)(v:UnitDirection (m+1)):
    (∫⁻x,G (x,v.val)*directionPullback f x v)≤fiberLIntegral f v:=by
  let H:Coord (m+1)→ℝ≥0∞:=fun x=>G (x,v.val)*directionPullback f x v
  have hH:Measurable H:=
    (hG.comp (measurable_id.prodMk measurable_const)).mul ((directionPullback_joint_measurable hf).comp
       (measurable_id.prodMk measurable_const))
  change (∫⁻x,H x)≤_
  rw [←(physicalLineChart_measurePreserving v).lintegral_comp hH]
  let P:ℝ×Coord m→ℝ≥0∞:=H∘physicalLineChart v
  change (∫⁻p,P p ∂(volume:Measure ℝ).prod (volume:Measure (Coord m)))≤_
  rw [lintegral_prod_symm P (hH.comp (physicalLineChart_measurePreserving v).measurable).aemeasurable]
  apply lintegral_mono
  intro z
  have he(t:ℝ):P (t,z)=G ((fiberPoint v z).ofLp+t•v.val.ofLp,v.val)*f (fiberBundlePoint v z):=by
    change G (physicalLineChart v (t,z),v.val)*f (bundleProjection v (WithLp.toLp 2 (physicalLineChart v (t,z))))=_
    rw [bundleProjection_physicalLineChart,physicalLineChart_apply]
  simp_rw [he]
  rw [lintegral_mul_const (f:=fun t:ℝ=>G ((fiberPoint v z).ofLp+t•v.val.ofLp,v.val)) _
    (hG.comp (by fun_prop))]
  simpa using mul_le_mul' (hL _ v.val v.property) (le_rfl (a:=f (fiberBundlePoint v z)))

theorem integratedFactor_mass {m:ℕ}(σ:Measure (UnitDirection (m+1)))[SigmaFinite σ]
    {f:DirectionBundle (m+1)→ℝ≥0∞}(hf:Measurable f){G:Coord (m+1)×Space (m+1)→ℝ≥0∞}
    (hG:Measurable G)(hL:lineBound G 1):
    (∫⁻x,integratedFactor σ f G x)≤directionMass σ f:=by
  let h:Coord (m+1)×UnitDirection (m+1)→ℝ≥0∞:=fun p=>G (p.1,p.2.val)*directionPullback f p.1 p.2
  have hm:Measurable h:=
    (hG.comp (measurable_fst.prodMk (measurable_subtypeVal.comp measurable_snd))).mul
      (directionPullback_joint_measurable hf)
  change (∫⁻x,∫⁻v,h (x,v) ∂σ)≤_
  rw [lintegral_lintegral_swap (by exact hm.aemeasurable)]
  exact lintegral_mono (fun v=>direction_fiber_line_integral hf hG hL v)

end
end R529
