module
public import R604.ActualGroupMajorant

@[expose] public section
namespace R604
open MeasureTheory MeasureTheory.Measure Set Filter
open scoped ENNReal
noncomputable section

/-- The actual parameter-space diagonal dilation, invertible for all
positive radii, so null sets are preserved for every radius vector. -/
def groupDilation {s:ℕ} (r:Fin s→ℝ) (hr:∀i,0<r i):Ambient s≃ₗ[ℝ] Ambient s where
  toFun t:=WithLp.toLp 2 (fun i=>r i*t i)
  invFun t:=WithLp.toLp 2 (fun i=>(r i)⁻¹*t i)
  left_inv t:=by ext i;change (r i)⁻¹*(r i*t i)=_;rw [←mul_assoc,inv_mul_cancel₀ (hr i).ne',one_mul]
  right_inv t:=by ext i;change r i*((r i)⁻¹*t i)=_;rw [←mul_assoc,mul_inv_cancel₀ (hr i).ne',one_mul]
  map_add' t u:=by ext i;change r i*(t i+u i)=r i*t i+r i*u i;ring
  map_smul' a t:=by ext i;change r i*(a*t i)=a*(r i*t i);ring

theorem groupDilation_eval {s:ℕ} (r:Fin s→ℝ) (hr:∀i,0<r i) (t:Ambient s) (i:Fin s):
    groupDilation r hr t i=r i*t i:=rfl

theorem groupDilation_qmp {s:ℕ} (r:Fin s→ℝ) (hr:∀i,0<r i):
    QuasiMeasurePreserving (groupDilation r hr) volume volume:=by
  let e:=groupDilation r hr
  haveI:IsAddHaarMeasure (volume.map e):=e.toContinuousLinearEquiv.isAddHaarMeasure_map _
  refine ⟨e.toContinuousLinearEquiv.continuous.measurable.aemeasurable,?_⟩
  rw [isAddLeftInvariant_eq_smul (volume.map e) volume]
  exact smul_absolutelyContinuous

/-- Any single a.e. input equality gives a single a.e. set of spatial
points on which all full-parameter shifts agree. No rank assumption on
the direction tuple. This is the exact universal-radius transfer. -/
theorem group_shift_ae {n s:ℕ} (v:Fin s→Ambient n) {f g:Ambient n→ℂ} (hfg:f=ᵐ[volume]g):
    ∀ᵐx:Ambient n ∂volume,∀ᵐt:Ambient s ∂volume,f (x-∑i:Fin s,t i • v i)=g (x-∑i:Fin s,t i • v i):=by
  obtain ⟨S,hSub,hS,hNull⟩:=exists_measurable_superset_of_null (ae_iff.mp hfg)
  have hAE:∀ᵐx:Ambient n ∂volume,x∉S:=by
    apply ae_iff.mpr
    simpa using hNull
  have hMap:Measurable (fun p:Ambient s×Ambient n=>p.2-∑i:Fin s,p.1 i • v i):=by fun_prop
  have hSet:MeasurableSet {p:Ambient s×Ambient n|p.2-∑i:Fin s,p.1 i • v i∉S}:=
    hS.compl.preimage hMap
  have hPairs:∀ᵐp:Ambient s×Ambient n ∂volume,p.2-∑i:Fin s,p.1 i • v i∉S:=by
    apply (Measure.ae_prod_iff_ae_ae hSet).mpr
    filter_upwards [] with t
    have H:=(measurePreserving_add_left (volume:Measure (Ambient n)) (-∑i:Fin s,t i • v i)).quasiMeasurePreserving.ae hAE
    simpa [sub_eq_add_neg,add_comm] using H
  have hP:∀ᵐp:Ambient s×Ambient n ∂volume,
      f (p.2-∑i:Fin s,p.1 i • v i)=g (p.2-∑i:Fin s,p.1 i • v i):=by
    filter_upwards [hPairs] with p hp
    by_contra H
    exact hp (hSub H)
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hP)

theorem groupAverage_ae_eq_all {n s:ℕ} (v:Fin s→Ambient n) {f g:Ambient n→ℂ} (hfg:f=ᵐ[volume]g):
    ∀ᵐx:Ambient n∂volume,∀r:Fin s→ℝ, (∀i,0<r i)→groupAverage v r f x=groupAverage v r g x:=by
  filter_upwards [group_shift_ae v hfg] with x hx
  intro r hr
  have hA:∀ᵐt:Ambient s ∂volume,f (x-∑i:Fin s,(r i*t i) • v i)=g (x-∑i:Fin s,(r i*t i) • v i):=by
    filter_upwards [(groupDilation_qmp r hr).ae hx] with t ht
    simpa only [groupDilation_eval] using ht
  unfold groupAverage
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hA] with t ht
  rw [ht]

theorem groupMaximal_ae_eq {α:Type*} {n s:ℕ} (E:Finset α) (V:α→Fin s→Ambient n)
    {f g:Ambient n→ℂ} (hfg:f=ᵐ[volume]g):groupMaximal E V f=ᵐ[volume]groupMaximal E V g:=by
  have hA:∀ᵐx:Ambient n ∂volume,∀z∈E,∀r:Fin s→ℝ, (∀i,0<r i)→groupAverage (V z) r f x=groupAverage (V z) r g x:=
    (ae_ball_iff E.finite_toSet.countable).mpr (fun z _=>groupAverage_ae_eq_all (V z) hfg)
  filter_upwards [hA] with x hx
  unfold groupMaximal
  congr 1
  funext z
  congr 1
  funext hz
  congr 1
  funext r
  congr 1
  funext hr
  rw [hx z hz r hr]

theorem actual_group_finite_strong_two {α:Type*} (n s:ℕ) (E:Finset α)
    (V:α→Fin s→Ambient (n+1)) (f:Ambient (n+1)→ℂ) (hf:AEStronglyMeasurable f volume)
    (hFin:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≠⊤):
    (∫⁻x,(groupMaximal E V f x)^2 ∂volume)≤
      (E.card:ℝ≥0∞)*(24:ℝ≥0∞)^s*(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume):=by
  let g:=hf.mk f
  have hg:Measurable g:=hf.stronglyMeasurable_mk.measurable
  have hfg:f=ᵐ[volume]g:=hf.ae_eq_mk
  have hM:=groupMaximal_ae_eq E V hfg
  have hI:(∫⁻x,(groupMaximal E V f x)^2 ∂volume)=∫⁻x,(groupMaximal E V g x)^2 ∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [hM] with x hx
    rw [hx]
  have hi:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)=∫⁻x,ENNReal.ofReal (‖g x‖^2) ∂volume:=by
    apply lintegral_congr_ae
    filter_upwards [hfg] with x hx
    rw [hx]
  rw [hI,hi]
  exact hardGroup_finite_strong_measurable n s E V g hg (hi ▸ hFin)

end
end R604
