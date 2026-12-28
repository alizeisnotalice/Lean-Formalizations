module
public import R529.DirectionTonelli
public import R529.Endpoint
public import Mathlib.Topology.Algebra.Group.Matrix

@[expose] public section
namespace R529
open MeasureTheory Set Finset Filter
open scoped BigOperators ENNReal Topology InnerProductSpace
noncomputable section
set_option maxHeartbeats 500000

def determinantDirection {n:ℕ}(v:Fin n→UnitDirection n):ℝ≥0∞:=
  determinantWeight (fun i=>(v i).val)

lemma determinantDirection_measurable (n:ℕ):Measurable (determinantDirection (n:=n)):=by
  have hM:Measurable (fun v:Fin n→UnitDirection n=>columns (fun i=>(v i).val.ofLp)):=by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    change Measurable (fun v:Fin n→UnitDirection n=>(v j).val.ofLp i)
    exact (measurable_pi_apply i).comp ((PiLp.continuous_ofLp 2 (fun _:Fin n=>ℝ)).measurable.comp (measurable_subtypeVal.comp (measurable_pi_apply j)))
  have hD:Measurable (fun v:Fin n→UnitDirection n=>(columns (fun i=>(v i).val.ofLp)).det):=(continuous_id.matrix_det : Continuous (fun M:Matrix (Fin n) (Fin n) ℝ=>M.det)).measurable.comp hM
  exact (continuous_abs.measurable.comp hD).ennreal_ofReal

def kakeyaIntegrand {n:ℕ}(f:Fin n→DirectionBundle n→ℝ≥0∞)(x:Coord n)(v:Fin n→UnitDirection n):ℝ≥0∞:=
  determinantDirection v*∏i,directionPullback (f i) x (v i)

lemma kakeyaIntegrand_measurable {n:ℕ}{f:Fin n→DirectionBundle n→ℝ≥0∞}(hf:∀i,Measurable (f i)):
    Measurable (fun p:Coord n×(Fin n→UnitDirection n)=>kakeyaIntegrand f p.1 p.2):=by
  unfold kakeyaIntegrand
  apply ((determinantDirection_measurable n).comp measurable_snd).mul
  apply Finset.measurable_fun_prod
  intro i hi
  exact (directionPullback_joint_measurable (hf i)).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))

def kakeyaA {n:ℕ}(σ:Fin n→Measure (UnitDirection n))(f:Fin n→DirectionBundle n→ℝ≥0∞)(x:Coord n):ℝ≥0∞:=
  ∫⁻v,kakeyaIntegrand f x v ∂Measure.pi σ

lemma kakeyaA_measurable {n:ℕ}(σ:Fin n→Measure (UnitDirection n))[∀i,SigmaFinite (σ i)]
    {f:Fin n→DirectionBundle n→ℝ≥0∞}(hf:∀i,Measurable (f i)):Measurable (kakeyaA σ f):=
  (kakeyaIntegrand_measurable hf).lintegral_prod_right'

lemma kakeya_factor_point {n:ℕ}(σ:Fin n→Measure (UnitDirection n))[∀i,SigmaFinite (σ i)]
    {f:Fin n→DirectionBundle n→ℝ≥0∞}(hf:∀i,Measurable (f i))
    {G:Coord n×Space n→ℝ≥0∞}(hG:Measurable G)(x:Coord n)(F K:ℝ≥0∞)
    (h:∀v:Fin n→Space n,(∀i,‖v i‖=1)→F*determinantWeight v≤K^n*∏i,G (x,v i)):
    F*kakeyaA σ f x≤K^n*∏i,integratedFactor (σ i) (f i) G x:=by
  unfold kakeyaA
  have hz:Measurable (fun v:Fin n→UnitDirection n=>kakeyaIntegrand f x v):=
    (kakeyaIntegrand_measurable hf).comp (measurable_const.prodMk measurable_id)
  rw [←lintegral_const_mul _ hz]
  let z:Fin n→UnitDirection n→ℝ≥0∞:=fun i v=>G (x,v.val)*directionPullback (f i) x v
  have hm:∀i,Measurable (z i):=fun i=>
    (hG.comp (measurable_const.prodMk measurable_subtypeVal)).mul
      ((directionPullback_joint_measurable (hf i)).comp (measurable_const.prodMk measurable_id))
  calc
    _≤∫⁻v,K^n*∏i,z i (v i) ∂Measure.pi σ:=by
      apply lintegral_mono
      intro v
      change F*(determinantDirection v*∏i,directionPullback (f i) x (v i))≤K^n*∏i,z i (v i)
      rw [←mul_assoc]
      calc
        _≤(K^n*∏i,G (x,(v i).val))*∏i,directionPullback (f i) x (v i):=
          mul_le_mul' (h (fun i=>(v i).val) (fun i=>(v i).property)) le_rfl
        _=_:=by rw [mul_assoc,←Finset.prod_mul_distrib]
    _=_:=by
      rw [lintegral_const_mul (f:=fun v:Fin n→UnitDirection n=>∏i,z i (v i)) _
        (Finset.measurable_fun_prod _ fun i _=>(hm i).comp (measurable_pi_apply i)),
        lintegral_fin_prod_separate n σ z hm]
      rfl

def densityTruncation {n:ℕ}(U:Coord n→ℝ≥0∞)(k:ℕ):Coord n→ℝ≥0∞:=
  (expandingCube n k).indicator (fun x=>min (U x) (k:ℝ≥0∞))

lemma densityTruncation_measurable {n:ℕ}{U:Coord n→ℝ≥0∞}(hU:Measurable U)(k:ℕ):
    Measurable (densityTruncation U k):=
  (hU.min measurable_const).indicator (cubeRect_measurable _ _)

lemma densityTruncation_le {n:ℕ}(U:Coord n→ℝ≥0∞)(k:ℕ)(x:Coord n):densityTruncation U k x≤U x:=by
  by_cases hx:x∈expandingCube n k
  · rw [densityTruncation,indicator_of_mem hx];exact min_le_left _ _
  · rw [densityTruncation,indicator_of_notMem hx];exact bot_le

lemma densityTruncation_mono {n:ℕ}(U:Coord n→ℝ≥0∞)(x:Coord n):
    Monotone (fun k=>densityTruncation U k x):=by
  intro k l hkl
  by_cases hx:x∈expandingCube n k
  · change densityTruncation U k x≤densityTruncation U l x
    simp only [densityTruncation,indicator_of_mem hx,indicator_of_mem (expandingCube_mono n hkl hx)]
    exact min_le_min le_rfl (by exact_mod_cast hkl)
  · change densityTruncation U k x≤densityTruncation U l x
    rw [densityTruncation,indicator_of_notMem hx];exact bot_le

lemma densityTruncation_iSup {n:ℕ}(U:Coord n→ℝ≥0∞)(x:Coord n):
    ⨆k,densityTruncation U k x=U x:=by
  apply le_antisymm (iSup_le fun k=>densityTruncation_le U k x)
  have hx:x∈⋃k,expandingCube n k:=by rw [expandingCube_cover];exact mem_univ _
  rcases mem_iUnion.mp hx with ⟨k,hk⟩
  by_contra! h
  have ht:(⨆k,densityTruncation U k x)<(∞:ℝ≥0∞):=h.trans_le le_top
  have hN:∃l:ℕ,(⨆k,densityTruncation U k x)<(l:ℝ≥0∞):=by
    rw [←ENNReal.iSup_natCast] at ht;exact lt_iSup_iff.mp ht
  rcases hN with ⟨l,hl⟩
  let j:=max k l
  have hj:x∈expandingCube n j:=expandingCube_mono n (le_max_left _ _) hk
  have hlt:(⨆k,densityTruncation U k x)<densityTruncation U j x:=by
    rw [densityTruncation,indicator_of_mem hj]
    exact lt_min h (hl.trans_le (by exact_mod_cast le_max_right k l))
  exact (not_lt_of_ge (le_iSup (fun k=>densityTruncation U k x) j)) hlt

lemma densityTruncation_lt_top {n:ℕ}(U:Coord n→ℝ≥0∞)(k:ℕ)(x:Coord n):densityTruncation U k x<∞:=by
  by_cases hx:x∈expandingCube n k
  · rw [densityTruncation,indicator_of_mem hx];exact (min_le_right _ _).trans_lt (ENNReal.natCast_lt_top k)
  · rw [densityTruncation,indicator_of_notMem hx];exact ENNReal.zero_lt_top

lemma densityTruncation_mass_finite {n:ℕ}(U:Coord n→ℝ≥0∞)(k:ℕ):
    (∫⁻x,densityTruncation U k x)<∞:=by
  calc
    _≤∫⁻x,(expandingCube n k).indicator (fun _:Coord n=>(k:ℝ≥0∞)) x:=by
      apply lintegral_mono
      intro x
      by_cases hx:x∈expandingCube n k
      · rw [densityTruncation,indicator_of_mem hx,indicator_of_mem hx];exact min_le_right _ _
      · rw [densityTruncation,indicator_of_notMem hx,indicator_of_notMem hx]
    _<∞:=by
      have hs:MeasurableSet (expandingCube n k):=cubeRect_measurable _ _
      rw [lintegral_indicator hs,lintegral_const,Measure.restrict_apply_univ]
      change (k:ℝ≥0∞)*volume (cubeRect (expandingCorner n k) (expandingSide k))<∞
      rw [cubeRect_volume _ (by unfold expandingSide;positivity)]
      exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top k) ENNReal.ofReal_lt_top

end
end R529
