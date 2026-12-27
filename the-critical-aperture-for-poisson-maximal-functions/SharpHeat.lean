module

public import Mathlib
public import R245.ActualHeatJensen

@[expose] public section

/-!
# Heat maximal inequality for the subcritical Poisson estimate

The tail recursion, layer integrals and dyadic maximal bound are adapted from
the PTZ R245 modules ActualRotaTail, ActualRotaMomentCore, ActualRotaSharp and
ActualHeatMaxComplete. Fatou's lemma passes to arbitrary positive times
directly from the explicit Gaussian kernel.
-/

namespace R245
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma heatPos_one {d:ℕ} (t:ℝ) (ht:0≤t) (x:HeatSpace d):
    heatPos t (fun _=>1) x=1 := by
  by_cases h:t=0
  · simp [h,heatPos_zero]
  · rw [heatPos,if_neg h]
    simp only [mul_one]
    exact heatDensity_mass _ _ (lt_of_le_of_ne ht (Ne.symm h))

lemma heatPos_add_actual {d:ℕ} (t:ℝ) {g h:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) (hh:Measurable h) (x:HeatSpace d):
    heatPos t (fun y=>g y+h y) x=heatPos t g x+heatPos t h x := by
  by_cases hz:t=0
  · simp [hz,heatPos_zero]
  · simp only [heatPos,if_neg hz,mul_add]
    exact lintegral_add_left ((heatDensity_section_measurable t x).mul hg) _

lemma heatPos_param_measurable {d:ℕ} (t:ℝ) {g:ℝ×HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) : Measurable (fun ax:ℝ×HeatSpace d=>heatPos t (fun y=>g (ax.1,y)) ax.2) := by
  by_cases h:t=0
  · simpa [h,heatPos_zero] using hg
  unfold heatPos
  simp only [if_neg h]
  have h1 : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>(z.1.2,z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h2 : Measurable (fun z:(ℝ×HeatSpace d)×HeatSpace d=>(z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  exact (((heatDensity_fixed_measurable t).comp h1).mul (hg.comp h2)).lintegral_prod_right'

def rotaValue {d:ℕ} (δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (j:ℕ) :=
    heatPos ((j:ℝ)*δ) g

def rotaHit {d:ℕ} (δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (j:ℕ) (a:ℝ) (x:HeatSpace d) : ℝ≥0∞ :=
    if ENNReal.ofReal a<rotaValue δ g j x then 1 else 0

/-- Conditional tail of the finite stationary Gaussian path, calculated
by the last-crossing recursion, retaining the real heat law. -/
def rotaTail {d:ℕ} (δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (j:ℕ) :
    ℕ→ℝ→HeatSpace d→ℝ≥0∞
  | 0 => rotaHit δ g j
  | n+1 => fun a x =>
      let P:=heatPos δ (rotaTail δ g (j+1) n a) x
      P+rotaHit δ g j a x*(1-P)

lemma rotaHit_joint_measurable {d:ℕ} (δ:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (j:ℕ):
    Measurable (fun ax:ℝ×HeatSpace d=>rotaHit δ g j ax.1 ax.2) := by
  unfold rotaHit rotaValue
  exact measurable_const.ite
    (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
      ((heatPos_measurable _ hg).comp measurable_snd)) measurable_const

lemma rotaTail_joint_measurable {d:ℕ} (δ:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (j n:ℕ):
    Measurable (fun ax:ℝ×HeatSpace d=>rotaTail δ g j n ax.1 ax.2) := by
  induction n generalizing j with
  | zero => exact rotaHit_joint_measurable δ hg j
  | succ n ih =>
    have hP := heatPos_param_measurable δ (ih (j+1))
    exact hP.add ((rotaHit_joint_measurable δ hg j).mul (measurable_const.sub hP))

lemma rotaTail_measurable {d:ℕ} (δ:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (j n:ℕ) (a:ℝ):
    Measurable (rotaTail δ g j n a) :=
  (rotaTail_joint_measurable δ hg j n).comp (measurable_const.prodMk measurable_id)

lemma rotaHit_le_one {d:ℕ} (δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (j:ℕ) (a:ℝ) (x:HeatSpace d):
    rotaHit δ g j a x≤1 := by unfold rotaHit; split <;> simp

lemma rotaTail_le_one {d:ℕ} (δ:ℝ) (hδ:0≤δ) (g:HeatSpace d→ℝ≥0∞) (j n:ℕ) (a:ℝ) (x:HeatSpace d):
    rotaTail δ g j n a x≤1 := by
  induction n generalizing j x with
  | zero => exact rotaHit_le_one δ g j a x
  | succ n ih =>
    rw [rotaTail]
    dsimp
    have hP : heatPos δ (rotaTail δ g (j+1) n a) x≤1 := by
      rw [←heatPos_one δ hδ x]
      exact heatPos_mono δ (fun y=>ih (j+1) y) x
    calc
      _ ≤ heatPos δ (rotaTail δ g (j+1) n a) x+1*(1-heatPos δ (rotaTail δ g (j+1) n a) x) :=
        add_le_add_right (mul_le_mul_left (rotaHit_le_one δ g j a x) _) _
      _ = 1 := by rw [one_mul,add_tsub_cancel_of_le hP]

lemma rotaHit_le_tail {d:ℕ} (δ:ℝ) (hδ:0≤δ) (g:HeatSpace d→ℝ≥0∞) (j n:ℕ) (a:ℝ) (x:HeatSpace d) :
    rotaHit δ g j a x≤rotaTail δ g j n a x := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [rotaTail]
    dsimp
    have hP : heatPos δ (rotaTail δ g (j+1) n a) x≤1 := by
      rw [←heatPos_one δ hδ x]
      exact heatPos_mono δ (fun y=>rotaTail_le_one δ hδ g (j+1) n a y) x
    unfold rotaHit
    split
    · rw [one_mul,add_tsub_cancel_of_le hP]
    · simp

lemma rotaTail_advance {d:ℕ} (δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (j n:ℕ) (a:ℝ) (x:HeatSpace d) :
    heatPos δ (rotaTail δ g (j+1) n a) x≤rotaTail δ g j (n+1) a x := by
  rw [rotaTail]; exact le_self_add

lemma rotaTail_later_hit {d:ℕ} (δ:ℝ) (hδ:0≤δ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g)
    (j n i:ℕ) (hi:i≤n) (a:ℝ) (x:HeatSpace d) :
    heatPos ((i:ℝ)*δ) (rotaHit δ g (j+i) a) x≤rotaTail δ g j n a x := by
  induction n generalizing j i x with
  | zero =>
    have : i=0:=Nat.eq_zero_of_le_zero hi
    subst i
    simpa [rotaTail,heatPos_zero]
  | succ n ih =>
    cases i with
    | zero => simpa [heatPos_zero] using rotaHit_le_tail δ hδ g j (n+1) a x
    | succ i =>
      have hi' : i≤n:=Nat.le_of_succ_le_succ hi
      have hsum : ((i+1:ℕ):ℝ)*δ=δ+(i:ℝ)*δ := by push_cast; ring
      rw [hsum,←heatPos_semigroup δ ((i:ℝ)*δ) hδ (by positivity)
        (show Measurable (rotaHit δ g (j+(i+1)) a) from
          (rotaHit_joint_measurable δ hg _).comp (measurable_const.prodMk measurable_id)) x]
      apply le_trans _ (rotaTail_advance δ g j n a x)
      apply heatPos_mono
      intro y
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (j+1) i hi' y

lemma rotaValue_step {d:ℕ} (δ:ℝ) (hδ:0≤δ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (j:ℕ) (x:HeatSpace d):
    heatPos δ (rotaValue δ g j) x=rotaValue δ g (j+1) x := by
  unfold rotaValue
  rw [heatPos_semigroup δ ((j:ℝ)*δ) hδ (by positivity) hg]
  congr 2
  push_cast; ring

/-- Actual last-crossing inequality. Reversible heat pairing recursively
transfers each layer's value to the first observed location. -/
theorem rotaTail_weak {d:ℕ} (δ:ℝ) (hδ:0≤δ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g)
    (j n:ℕ) (a:ℝ) :
    ENNReal.ofReal a*(∫⁻ x,rotaTail δ g j n a x)≤∫⁻ x,rotaValue δ g j x*rotaTail δ g j n a x := by
  have hm (j:ℕ):Measurable (rotaValue δ g j):=heatPos_measurable _ hg
  have hit_bound (j:ℕ) (x:HeatSpace d) (b:ℝ≥0∞) : ENNReal.ofReal a*(rotaHit δ g j a x*b)≤
    rotaValue δ g j x*(rotaHit δ g j a x*b) := by
    unfold rotaHit
    split
    · rename_i h; exact mul_le_mul_left h.le _
    · simp
  induction n generalizing j with
  | zero =>
    rw [←lintegral_const_mul _ (rotaTail_measurable δ hg j 0 a)]
    exact lintegral_mono (fun x=>by simpa [rotaTail] using hit_bound j x 1)
  | succ n ih =>
    let P:=heatPos δ (rotaTail δ g (j+1) n a)
    let D:=fun x=>rotaHit δ g j a x*(1-P x)
    have hPm:Measurable P:=heatPos_measurable _ (rotaTail_measurable δ hg _ _ a)
    have hDm:Measurable D:=((rotaHit_joint_measurable δ hg j).comp
      (measurable_const.prodMk measurable_id)).mul (measurable_const.sub hPm)
    have hpart : ENNReal.ofReal a*(∫⁻ x,P x)≤∫⁻ x,rotaValue δ g j x*P x := by
      dsimp [P]
      rw [heatPos_preserves_mass δ hδ (rotaTail_measurable δ hg _ _ a),
        heatPos_reversible δ (hm j) (rotaTail_measurable δ hg _ _ a)]
      simp_rw [rotaValue_step δ hδ hg,mul_comm (rotaTail δ g (j+1) n a _)]
      exact ih (j+1)
    have hDpart : ENNReal.ofReal a*(∫⁻ x,D x)≤∫⁻ x,rotaValue δ g j x*D x := by
      rw [←lintegral_const_mul _ hDm]
      exact lintegral_mono (fun x=>hit_bound j x (1-P x))
    change ENNReal.ofReal a*(∫⁻ x,P x+D x)≤∫⁻ x,rotaValue δ g j x*(P x+D x)
    rw [lintegral_add_left hPm, mul_add]
    simp_rw [mul_add]
    rw [lintegral_add_left ((hm j).fun_mul hPm)]
    exact add_le_add hpart hDpart

end
end R245

namespace R245
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def layerWeight (p a:ℝ) : ℝ≥0∞ := ENNReal.ofReal (p*a^(p-1))

lemma layerWeight_measurable (p:ℝ) : Measurable (layerWeight p) := by unfold layerWeight; fun_prop

lemma layer_hit_formula {X:Type*} [MeasurableSpace X] (μ:Measure X) [SFinite μ] {h:X→ℝ≥0∞}
    (hm:Measurable h) (hf:∀ x,h x≠⊤) {p:ℝ} (hp:0<p):
    (∫⁻ x,h x^p ∂μ)=∫⁻ a in Ioi (0:ℝ),layerWeight p a*
        (∫⁻ x,if ENNReal.ofReal a<h x then (1:ℝ≥0∞) else 0 ∂μ) := by
  have hc (x:X):ENNReal.ofReal (h x).toReal=h x := ENNReal.ofReal_toReal (hf x)
  have he (x:X):ENNReal.ofReal ((h x).toReal^p)=h x^p:=by
    rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le] <;> rw [hc]
  simp_rw [←he]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul μ
    (Eventually.of_forall fun _=>ENNReal.toReal_nonneg) hm.ennreal_toReal.aemeasurable hp]
  have hmem : ∀ᵐ a ∂volume.restrict (Ioi (0:ℝ)),0<a := ae_restrict_mem measurableSet_Ioi
  have haux (a:ℝ):MeasurableSet {x:X|a<(h x).toReal}:=measurableSet_lt measurable_const hm.ennreal_toReal
  have hma : Measurable (fun a:ℝ=>μ {x:X|a<(h x).toReal}) := by
    have hm' := measurableSet_lt (measurable_fst:Measurable (Prod.fst:ℝ×X→ℝ))
      (hm.ennreal_toReal.comp measurable_snd)
    exact measurable_measure_prodMk_left hm'
  have hma' : Measurable (fun a:ℝ=>μ {x:X|a<(h x).toReal}*ENNReal.ofReal (a^(p-1))) :=
    hma.mul ((measurable_id.pow_const (p-1)).ennreal_ofReal)
  rw [←lintegral_const_mul (μ:=volume.restrict (Ioi (0:ℝ))) (ENNReal.ofReal p) hma']
  apply lintegral_congr_ae
  filter_upwards [hmem] with a ha
  have hset : {x:X|a<(h x).toReal}={x:X|ENNReal.ofReal a<h x}:=by
    ext x; simp only [mem_setOf_eq]
    rw [←ENNReal.ofReal_lt_ofReal_iff_of_nonneg ha.le,hc x]
  have hint : (∫⁻ x,if ENNReal.ofReal a<h x then (1:ℝ≥0∞) else 0 ∂μ)=μ {x:X|a<(h x).toReal} := by
    rw [hset]
    rw [←lintegral_indicator_one (measurableSet_lt (measurable_const (a:=ENNReal.ofReal a)) hm)]
    apply lintegral_congr
    intro x; simp [Set.indicator]
  rw [hint,layerWeight,ENNReal.ofReal_mul hp.le]; ring

lemma rotaValue_finite {d:ℕ} (δ:ℝ) (hδ:0≤δ) (g:HeatSpace d→ℝ≥0∞) (B:ℝ≥0∞)
    (hB:B≠⊤) (hgB:∀ x,g x≤B) (j:ℕ) (x:HeatSpace d):
    rotaValue δ g j x≠⊤ := by
  have ht:0≤(j:ℝ)*δ:=by positivity
  have hc : heatPos ((j:ℝ)*δ) (fun _=>B) x=B:=by
    have he : (fun _:HeatSpace d=>B)=(fun _=>B*1):=by simp
    rw [he,heatPos_const_mul _ B measurable_const,heatPos_one _ ht x,mul_one]
  have h := heatPos_mono ((j:ℝ)*δ) hgB x
  rw [hc] at h
  exact ne_top_of_le_ne_top hB h

def rotaMoment {d:ℕ} (p δ:ℝ) (g:HeatSpace d→ℝ≥0∞) (j n:ℕ) (x:HeatSpace d) : ℝ≥0∞ :=
  ∫⁻ a in Ioi (0:ℝ), layerWeight p a*rotaTail δ g j n a x

lemma rotaMoment_measurable {d:ℕ} (p δ:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (j n:ℕ):
    Measurable (rotaMoment p δ g j n) := by
  exact ((layerWeight_measurable p).comp measurable_snd |>.mul
     ((rotaTail_joint_measurable δ hg j n).comp (measurable_snd.prodMk measurable_fst))).lintegral_prod_right'

lemma heatPos_hit_formula {d:ℕ} (s:ℝ) (hs:0 ≤ s) {h:HeatSpace d→ℝ≥0∞} (hm:Measurable h)
    (hf:∀ x,h x≠⊤) {p:ℝ} (hp:0<p) (x:HeatSpace d):
    heatPos s (fun y=>h y^p) x=∫⁻ a in Ioi (0:ℝ),layerWeight p a*
      heatPos s (fun y=>if ENNReal.ofReal a<h y then (1:ℝ≥0∞) else 0) x := by
  let μ : Measure (HeatSpace d) := if s=0 then Measure.dirac x else heatProbability s x
  have hP {v:HeatSpace d→ℝ≥0∞} (hv:Measurable v) :
      heatPos s v x=∫⁻ y,v y ∂μ := by
    by_cases hz:s=0
    · simp [μ,hz,heatPos_zero,lintegral_dirac]
    · simp only [μ,if_neg hz]
      exact heatPos_prob_integral s (lt_of_le_of_ne hs (Ne.symm hz)) hv x
  letI : SFinite μ := by
    by_cases hz:s=0
    · simp only [μ,if_pos hz]; infer_instance
    · haveI := heatProbability_isProbability s x (lt_of_le_of_ne hs (Ne.symm hz))
      simp only [μ,if_neg hz]; infer_instance
  rw [hP (hm.pow_const _),layer_hit_formula μ hm hf hp]
  apply lintegral_congr
  intro a
  rw [hP (measurable_const.ite (measurableSet_lt measurable_const hm) measurable_const)]

lemma rotaMoment_dominates {d:ℕ} (p δ:ℝ) (hp:1<p) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (B:ℝ≥0∞) (hB:B≠⊤) (hgB:∀ x,g x≤B)
    (n i:ℕ) (hi:i≤n) (x:HeatSpace d) :
    heatPos (2*(i:ℝ)*δ) g x ^ p≤rotaMoment p δ g 0 n x := by
  have ht:0≤(i:ℝ)*δ:=by positivity
  have hm:Measurable (rotaValue δ g i):=heatPos_measurable _ hg
  have he:heatPos ((i:ℝ)*δ) (rotaValue δ g i) x=heatPos (2*(i:ℝ)*δ) g x:=by
    unfold rotaValue
    rw [heatPos_semigroup _ _ ht ht hg x]
    congr 2; ring
  rw [←he]
  apply (heatPos_jensen _ p ht hp hm x).trans
  rw [heatPos_hit_formula _ ht hm (rotaValue_finite δ hδ g B hB hgB i) (by linarith) x]
  apply lintegral_mono
  intro a
  apply mul_le_mul_right
  simpa [rotaHit] using! rotaTail_later_hit δ hδ hg 0 n i hi a x

lemma rotaMoment_swap {d:ℕ} (p δ:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (j n:ℕ):
    (∫⁻ x,rotaMoment p δ g j n x)=
      ∫⁻ a in Ioi (0:ℝ),layerWeight p a*(∫⁻ x,rotaTail δ g j n a x) := by
  unfold rotaMoment
  rw [lintegral_lintegral_swap
    (((layerWeight_measurable p).comp measurable_snd).mul
      ((rotaTail_joint_measurable δ hg j n).comp (measurable_snd.prodMk measurable_fst))).aemeasurable]
  apply lintegral_congr
  intro a
  exact lintegral_const_mul _ (rotaTail_measurable δ hg j n a)

lemma rotaTail_mass_step {d:ℕ} (δ:ℝ) (hδ:0≤δ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g)
    (j n:ℕ) (a:ℝ):
    (∫⁻ x,rotaTail δ g j (n+1) a x)≤
      (∫⁻ x,rotaTail δ g (j+1) n a x)+(∫⁻ x,rotaHit δ g j a x) := by
  calc
    _ ≤ ∫⁻ x,heatPos δ (rotaTail δ g (j+1) n a) x+rotaHit δ g j a x := by
      apply lintegral_mono
      intro x; rw [rotaTail]; dsimp
      apply add_le_add_right
      exact mul_le_of_le_one_right' (tsub_le_self : 1-heatPos δ (rotaTail δ g (j+1) n a) x≤1)
    _ = _ := by
      rw [lintegral_add_left (heatPos_measurable _ (rotaTail_measurable δ hg _ _ a)),
        heatPos_preserves_mass δ hδ (rotaTail_measurable δ hg _ _ a)]

lemma rotaMoment_mass_bound {d:ℕ} (p δ:ℝ) (hp:1<p) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (B:ℝ≥0∞) (hB:B≠⊤) (hgB:∀ x,g x≤B)
    (j n:ℕ):
    (∫⁻ x,rotaMoment p δ g j n x)≤(n+1:ℕ)*(∫⁻ x,g x^p) := by
  have hit_bound (j:ℕ) :
      (∫⁻ a in Ioi (0:ℝ),layerWeight p a*(∫⁻ x,rotaHit δ g j a x))≤∫⁻ x,g x^p := by
    unfold rotaHit
    rw [←layer_hit_formula (h:=rotaValue δ g j) volume (heatPos_measurable _ hg)
      (rotaValue_finite δ hδ g B hB hgB j) (by linarith : 0<p)]
    exact heatPos_contracts_energy _ p (by positivity) hp hg
  induction n generalizing j with
  | zero =>
    rw [rotaMoment_swap p δ hg j 0]
    simpa [rotaTail] using hit_bound j
  | succ n ih =>
    rw [rotaMoment_swap p δ hg j (n+1)]
    calc
      _ ≤ ∫⁻ a in Ioi (0:ℝ),layerWeight p a*((∫⁻ x,rotaTail δ g (j+1) n a x)+
          (∫⁻ x,rotaHit δ g j a x)) :=
        lintegral_mono (fun a=>mul_le_mul_right (rotaTail_mass_step δ hδ hg j n a) _)
      _ = (∫⁻ a in Ioi (0:ℝ),layerWeight p a*(∫⁻ x,rotaTail δ g (j+1) n a x))+
          (∫⁻ a in Ioi (0:ℝ),layerWeight p a*(∫⁻ x,rotaHit δ g j a x)) := by
        simp_rw [mul_add]
        exact lintegral_add_left ((layerWeight_measurable p).mul
          ((rotaTail_joint_measurable δ hg (j+1) n).lintegral_prod_right')) _
      _ ≤ (n+1:ℕ)*(∫⁻ x,g x^p)+(∫⁻ x,g x^p) := by
        rw [←rotaMoment_swap p δ hg (j+1) n]
        exact add_le_add (ih (j+1)) (hit_bound j)
      _ = _ := by push_cast; ring
end
end R245
namespace R245
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- All real positive power layer densities are integrable on each bounded
positive interval, including the integrable singularity at zero. -/
lemma realLayer_integrable {B p:ℝ} (hB:0≤B) (hp:0<p) :
    IntegrableOn (fun a:ℝ=>p*a^(p-1)) (Ioc 0 B) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hB).1
  exact (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1<p-1)).const_mul p

lemma realLayer_integral {B p:ℝ} (hB:0≤B) (hp:0<p) :
    (∫ a in Ioc (0:ℝ) B,p*a^(p-1))=B^p := by
  rw [←intervalIntegral.integral_of_le hB,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith : -1<p-1)),
    show p-1+1=p by ring,Real.zero_rpow (ne_of_gt hp), sub_zero]
  field_simp [ne_of_gt hp]

lemma weightedRealLayer_integrable {B p:ℝ} (hB:0≤B) (hp:0<p) {E:ℝ→ℝ}
    (hm:Measurable E) (hE:∀ a,0≤E a∧E a≤1) :
    IntegrableOn (fun a:ℝ=>p*a^(p-1)*E a) (Ioc 0 B) := by
  apply (realLayer_integrable hB hp).mono'
    (((measurable_const.mul (measurable_id.pow_const _)).mul hm).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  change |p*a^(p-1)*E a|≤p*a^(p-1)
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg ha.1.le _)) (hE a).1)]
  exact mul_le_of_le_one_right (mul_nonneg hp.le (Real.rpow_nonneg ha.1.le _)) (hE a).2

lemma weightedRealLayer_nonneg {B p:ℝ} (hp:0<p) {E:ℝ→ℝ} (hE:∀ a,0≤E a):
    0≤ᵐ[volume.restrict (Ioc (0:ℝ) B)] fun a=>p*a^(p-1)*E a := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  exact mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg ha.1.le _)) (hE a)

/-- Exact moment interpolation for any bounded fractional tail. No
probability-law or independent-sampling assumption is needed. -/
theorem fractional_tail_moment {B r:ℝ} (hB:0≤B) (hr:1<r) {E:ℝ→ℝ} (hm:Measurable E)
    (hE:∀ a,0≤E a∧E a≤1):
    (∫ a in Ioc (0:ℝ) B,(r-1)*a^(r-2)*E a) ≤
      (∫ a in Ioc (0:ℝ) B,r*a^(r-1)*E a)^((r-1)/r) := by
  let A:=∫ a in Ioc (0:ℝ) B,r*a^(r-1)*E a
  let C:=∫ a in Ioc (0:ℝ) B,(r-1)*a^(r-2)*E a
  have hr0:0<r:=by linarith
  have hr1:0<r-1:=by linarith
  have hAI:IntegrableOn (fun a:ℝ=>r*a^(r-1)*E a) (Ioc 0 B):=
    weightedRealLayer_integrable hB hr0 hm hE
  have hCI:IntegrableOn (fun a:ℝ=>(r-1)*a^(r-2)*E a) (Ioc 0 B):=by
    simpa only [show r-1-1=r-2 by ring] using weightedRealLayer_integrable hB hr1 hm hE
  have hAnn:=weightedRealLayer_nonneg (B:=B) hr0 (fun a=>(hE a).1)
  have hA:0≤A:=integral_nonneg_of_ae hAnn
  have hAB:A≤B^r:=by
    rw [←realLayer_integral hB hr0]
    apply integral_mono_ae hAI (realLayer_integrable hB hr0)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    exact mul_le_of_le_one_right (mul_nonneg hr0.le (Real.rpow_nonneg ha.1.le _)) (hE a).2
  change C≤A^((r-1)/r)
  by_cases hz:A=0
  · have he := (integral_eq_zero_iff_of_nonneg_ae hAnn hAI).1 hz
    have hCzero : (fun a:ℝ=>(r-1)*a^(r-2)*E a)=ᵐ[volume.restrict (Ioc 0 B)] 0 := by
      filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with a ha hae
      have hh : 0<r*a^(r-1):=mul_pos hr0 (Real.rpow_pos_of_pos hae.1 _)
      have he0:E a=0:=(mul_eq_zero.mp ha).resolve_left (ne_of_gt hh)
      simp [he0]
    rw [hz,Real.zero_rpow (ne_of_gt (div_pos hr1 hr0))]
    unfold C
    rw [integral_congr_ae hCzero]; simp
  have hAp:0<A:=lt_of_le_of_ne hA (Ne.symm hz)
  let c:=A^(1/r)
  have hc:0<c:=Real.rpow_pos_of_pos hAp _
  have hcA:c^r=A:=by
    dsimp [c]; rw [←Real.rpow_mul hA,show 1/r*r=1 by field_simp [ne_of_gt hr0],Real.rpow_one]
  have hcB:c≤B:=by
    exact (Real.rpow_le_rpow_iff hc.le hB hr0).1 (hcA.symm ▸ hAB)
  let k:=(r-1)/(r*c)
  let D:=fun a:ℝ=>(r-1)*a^(r-2)-k*(r*a^(r-1))
  have hDsign (a:ℝ) (ha:0<a):
      D a=(r-1)*a^(r-2)*(1-a/c):=by
    have hpow:a^(r-1)=a^(r-2)*a:=by
      calc a^(r-1)=a^((r-2)+1):=by congr 1;ring
        _=a^(r-2)*a^((1:ℝ)):=Real.rpow_add ha _ _
        _=_:=by rw [Real.rpow_one]
    unfold D k
    rw [hpow]; field_simp [ne_of_gt hr0,ne_of_gt hc] <;> ring
  have hDI : IntegrableOn D (Ioc 0 B):=by
    unfold D
    apply Integrable.sub
    · simpa only [show r-1-1=r-2 by ring] using! realLayer_integrable hB hr1
    · exact (realLayer_integrable hB hr0).const_mul k
  have hDEI : IntegrableOn (fun a=>D a*E a) (Ioc 0 B):=by
    have h: (fun a=>D a*E a)=(fun a=>(r-1)*a^(r-2)*E a-k*(r*a^(r-1)*E a)):=by
      funext a; unfold D; ring
    rw [h]; exact hCI.sub (hAI.const_mul k)
  have hDsmall:IntegrableOn D (Ioc 0 c):=hDI.mono_set (Ioc_subset_Ioc_right hcB)
  have hDEsmall:IntegrableOn (fun a=>D a*E a) (Ioc 0 c):=hDEI.mono_set (Ioc_subset_Ioc_right hcB)
  have hDEbig:IntegrableOn (fun a=>D a*E a) (Ioc c B):=hDEI.mono_set (Ioc_subset_Ioc_left hc.le)
  have hsmall : (∫ a in Ioc (0:ℝ) c,D a*E a)≤∫ a in Ioc (0:ℝ) c,D a := by
    apply integral_mono_ae hDEsmall hDsmall
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have hd : 0≤D a:=by
      rw [hDsign a ha.1]
      exact mul_nonneg (mul_nonneg hr1.le (Real.rpow_nonneg ha.1.le _))
        (sub_nonneg.mpr ((div_le_one hc).2 ha.2))
    exact mul_le_of_le_one_right hd (hE a).2
  have hbig : (∫ a in Ioc c B,D a*E a)≤0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have hap:=hc.trans ha.1
    have hd : D a≤0:=by
      rw [hDsign a hap]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr1.le (Real.rpow_nonneg hap.le _))
        (sub_nonpos.mpr ((one_le_div hc).2 ha.1.le))
    exact mul_nonpos_of_nonpos_of_nonneg hd (hE a).1
  have hsplit : (∫ a in Ioc (0:ℝ) B,D a*E a) =
      (∫ a in Ioc (0:ℝ) c,D a*E a)+(∫ a in Ioc c B,D a*E a):=by
    rw [←Ioc_union_Ioc_eq_Ioc hc.le hcB,setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hDEsmall hDEbig]
  have hlt : (∫ a in Ioc (0:ℝ) B,D a*E a)≤∫ a in Ioc (0:ℝ) c,D a:=by
    rw [hsplit]; linarith
  have hleft : (∫ a in Ioc (0:ℝ) B,D a*E a)=C-k*A:=by
    change (∫ a in Ioc (0:ℝ) B,((r-1)*a^(r-2)-k*(r*a^(r-1)))*E a)=_
    have he : (fun a:ℝ=>((r-1)*a^(r-2)-k*(r*a^(r-1)))*E a)=
        (fun a:ℝ=>(r-1)*a^(r-2)*E a-k*(r*a^(r-1)*E a)) := by funext a; ring
    rw [he,integral_sub hCI (hAI.const_mul k)]
    change (∫ a in Ioc (0:ℝ) B,(r-1)*a^(r-2)*E a)-(∫ a in Ioc (0:ℝ) B,k*(r*a^(r-1)*E a))=_
    rw [integral_const_mul]
  have hright : (∫ a in Ioc (0:ℝ) c,D a)=c^(r-1)-k*c^r:=by
    unfold D
    have hj:IntegrableOn (fun a:ℝ=>(r-1)*a^(r-2)) (Ioc 0 c):=by
      simpa only [show r-1-1=r-2 by ring] using realLayer_integrable hc.le hr1
    rw [integral_sub hj ((realLayer_integrable hc.le hr0).const_mul k)]
    have he: (∫ a in Ioc (0:ℝ) c,k*(r*a^(r-1)))=k*c^r:=by
      rw [integral_const_mul,realLayer_integral hc.le hr0]
    have he':(∫ a in Ioc (0:ℝ) c,(r-1)*a^(r-2))=c^(r-1):=by
      simpa only [show r-1-1=r-2 by ring] using realLayer_integral hc.le hr1
    rw [he,he']
  rw [hleft,hright,hcA] at hlt
  have hl:C≤c^(r-1):=by linarith
  calc C≤c^(r-1):=hl
    _=A^((r-1)/r):=by dsimp [c];rw [←Real.rpow_mul hA];congr 1;ring

end
end R245

namespace R245
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma rotaValue_bounded {d:ℕ} (δ:ℝ) (hδ:0≤δ) {g:HeatSpace d→ℝ≥0∞} (B:ℝ≥0∞)
    (hgB:∀ x,g x≤B) (j:ℕ) (x:HeatSpace d):
    rotaValue δ g j x≤B := by
  have ht:0≤(j:ℝ)*δ:=by positivity
  have hc : heatPos ((j:ℝ)*δ) (fun _=>B) x=B:=by
    have he : (fun _:HeatSpace d=>B)=(fun _=>B*1):=by simp
    rw [he,heatPos_const_mul _ B measurable_const,heatPos_one _ ht x,mul_one]
  exact (heatPos_mono ((j:ℝ)*δ) hgB x).trans_eq hc

lemma heatPos_zero_actual {d:ℕ} (t:ℝ) (x:HeatSpace d):heatPos t (fun _=>0) x=0 := by
  by_cases h:t=0
  · simp [h,heatPos_zero]
  · simp [heatPos,h]

lemma rotaTail_zero_above {d:ℕ} (δ:ℝ) (hδ:0≤δ) {g:HeatSpace d→ℝ≥0∞} {B:ℝ}
    (hgB:∀ x,g x≤ENNReal.ofReal B) (j n:ℕ) (a:ℝ) (ha:B≤a) (x:HeatSpace d):
    rotaTail δ g j n a x=0 := by
  have hhit (j:ℕ) (x:HeatSpace d):rotaHit δ g j a x=0:=by
    unfold rotaHit
    rw [if_neg (not_lt_of_ge ((rotaValue_bounded δ hδ (ENNReal.ofReal B) hgB j x).trans (ENNReal.ofReal_le_ofReal ha)))]
  induction n generalizing j x with
  | zero => exact hhit j x
  | succ n ih =>
    rw [rotaTail]
    dsimp
    rw [show rotaTail δ g (j+1) n a=(fun _=>0) from funext (ih (j+1)),heatPos_zero_actual,hhit]
    simp

lemma rotaMoment_as_real {d:ℕ} (p δ:ℝ) (hp:0<p) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) {B:ℝ} (hB:0≤B)
    (hgB:∀ x,g x≤ENNReal.ofReal B) (j n:ℕ) (x:HeatSpace d):
    rotaMoment p δ g j n x=ENNReal.ofReal
       (∫ a in Ioc (0:ℝ) B,p*a^(p-1)*(rotaTail δ g j n a x).toReal) := by
  let E:=fun a:ℝ=>(rotaTail δ g j n a x).toReal
  have hEm : Measurable E:=(rotaTail_joint_measurable δ hg j n).comp
    (measurable_id.prodMk measurable_const) |>.ennreal_toReal
  have hE (a:ℝ):0≤E a∧E a≤1 := ⟨ENNReal.toReal_nonneg,by
    rw [←ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top (rotaTail_le_one δ hδ g j n a x)⟩
  have hI:IntegrableOn (fun a:ℝ=>p*a^(p-1)*E a) (Ioc 0 B):=weightedRealLayer_integrable hB hp hEm hE
  have hnn:=weightedRealLayer_nonneg (B:=B) hp (fun a=>(hE a).1)
  rw [ofReal_integral_eq_lintegral_ofReal hI hnn]
  unfold rotaMoment
  have hsup : (fun a:ℝ=>layerWeight p a*rotaTail δ g j n a x).support ⊆ Iic B := by
    intro a ha
    by_contra h
    have hab : B≤a:=le_of_lt (lt_of_not_ge h)
    have hh:=rotaTail_zero_above δ hδ hgB j n a hab x
    exact ha (by simp [hh])
  have hset := setLIntegral_eq_of_support_subset (μ:=volume.restrict (Ioi (0:ℝ))) hsup
  rw [Measure.restrict_restrict measurableSet_Iic,show Iic B∩Ioi (0:ℝ)=Ioc 0 B by ext a; simp [and_comm]] at hset
  rw [←hset]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
  rw [layerWeight,ENNReal.ofReal_mul (mul_nonneg hp.le (Real.rpow_nonneg ha.1.le _))]
  dsimp [E]
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (rotaTail_le_one δ hδ g j n a x))]

lemma rotaMoment_interpolate {d:ℕ} (r δ:ℝ) (hr:1<r) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) {B:ℝ} (hB:0≤B)
    (hgB:∀ x,g x≤ENNReal.ofReal B) (j n:ℕ) (x:HeatSpace d):
    rotaMoment (r-1) δ g j n x≤(rotaMoment r δ g j n x)^((r-1)/r) := by
  let E:=fun a:ℝ=>(rotaTail δ g j n a x).toReal
  have hEm : Measurable E:=(rotaTail_joint_measurable δ hg j n).comp
    (measurable_id.prodMk measurable_const) |>.ennreal_toReal
  have hE (a:ℝ):0≤E a∧E a≤1:=⟨ENNReal.toReal_nonneg,by
    rw [←ENNReal.toReal_one]; exact ENNReal.toReal_mono ENNReal.one_ne_top (rotaTail_le_one δ hδ g j n a x)⟩
  rw [rotaMoment_as_real (r-1) δ (by linarith) hδ hg hB hgB j n x,
      rotaMoment_as_real r δ (by linarith) hδ hg hB hgB j n x,
      ENNReal.ofReal_rpow_of_nonneg]
  · apply ENNReal.ofReal_le_ofReal
    simpa only [show r-1-1=r-2 by ring] using fractional_tail_moment hB hr hEm hE
  · exact integral_nonneg_of_ae (weightedRealLayer_nonneg (B:=B) (by linarith : 0<r) (fun a=>(hE a).1))
  · exact div_nonneg (by linarith) (by linarith)

lemma layerWeight_step (r a:ℝ) (hr:1<r) (ha:0<a) :
    layerWeight r a=ENNReal.ofReal (r/(r-1))*layerWeight (r-1) a*ENNReal.ofReal a := by
  unfold layerWeight
  have hr0:0<r:=by linarith
  have hr1:0<r-1:=by linarith
  rw [←ENNReal.ofReal_mul (div_nonneg hr0.le hr1.le),←ENNReal.ofReal_mul (mul_nonneg (div_nonneg hr0.le hr1.le) (mul_nonneg hr1.le (Real.rpow_nonneg ha.le _)))]
  congr 1
  have hpow:a^(r-1)=a^(r-1-1)*a := by
    calc a^(r-1)=a^((r-1-1)+1):=by congr 1;ring
      _=a^(r-1-1)*a^(1:ℝ):=Real.rpow_add ha _ _
      _=_:=by rw [Real.rpow_one]
  rw [hpow]; field_simp [ne_of_gt (by linarith : 0<r-1)] <;> ring

lemma rotaMoment_cross_bound {d:ℕ} (r δ:ℝ) (hr:1<r) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (n:ℕ):
    (∫⁻ x,rotaMoment r δ g 0 n x)≤ENNReal.ofReal (r/(r-1))*
      (∫⁻ x,g x*rotaMoment (r-1) δ g 0 n x) := by
  rw [rotaMoment_swap r δ hg 0 n]
  have hgM (a:ℝ):Measurable (fun x:HeatSpace d=>g x*rotaTail δ g 0 n a x) :=
    hg.mul (rotaTail_measurable δ hg 0 n a)
  have ht : Measurable (fun ax:ℝ×HeatSpace d=>layerWeight (r-1) ax.1*(g ax.2*rotaTail δ g 0 n ax.1 ax.2)) :=
    ((layerWeight_measurable _).comp measurable_fst).mul ((hg.comp measurable_snd).mul (rotaTail_joint_measurable δ hg 0 n))
  have hrhs : (∫⁻ x,g x*rotaMoment (r-1) δ g 0 n x)=
      ∫⁻ a in Ioi (0:ℝ),layerWeight (r-1) a*(∫⁻ x,g x*rotaTail δ g 0 n a x):=by
    unfold rotaMoment
    have hh (x:HeatSpace d):g x*(∫⁻ a in Ioi (0:ℝ),layerWeight (r-1) a*rotaTail δ g 0 n a x)=
      ∫⁻ a in Ioi (0:ℝ),layerWeight (r-1) a*(g x*rotaTail δ g 0 n a x):=by
      have hfm:Measurable (fun a:ℝ=>layerWeight (r-1) a*rotaTail δ g 0 n a x):=
        (layerWeight_measurable _).mul ((rotaTail_joint_measurable δ hg 0 n).comp
          (measurable_id.prodMk measurable_const))
      rw [←lintegral_const_mul (μ:=volume.restrict (Ioi (0:ℝ))) (g x) hfm]
      apply lintegral_congr
      intro a; ac_rfl
    simp_rw [hh]
    have htm:Measurable (fun xa:HeatSpace d×ℝ=>layerWeight (r-1) xa.2*(g xa.1*rotaTail δ g 0 n xa.2 xa.1)) := ht.comp (measurable_snd.prodMk measurable_fst)
    rw [lintegral_lintegral_swap (f:=fun x a=>layerWeight (r-1) a*(g x*rotaTail δ g 0 n a x)) htm.aemeasurable]
    apply lintegral_congr
    intro a; exact lintegral_const_mul _ (hgM a)
  have htm:Measurable (fun a:ℝ=>layerWeight (r-1) a*(∫⁻ x,g x*rotaTail δ g 0 n a x)):=
    (layerWeight_measurable _).mul ((hg.comp measurable_snd).mul
      (rotaTail_joint_measurable δ hg 0 n)).lintegral_prod_right'
  rw [hrhs,←lintegral_const_mul (μ:=volume.restrict (Ioi (0:ℝ))) (ENNReal.ofReal (r/(r-1))) htm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  rw [layerWeight_step r a hr ha,mul_assoc]
  have h:ENNReal.ofReal a*(∫⁻ x,rotaTail δ g 0 n a x)≤∫⁻ x,g x*rotaTail δ g 0 n a x:=by
    simpa [rotaValue,heatPos_zero] using rotaTail_weak δ hδ hg 0 n a
  calc _≤ (ENNReal.ofReal (r/(r-1))*layerWeight (r-1) a)*(∫⁻ x,g x*rotaTail δ g 0 n a x):=mul_le_mul_right h _
    _=_:=by ac_rfl

lemma finite_doob_absorb {A F:ℝ≥0∞} (hA:A≠⊤) (hF:F≠⊤) {r:ℝ} (hr:1<r)
    (h:A≤ENNReal.ofReal (r/(r-1))*F^(1/r)*A^((r-1)/r)) :
    A≤ENNReal.ofReal (r/(r-1))^r*F := by
  have hr0:0<r:=by linarith
  have hr1:0<r-1:=by linarith
  have hd:0<r/(r-1):=div_pos hr0 hr1
  have hz : 0<(r-1)/r:=div_pos hr1 hr0
  have hpos:0<1/r:=by positivity
  by_cases hAz:A=0
  · simp [hAz]
  let a:=A.toReal
  let f:=F.toReal
  have ha:0<a:=ENNReal.toReal_pos hAz hA
  have hf:0≤f:=ENNReal.toReal_nonneg
  have hnon : ENNReal.ofReal (r/(r-1))*F^(1/r)*A^((r-1)/r)≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hpos.le hF)))
      (ne_of_lt (ENNReal.rpow_lt_top_of_nonneg hz.le hA))
  have hh:=ENNReal.toReal_mono hnon h
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hd.le] at hh
  rw [←ENNReal.toReal_rpow,←ENNReal.toReal_rpow] at hh
  change a≤r/(r-1)*f^(1/r)*a^((r-1)/r) at hh
  have he : a=a^(1/r)*a^((r-1)/r):=by
    rw [←Real.rpow_add ha,show 1/r+(r-1)/r=1 by field_simp [ne_of_gt hr0] <;> ring,Real.rpow_one]
  have hh' : a^(1/r)*a^((r-1)/r)≤r/(r-1)*f^(1/r)*a^((r-1)/r):=by
    calc _=a:=he.symm
      _≤_:=hh
  have hroot := le_of_mul_le_mul_right hh' (Real.rpow_pos_of_pos ha _)
  have hc := Real.rpow_le_rpow (Real.rpow_nonneg ha.le _) hroot hr0.le
  rw [←Real.rpow_mul ha.le,show 1/r*r=1 by field_simp [ne_of_gt hr0],Real.rpow_one,
    Real.mul_rpow hd.le (Real.rpow_nonneg hf _),←Real.rpow_mul hf,
    show 1/r*r=1 by field_simp [ne_of_gt hr0],Real.rpow_one] at hc
  have hAeq:ENNReal.ofReal a=A:=ENNReal.ofReal_toReal hA
  have hFeq:ENNReal.ofReal f=F:=ENNReal.ofReal_toReal hF
  rw [←hAeq,←hFeq,ENNReal.ofReal_rpow_of_nonneg hd.le hr0.le,←ENNReal.ofReal_mul (Real.rpow_nonneg hd.le _)]
  exact ENNReal.ofReal_le_ofReal hc

/-- Sharp actual finite stationary Gaussian maximal moment estimate with
the exact Doob constant, all finite horizons. -/
theorem rotaMoment_sharp {d:ℕ} (r δ:ℝ) (hr:1<r) (hδ:0≤δ)
    {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) {B:ℝ} (hB:0≤B)
    (hgB:∀ x,g x≤ENNReal.ofReal B) (hF:(∫⁻ x,g x^r)≠⊤) (n:ℕ):
    (∫⁻ x,rotaMoment r δ g 0 n x)≤ENNReal.ofReal (r/(r-1))^r*(∫⁻ x,g x^r) := by
  let A:=rotaMoment r δ g 0 n
  let I:=∫⁻ x,A x
  have hI:I≠⊤:=ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hF)
    (rotaMoment_mass_bound r δ hr hδ hg _ ENNReal.ofReal_ne_top hgB 0 n)
  apply finite_doob_absorb hI hF hr
  have H:=rotaMoment_cross_bound r δ hr hδ hg n
  apply H.trans
  rw [mul_assoc]
  apply mul_le_mul_right
  have h1:(∫⁻ x,g x*rotaMoment (r-1) δ g 0 n x)≤∫⁻ x,g x*(A x)^((r-1)/r):=
    lintegral_mono (fun x=>mul_le_mul_right (rotaMoment_interpolate r δ hr hδ hg hB hgB 0 n x) _)
  apply h1.trans
  have hc:=Real.HolderConjugate.conjExponent hr
  have hAM:Measurable A:=rotaMoment_measurable r δ hg 0 n
  have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq volume hc hg.aemeasurable
    ((hAM.pow_const ((r-1)/r)).aemeasurable)
  change (∫⁻ x,g x*A x^((r-1)/r))≤(∫⁻ x,g x^r)^(1/r)*
    (∫⁻ x,(A x^((r-1)/r))^r.conjExponent)^(1/r.conjExponent) at hh
  rw [Real.conjExponent] at hh
  simp only [←ENNReal.rpow_mul,show (r-1)/r*(r/(r-1))=1 by field_simp [ne_of_gt (by linarith:0<r-1),ne_of_gt (by linarith:0<r)],
    ENNReal.rpow_one,show 1/(r/(r-1))=(r-1)/r by field_simp [ne_of_gt (by linarith:0<r-1),ne_of_gt (by linarith:0<r)]] at hh
  exact hh

end
end R245

namespace R245
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma ennreal_iSup_rpow {ι:Type*} (a:ι→ℝ≥0∞) {r:ℝ} (hr:0<r) :
    (⨆ i,a i)^r=⨆ i,a i^r := by
  apply le_antisymm _ (iSup_le fun i=>ENNReal.rpow_le_rpow (le_iSup a i) hr.le)
  have h : (⨆ i,a i)≤(⨆ i,a i^r)^(1/r):=iSup_le fun i=>by
    have hh:=ENNReal.rpow_le_rpow (le_iSup (fun i=>a i^r) i) (by positivity:0≤1/r)
    rwa [←ENNReal.rpow_mul,show r*(1/r)=1 by field_simp [ne_of_gt hr],ENNReal.rpow_one] at hh
  have hh:=ENNReal.rpow_le_rpow h hr.le
  rwa [←ENNReal.rpow_mul,show 1/r*r=1 by field_simp [ne_of_gt hr],ENNReal.rpow_one] at hh

def heatGridTime (n i:ℕ):ℝ := (i:ℝ)/(2:ℝ)^n

def heatGrid {d:ℕ} (n:ℕ) (g:HeatSpace d→ℝ≥0∞) (x:HeatSpace d):ℝ≥0∞ :=
  ⨆ i:Fin (2^(2*n)+1),heatPos (heatGridTime n i.val) g x

def actualHeatMax {d:ℕ} (g:HeatSpace d→ℝ≥0∞) (x:HeatSpace d):ℝ≥0∞ := ⨆ n:ℕ,heatGrid n g x

lemma heatGrid_measurable {d:ℕ} (n:ℕ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g):
    Measurable (heatGrid n g):=
  Measurable.iSup fun i=>heatPos_measurable _ hg

lemma actualHeatMax_measurable {d:ℕ} {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g):
    Measurable (actualHeatMax g):=
  Measurable.iSup (fun n=>heatGrid_measurable n hg)

lemma heatGrid_succ {d:ℕ} (n:ℕ) (g:HeatSpace d→ℝ≥0∞) (x:HeatSpace d):
    heatGrid n g x≤heatGrid (n+1) g x := by
  unfold heatGrid
  apply iSup_le
  intro i
  have hi : i.val≤2^(2*n):=Nat.le_of_lt_succ i.isLt
  have hj : 2*i.val<2^(2*(n+1))+1:=by
    have he:2^(2*(n+1))=4*2^(2*n):=by rw [show 2*(n+1)=2*n+2 by omega,pow_add]; omega
    rw [he]; omega
  let j:Fin (2^(2*(n+1))+1):=⟨2*i.val,hj⟩
  have he:heatGridTime n i.val=heatGridTime (n+1) j.val:=by
    unfold heatGridTime j
    push_cast
    rw [pow_succ]
    field_simp [ne_of_gt (by positivity:(0:ℝ)<2^n)] <;> ring
  rw [he]
  exact le_iSup (fun j:Fin (2^(2*(n+1))+1)=>heatPos (heatGridTime (n+1) j.val) g x) j

lemma heatGrid_mono {d:ℕ} (g:HeatSpace d→ℝ≥0∞):Monotone (fun n=>heatGrid n g) :=
  monotone_nat_of_le_succ (fun n x=>heatGrid_succ n g x)

lemma heatGrid_bounded_energy {d:ℕ} (r:ℝ) (hr:1<r) {g:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) {B:ℝ} (hB:0≤B) (hgB:∀ x,g x≤ENNReal.ofReal B)
    (hF:(∫⁻ x,g x^r)≠⊤) (n:ℕ):
    (∫⁻ x,heatGrid n g x^r)≤ENNReal.ofReal (r/(r-1))^r*(∫⁻ x,g x^r) := by
  let δ:ℝ:=1/(2*(2:ℝ)^n)
  let N:ℕ:=2^(2*n)
  have hδ:0≤δ:=by dsimp [δ];positivity
  apply le_trans _ (rotaMoment_sharp r δ hr hδ hg hB hgB hF N)
  apply lintegral_mono
  intro x
  change (⨆ i:Fin (2^(2*n)+1),heatPos (heatGridTime n i.val) g x)^r≤rotaMoment r δ g 0 N x
  rw [ennreal_iSup_rpow _ (by linarith:0<r)]
  apply iSup_le
  intro i
  have hi:i.val≤N:=Nat.le_of_lt_succ i.isLt
  have he:heatGridTime n i.val=2*(i.val:ℝ)*δ:=by
    unfold heatGridTime δ
    field_simp [ne_of_gt (by positivity:(0:ℝ)<2^n)] <;> ring
  rw [he]
  exact rotaMoment_dominates r δ hr hδ hg _ ENNReal.ofReal_ne_top hgB N i.val hi x

theorem actualHeatMax_bounded_energy {d:ℕ} (r:ℝ) (hr:1<r) {g:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) {B:ℝ} (hB:0≤B) (hgB:∀ x,g x≤ENNReal.ofReal B)
    (hF:(∫⁻ x,g x^r)≠⊤):
    (∫⁻ x,actualHeatMax g x^r)≤ENNReal.ofReal (r/(r-1))^r*(∫⁻ x,g x^r) := by
  unfold actualHeatMax
  simp_rw [ennreal_iSup_rpow _ (by linarith:0<r)]
  rw [lintegral_iSup (fun n=>(heatGrid_measurable n hg).pow_const r)
    (fun n m hnm x=>ENNReal.rpow_le_rpow (heatGrid_mono g hnm x) (by linarith))]
  exact iSup_le fun n=>heatGrid_bounded_energy r hr hg hB hgB hF n

/-- Positive dyadic grids exhaust every real heat time. -/
lemma gridTime_ceil_tendsto (t:ℝ) (ht:0≤t):
    Tendsto (fun n:ℕ=>heatGridTime n ⌈t*(2:ℝ)^n⌉₊) atTop (𝓝 t) := by
  have h0:∀ n:ℕ,t≤heatGridTime n ⌈t*(2:ℝ)^n⌉₊ := fun n=>
    (le_div_iff₀ (by positivity)).2 (Nat.le_ceil _)
  have h1:∀ n:ℕ,heatGridTime n ⌈t*(2:ℝ)^n⌉₊≤t+(1/2:ℝ)^n:=by
    intro n
    have hp:0<(2:ℝ)^n:=by positivity
    have hceil:=Nat.ceil_lt_add_one (show 0≤t*(2:ℝ)^n by positivity)
    unfold heatGridTime
    rw [div_pow,one_pow]
    apply (div_le_iff₀ hp).2
    calc (⌈t*(2:ℝ)^n⌉₊:ℝ)≤t*(2:ℝ)^n+1:=hceil.le
      _=(t+1/(2:ℝ)^n)*(2:ℝ)^n:=by field_simp [ne_of_gt hp]
  have hh:Tendsto (fun n:ℕ=>t+(1/2:ℝ)^n) atTop (𝓝 (t+0)):=
    tendsto_const_nhds.add (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [add_zero] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh h0 h1

lemma gridTime_ceil_eventually (t:ℝ) (ht:0≤t):
    ∀ᶠ n:ℕ in atTop,⌈t*(2:ℝ)^n⌉₊≤2^(2*n) := by
  have hd:Tendsto (fun n:ℕ=>(2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hd.eventually_ge_atTop (t+1)] with n hn
  have hp:0<(2:ℝ)^n:=by positivity
  have hpp:1≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
  have hceil:=Nat.ceil_lt_add_one (show 0≤t*(2:ℝ)^n by positivity)
  have hbound : (⌈t*(2:ℝ)^n⌉₊:ℝ)≤((2^(2*n):ℕ):ℝ):=by
    push_cast
    rw [show 2*n=n+n by omega,pow_add]
    nlinarith [mul_le_mul_of_nonneg_right hn hp.le]
  exact_mod_cast hbound

theorem heatPos_le_actualHeatMax_bounded {d:ℕ} (t:ℝ) (ht:0<t) {g:HeatSpace d→ℝ≥0∞}
    (hg:Measurable g) {B:ℝ} (hB:0≤B) (hgB:∀ x,g x≤ENNReal.ofReal B) (x:HeatSpace d):
    heatPos t g x≤actualHeatMax g x := by
  let u (n : ℕ) := heatGridTime n ⌈t*(2:ℝ)^n⌉₊
  have hu : Tendsto u atTop (𝓝 t) := gridTime_ceil_tendsto t ht.le
  let F (n : ℕ) (y : HeatSpace d) := heatDensity (u n) x y * g y
  have hm (n : ℕ) : Measurable (F n) :=
    (heatDensity_section_measurable (u n) x).mul hg
  have hlim (y : HeatSpace d) :
      Tendsto (fun n => F n y) atTop (𝓝 (heatDensity t x y * g y)) := by
    have hc : ContinuousAt (fun s => heatKernel d s x y) t := by
      unfold heatKernel heat1
      fun_prop (disch := positivity)
    have he : Tendsto (fun n => heatDensity (u n) x y) atTop (𝓝 (heatDensity t x y)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hc.tendsto.comp hu)
    exact ENNReal.Tendsto.mul_const he (Or.inr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hgB y)))
  rw [heatPos, if_neg ht.ne']
  change (∫⁻ y, heatDensity t x y * g y) ≤ _
  calc
    _ = ∫⁻ y, liminf (fun n => F n y) atTop := lintegral_congr fun y => (hlim y).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ y, F n y) atTop := lintegral_liminf_le hm
    _ ≤ actualHeatMax g x := by
      apply liminf_le_of_frequently_le'
      apply Eventually.frequently
      filter_upwards [gridTime_ceil_eventually t ht.le, hu.eventually (Ioi_mem_nhds ht)] with n hn hpos
      have hn' : 0 < u n := hpos
      have he : (∫⁻ y, F n y) = heatPos (u n) g x := by
        rw [heatPos, if_neg hn'.ne']
        rfl
      rw [he]
      let i : Fin (2^(2*n)+1) := ⟨⌈t*(2:ℝ)^n⌉₊,Nat.lt_succ_of_le hn⟩
      exact (le_iSup (fun j : Fin (2^(2*n)+1) => heatPos (heatGridTime n j.val) g x) i).trans
        (le_iSup (fun n => heatGrid n g x) n)

end
end R245
namespace R245
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

def heatTrunc {d:ℕ} (g:HeatSpace d→ℝ≥0∞) (n:ℕ) (x:HeatSpace d) :=
    min (g x) (n:ℝ≥0∞)

lemma heatTrunc_measurable {d:ℕ} {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (n:ℕ):
    Measurable (heatTrunc g n):=hg.min measurable_const

lemma heatTrunc_mono {d:ℕ} (g:HeatSpace d→ℝ≥0∞):Monotone (heatTrunc g) :=
  fun i j hij x=>min_le_min le_rfl (by exact_mod_cast hij)

lemma heatTrunc_iSup {d:ℕ} (g:HeatSpace d→ℝ≥0∞) (x:HeatSpace d):
    (⨆ n:ℕ,heatTrunc g n x)=g x := by
  change (⨆ n:ℕ,g x ⊓ (n:ℝ≥0∞))=g x
  rw [←inf_iSup_eq,ENNReal.iSup_natCast,inf_top_eq]

lemma heatPos_iSup_actual {d:ℕ} (t:ℝ) {g:ℕ→HeatSpace d→ℝ≥0∞}
    (hg:∀ n,Measurable (g n)) (hm:Monotone g) (x:HeatSpace d):
    heatPos t (fun y=>⨆ n,g n y) x=⨆ n,heatPos t (g n) x := by
  by_cases ht:t=0
  · simp [ht,heatPos_zero]
  simp only [heatPos,if_neg ht]
  simp_rw [ENNReal.mul_iSup]
  change (∫⁻ y,⨆ n,heatDensity t x y*g n y)=⨆ n,∫⁻ y,heatDensity t x y*g n y
  exact lintegral_iSup (fun n=>(heatDensity_section_measurable t x).mul (hg n))
    (fun i j hij y=>mul_le_mul_right (hm hij y) _)

lemma heatPos_trunc_iSup {d:ℕ} (t:ℝ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (x:HeatSpace d):
    (⨆ n,heatPos t (heatTrunc g n) x)=heatPos t g x := by
  rw [←heatPos_iSup_actual t (heatTrunc_measurable hg) (heatTrunc_mono g)]
  simp_rw [heatTrunc_iSup]

lemma heatGrid_trunc_iSup {d:ℕ} (m:ℕ) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (x:HeatSpace d):
    (⨆ n,heatGrid m (heatTrunc g n) x)=heatGrid m g x := by
  unfold heatGrid
  rw [iSup_comm]
  simp_rw [heatPos_trunc_iSup _ hg]

lemma actualHeatMax_trunc_iSup {d:ℕ} {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (x:HeatSpace d):
    (⨆ n,actualHeatMax (heatTrunc g n) x)=actualHeatMax g x := by
  unfold actualHeatMax
  rw [iSup_comm]
  simp_rw [heatGrid_trunc_iSup _ hg]

lemma actualHeatMax_mono {d:ℕ} {g h:HeatSpace d→ℝ≥0∞} (hh:∀ x,g x≤h x) (x:HeatSpace d):
    actualHeatMax g x≤actualHeatMax h x:=iSup_mono fun n=>iSup_mono fun i=>heatPos_mono _ hh _

/-- The actual dimension-independent maximal inequality with exact
constant r/(r−1), for every measurable nonnegative input. -/
theorem actualHeatMax_energy {d:ℕ} (r:ℝ) (hr:1<r) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g)
    (hF:(∫⁻ x,g x^r)≠⊤):
    (∫⁻ x,actualHeatMax g x^r)≤ENNReal.ofReal (r/(r-1))^r*(∫⁻ x,g x^r) := by
  simp_rw [←actualHeatMax_trunc_iSup hg,ennreal_iSup_rpow _ (by linarith:0<r)]
  rw [lintegral_iSup (fun n=>(actualHeatMax_measurable (heatTrunc_measurable hg n)).pow_const r)
    (fun i j hij x=>ENNReal.rpow_le_rpow (actualHeatMax_mono (heatTrunc_mono g hij) x) (by linarith))]
  apply iSup_le
  intro n
  have htr : (∫⁻ x,heatTrunc g n x^r)≤∫⁻ x,g x^r :=
    lintegral_mono (fun x=>ENNReal.rpow_le_rpow (min_le_left _ _) (by linarith))
  apply (actualHeatMax_bounded_energy r hr (heatTrunc_measurable hg n) (B:=(n:ℝ))
    (by positivity) (fun x=>by simpa [heatTrunc] using (min_le_right (g x) (n:ℝ≥0∞)))
    (ne_top_of_le_ne_top hF htr)).trans
  exact mul_le_mul_right htr _

/-- Supremum includes every positive real time, not only the dyadic grid. -/
theorem heatPos_le_actualHeatMax {d:ℕ} (t:ℝ) (ht:0≤t) {g:HeatSpace d→ℝ≥0∞} (hg:Measurable g) (x:HeatSpace d):
    heatPos t g x≤actualHeatMax g x := by
  by_cases hz:t=0
  · rw [hz,heatPos_zero]
    have hh:heatPos (heatGridTime 0 (0:Fin (2^(2*0)+1)).val) g x≤heatGrid 0 g x:=
      le_iSup (fun i:Fin (2^(2*0)+1)=>heatPos (heatGridTime 0 i.val) g x) 0
    have he:heatGridTime 0 (0:Fin (2^(2*0)+1)).val=0:=by norm_num [heatGridTime]
    rw [he,heatPos_zero] at hh
    exact hh.trans (le_iSup (fun n=>heatGrid n g x) 0)
  have htp:0<t:=lt_of_le_of_ne ht (Ne.symm hz)
  rw [←heatPos_trunc_iSup t hg,←actualHeatMax_trunc_iSup hg]
  apply iSup_mono
  intro n
  exact heatPos_le_actualHeatMax_bounded t htp (heatTrunc_measurable hg n)
    (B:=(n:ℝ)) (by positivity) (fun x=>by simpa [heatTrunc] using min_le_right (g x) (n:ℝ≥0∞)) x

end
end R245
