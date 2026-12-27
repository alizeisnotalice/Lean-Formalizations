module

public import R256.ActualBinaryHitting
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Data.Fintype.BigOperators

/-! ## R256.ActualBinaryInterpolation -/

@[expose] public section

/-! A continuous piecewise-linear interpolation of the ACTUAL finite
symmetric martingale path, parameterized by its predictable squared
increment clock. Zero-energy steps are constant; no division-by-zero
or inserted auxiliary stochastic process. -/
namespace R256.Actual
noncomputable section
set_option maxHeartbeats 1500000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def binaryClockClip (c t:ℝ) : ℝ := min 1 (max 0 (t/c))

def binaryInterp (v:List Bool→H) (w:List Bool) : List Bool→ℝ→H
  | [] => fun _=>0
  | b::p => fun t=>binaryClockClip (‖v w‖^2) t • binaryStep (v w) b+
      binaryInterp v (w++[b]) p (t-‖v w‖^2)

theorem binaryStep_norm (x:H) (b:Bool) : ‖binaryStep x b‖=‖x‖ := by cases b <;> simp [binaryStep]

theorem binaryWalk_translate (v:List Bool→H) (w p:List Bool) (x:H) :
    binaryWalk v w x p=x+binaryWalk v w 0 p := by
  induction p generalizing w x with
  |nil => simp [binaryWalk]
  |cons b p ih =>
    simp only [binaryWalk]
    rw [ih _ (x+binaryStep (v w) b),zero_add,ih _ (binaryStep (v w) b)]
    abel

theorem binaryClockClip_nonpos {c t:ℝ} (hc:0≤c) (ht:t≤0) :
    binaryClockClip c t=0 := by
  unfold binaryClockClip
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg ht hc)]
  norm_num

theorem binaryClockClip_before {c t:ℝ} (hc:0≤c) (ht:0≤t) (htc:t≤c) :
    binaryClockClip c t=t/c := by
  unfold binaryClockClip
  rw [max_eq_right (div_nonneg ht hc)]
  by_cases hz:c=0
  · simp [hz]
  · rw [min_eq_right ((div_le_iff₀ (lt_of_le_of_ne hc (Ne.symm hz))).mpr (by simpa using htc))]

theorem binaryClockClip_after {c t:ℝ} (hc:0<c) (ht:c≤t) :
    binaryClockClip c t=1 := by
  unfold binaryClockClip
  have H : 1≤t/c := (le_div_iff₀ hc).mpr (by simpa using ht)
  exact min_eq_left (H.trans (le_max_right _ _))

theorem binaryInterp_continuous (v:List Bool→H) (w p:List Bool) :
    Continuous (binaryInterp v w p) := by
  induction p generalizing w with
  |nil => exact continuous_const
  |cons b p ih =>
    simp only [binaryInterp,binaryClockClip]
    exact ((continuous_const.min (continuous_const.max (continuous_id.div_const _))).smul continuous_const).add
      ((ih _).comp (continuous_id.sub continuous_const))

theorem binaryInterp_nonpos (v:List Bool→H) (w p:List Bool) {t:ℝ} (ht:t≤0) :
    binaryInterp v w p t=0 := by
  induction p generalizing w t with
  |nil => rfl
  |cons b p ih =>
    simp only [binaryInterp,binaryClockClip_nonpos (sq_nonneg _) ht,zero_smul,zero_add]
    exact ih _ (by linarith [sq_nonneg ‖v w‖])

theorem binaryInterp_before (v:List Bool→H) (w p:List Bool) (b:Bool)
    {t:ℝ} (ht:0≤t) (hc:t≤‖v w‖^2) :
    binaryInterp v w (b::p) t=(t/‖v w‖^2)•binaryStep (v w) b := by
  simp only [binaryInterp,binaryClockClip_before (sq_nonneg _) ht hc,
    binaryInterp_nonpos v (w++[b]) p (sub_nonpos.mpr hc),add_zero]

theorem binaryInterp_after (v:List Bool→H) (w p:List Bool) (b:Bool)
    {t:ℝ} (hc:‖v w‖^2≤t) :
    binaryInterp v w (b::p) t=binaryStep (v w) b+binaryInterp v (w++[b]) p (t-‖v w‖^2) := by
  by_cases h:v w=0
  · simp [binaryInterp,binaryStep,h]
  · simp only [binaryInterp,binaryClockClip_after (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr h)) hc,one_smul]

theorem binaryInterp_endpoint (v:List Bool→H) (w a b:List Bool) :
    binaryInterp v w (a++b) (binaryEnergy v w a)=binaryWalk v w 0 a := by
  induction a generalizing w with
  |nil => simp only [List.nil_append,binaryEnergy,binaryWalk]; exact binaryInterp_nonpos _ _ _ le_rfl
  |cons c a ih =>
    simp only [List.cons_append,binaryEnergy]
    rw [binaryInterp_after _ _ _ _ (by linarith [binaryEnergy_nonneg v (w++[c]) a]),
      show ‖v w‖^2+binaryEnergy v (w++[c]) a-‖v w‖^2=binaryEnergy v (w++[c]) a by ring,
      ih]
    simp only [binaryWalk,zero_add]
    exact (binaryWalk_translate v (w++[c]) a (binaryStep (v w) c)).symm

theorem binaryInterp_short_first_dist (v:List Bool→H) (w p:List Bool) (b:Bool)
    {s t:ℝ} (hs:0≤s) (hst:s≤t) (ht:t≤‖v w‖^2) :
    ‖binaryInterp v w (b::p) t-binaryInterp v w (b::p) s‖≤Real.sqrt (t-s) := by
  rw [binaryInterp_before _ _ _ _ (hs.trans hst) ht,binaryInterp_before _ _ _ _ hs (hst.trans ht),
    ←sub_smul,norm_smul,Real.norm_eq_abs,binaryStep_norm]
  by_cases h:v w=0
  · simp [h]
  have hv : 0<‖v w‖ := norm_pos_iff.mpr h
  have hv2 : 0<‖v w‖^2 := sq_pos_of_ne_zero hv.ne'
  rw [←sub_div,abs_of_nonneg (div_nonneg (sub_nonneg.mpr hst) hv2.le)]
  have hd : 0≤t-s := sub_nonneg.mpr hst
  have hh : Real.sqrt (t-s)≤‖v w‖ := by
    rw [←Real.sqrt_sq hv.le]
    exact Real.sqrt_le_sqrt (by linarith)
  calc
    _=(t-s)/‖v w‖ := by field_simp [hv.ne'] <;> ring
    _=(Real.sqrt (t-s))^2/‖v w‖ := by rw [Real.sq_sqrt hd]
    _≤(Real.sqrt (t-s)*‖v w‖)/‖v w‖ :=
      div_le_div_of_nonneg_right (by simpa only [pow_two] using mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (t-s))) hv.le
    _=_ := by field_simp [hv.ne']

/-- At any nonnegative physical clock time, choose the genuine prefix
whose left endpoint is reached. Its actual endpoint value differs by
at most √time from the interpolated value. -/
theorem binaryInterp_prefix_approx (v:List Bool→H) (w p:List Bool) {t:ℝ} (ht:0≤t) :
    ∃ a b : List Bool,p=a++b ∧ binaryEnergy v w a≤t ∧
      ‖binaryInterp v w p t-binaryWalk v w 0 a‖≤Real.sqrt t := by
  induction p generalizing w t with
  |nil => exact ⟨[],[],rfl,ht,by simp [binaryInterp,binaryWalk,Real.sqrt_nonneg]⟩
  |cons c p ih =>
    by_cases h:t≤‖v w‖^2
    · refine ⟨[],c::p,rfl,ht,?_⟩
      have H := binaryInterp_short_first_dist v w p c (s:=0) (t:=t) le_rfl ht h
      simpa [binaryWalk,binaryInterp_nonpos v w (c::p) (t:=0) le_rfl] using H
    · have hc : ‖v w‖^2≤t := le_of_not_ge h
      obtain ⟨a,b,hab,hen,hdist⟩ := ih (w++[c]) (sub_nonneg.mpr hc)
      refine ⟨c::a,b,by simp [hab], by simp only [binaryEnergy]; linarith,?_⟩
      rw [binaryInterp_after _ _ _ _ hc]
      simp only [binaryWalk,zero_add]
      rw [binaryWalk_translate]
      have he : binaryStep (v w) c+binaryInterp v (w++[c]) p (t-‖v w‖^2)-
        (binaryStep (v w) c+binaryWalk v (w++[c]) 0 a)=
        binaryInterp v (w++[c]) p (t-‖v w‖^2)-binaryWalk v (w++[c]) 0 a := by abel
      rw [he]
      exact hdist.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖v w‖]))

end
end R256.Actual

end

/-! ## R256.ActualBinaryWindowTail -/

@[expose] public section

/-! The actual arbitrary deterministic window tail for the linearly
interpolated predictable-energy clock. A window need not begin/end at
an actual martingale jump. The first and last fractional jumps cost at
most square-root window length; the central actual binary subtree has
the exact preceding cosh hitting estimate. -/
namespace R256.Actual
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem binaryProbability_mono (n:ℕ) (E F : List Bool→Prop)
    (h:∀ p,p.length=n→E p→F p) : binaryProbability n E≤binaryProbability n F := by
  apply binaryAverage_mono
  intro p hp
  by_cases hE:E p
  · simp [hE,h p hp hE]
  · simp [hE]
    split <;> norm_num

def binaryWindowEvent (v:List Bool→H) (w:List Bool) (a B R:ℝ)
    (p:List Bool) : Prop :=
  ∃ s t:ℝ, a≤s ∧ s≤t ∧ t≤a+B ∧
    R<‖binaryInterp v w p t-binaryInterp v w p s‖

theorem binaryWindowEvent_shift (v:List Bool→H) (w p:List Bool) (b:Bool)
    {a B R:ℝ} (ha:‖v w‖^2≤a) :
    binaryWindowEvent v w a B R (b::p) →
      binaryWindowEvent v (w++[b]) (a-‖v w‖^2) B R p := by
  rintro ⟨s,t,hs,hst,ht,hR⟩
  refine ⟨s-‖v w‖^2,t-‖v w‖^2,by linarith,by linarith,by linarith,?_⟩
  rw [binaryInterp_after _ _ _ _ (ha.trans (hs.trans hst)),
    binaryInterp_after _ _ _ _ (ha.trans hs)] at hR
  simpa only [add_sub_add_left_eq_sub] using hR

theorem binaryWindowEvent_boundary_to_hit (v:List Bool→H) (w p:List Bool) (b:Bool)
    {a B R:ℝ} (ha:0≤a) (hB:0<B) (hR:4*Real.sqrt B≤R) (hc:a<‖v w‖^2) :
    binaryWindowEvent v w a B R (b::p) →
      ∃ d e:List Bool,p=d++e ∧ binaryEnergy v (w++[b]) d≤B ∧
        R/4≤‖binaryWalk v (w++[b]) 0 d‖ := by
  rintro ⟨s,t,hs,hst,ht,hr⟩
  let x:=binaryStep (v w) b
  have Hdist : ‖binaryInterp v w (b::p) t-binaryInterp v w (b::p) s‖≤
      ‖binaryInterp v w (b::p) t-x‖+‖binaryInterp v w (b::p) s-x‖ := by
    calc
      _=‖(binaryInterp v w (b::p) t-x)-(binaryInterp v w (b::p) s-x)‖ := by congr 1; abel
      _≤_ := norm_sub_le _ _
  have hchoice : ∃ q:ℝ,a≤q ∧ q≤a+B ∧ R/2<‖binaryInterp v w (b::p) q-x‖ := by
    by_cases H:R/2<‖binaryInterp v w (b::p) t-x‖
    · exact ⟨t,hs.trans hst,ht,H⟩
    · exact ⟨s,hs,hst.trans ht,by linarith⟩
  obtain ⟨q,hq,hqB,hqx⟩ := hchoice
  have hqc : ‖v w‖^2≤q := by
    by_contra! h
    by_cases hcB : ‖v w‖^2≤a+B
    · have hstep : binaryInterp v w (b::p) (‖v w‖^2)=x := by
        rw [binaryInterp_after _ _ _ _ le_rfl,sub_self,binaryInterp_nonpos _ _ _ le_rfl,add_zero]
      have H := binaryInterp_short_first_dist v w p b (s:=q) (t:=‖v w‖^2)
        (ha.trans hq) h.le le_rfl
      rw [hstep,norm_sub_rev] at H
      have H' := H.trans (Real.sqrt_le_sqrt (show ‖v w‖^2-q≤B by linarith))
      linarith [Real.sqrt_nonneg B]
    · -- If the first jump extends past the window, use its own slope
      -- from s to t rather than comparing to the distant endpoint.
      have H := binaryInterp_short_first_dist v w p b (s:=s) (t:=t)
        (ha.trans hs) hst (by linarith)
      have H' := H.trans (Real.sqrt_le_sqrt (show t-s≤B by linarith))
      linarith [Real.sqrt_nonneg B]
  have hqd : 0≤q-‖v w‖^2 := sub_nonneg.mpr hqc
  have hqD : q-‖v w‖^2≤B := by linarith
  rw [binaryInterp_after _ _ _ _ hqc] at hqx
  have hex : binaryStep (v w) b+binaryInterp v (w++[b]) p (q-‖v w‖^2)-x=
      binaryInterp v (w++[b]) p (q-‖v w‖^2) := by dsimp [x]; abel
  rw [hex] at hqx
  obtain ⟨d,e,hde,hen,hdist⟩ := binaryInterp_prefix_approx v (w++[b]) p hqd
  refine ⟨d,e,hde,hen.trans hqD,?_⟩
  have hnorm : ‖binaryInterp v (w++[b]) p (q-‖v w‖^2)‖≤
      ‖binaryInterp v (w++[b]) p (q-‖v w‖^2)-binaryWalk v (w++[b]) 0 d‖+
       ‖binaryWalk v (w++[b]) 0 d‖ := by
    convert norm_add_le (binaryInterp v (w++[b]) p (q-‖v w‖^2)-binaryWalk v (w++[b]) 0 d)
      (binaryWalk v (w++[b]) 0 d) using 2 <;> abel
  have hh := hdist.trans (Real.sqrt_le_sqrt hqD)
  linarith

theorem actual_binary_window_tail_large (n:ℕ) (v:List Bool→H) (w:List Bool)
    {a B R:ℝ} (ha:0≤a) (hB:0<B) (hR:4*Real.sqrt B≤R) :
    binaryProbability n (binaryWindowEvent v w a B R)≤2*Real.exp (-R^2/(32*B)) := by
  have hR0 : 0≤R := by linarith [Real.sqrt_nonneg B]
  induction n generalizing w a with
  |zero =>
    have h : ¬binaryWindowEvent v w a B R [] := by
      rintro ⟨s,t,hs,hst,ht,H⟩
      simp [binaryInterp] at H
      linarith
    simp [binaryProbability,binaryAverage,h]
    positivity
  |succ n ih =>
    rw [binaryProbability_succ]
    by_cases hc:‖v w‖^2≤a
    · have h (b:Bool) : binaryProbability n (fun p=>binaryWindowEvent v w a B R (b::p))≤
          2*Real.exp (-R^2/(32*B)) :=
        (binaryProbability_mono n _ _ (fun p hp=>binaryWindowEvent_shift v w p b hc)).trans
          (ih (w++[b]) (sub_nonneg.mpr hc))
      linarith [h false,h true]
    · have h (b:Bool) : binaryProbability n (fun p=>binaryWindowEvent v w a B R (b::p))≤
          2*Real.exp (-R^2/(32*B)) := by
        apply (binaryProbability_mono n _ _ (fun p hp=>
          binaryWindowEvent_boundary_to_hit v w p b ha hB hR (lt_of_not_ge hc))).trans
        have H:=actual_binary_clock_tail n v (w++[b]) (r:=R/4) (B:=B) (by positivity) hB
        convert H using 3 <;> ring
      linarith [h false,h true]

theorem actual_binary_window_tail (n:ℕ) (v:List Bool→H) (w:List Bool)
    {a B R:ℝ} (ha:0≤a) (hB:0<B) (hR:0≤R) :
    binaryProbability n (binaryWindowEvent v w a B R)≤
      (2*Real.exp 1)*Real.exp (-R^2/(32*B)) := by
  by_cases h:4*Real.sqrt B≤R
  · refine (actual_binary_window_tail_large n v w ha hB h).trans ?_
    have hh : 1≤Real.exp 1 := by norm_num
    nlinarith [Real.exp_pos (-R^2/(32*B))]
  · apply (binaryProbability_le_one n _).trans
    have hr : R^2≤16*B := by
      have H := mul_self_le_mul_self hR (le_of_not_ge h)
      have H' : (4*Real.sqrt B)^2=16*B := by rw [mul_pow,Real.sq_sqrt hB.le]; ring
      simpa only [←pow_two,H'] using H
    have H : 0≤1-R^2/(32*B) := by
      have hh : R^2/(32*B)≤1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have H' : 1≤Real.exp (1-R^2/(32*B)) := by simpa using Real.exp_le_exp.mpr H
    rw [sub_eq_add_neg,Real.exp_add] at H'
    rw [show -(R^2/(32*B))=-R^2/(32*B) by ring] at H'
    nlinarith [Real.exp_pos 1,Real.exp_pos (-R^2/(32*B))]

end
end R256.Actual

end

/-! ## R256.ActualBinaryMeasure -/

@[expose] public section

/-! Connect the exact recursive fair-bit average to the genuine uniform
probability measure on length-n Boolean vectors. -/
namespace R256.Actual
open Set MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev BinaryLeaf (n:ℕ) := List.Vector Bool n

def binaryLeafConsEquiv (n:ℕ) : BinaryLeaf (n+1) ≃ Bool×BinaryLeaf n where
  toFun p := (p.head,p.tail)
  invFun q := List.Vector.cons q.1 q.2
  left_inv := List.Vector.cons_head_tail
  right_inv := by intro q; cases q; simp

theorem binaryAverage_eq_sum (n:ℕ) (F : List Bool→ℝ) :
    binaryAverage n F=(∑ p : BinaryLeaf n,F p.val)/(2:ℝ)^n := by
  induction n generalizing F with
  |zero =>
    haveI : Unique (BinaryLeaf 0) := ⟨inferInstance,fun _=>Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
    simp [binaryAverage]
    congr 1
    symm
    exact List.length_eq_zero_iff.mp (List.Vector.length_val _)
  |succ n ih =>
    have hs : (∑ p : BinaryLeaf (n+1),F p.val)=
        ∑ q:Bool×BinaryLeaf n,F (q.1::q.2.val) := by
      apply Fintype.sum_equiv (binaryLeafConsEquiv n)
      intro p
      change F p.val=F (p.head::p.tail.val)
      congr 1
      exact congrArg Subtype.val (List.Vector.cons_head_tail p).symm
    rw [binaryAverage,ih (fun p=>F (false::p)),ih (fun p=>F (true::p)),hs,Fintype.sum_prod_type,Fintype.sum_bool,pow_succ]
    ring

instance binaryLeafMeasurableSpace (n:ℕ) : MeasurableSpace (BinaryLeaf n) := ⊤

instance binaryLeafDiscreteMeasurable (n:ℕ) : DiscreteMeasurableSpace (BinaryLeaf n) :=
  ⟨fun _=>MeasurableSpace.measurableSet_top⟩

def binaryLeafMeasure (n:ℕ) : Measure (BinaryLeaf n) :=
  Measure.uniformOfFinset (Finset.univ : Finset (BinaryLeaf n))

instance binaryLeafProbabilityMeasure (n:ℕ) : IsProbabilityMeasure (binaryLeafMeasure n) :=
  ⟨by
    rw [binaryLeafMeasure,Measure.uniformOfFinset_apply]
    simp [ENNReal.div_self]⟩

theorem binaryLeafMeasure_event (n:ℕ) (E:List Bool→Prop) :
    binaryLeafMeasure n {p|E p.val}=ENNReal.ofReal (binaryProbability n E) := by
  unfold binaryLeafMeasure binaryProbability
  rw [binaryAverage_eq_sum,Finset.sum_boole,ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_pow (by norm_num : 0≤(2:ℝ))]
  simp only [Measure.uniformOfFinset_apply,
    Finset.card_univ,Fintype.card_congr (Equiv.vectorEquivFin Bool n),Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,ENNReal.ofReal_ofNat]
  rfl

end
end R256.Actual

end
