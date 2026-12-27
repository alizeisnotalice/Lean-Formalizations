module

public import R324.ActualAdaptiveGreedy
public import R324.FiniteDisjointPath
public import R324.ActualJumpPerturbation
public import R324.ActualCircularEnergyClass

/-! ## R324.ActualAdaptiveEnergy -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}

lemma adaptiveHeld_measurable (hm:∀k,Measurable (f k))(c:ℝ)(k:ℕ):
    Measurable (fun x=>adaptiveHeld (fun j=>f j x) c k):=by
  induction k with
  | zero=>exact hm 0
  | succ k ih=>
    simp_rw [adaptiveHeld]
    exact Measurable.ite (measurableSet_lt (measurable_const.mul (runningAbsMax_measurable hm (k+1))) ((hm (k+1)).sub ih).abs) (hm (k+1)) ih
lemma adaptivePending_measurable (hm:∀k,Measurable (f k))(c:ℝ)(k:ℕ):
    Measurable (fun x=>adaptivePending (fun j=>f j x) c k):=(hm k).sub (adaptiveHeld_measurable hm c k)
lemma adaptiveHeld_prefix_congr {a b:ℕ→ℝ}(c:ℝ)(k:ℕ)(h:∀j≤ k,a j=b j):
    adaptiveHeld a c k=adaptiveHeld b c k:=by
  induction k with
  | zero=>exact h 0 le_rfl
  | succ k ih=>
    rw [adaptiveHeld,adaptiveHeld,h (k+1) le_rfl,runningAbsMax_prefix_congr _ h,ih (fun j hj=>h j (hj.trans (Nat.le_succ _)))]
lemma adaptivePending_prefix_congr {a b:ℕ→ℝ}(c:ℝ)(k:ℕ)(h:∀j≤ k,a j=b j):
    adaptivePending a c k=adaptivePending b c k:=by
  unfold adaptivePending
  rw [h k le_rfl,adaptiveHeld_prefix_congr c k h]

theorem actual_cross_zero_adaptive_energy (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c:ℝ}(hM:∀k x,|f k x|≤ M)(hc:0≤ c)(N:ℕ)
    (hCross:∀k,(∫x,adaptivePending (fun i=>f i x) c k*(f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,f k x*(f (k+1) x-f k x) ∂μ)=0):
    Integrable (fun x=>adaptiveTotalEnergy (fun i=>f i x) c N) μ ∧
      (∫x,adaptiveTotalEnergy (fun i=>f i x) c N ∂μ)≤∫x,(f N x)^2 ∂μ:=by
  let e:ℕ→X→ℝ:=fun k x=>adaptiveTotalEnergy (fun i=>f i x) c k
  let b:ℕ→X→ℝ:=fun k x=>adaptivePending (fun i=>f i x) c k
  let d:ℕ→X→ℝ:=fun k x=>f (k+1) x-f k x
  have hd:∀k,Integrable (d k) μ:=fun k=>(hf _).sub (hf _)
  have hdb:∀k x,|d k x|≤2*M:=by
    intro k x
    exact (abs_sub _ _).trans (by linarith [hM (k+1) x,hM k x])
  have hb:∀k,Measurable (b k):=fun k=>adaptivePending_measurable hm c k
  have hbB:∀k x,|b k x|≤ c*M:=fun k x=>(adaptivePending_bound _ hc _).trans
    (mul_le_mul_of_nonneg_left (runningAbsMax_le _ (fun j=>hM j x) _) hc)
  have hbbI:∀k,Integrable (fun x=>b k x*d k x) μ:=by
    intro k
    simpa only [mul_comm] using ((hd k).bdd_mul_uniform (hb k).aestronglyMeasurable
      ⟨c*M,fun x=>by simpa only [Real.norm_eq_abs] using hbB k x⟩)
  have hfI:∀k,Integrable (fun x=>f k x*d k x) μ:=by
    intro k
    simpa only [mul_comm] using ((hd k).bdd_mul_uniform (hm k).aestronglyMeasurable
      ⟨M,fun x=>by simpa only [Real.norm_eq_abs] using hM k x⟩)
  have hcross:∀k,(∫x,b k x*d k x ∂μ)=0:=hCross
  have hcrossF:∀k,(∫x,f k x*d k x ∂μ)=0:=hCrossF
  have hd2:∀k,Integrable (fun x=>(d k x)^2) μ:=fun k=>integrable_sq_of_bounded (hd k) (hdb k)
  have hf2:∀k,Integrable (fun x=>(f k x)^2) μ:=fun k=>integrable_sq_of_bounded (hf k) (hM k)
  have heI:∀k,Integrable (e k) μ:=by
    intro k
    induction k with
    | zero=>simpa [e,adaptiveTotalEnergy_zero] using (integrable_zero X ℝ μ)
    | succ k ih=>
      have he:(e (k+1))=fun x=>e k x+(d k x)^2+2*(b k x*d k x):=by
        funext x
        rw [show e (k+1) x=e k x+(d k x)^2+2*b k x*d k x from adaptiveTotalEnergy_step _ _ _]
        ring
      rw [he]
      exact (ih.add (hd2 k)).add ((hbbI k).const_mul 2)
  have hE:∀k,(∫x,e k x ∂μ)≤∫x,(f k x)^2 ∂μ:=by
    intro k
    induction k with
    | zero=>
      rw [show e 0=(fun _=>0) from funext fun x=>adaptiveTotalEnergy_zero _ _]
      simp only [integral_zero]
      exact integral_nonneg fun x=>sq_nonneg _
    | succ k ih=>
      have he:(e (k+1))=fun x=>e k x+(d k x)^2+2*(b k x*d k x):=by
        funext x
        rw [show e (k+1) x=e k x+(d k x)^2+2*b k x*d k x from adaptiveTotalEnergy_step _ _ _]
        ring
      rw [he]
      have hIntE:(∫x,e k x+(d k x)^2+2*(b k x*d k x) ∂μ)=
          (∫x,e k x ∂μ)+(∫x,(d k x)^2 ∂μ):=by
        have h1:=integral_add ((heI k).add (hd2 k)) ((hbbI k).const_mul 2)
        simp only [Pi.add_apply] at h1
        rw [h1,integral_add (heI k) (hd2 k),integral_const_mul,hcross k,mul_zero,add_zero]
      rw [hIntE]
      have hh:(fun x=>(f (k+1) x)^2)=fun x=>(f k x)^2+(d k x)^2+2*(f k x*d k x):=by
        funext x
        unfold d
        ring
      rw [hh]
      have hIntF:(∫x,(f k x)^2+(d k x)^2+2*(f k x*d k x) ∂μ)=
          (∫x,(f k x)^2 ∂μ)+(∫x,(d k x)^2 ∂μ):=by
        have h1:=integral_add ((hf2 k).add (hd2 k)) ((hfI k).const_mul 2)
        simp only [Pi.add_apply] at h1
        rw [h1,integral_add (hf2 k) (hd2 k),integral_const_mul,hcrossF k,mul_zero,add_zero]
      rw [hIntF]
      exact add_le_add_left ih _
  exact ⟨heI N,hE N⟩

end
end R324

end

/-! ## R324.ActualAdaptiveDyadicReceive -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000

def adaptiveLevel (m:ℕ):ℝ:=((2:ℝ)⁻¹)^m/4
lemma adaptiveLevel_pos (m:ℕ):0<adaptiveLevel m:=by unfold adaptiveLevel;positivity
lemma adaptiveLevel_le (m:ℕ):adaptiveLevel m≤1/4:=by
  unfold adaptiveLevel
  exact div_le_div_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
lemma adaptiveLevel_choose {d G:ℝ}(hd:0<d)(hG:0<G)(hD:d≤2*G):
    ∃m:ℕ,2*adaptiveLevel m*G<d∧d≤16*adaptiveLevel m*G:=by
  obtain ⟨k,hk1,hk2⟩:=dyadicFrequency_base (d/G) (div_pos hd hG)
  have hk:k≥(-1:ℤ):=by
    by_contra h
    have hp:(2:ℝ)^k≤(2:ℝ)^(-2:ℤ):=zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hρ:d/G≤2:=(div_le_iff₀ hG).2 hD
    have hh:=mul_le_mul hp hρ (div_nonneg hd.le hG.le) (show 0≤(2:ℝ)^(-2:ℤ) by positivity)
    norm_num at hh
    linarith
  let m:ℕ:=(k+1).toNat
  have hm:(m:ℤ)=k+1:=Int.toNat_of_nonneg (by omega)
  have hC:(2:ℝ)^k*adaptiveLevel m=1/8:=by
    unfold adaptiveLevel
    rw [←mul_div_assoc,inv_pow,←zpow_natCast,←zpow_neg,←zpow_add₀ (by norm_num:(2:ℝ)≠0)]
    rw [hm,show k + -(k+1) = (-1:ℤ) by ring]
    norm_num
  have hp:0<(2:ℝ)^k:=by positivity
  have h1:G≤(2:ℝ)^k*d:=by
    have h:= (le_div_iff₀ hG).1 (show 1≤((2:ℝ)^k*d)/G from by simpa only [mul_div_assoc] using hk1)
    simpa using h
  have h2:(2:ℝ)^k*d<2*G:=(div_lt_iff₀ hG).1 (show ((2:ℝ)^k*d)/G<2 from by simpa only [mul_div_assoc] using hk2)
  refine ⟨m,?_,?_⟩
  · apply lt_of_mul_lt_mul_left _ hp.le
    calc
      _=G/4:=by rw [show (2:ℝ)^k*(2*adaptiveLevel m*G)=2*((2:ℝ)^k*adaptiveLevel m)*G by ring,hC];ring
      _<G:=by linarith
      _≤_:=h1
  · apply le_of_mul_le_mul_left _ hp
    calc
      _≤2*G:=h2.le
      _=(2:ℝ)^k*(16*adaptiveLevel m*G):=by rw [show (2:ℝ)^k*(16*adaptiveLevel m*G)=16*((2:ℝ)^k*adaptiveLevel m)*G by ring,hC];ring

/-- Each nonzero literal disjoint increment is received by one relative
dyadic stopping scale and a reset inside that interval. The reset
amplitude pays d/32; relative level pays d/(16 G_t). -/
lemma adaptive_dyadic_receive (a:ℕ→ℝ){s t:ℕ}(hst:s<t)(hd:0 < |a t-a s|):
    ∃m j:ℕ,s<j∧j≤ t∧|a t-a s| ≤ 32*|a j-adaptiveHeld a (adaptiveLevel m) (j-1)|∧
      |a t-a s| ≤ 16*adaptiveLevel m*runningAbsMax a t∧
      adaptiveLevel m*runningAbsMax a j < |a j-adaptiveHeld a (adaptiveLevel m) (j-1)|:=by
  have hD:|a t-a s| ≤ 2*runningAbsMax a t:=(abs_sub _ _).trans (by
    linarith only [runningAbsMax_ge a hst.le,runningAbsMax_ge a (le_refl t)])
  have hG:0<runningAbsMax a t:=by linarith
  obtain ⟨m,hm1,hm2⟩:=adaptiveLevel_choose hd hG hD
  obtain ⟨j,hjs,hjt,hGJ,hReset⟩:=adaptive_jump_receive a (adaptiveLevel_pos m) (adaptiveLevel_le m) hst hm1
  have hB:adaptiveLevel m*(runningAbsMax a t/2)≤ adaptiveLevel m*runningAbsMax a j:=
    mul_le_mul_of_nonneg_left hGJ (adaptiveLevel_pos m).le
  exact ⟨m,j,hjs,hjt,by linarith only [hm2,hB,hReset],hm2,hReset⟩

lemma adaptive_dyadic_receive_q (a:ℕ→ℝ){q:ℝ}(hq:2<q){s t T:ℕ}(hst:s<t)(htT:t≤ T)
    (hd:0 < |a t-a s|):
    ∃m j:ℕ,s<j∧j≤ t∧
      |a t-a s|^q≤1024*((16*runningAbsMax a T)^(q-2))*((adaptiveLevel m)^(q-2))*adaptiveResetSquare a (adaptiveLevel m) j:=by
  obtain ⟨m,j,hjs,hjt,hR,hM,hReset⟩:=adaptive_dyadic_receive a hst hd
  refine ⟨m,j,hjs,hjt,?_⟩
  have hM':|a t-a s| ≤ 16*runningAbsMax a T*adaptiveLevel m:=by
    refine hM.trans ?_
    calc
      _≤16*adaptiveLevel m*runningAbsMax a T:=mul_le_mul_of_nonneg_left (runningAbsMax_mono a htT) (by unfold adaptiveLevel;positivity)
      _=_:=by ring
  have hD:|a t-a s|^2≤1024*(adaptiveResetSquare a (adaptiveLevel m) j):=by
    unfold adaptiveResetSquare
    rw [if_neg (by omega),if_pos hReset]
    have h:=pow_le_pow_left₀ (abs_nonneg _) hR 2
    rw [mul_pow,sq_abs (a j-adaptiveHeld a (adaptiveLevel m) (j-1))] at h
    norm_num at h ⊢
    exact h
  have hP:|a t-a s|^(q-2)≤(16*runningAbsMax a T)^(q-2)*(adaptiveLevel m)^(q-2):=by
    have h:=Real.rpow_le_rpow hd.le hM' (show 0≤ q-2 by linarith)
    rw [Real.mul_rpow (mul_nonneg (by norm_num) (runningAbsMax_nonneg a T)) (adaptiveLevel_pos m).le] at h
    exact h
  calc
    _=|a t-a s|^2*|a t-a s|^(q-2):=by
      rw [←Real.rpow_natCast,←Real.rpow_add hd]
      congr 1
      push_cast
      ring
    _≤_:= (mul_le_mul hD hP (Real.rpow_nonneg hd.le _) (mul_nonneg (by norm_num) (adaptiveResetSquare_nonneg _ _ _))).trans_eq (by ring)
end
end R324

end

/-! ## R324.ActualAdaptiveVariationBudget -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000

def adaptiveVarEnergy (a:ℕ→ℝ)(q:ℝ)(N:ℕ):ℝ≥0∞:=
  ∑'m:ℕ,ENNReal.ofReal ((adaptiveLevel m)^(q-2))*ENNReal.ofReal (adaptiveCompletedEnergy a (adaptiveLevel m) N)

/-- Deterministic self-normalized Lépingle budget. Every original
disjoint variation interval allocates to one actual reset within it;
same-level receiver indices are injective. -/
theorem actual_adaptive_variation_power_bound (a:ℕ→ℝ){q:ℝ}(hq:2<q)(N:ℕ):
    finiteVariationPower (fun i:Time N=>a i.val) q≤
      ENNReal.ofReal (1024*(16*runningAbsMax a N)^(q-2))*adaptiveVarEnergy a q N:=by
  classical
  unfold finiteVariationPower
  apply Finset.sup_le
  intro S hS
  have hDis:DisjointFamily S:=(Finset.mem_filter.mp hS).2
  let d:Interval N→ℝ:=fun p=>|a p.2.val-a p.1.val|
  let U:=S.filter (fun p=>0<d p)
  have hUS:U⊆S:=Finset.filter_subset _ _
  let C:=ENNReal.ofReal (1024*(16*runningAbsMax a N)^(q-2))
  let P:Interval N→ℝ≥0∞:=fun p=>ENNReal.ofReal ((d p)^q)
  have hEq:(∑p∈S,ENNReal.ofReal (‖a p.2.val-a p.1.val‖^q))=∑p∈U,P p:=by
    simp_rw [Real.norm_eq_abs]
    change (∑p∈S,P p)=∑p∈U,P p
    symm
    apply Finset.sum_subset hUS
    intro p hp hNot
    have hd0:d p=0:=le_antisymm (le_of_not_gt (fun h=>hNot (Finset.mem_filter.mpr ⟨hp,h⟩))) (abs_nonneg _)
    simp only [P,hd0,Real.zero_rpow (by linarith: q≠0),ENNReal.ofReal_zero]
  rw [hEq]
  have hRec:∀p∈U,∃m j:ℕ,p.1.val<j∧j≤ p.2.val∧(d p)^q≤
      1024*(16*runningAbsMax a N)^(q-2)*(adaptiveLevel m)^(q-2)*adaptiveResetSquare a (adaptiveLevel m) j:=by
    intro p hp
    exact adaptive_dyadic_receive_q a hq (hDis.1 p (hUS hp)) (Nat.le_of_lt_succ p.2.isLt) (Finset.mem_filter.mp hp).2
  let m:Interval N→ℕ:=fun p=>if hp:p∈U then Classical.choose (hRec p hp) else 0
  let j:Interval N→ℕ:=fun p=>if hp:p∈U then Classical.choose (Classical.choose_spec (hRec p hp)) else 0
  have hSpec:∀p∈U,p.1.val<j p∧j p≤ p.2.val∧(d p)^q≤
      1024*(16*runningAbsMax a N)^(q-2)*(adaptiveLevel (m p))^(q-2)*adaptiveResetSquare a (adaptiveLevel (m p)) (j p):=by
    intro p hp
    simp only [m,j,dif_pos hp]
    exact Classical.choose_spec (Classical.choose_spec (hRec p hp))
  let Q:Interval N→ℝ≥0∞:=fun p=>ENNReal.ofReal ((adaptiveLevel (m p))^(q-2))*ENNReal.ofReal (adaptiveResetSquare a (adaptiveLevel (m p)) (j p))
  have hP:∀p∈U,P p≤ C*Q p:=by
    intro p hp
    have h:=ENNReal.ofReal_le_ofReal (hSpec p hp).2.2
    unfold P C Q
    have hG:=runningAbsMax_nonneg a N
    have hL:= (adaptiveLevel_pos (m p)).le
    have h1:0≤1024*(16*runningAbsMax a N)^(q-2):=mul_nonneg (by norm_num) (Real.rpow_nonneg (mul_nonneg (by norm_num) hG) _)
    have h2:0≤(adaptiveLevel (m p))^(q-2):=Real.rpow_nonneg hL _
    rw [ENNReal.ofReal_mul (mul_nonneg h1 h2),ENNReal.ofReal_mul h1,mul_assoc] at h
    exact h
  refine (Finset.sum_le_sum hP).trans ?_
  rw [←Finset.mul_sum]
  apply mul_le_mul_right
  let M:=U.image m
  rw [←Finset.sum_fiberwise_of_maps_to (s:=U) (t:=M) (g:=m) (fun p hp=>Finset.mem_image.mpr ⟨p,hp,rfl⟩) Q]
  unfold adaptiveVarEnergy
  refine (Finset.sum_le_sum (fun l hl=>?_)).trans (ENNReal.sum_le_tsum M)
  let T:=U.filter (fun p=>m p=l)
  let W:ℕ→ℝ≥0∞:=fun v=>ENNReal.ofReal (adaptiveResetSquare a (adaptiveLevel l) v)
  have hQ:∀p∈T,Q p=ENNReal.ofReal ((adaptiveLevel l)^(q-2))*W (j p):=by
    intro p hp
    unfold Q W
    rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hQ,←Finset.mul_sum]
  apply mul_le_mul_right
  have hInj:Set.InjOn j (↑T:Set (Interval N)):=by
    intro p hp p' hp' he
    by_cases heq:p=p'
    · exact heq
    exfalso
    have hpU: p∈U := (Finset.mem_filter.mp hp).1
    have hpU': p'∈U := (Finset.mem_filter.mp hp').1
    rcases hDis.2 p (hUS hpU) p' (hUS hpU') heq with hh|hh
    · have h:= (hSpec p hpU).2.1.trans (show p.2.val≤ p'.1.val from hh)
      rw [he] at h
      exact (not_le_of_gt (hSpec p' hpU').1) h
    · have h:= (hSpec p' hpU').2.1.trans (show p'.2.val≤ p.1.val from hh)
      rw [←he] at h
      exact (not_le_of_gt (hSpec p hpU).1) h
  have hSub:T.image j⊆Finset.range (N+1):=by
    intro v hv
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (lt_of_le_of_lt (hSpec p (Finset.mem_filter.mp hp).1).2.1 p.2.isLt)
  have hSum:(∑p∈T,W (j p))≤∑v∈Finset.range (N+1),W v:=by
    rw [←Finset.sum_image hInj]
    exact Finset.sum_le_sum_of_subset hSub
  exact hSum.trans_eq (by unfold W adaptiveCompletedEnergy;rw [ENNReal.ofReal_sum_of_nonneg (fun j _=>adaptiveResetSquare_nonneg _ _ _)])
end
end R324

end

/-! ## R324.ActualAdaptiveMoment -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}

lemma adaptiveResetSquare_measurable (hm:∀k,Measurable (f k))(c:ℝ)(j:ℕ):
    Measurable (fun x=>adaptiveResetSquare (fun i=>f i x) c j):=by
  unfold adaptiveResetSquare
  split_ifs with hj
  · exact measurable_const
  · let g:=fun x=>f j x-adaptiveHeld (fun i=>f i x) c (j-1)
    have h:Measurable g:=(hm j).sub (adaptiveHeld_measurable hm c _)
    exact Measurable.ite (measurableSet_lt (measurable_const.mul (runningAbsMax_measurable hm j)) h.abs)
      (h.pow_const 2) measurable_const
lemma adaptiveCompletedEnergy_measurable (hm:∀k,Measurable (f k))(c:ℝ)(N:ℕ):
    Measurable (fun x=>adaptiveCompletedEnergy (fun i=>f i x) c N):=by
  unfold adaptiveCompletedEnergy
  exact Finset.measurable_sum _ (fun j _=>adaptiveResetSquare_measurable hm c j)
lemma adaptiveVarEnergy_measurable (hm:∀k,Measurable (f k))(q:ℝ)(N:ℕ):
    Measurable (fun x=>adaptiveVarEnergy (fun i=>f i x) q N):=by
  unfold adaptiveVarEnergy
  exact Measurable.tsum (fun m=>measurable_const.mul ((adaptiveCompletedEnergy_measurable hm (adaptiveLevel m) N).ennreal_ofReal))

def adaptiveGeom (q:ℝ):ℝ≥0∞:=∑'m:ℕ,ENNReal.ofReal ((adaptiveLevel m)^(q-2))
lemma adaptiveGeom_ne_top {q:ℝ}(hq:2<q):adaptiveGeom q≠⊤:=by
  let w:ℝ≥0∞:=ENNReal.ofReal ((1/4:ℝ)^(q-2))
  let b:ℝ≥0∞:=ENNReal.ofReal ((1/2:ℝ)^(q-2))
  have hb:b<1:=by
    unfold b
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num:0<(1:ℝ)) |>.2 (Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith))
  have h:∀m:ℕ,ENNReal.ofReal ((adaptiveLevel m)^(q-2))=w*b^m:=by
    intro m
    unfold adaptiveLevel b w
    rw [div_eq_mul_inv,Real.mul_rpow (by positivity) (by positivity),ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    rw [←ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
    have hh:((((2:ℝ)⁻¹)^m)^(q-2))=(((1/2:ℝ)^(q-2))^m):=by
      rw [←Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)⁻¹),←Real.rpow_natCast (((1/2:ℝ)^(q-2))) m,←Real.rpow_mul (by norm_num:0≤(1/2:ℝ))]
      norm_num
      ring_nf
    rw [hh,show (4:ℝ)⁻¹=1/4 by norm_num,mul_comm]
  unfold adaptiveGeom
  simp_rw [h]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hb)))

lemma actual_adaptive_completed_budget (hm:∀k,Measurable (f k))(hf:∀k,Integrable (f k) μ)
    {M c:ℝ}(hM:∀k x,|f k x|≤ M)(hc:0≤ c)(N:ℕ)
    (hCross:∀k,(∫x,adaptivePending (fun i=>f i x) c k*(f (k+1) x-f k x) ∂μ)=0)
    (hCrossF:∀k,(∫x,f k x*(f (k+1) x-f k x) ∂μ)=0):
    (∫⁻x,ENNReal.ofReal (adaptiveCompletedEnergy (fun i=>f i x) c N) ∂μ)≤
      ∫⁻x,ENNReal.ofReal ((f N x)^2) ∂μ:=by
  obtain ⟨hI,hB⟩:=actual_cross_zero_adaptive_energy hm hf hM hc N hCross hCrossF
  have hN:∀x,0≤ adaptiveTotalEnergy (fun i=>f i x) c N:=fun x=>add_nonneg (adaptiveCompleted_nonneg _ _ _) (sq_nonneg _)
  have hf2:=integrable_sq_of_bounded (hf N) (hM N)
  refine (lintegral_mono (g:=fun x=>ENNReal.ofReal (adaptiveTotalEnergy (fun i=>f i x) c N)) (fun x=>ENNReal.ofReal_le_ofReal ?_)).trans ?_
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hN),
      ←ofReal_integral_eq_lintegral_ofReal hf2 (Eventually.of_forall fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hB

lemma actual_adaptiveVarEnergy_budget (hm:∀k,Measurable (f k))(q:ℝ)(N:ℕ)(B:ℝ≥0∞)
    (hB:∀m,(∫⁻x,ENNReal.ofReal (adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N) ∂μ)≤ B):
    (∫⁻x,adaptiveVarEnergy (fun i=>f i x) q N ∂μ)≤ adaptiveGeom q*B:=by
  unfold adaptiveVarEnergy adaptiveGeom
  rw [lintegral_tsum (f:=fun m x=>ENNReal.ofReal (adaptiveLevel m^(q-2))*ENNReal.ofReal (adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N)) (fun m=>(measurable_const.mul (adaptiveCompletedEnergy_measurable hm (adaptiveLevel m) N).ennreal_ofReal).aemeasurable)]
  simp_rw [lintegral_const_mul _ (adaptiveCompletedEnergy_measurable hm _ N).ennreal_ofReal]
  rw [←ENNReal.tsum_mul_right]
  exact ENNReal.tsum_le_tsum (fun m=>mul_le_mul_right (hB m) _)

def adaptiveMomentC (q:ℝ):ℝ≥0∞:= (ENNReal.ofReal (1024*16^(q-2)))^(2/q)
lemma adaptiveMomentC_ne_top {q:ℝ}(hq:2<q):adaptiveMomentC q≠⊤:=
  ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

lemma actual_adaptive_variation_squared_bound (a:ℕ→ℝ){q:ℝ}(hq:2<q)(N:ℕ):
    (finiteVariationPower (fun i:Time N=>a i.val) q)^(2/q)≤
      adaptiveMomentC q*(ENNReal.ofReal ((runningAbsMax a N)^2)+adaptiveVarEnergy a q N):=by
  have hq0:0<q:=by linarith
  have hq2:0≤ q-2:=by linarith
  have hs:0≤2/q:=by positivity
  have hu:0≤(q-2)/q:=div_nonneg hq2 hq0.le
  have hG:=runningAbsMax_nonneg a N
  let G:=ENNReal.ofReal ((runningAbsMax a N)^2)
  let Y:=adaptiveVarEnergy a q N
  have h:=ENNReal.rpow_le_rpow (actual_adaptive_variation_power_bound a hq N) hs
  have hPow: (ENNReal.ofReal (1024*(16*runningAbsMax a N)^(q-2)))^(2/q)
      =adaptiveMomentC q*G^((q-2)/q):=by
    rw [Real.mul_rpow (by norm_num:0≤(16:ℝ)) hG]
    rw [←mul_assoc,ENNReal.ofReal_mul (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _)),
      ENNReal.mul_rpow_of_nonneg _ _ hs,show (ENNReal.ofReal (1024*16^(q-2)))^(2/q)=adaptiveMomentC q from rfl]
    congr 1
    unfold G
    rw [←ENNReal.ofReal_rpow_of_nonneg hG hq2,←ENNReal.rpow_mul,
      ENNReal.ofReal_pow hG 2,←ENNReal.rpow_natCast (ENNReal.ofReal (runningAbsMax a N)) 2,←ENNReal.rpow_mul]
    congr 1
    push_cast
    ring
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs,hPow,mul_assoc] at h
  refine h.trans (mul_le_mul_right ?_ _)
  change G^((q-2)/q)*Y^(2/q)≤ G+Y
  calc
    _≤(G+Y)^((q-2)/q)*(G+Y)^(2/q):=mul_le_mul' (ENNReal.rpow_le_rpow le_self_add hu)
      (ENNReal.rpow_le_rpow le_add_self hs)
    _=(G+Y)^((q-2)/q+2/q):=(ENNReal.rpow_add_of_nonneg _ _ hu hs).symm
    _=_:=by rw [show (q-2)/q+2/q=1 by field_simp <;> ring,ENNReal.rpow_one]

theorem actual_adaptive_variation_L2 (hm:∀k,Measurable (f k)){q:ℝ}(hq:2<q)(N:ℕ)(B:ℝ≥0∞)
    (hMax:(∫⁻x,ENNReal.ofReal ((runningAbsMax (fun i=>f i x) N)^2) ∂μ)≤4*B)
    (hMore:∀m,(∫⁻x,ENNReal.ofReal (adaptiveCompletedEnergy (fun i=>f i x) (adaptiveLevel m) N) ∂μ)≤ B):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>f i.val x) q)^(2/q) ∂μ)≤
      adaptiveMomentC q*(4+adaptiveGeom q)*B:=by
  refine (lintegral_mono (fun x=>actual_adaptive_variation_squared_bound (fun i=>f i x) hq N)).trans ?_
  rw [lintegral_const_mul _ (f:=fun x=>ENNReal.ofReal (runningAbsMax (fun i=>f i x) N ^ 2)+adaptiveVarEnergy (fun i=>f i x) q N) (((runningAbsMax_measurable hm N).pow_const 2).ennreal_ofReal.add (adaptiveVarEnergy_measurable hm q N)),
    lintegral_add_left ((runningAbsMax_measurable hm N).pow_const 2).ennreal_ofReal]
  exact (mul_le_mul_right (add_le_add hMax (actual_adaptiveVarEnergy_budget hm q N B hMore)) _).trans_eq (by ring)

end
end R324

end

/-! ## R324.ActualVariationAlgebra -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {N M:ℕ}{E:Type*}[NormedAddCommGroup E]

lemma finiteVariationPower_subsequence (a:Time N→E)(e:Time M→Time N)(he:StrictMono e)(q:ℝ):
    finiteVariationPower (fun i=>a (e i)) q≤finiteVariationPower a q:=by
  unfold finiteVariationPower
  apply Finset.sup_le
  intro S hS
  have hJ:DisjointFamily S:=(Finset.mem_filter.mp hS).2
  let g:Interval M→Interval N:=fun p=>(e p.1,e p.2)
  have hg:Function.Injective g:=by
    intro p t hpq
    exact Prod.ext (he.injective (congrArg Prod.fst hpq)) (he.injective (congrArg Prod.snd hpq))
  let T:=S.image g
  have hT:DisjointFamily T:=by
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hp
      exact he (hJ.1 u hu)
    · intro p hp t ht hpt
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨t',ht',rfl⟩:=Finset.mem_image.mp ht
      have hn:p'≠t':=fun h=>hpt (congrArg g h)
      rcases hJ.2 p' hp' t' ht' hn with h|h
      · exact Or.inl (he.monotone h)
      · exact Or.inr (he.monotone h)
  have h:=finiteVariationPower_ge (a:=a) (r:=q) hT
  rw [Finset.sum_image hg.injOn] at h
  exact h

lemma finiteVariationPower_reverse_subsequence (a:Time N→E)(e:Time M→Time N)(he:StrictAnti e)(q:ℝ):
    finiteVariationPower (fun i=>a (e i)) q≤finiteVariationPower a q:=by
  unfold finiteVariationPower
  apply Finset.sup_le
  intro S hS
  have hJ:DisjointFamily S:=(Finset.mem_filter.mp hS).2
  let g:Interval M→Interval N:=fun p=>(e p.2,e p.1)
  have hg:Function.Injective g:=by
    intro p t hpq
    exact Prod.ext (he.injective (congrArg Prod.snd hpq)) (he.injective (congrArg Prod.fst hpq))
  let T:=S.image g
  have hT:DisjointFamily T:=by
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hp
      exact he (hJ.1 u hu)
    · intro p hp t ht hpt
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨t',ht',rfl⟩:=Finset.mem_image.mp ht
      have hn:p'≠t':=fun h=>hpt (congrArg g h)
      rcases hJ.2 p' hp' t' ht' hn with h|h
      · exact Or.inr (he.antitone h)
      · exact Or.inl (he.antitone h)
  have h:=finiteVariationPower_ge (a:=a) (r:=q) hT
  rw [Finset.sum_image hg.injOn] at h
  change (∑p∈S,ENNReal.ofReal (‖a (e p.2)-a (e p.1)‖^q))≤finiteVariationPower a q
  have heq:∀p∈S,ENNReal.ofReal (‖a (g p).2-a (g p).1‖^q)=ENNReal.ofReal (‖a (e p.2)-a (e p.1)‖^q):=by intro p hp;change ENNReal.ofReal (‖a (e p.1)-a (e p.2)‖^q)=_;rw [norm_sub_rev]
  rw [Finset.sum_congr rfl heq] at h
  exact h

lemma finiteVariationPower_reverse_eq (a:Time N→E)(q:ℝ):
    finiteVariationPower (fun i=>a i.rev) q=finiteVariationPower a q:=by
  have he:StrictAnti (Fin.rev:Time N→Time N):=fun i j hij=>Fin.rev_lt_rev.mpr hij
  apply le_antisymm (finiteVariationPower_reverse_subsequence a Fin.rev he q)
  have h:=finiteVariationPower_reverse_subsequence (fun i=>a i.rev) Fin.rev he q
  simpa only [Fin.rev_rev] using h

lemma finiteVariationPower_norm_le {F:Type*}[NormedAddCommGroup F](a:Time N→E)(b:Time N→F)
    {q:ℝ}(hq:0≤q)(h:∀i j,‖a j-a i‖≤‖b j-b i‖):
    finiteVariationPower a q≤finiteVariationPower b q:=by
  unfold finiteVariationPower
  apply Finset.sup_le
  intro S hS
  exact (Finset.sum_le_sum (fun p hp=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (h p.1 p.2) hq))).trans
    (finiteVariationPower_ge (a:=b) (r:=q) (Finset.mem_filter.mp hS).2)

lemma finiteVariationPower_triangle_gate {F G:Type*}[NormedAddCommGroup F][NormedAddCommGroup G]
    (a:Time N→E)(b:Time N→F)(c:Time N→G){q:ℝ}(hq:0≤q)
    (h:∀i j,‖a j-a i‖≤‖b j-b i‖+‖c j-c i‖):
    finiteVariationPower a q≤ENNReal.ofReal ((2:ℝ)^q)*(finiteVariationPower b q+finiteVariationPower c q):=by
  unfold finiteVariationPower
  apply Finset.sup_le
  intro S hS
  have hD:DisjointFamily S:=(Finset.mem_filter.mp hS).2
  calc
    _≤∑p∈S,ENNReal.ofReal ((2:ℝ)^q)*(ENNReal.ofReal (‖b p.2-b p.1‖^q)+ENNReal.ofReal (‖c p.2-c p.1‖^q)):=by
      apply Finset.sum_le_sum
      intro p hp
      let u:=‖b p.2-b p.1‖
      let v:=‖c p.2-c p.1‖
      have hB:‖a p.2-a p.1‖≤2*max u v:=(h _ _).trans (by linarith [le_max_left u v,le_max_right u v])
      refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hB hq)).trans ?_
      rw [Real.mul_rpow (by norm_num) (le_trans (norm_nonneg _) (le_max_left u v)),
        ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      apply mul_le_mul_right
      rcases le_total u v with huv|hvu
      · rw [max_eq_right huv]; exact le_add_self
      · rw [max_eq_left hvu]; exact le_self_add
    _=_+_:=by rw [←Finset.mul_sum,Finset.sum_add_distrib,mul_add]
    _≤_:=add_le_add (mul_le_mul_right (finiteVariationPower_ge (a:=b) (r:=q) hD) _)
      (mul_le_mul_right (finiteVariationPower_ge (a:=c) (r:=q) hD) _) |>.trans_eq (by rw [mul_add];rfl)

lemma finiteVariationSquared_triangle_gate {F G:Type*}[NormedAddCommGroup F][NormedAddCommGroup G]
    (a:Time N→E)(b:Time N→F)(c:Time N→G){q:ℝ}(hq:2≤q)
    (h:∀i j,‖a j-a i‖≤‖b j-b i‖+‖c j-c i‖):
    (finiteVariationPower a q)^(2/q)≤4*((finiteVariationPower b q)^(2/q)+(finiteVariationPower c q)^(2/q)):=by
  have hs:0≤2/q:=by positivity
  have hs1:2/q≤1:=(div_le_one (show 0<q by linarith)).2 hq
  have hR:=ENNReal.rpow_le_rpow (finiteVariationPower_triangle_gate a b c (show 0≤q by linarith) h) hs
  rw [ENNReal.mul_rpow_of_nonneg _ _ hs,ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (by norm_num) _) hs,
    ←Real.rpow_mul (by norm_num:0≤(2:ℝ)),show q*(2/q)=2 by field_simp,Real.rpow_two] at hR
  norm_num at hR
  exact hR.trans (mul_le_mul_right (ENNReal.rpow_add_le_add_rpow _ _ hs hs1) _)
end
end R324

end

/-! ## R324.ActualWeightedFiniteVariationL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

lemma ennreal_sum_rpow_le {ι:Type*}(S:Finset ι)(a:ι→ℝ≥0∞){s:ℝ}(hs:0<s)(hs1:s≤1):
    (∑i∈S,a i)^s≤∑i∈S,a i^s:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [ENNReal.zero_rpow_of_pos hs]
  | @insert i S hi ih=>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hs.le hs1).trans (add_le_add_right ih _)

lemma finiteVariationSquared_family_bound (a:Time N→E){q:ℝ}(hq:2≤q)(B:ℝ≥0∞)
    (hB:∀S:Finset (Interval N),DisjointFamily S→(∑p∈S,ENNReal.ofReal (‖a p.2-a p.1‖^2))≤B):
    (finiteVariationPower a q)^(2/q)≤B:=by
  have hq0:0<q:=by linarith
  have hs:0<2/q:=by positivity
  have hs1:2/q≤1:=(div_le_one hq0).2 hq
  unfold finiteVariationPower
  have hn:((allFamilies N).filter DisjointFamily).Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N⟩⟩
  obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hn (fun S=>∑p∈S,ENNReal.ofReal (‖a p.2-a p.1‖^q))
  rw [←Finset.sup'_eq_sup hn,he]
  refine (ennreal_sum_rpow_le _ _ hs hs1).trans ?_
  simp_rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _) hs.le,←Real.rpow_mul (norm_nonneg _),
    show q*(2/q)=2 by field_simp,Real.rpow_two]
  exact hB S (Finset.mem_filter.mp hS).2

lemma finiteVariationSquared_le_square_sum (a:Time N→E){q:ℝ}(hq:2≤q):
    (finiteVariationPower a q)^(2/q)≤4*∑i,ENNReal.ofReal (‖a i‖^2):=by
  apply finiteVariationSquared_family_bound a hq
  intro S hS
  let A:Time N→ℝ≥0∞:=fun i=>ENNReal.ofReal (‖a i‖^2)
  have h1:(∑p∈S,A p.1)≤∑i,A i:=by
    rw [←Finset.sum_image (disjointFamily_injective_fst hS)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2:(∑p∈S,A p.2)≤∑i,A i:=by
    rw [←Finset.sum_image (disjointFamily_injective_snd hS)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc
    _≤∑p∈S,2*(A p.1+A p.2):=by
      apply Finset.sum_le_sum
      intro p hp
      have h:‖a p.2-a p.1‖^2≤2*(‖a p.1‖^2+‖a p.2‖^2):=
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith only [sq_nonneg (‖a p.1‖-‖a p.2‖)])
      exact (ENNReal.ofReal_le_ofReal h).trans_eq (by unfold A;rw [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)])
    _=2*((∑p∈S,A p.1)+(∑p∈S,A p.2)):=by rw [←Finset.mul_sum,Finset.sum_add_distrib]
    _≤_ :=(mul_le_mul_right (add_le_add h1 h2) 2).trans_eq (by ring)

variable [NormedSpace ℝ E][CompleteSpace E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E][MeasurableSub₂ E]

lemma finiteVariation_sum_le {ι:Type*}[Fintype ι](a:ι→Time N→E){q:ℝ}(hq:1≤q):
    finiteVariation (fun i=>∑j,a j i) q≤∑j,finiteVariation (a j) q:=by
  letI:MeasurableSpace ι:=⊤
  letI:MeasurableSingletonClass ι:=⟨fun s=>by trivial⟩
  have h:=finiteVariation_average_le (μ:=Measure.count) a (fun i=>measurable_of_countable _)
    (fun i=>integrable_count_iff.mpr ((hasSum_fintype _).summable)) hq
  simp_rw [integral_count,lintegral_count,tsum_fintype] at h
  exact h

lemma finiteVariationSquared_eq (a:Time N→E){q:ℝ}(hq:0<q):
    (finiteVariationPower a q)^(2/q)=finiteVariation a q^2:=by
  unfold finiteVariation
  rw [←ENNReal.rpow_natCast _ 2,←ENNReal.rpow_mul,show 1/q*(↑(2:ℕ):ℝ)=2/q by push_cast;ring]

lemma finiteVariationSquared_weighted_sum {ι:Type*}[Fintype ι](a:ι→Time N→E)(w:ι→ℝ)(hw:∀j,0<w j)
    {H q:ℝ}(hq:1≤q)(hH:0<H)(hSum:∑j,w j=H):
    (finiteVariationPower (fun i=>∑j,a j i) q)^(2/q)≤
      ENNReal.ofReal H*∑j,(ENNReal.ofReal (w j))⁻¹*(finiteVariationPower (a j) q)^(2/q):=by
  have hq0:0<q:=by linarith
  let v:ι→ℝ:=fun j=>(finiteVariation (a j) q).toReal
  have hv:∀j,ENNReal.ofReal (v j)=finiteVariation (a j) q:=fun j=>ENNReal.ofReal_toReal (finiteVariation_ne_top _ hq0)
  have hv0:∀j,0≤v j:=fun j=>ENNReal.toReal_nonneg
  have h:=Finset.sq_sum_div_le_sum_sq_div Finset.univ v (g:=w) (fun j _=>hw j)
  rw [hSum] at h
  have h1:(∑j,v j)^2≤H*∑j,v j^2/w j:=(div_le_iff₀ hH).1 h |>.trans_eq (mul_comm _ _)
  simp_rw [finiteVariationSquared_eq _ hq0]
  refine (pow_le_pow_left' (finiteVariation_sum_le a hq) 2).trans ?_
  simp_rw [←hv,←ENNReal.ofReal_sum_of_nonneg (fun j _=>hv0 j),←ENNReal.ofReal_pow (Finset.sum_nonneg (fun j _=>hv0 j))]
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul hH.le,ENNReal.ofReal_sum_of_nonneg (fun j _=>div_nonneg (sq_nonneg _) (hw j).le)]
  apply mul_le_mul_right
  apply Finset.sum_le_sum
  intro j hj
  rw [div_eq_mul_inv,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_inv_of_pos (hw j),mul_comm,ENNReal.ofReal_pow (hv0 j)]

variable {X:Type*}[MeasurableSpace X]
theorem actual_finite_weighted_sum_variation_L2 (μ:Measure X)
    {ι:Type*}[Fintype ι](a:ι→X→Time N→E)(ha:∀j i,Measurable (fun x=>a j x i))
    (w:ι→ℝ)(hw:∀j,0<w j){H q:ℝ}(hq:1≤q)(hH:0<H)(hSum:∑j,w j=H)
    (hB:∀j,(∫⁻x,(finiteVariationPower (a j x) q)^(2/q) ∂μ)≤ENNReal.ofReal (w j)^2):
    (∫⁻x,(finiteVariationPower (fun i=>∑j,a j x i) q)^(2/q) ∂μ)≤ENNReal.ofReal H^2:=by
  have hM:∀j,Measurable (fun x=>(finiteVariationPower (a j x) q)^(2/q)):=fun j=>(finiteVariationPower_measurable _ (ha j) _).pow_const _
  refine (lintegral_mono (fun x=>finiteVariationSquared_weighted_sum (fun j=>a j x) w hw hq hH hSum)).trans ?_
  have hMS : Measurable (fun x : X => ∑ j, (ENNReal.ofReal (w j))⁻¹ * finiteVariationPower (a j x) q ^ (2/q)) :=
    Finset.measurable_fun_sum _ fun j _=>measurable_const.fun_mul (hM j)
  rw [lintegral_const_mul _ hMS,lintegral_finsetSum _ (fun j _=>measurable_const.fun_mul (hM j))]
  simp_rw [lintegral_const_mul _ (hM _)]
  have hh:∑j, (ENNReal.ofReal (w j))⁻¹*(∫⁻x,(finiteVariationPower (a j x) q)^(2/q) ∂μ)≤∑j,ENNReal.ofReal (w j):=by
    apply Finset.sum_le_sum
    intro j _
    refine (mul_le_mul_right (hB j) _).trans_eq ?_
    rw [pow_two,←mul_assoc,ENNReal.inv_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr (hw j))) ENNReal.ofReal_ne_top,one_mul]
  refine (mul_le_mul_right hh _).trans_eq ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun j _=>(hw j).le),hSum,pow_two]

theorem actual_finite_variation_L2_ae_limit (μ:Measure X)(a:ℕ→X→Time N→E)(b:X→Time N→E)
    (ha:∀n i,Measurable (fun x=>a n x i)){q:ℝ}(hq:0<q)
    (h:∀ᵐx ∂μ,∀i,Tendsto (fun n=>a n x i) atTop (𝓝 (b x i)))
    (B:ℝ≥0∞)(hB:∀n,(∫⁻x,(finiteVariationPower (a n x) q)^(2/q) ∂μ)≤B):
    (∫⁻x,(finiteVariationPower (b x) q)^(2/q) ∂μ)≤B:=by
  have hPoint:∀ᵐx ∂μ,(finiteVariationPower (b x) q)^(2/q)≤liminf (fun n=>(finiteVariationPower (a n x) q)^(2/q)) atTop:=by
    filter_upwards [h] with x hx
    unfold finiteVariationPower
    have hn:((allFamilies N).filter DisjointFamily).Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨mem_allFamilies _,disjointFamily_empty N⟩⟩
    obtain ⟨S,hS,he⟩:=Finset.exists_mem_eq_sup' hn (fun S=>∑p∈S,ENNReal.ofReal (‖b x p.2-b x p.1‖^q))
    conv_lhs=>rw [←Finset.sup'_eq_sup hn,he]
    have hT:Tendsto (fun n=>(∑p∈S,ENNReal.ofReal (‖a n x p.2-a n x p.1‖^q))^(2/q)) atTop
        (𝓝 ((∑p∈S,ENNReal.ofReal (‖b x p.2-b x p.1‖^q))^(2/q))):=by
      apply ENNReal.continuous_rpow_const.continuousAt.tendsto.comp
      exact tendsto_finsetSum _ (fun p hp=>ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuous_rpow_const hq.le).continuousAt.tendsto.comp ((hx p.2).sub (hx p.1)).norm))
    rw [←hT.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun n=>ENNReal.rpow_le_rpow (finiteVariationPower_ge (a:=a n x) (r:=q) (Finset.mem_filter.mp hS).2) (by positivity))
  exact (lintegral_mono_ae hPoint).trans ((lintegral_liminf_le (fun n=>(finiteVariationPower_measurable _ (ha n) _).pow_const _)).trans
    ((liminf_le_liminf (Eventually.of_forall hB)).trans_eq (liminf_const _)))
end
end R324

end

/-! ## R324.ActualVariationTransfer -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {n N:ℕ}

/-- Literal actual planar finite-annulus variation estimate. Analytic
premise only; not an assumed proof of the paper. -/
def PlanarFiniteVariationAt (p q C:ℝ):Prop:=
  ∀(N:ℕ)(ε:Time N→ℝ)(R:ℝ),Monotone ε→(∀i,0<ε i∧ε i<R)→
  ∀(K:Circle→ℂ)(g:Vec 2→ℂ),Measurable K→Measurable g→(∫z,K z ∂circleProb)=0→
  (∃M:ℝ,∀x,‖g x‖≤M)→∀A:ℝ,0<A → orliczModular circleProb K A≤1→
    (∫⁻x,(finiteVariationPower (fun i=>planeAnnulus K g (ε i) R x) q)^(p/q) ∂volume)≤
      ENNReal.ofReal ((C*A)^p)*(∫⁻x,ENNReal.ofReal (‖g x‖^p) ∂volume)

lemma finiteVariationPower_smul {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (a:Time N→E){c q:ℝ}(hc:0≤c)(hq:0≤q):
    finiteVariationPower (fun i=>c•a i) q=ENNReal.ofReal (c^q)*finiteVariationPower a q:=by
  unfold finiteVariationPower
  simp_rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc,Real.mul_rpow hc (norm_nonneg _),
    ENNReal.ofReal_mul (Real.rpow_nonneg hc _),←Finset.mul_sum]
  let F:Finset (Interval N)→ℝ≥0∞:=fun S=>∑p∈S,ENNReal.ofReal (‖a p.2-a p.1‖^q)
  let C:=ENNReal.ofReal (c^q)
  have h:∀T:Finset (Finset (Interval N)),T.sup (fun S=>C*F S)=C*T.sup F:=by
    intro T
    induction T using Finset.induction_on with
    | empty=>simp
    | @insert S T hS ih=>
      rw [Finset.sup_insert,Finset.sup_insert,ih]
      rcases le_total (F S) (T.sup F) with h|h
      · rw [max_eq_right h,max_eq_right (mul_le_mul_right h _)]
      · rw [max_eq_left h,max_eq_left (mul_le_mul_right h _)]
  exact h _

/-- Actual probability tilt with a varying positive variation budget,
the direct Minkowski/Hölder analogue of the jump tilt. -/
theorem actual_weighted_finite_variation_average {X Y E:Type*}[MeasurableSpace X][MeasurableSpace Y]
    [NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E][MeasurableSpace E][BorelSpace E]
    [SecondCountableTopology E][MeasurableSub₂ E]
    (μ:Measure X)(ν:Measure Y)[SigmaFinite μ][SigmaFinite ν]
    (a:Y×X→Time N→E)(ha:∀i,Measurable (fun z=>a z i))
    (hi:∀x i,Integrable (fun y=>a (y,x) i) ν)
    (w:Y→ℝ)(hw:Measurable w)(hwpos:∀y,0<w y)(H:ℝ)(hH:0<H)
    (hInt:∫⁻y,ENNReal.ofReal (w y) ∂ν=ENNReal.ofReal H)
    {r s:ℝ}(hr:1≤r)(hs:0<s)(hrs:1≤r*s)
    (hBound:∀ᵐy ∂ν,∫⁻x,(finiteVariationPower (a (y,x)) r)^s ∂μ≤ENNReal.ofReal ((w y)^(r*s))):
    (∫⁻x,(finiteVariationPower (fun i=>∫y,a (y,x) i ∂ν) r)^s ∂μ)≤ENNReal.ofReal (H^(r*s)):=by
  let f:Y→ℝ≥0∞:=fun y=>ENNReal.ofReal (w y/H)
  have hf:Measurable f:=(hw.div_const H).ennreal_ofReal
  let ν':Measure Y:=ν.withDensity f
  have hFint:∫⁻y,f y ∂ν=1:=by
    unfold f
    simp_rw [div_eq_mul_inv,ENNReal.ofReal_mul (le_of_lt (hwpos _)),lintegral_mul_const'' _ hw.ennreal_ofReal.aemeasurable]
    rw [hInt,←ENNReal.ofReal_mul hH.le]
    simp [mul_inv_cancel₀ hH.ne']
  haveI:IsProbabilityMeasure ν':=⟨by change ν.withDensity f Set.univ=1;rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,hFint]⟩
  let b:Y×X→Time N→E:=fun z i=>(H/w z.1)•a z i
  have hb:∀i,Measurable (fun z=>b z i):=fun i=>(measurable_const.div (hw.comp measurable_fst)).smul (ha i)
  have hscale:∀y x i,(f y).toReal•b (y,x) i=a (y,x) i:=by
    intro y x i
    change (ENNReal.ofReal (w y/H)).toReal•((H/w y)•a (y,x) i)=_
    rw [ENNReal.toReal_ofReal (div_nonneg (hwpos y).le hH.le),smul_smul]
    have he:w y/H*(H/w y)=1:=by field_simp [(hwpos y).ne',hH.ne']
    rw [he,one_smul]
  have hbi:∀x i,Integrable (fun y=>b (y,x) i) ν':=by
    intro x i
    apply (integrable_withDensity_iff_integrable_smul' hf (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)).2
    simpa only [hscale] using hi x i
  have hbInt:∀x i,(∫y,b (y,x) i ∂ν')=(∫y,a (y,x) i ∂ν):=by
    intro x i
    rw [integral_withDensity_eq_integral_toReal_smul hf (Filter.Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
    simp_rw [hscale]
  have hbJ:∀ᵐy ∂ν',∫⁻x,(finiteVariationPower (b (y,x)) r)^s ∂μ≤ENNReal.ofReal (H^(r*s)):=by
    filter_upwards [(withDensity_absolutelyContinuous ν f).ae_le hBound] with y hj
    change (∫⁻x,(finiteVariationPower (fun i=>(H/w y)•a (y,x) i) r)^s ∂μ)≤_
    simp_rw [finiteVariationPower_smul _ (div_nonneg hH.le (hwpos y).le) (zero_le_one.trans hr),
      ENNReal.mul_rpow_of_nonneg _ _ hs.le]
    have hM:Measurable (fun x:X=>(finiteVariationPower (a (y,x)) r)^s):=
      (finiteVariationPower_measurable (fun x=>a (y,x)) (fun i=>(ha i).comp
        (measurable_const.prodMk measurable_id)) r).pow_const s
    rw [lintegral_const_mul _ hM]
    refine (mul_le_mul_right hj _).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (div_nonneg hH.le (hwpos y).le) _) hs.le,
      ←Real.rpow_mul (div_nonneg hH.le (hwpos y).le),←ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hH.le (hwpos y).le) _),
      ←Real.mul_rpow (div_nonneg hH.le (hwpos y).le) (hwpos y).le]
    have he:H/w y*w y=H:=div_mul_cancel₀ H (hwpos y).ne'
    rw [he]
  have h:=finiteVariation_average_moment μ ν' b hb hbi hr hs hrs _ hbJ
  simpa only [hbInt] using h
end
end R324

end

/-! ## R324.ActualHeatVariationL2 -/

@[expose] public section
namespace R324
open MeasureTheory ProbabilityTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {N:ℕ}

def heatVarC2 (q:ℝ):ℝ≥0∞:=adaptiveMomentC q*(4+adaptiveGeom q)
lemma heatVarC2_ne_top {q:ℝ}(hq:2<q):heatVarC2 q≠⊤:=
  ENNReal.mul_ne_top (adaptiveMomentC_ne_top hq) (ENNReal.add_ne_top.mpr ⟨by norm_num,adaptiveGeom_ne_top hq⟩)

theorem actual_heatPath_variation_L2 {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s){f:Plane→ℝ}
    (hmf:Measurable f)(hf:Integrable f){M q:ℝ}(hM:∀x,|f x|≤M)(hq:2<q):
    (∫⁻p,(finiteVariationPower (fun i:Time (n+1)=>heatPath s f i.val p) q)^(2/q) ∂gaussianPathMeasure n s)≤
      heatVarC2 q*(∫⁻p,ENNReal.ofReal ((heatPath s f (n+1) p)^2) ∂gaussianPathMeasure n s):=by
  apply actual_adaptive_variation_L2 (fun i=>heatPath_measurable s hmf i) hq (n+1)
      _ (actual_heatPath_max_L2 s hs hmf hf hM)
  intro m
  apply actual_adaptive_completed_budget (fun k=>heatPath_measurable s hmf k)
    (fun k=>heatPath_integrable s hmf hf hM k) (heatPath_bound s hmf hM)
    (adaptiveLevel_pos m).le (n+1)
  · intro k
    let B:=fun p:Plane×(Fin (n+1)→Plane)=>adaptivePending (fun j=>heatPath s f j p) (adaptiveLevel m) k
    apply actual_heatPath_cross_zero s hs hmf hf hM k B
      (adaptivePending_measurable (fun j=>heatPath_measurable s hmf j) _ k)
      (fun p=>(adaptivePending_bound _ (adaptiveLevel_pos m).le k).trans
        (mul_le_mul_of_nonneg_left (runningAbsMax_le _ (fun j=>heatPath_bound s hmf hM j p) _) (adaptiveLevel_pos m).le))
    intro i hi x z t
    apply adaptivePending_prefix_congr
    intro j hj
    exact heatPath_update_before s f x z i t (hj.trans_eq hi.symm)
  · intro k
    apply actual_heatPath_cross_zero s hs hmf hf hM k (heatPath s f k) (heatPath_measurable s hmf k) (heatPath_bound s hmf hM k)
    intro i hi x z t
    exact heatPath_update_before s f x z i t hi.symm.le

theorem actual_heatReal_long_variation_L2 {n:ℕ}(s:ℕ→ℝ≥0)(hs:Antitone s)(hEnd:s (n+1)=0)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M q:ℝ}(hM:∀x,|f x|≤M)(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) q)^(2/q))≤
      heatVarC2 q*(∫⁻x,ENNReal.ofReal ((f x)^2)):=by
  let ν:=gaussianNoise n s
  let a:(Fin (n+1)→Plane)×Plane→Time (n+1)→ℝ:=fun p k=>rootedHeatPath s f k.val p
  have ha:∀i:Time (n+1),Measurable (fun p=>a p i):=fun i=>rootedHeatPath_measurable s hmf i.val
  have hI:∀x i,Integrable (fun z=>a (z,x) i) ν:=fun x i=>(integrable_const M).mono'
    ((ha i).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    (Eventually.of_forall fun z=>by simpa only [a,rootedHeatPath,Real.norm_eq_abs] using heatPath_bound s hmf hM i.val (x+(∑j:Fin (n+1),z j),z))
  have hPt:∀x,(finiteVariationPower (fun i:Time (n+1)=>heatReal (s i.val+s i.val) f x) q)^(2/q)≤
      ∫⁻z,(finiteVariationPower (a (z,x)) q)^(2/q) ∂ν:=by
    intro x
    have he:∀i:Time (n+1),heatReal (s i.val+s i.val) f x=(∫z,a (z,x) i ∂ν):=fun i=>
      (actual_rootedHeatPath_average s hs hEnd hmf hM (Nat.le_of_lt_succ i.isLt) x).symm
    simp_rw [he]
    have h:=finiteVariation_average_le (μ:=ν) (fun z=>a (z,x))
      (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) (hI x) (show 1≤q by linarith)
    have hh:=ENNReal.rpow_le_rpow h (show 0≤(2:ℝ) by norm_num)
    unfold finiteVariation at hh
    rw [←ENNReal.rpow_mul,show 1/q*2=2/q by ring] at hh
    refine hh.trans ?_
    have hJ:=lintegral_prob_power_le ν (fun z=>finiteVariation (a (z,x)) q)
      (finiteVariation_measurable _ (fun i=>(ha i).comp (measurable_id.prodMk measurable_const)) _) (show 1≤(2:ℝ) by norm_num)
    unfold finiteVariation at hJ
    simp_rw [←ENNReal.rpow_mul,show 1/q*2=2/q by ring] at hJ
    exact hJ
  refine (lintegral_mono hPt).trans ?_
  have hMe:Measurable (fun p:(Fin (n+1)→Plane)×Plane=>(finiteVariationPower (a p) q)^(2/q)):=
    (finiteVariationPower_measurable _ ha _).pow_const _
  rw [←lintegral_prod_symm _ hMe.aemeasurable]
  let F:Plane×(Fin (n+1)→Plane)→ℝ≥0∞:=fun p=>(finiteVariationPower (fun i:Time (n+1)=>heatPath s f i.val p) q)^(2/q)
  have hF:Measurable F:=(finiteVariationPower_measurable _ (fun i=>heatPath_measurable s hmf i.val) _).pow_const _
  change (∫⁻p,F (p.2+(∑i:Fin (n+1),p.1 i),p.1) ∂ν.prod volume)≤_
  rw [actual_shifted_path_lintegral s F hF,←actual_terminal_path_energy s hEnd f hmf]
  exact actual_heatPath_variation_L2 s hs hmf hf hM hq

set_option maxHeartbeats 9000000 in
theorem actual_heatReal_monotone_variation_L2 (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℝ}(hmf:Measurable f)(hf:Integrable f){M q:ℝ}(hM:∀x,|f x|≤M)(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>heatReal (t i) f x) q)^(2/q))≤
      heatVarC2 q*(∫⁻x,ENNReal.ofReal ((f x)^2)):=by
  let u:Time N→ℝ≥0:=fun i=>t i.rev
  have hu:Antitone u:=fun i j hij=>ht (Fin.rev_le_rev.mpr hij)
  let s:=reversedHalfTimes u
  have h:=actual_heatReal_long_variation_L2 s (reversedHalfTimes_antitone hu) (reversedHalfTimes_end u) hmf hf hM hq
  have hPt:∀x:Plane,finiteVariationPower (fun i:Time N=>heatReal (t i) f x) q≤finiteVariationPower (fun i:Time (N+1)=>heatReal (s i.val+s i.val) f x) q:=by
    intro x
    have he:∀i:Time N,heatReal (s (Fin.castSucc i.rev).val+s (Fin.castSucc i.rev).val) f x=heatReal (t i) f x:=by
      intro i
      change heatReal (reversedHalfTimes u i.rev.val+reversedHalfTimes u i.rev.val) f x=_
      rw [reversedHalfTimes_twice]
      simp [u]
    let g:Time (N+1)→ℝ:=fun i=>heatReal (s i.val+s i.val) f x
    let e:Time N→Time (N+1):=fun i=>Fin.castSucc i.rev
    have he':(fun i:Time N=>heatReal (t i) f x)=(fun i=>g (e i)):=funext fun i=>(he i).symm
    rw [he']
    exact finiteVariationPower_reverse_subsequence g e (fun i j hij=>show j.rev.val < i.rev.val from Fin.rev_lt_rev.mpr hij) q
  exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPt x) (show 0≤2/q by positivity))).trans h

theorem actual_complex_heat_monotone_variation_L2 (t:Time N→ℝ≥0)(ht:Monotone t)
    {f:Plane→ℂ}(hmf:Measurable f)(hf:Integrable f){M q:ℝ}(hM:∀x,‖f x‖≤M)(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>heatConvolution (t i) f x) q)^(2/q))≤
      8*heatVarC2 q*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let fr:Plane→ℝ:=fun x=>(f x).re
  let fi:Plane→ℝ:=fun x=>(f x).im
  let R:Plane→ℝ≥0∞:=fun x=>(finiteVariationPower (fun i=>heatReal (t i) fr x) q)^(2/q)
  let I:Plane→ℝ≥0∞:=fun x=>(finiteVariationPower (fun i=>heatReal (t i) fi x) q)^(2/q)
  have hmr:Measurable fr:=Complex.continuous_re.measurable.comp hmf
  have hmi:Measurable fi:=Complex.continuous_im.measurable.comp hmf
  have hr:Integrable fr:=Complex.reCLM.integrable_comp hf
  have hi:Integrable fi:=Complex.imCLM.integrable_comp hf
  have hMr:∀x,|fr x|≤M:=fun x=>(Complex.abs_re_le_norm _).trans (hM _)
  have hMi:∀x,|fi x|≤M:=fun x=>(Complex.abs_im_le_norm _).trans (hM _)
  have hR:=actual_heatReal_monotone_variation_L2 t ht hmr hr hMr hq
  have hI:=actual_heatReal_monotone_variation_L2 t ht hmi hi hMi hq
  have hmR:Measurable R:=(finiteVariationPower_measurable _ (fun i=>heatReal_measurable (t i) hmr) _).pow_const _
  have hmI:Measurable I:=(finiteVariationPower_measurable _ (fun i=>heatReal_measurable (t i) hmi) _).pow_const _
  have hPt:∀x:Plane,(finiteVariationPower (fun i=>heatConvolution (t i) f x) q)^(2/q)≤4*(R x+I x):=by
    intro x
    apply finiteVariationSquared_triangle_gate _ (fun i=>heatReal (t i) fr x) (fun i=>heatReal (t i) fi x) hq.le
    intro i j
    let z:=heatConvolution (t j) f x-heatConvolution (t i) f x
    have he:z=(z.re:ℂ)+(z.im:ℂ)*Complex.I:=(Complex.re_add_im _).symm
    have h:=norm_add_le ((z.re:ℂ)) ((z.im:ℂ)*Complex.I)
    rw [←he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real] at h
    unfold z at h
    simp_rw [Complex.sub_re,Complex.sub_im,heatConvolution_re _ hmf hM,heatConvolution_im _ hmf hM] at h
    exact h
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (hmR.fun_add hmI),lintegral_add_left hmR]
  have hBr:(∫⁻x,ENNReal.ofReal ((fr x)^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_re_le_norm (f x)))
  have hBi:(∫⁻x,ENNReal.ofReal ((fi x)^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=
    lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (sq_le_sq.mpr (by simpa only [abs_of_nonneg (norm_nonneg _)] using Complex.abs_im_le_norm (f x)))
  exact (mul_le_mul_right (add_le_add (hR.trans (mul_le_mul_right hBr _)) (hI.trans (mul_le_mul_right hBi _))) _).trans_eq (by ring)
end
end R324

end

/-! ## R324.ActualLocalizedTailVariationL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

def variationScale (q:ℝ):ℝ:=1+(heatVarC2 q).toReal
lemma variationScale_pos (q:ℝ):0<variationScale q:=by unfold variationScale;positivity

theorem actual_localized_tail_variation_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S:Finset ℤ)(h:ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q:ℝ}(hq:2<q)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>localizedTailOperator K S h (l i) f x) q)^(2/q))≤
      ENNReal.ofReal ((variationScale q*6000*offsetCost m A h*J)^2):=by
  let C:=offsetCost m A h
  have hC:0<C:=offsetCost_pos m hA h
  let g:=localizedTotalOperator K S h f
  have hg:FourierFunctionClass g:=hf.localizedTotal hmK hK S h
  let t:Time N→ℝ≥0:=fun i=>heatScale (l i-h)
  have ht:Monotone t:=fun i j hij=>heatScale_mono (sub_le_sub_right (hl.monotone hij) h)
  let a:Plane→Time N→ℂ:=fun x i=>heatConvolution (t i) g x
  let b:Plane→Time N→ℂ:=fun x i=>localizedBoundaryOperator K S h (l i) f x
  obtain ⟨M,hM⟩:=hg.bounded
  have hG:∫⁻x,ENNReal.ofReal (‖g x‖^2)≤ENNReal.ofReal ((64*C*J)^2):=by
    refine (actual_localized_total_L2 hmK hK hZero m (ENNReal.ofReal A) hLA hAtom S h hf).trans ?_
    refine (mul_le_mul_right hBudget _).trans_eq ?_
    rw [mul_assoc,←offsetCost_ofReal m hA.le h,←ENNReal.ofReal_ofNat (n:=64),←ENNReal.ofReal_mul (by norm_num:0≤(64:ℝ)),
      ←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hAJ:(∫⁻x,(finiteVariationPower (a x) q)^(2/q))≤8*heatVarC2 q*ENNReal.ofReal ((64*C*J)^2):=
    (actual_complex_heat_monotone_variation_L2 t ht hg.continuous.measurable hg.integrable hM hq).trans (mul_le_mul_right hG _)
  have hE:∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2)≤ENNReal.ofReal ((320*C*J)^2):=by
    let L:=Finset.univ.image l
    have he:∑i:Time N,∫⁻x,ENNReal.ofReal (‖b x i‖^2)=
        ∑j∈L,∫⁻x,ENNReal.ofReal (‖localizedBoundaryOperator K S h j f x‖^2):=by
      unfold L
      rw [Finset.sum_image (fun _ _ _ _ he=>hl.injective he)]
    rw [he]
    refine (actual_localized_boundary_L2 hmK hK hZero m (ENNReal.ofReal A) hLA hAtom S L h hf).trans ?_
    refine (mul_le_mul_right hBudget _).trans_eq ?_
    rw [mul_assoc,←offsetCost_ofReal m hA.le h,←ENNReal.ofReal_ofNat (n:=320),←ENNReal.ofReal_mul (by norm_num:0≤(320:ℝ)),
      ←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have ha:∀i,Measurable (fun x=>a x i):=fun i=>(hg.heat (t i)).continuous.measurable
  have hb:∀i,Measurable (fun x=>ENNReal.ofReal (‖b x i‖^2)):=fun i=>((hf.localizedBoundary hmK hK S h (l i)).continuous.measurable.norm.pow_const 2).ennreal_ofReal
  have he:∀x i,a x i+b x i=localizedTailOperator K S h (l i) f x:=by intro x i;unfold a b localizedBoundaryOperator t g;ring
  have hPt:∀x,(finiteVariationPower (fun i:Time N=>localizedTailOperator K S h (l i) f x) q)^(2/q)≤
      4*((finiteVariationPower (a x) q)^(2/q)+4*∑i,ENNReal.ofReal (‖b x i‖^2)):=by
    intro x
    have h:=finiteVariationSquared_triangle_gate (fun i=>localizedTailOperator K S h (l i) f x) (a x) (b x) hq.le
      (fun i j=>by change ‖localizedTailOperator K S h (l j) f x-localizedTailOperator K S h (l i) f x‖≤_;rw [←he x i,←he x j,show a x j+b x j-(a x i+b x i)=(a x j-a x i)+(b x j-b x i) by ring];exact norm_add_le _ _)
    exact h.trans (mul_le_mul_right (add_le_add_right (finiteVariationSquared_le_square_sum (b x) hq.le) _) _)
  have hV:Measurable (fun x=>(finiteVariationPower (a x) q)^(2/q)):=(finiteVariationPower_measurable _ ha _).pow_const _
  have hB:Measurable (fun x=>∑i,ENNReal.ofReal (‖b x i‖^2)):=Finset.univ.measurable_sum (fun i _=>hb i)
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (hV.fun_add (measurable_const.fun_mul hB)),lintegral_add_left hV,
    lintegral_const_mul _ hB,lintegral_finsetSum _ (fun i _=>hb i)]
  refine (mul_le_mul_right (add_le_add hAJ (mul_le_mul_right hE 4)) 4).trans ?_
  rw [←ENNReal.ofReal_toReal (heatVarC2_ne_top hq),←ENNReal.ofReal_ofNat (n:=8),←ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ)),
    ←ENNReal.ofReal_mul (mul_nonneg (by norm_num) ENNReal.toReal_nonneg),←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),
    ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ))]
  apply ENNReal.ofReal_le_ofReal
  unfold variationScale
  have hX:0≤(heatVarC2 q).toReal:=ENNReal.toReal_nonneg
  have hC2:0≤(C*J)^2:=sq_nonneg _
  convert mul_le_mul_of_nonneg_right (show 4*(8*(heatVarC2 q).toReal*64^2+4*320^2)≤((1+(heatVarC2 q).toReal)*6000)^2 by
    nlinarith [sq_nonneg (heatVarC2 q).toReal]) hC2 using 1 <;> ring
end
end R324

end

/-! ## R324.ActualAnnularTailVariationAtom -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem actual_summed_offset_tail_variation_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S H:Finset ℤ)(hH:H.Nonempty)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q:ℝ}(hq:2<q)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>∑h∈H,localizedTailOperator K S h (l i) f x) q)^(2/q))≤
      ENNReal.ofReal ((variationScale q*offsetSumBudget m A J)^2):=by
  let w:H→ℝ:=fun h=>variationScale q*6000*offsetCost m A h*J
  have hw:∀h:H,0<w h:=fun h=>mul_pos (mul_pos (mul_pos (variationScale_pos q) (by norm_num)) (offsetCost_pos m hA _)) hJ
  have hW:0<∑h:H,w h:=Finset.sum_pos (fun h _=>hw h) (by simpa using hH)
  have h:=actual_finite_weighted_sum_variation_L2 volume
    (fun (h:H) x i=>localizedTailOperator K S h.1 (l i) f x)
    (fun h i=>(hf.localizedTail hmK hK S h.1 (l i)).continuous.measurable)
    w hw (show 1≤q by linarith) hW rfl
    (fun h=>by rw [←ENNReal.ofReal_pow (hw h).le];exact actual_localized_tail_variation_L2 hmK hK hZero m hA hLA hAtom S h.1 l hl hq hf hJ hBudget)
  have he:∀x i,(∑h:H,localizedTailOperator K S h.1 (l i) f x)=∑h∈H,localizedTailOperator K S h (l i) f x:=by
    intro x i
    exact Finset.sum_attach H (fun h:ℤ=>localizedTailOperator K S h (l i) f x)
  simp_rw [he] at h
  rw [←ENNReal.ofReal_pow hW.le] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hW.le ?_ 2))
  unfold w offsetSumBudget offsetCost
  calc
    _=variationScale q*6000*A*J*∑h∈H,(offsetFactor m h).toReal:=by
      rw [Finset.mul_sum,←(Finset.sum_attach H (fun h:ℤ=>variationScale q*6000*A*J*(offsetFactor m h).toReal))]
      apply Finset.sum_congr rfl
      intro h _
      ring
    _≤_:= (mul_le_mul_of_nonneg_left (offsetFactor_real_sum m H) (by have h:=variationScale_pos q;positivity)).trans_eq (by ring)

theorem actual_annular_tail_variation_atom_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(m:ℕ){A:ℝ}(hA:0<A)(hLA:annularL1 K≤ENNReal.ofReal A)
    (hAtom:annularL2 K≤(2:ℝ≥0∞)^m*ENNReal.ofReal A)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q:ℝ}(hq:2<q)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>annularTail K S (l i) f x) q)^(2/q))≤
      ENNReal.ofReal ((variationScale q*offsetSumBudget m A J)^2):=by
  exact actual_finite_variation_L2_ae_limit volume
    (fun n x i=>summedOffsetTail K S (l i) n f x)
    (fun x i=>annularTail K S (l i) f x)
    (fun n i=>(hf.summedOffsetTail hmK hK S (l i) n).continuous.measurable)
    (by linarith:0<q)
    (Eventually.of_forall fun x i=>actual_summedOffset_tendsto hmK hK hZero S (l i) hf x) _
    (fun n=>actual_summed_offset_tail_variation_L2 hmK hK hZero m hA hLA hAtom S
      (centeredOffsets n) (centeredOffsets_nonempty n) l hl hq hf hJ hBudget)
end
end R324

end

/-! ## R324.ActualVariationMonotone -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {N M:ℕ}{E:Type*}[NormedAddCommGroup E]
lemma finiteVariationPower_monotone_reindex (a:Time N→E)(e:Time M→Time N)(he:Monotone e){q:ℝ}(hq:0<q):
    finiteVariationPower (fun i=>a (e i)) q≤finiteVariationPower a q:=by
  unfold finiteVariationPower
  apply Finset.sup_le
  intro S hS
  have hD:DisjointFamily S:=(Finset.mem_filter.mp hS).2
  let T:=S.filter (fun p=>e p.1 < e p.2)
  have hSub:T⊆S:=Finset.filter_subset _ _
  have hT:DisjointFamily T:=disjointFamily_subset hD hSub
  let F:Interval M→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖a (e p.2)-a (e p.1)‖^q)
  change (∑p∈S,F p)≤finiteVariationPower a q
  have hEq:(∑p∈S,F p)=(∑p∈T,F p):=by
    symm
    apply Finset.sum_subset hSub
    intro p hp hn
    have h:e p.1=e p.2:=le_antisymm (he (hD.1 p hp).le) (le_of_not_gt (fun h=>hn (Finset.mem_filter.mpr ⟨hp,h⟩)))
    simp [F,h,Real.zero_rpow hq.ne']
  rw [hEq]
  let g:Interval M→Interval N:=fun p=>(e p.1,e p.2)
  have hg:Set.InjOn g (↑T:Set (Interval M)):=by
    intro p hp u hu eq
    by_cases h:p=u
    · exact h
    exfalso
    rcases hT.2 p hp u hu h with h1|h1
    · have hh:=he h1
      have heq:e p.1=e u.1:=congrArg Prod.fst eq
      rw [←heq] at hh
      exact (not_le_of_gt (Finset.mem_filter.mp hp).2) hh
    · have hh:=he h1
      have heq:e p.1=e u.1:=congrArg Prod.fst eq
      rw [heq] at hh
      exact (not_le_of_gt (Finset.mem_filter.mp hu).2) hh
  have hU:DisjointFamily (T.image g):=by
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hu).2
    · intro p hp u hu h
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨u',hu',rfl⟩:=Finset.mem_image.mp hu
      rcases hT.2 p' hp' u' hu' (fun h'=>h (congrArg g h')) with h1|h1
      · exact Or.inl (he h1)
      · exact Or.inr (he h1)
  have hb:=finiteVariationPower_ge (a:=a) (r:=q) hU
  rw [Finset.sum_image hg] at hb
  exact hb

lemma finiteVariationPower_congr_differences (a b:Time N→E)(q:ℝ)
    (h:∀i j,i<j→‖a j-a i‖=‖b j-b i‖):
    finiteVariationPower a q=finiteVariationPower b q:=by
  unfold finiteVariationPower
  apply Finset.sup_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro p hp
  rw [h p.1 p.2 ((Finset.mem_filter.mp hS).2.1 p hp)]
end
end R324

end

/-! ## R324.ActualLlogLAnnularTailVariation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000

theorem actual_angular_cutoff_annularTail_variation_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)(n:ℕ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q:ℝ}(hq:2<q)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>annularTail (angularAtom K (angularCutoff K n)) S (l i) f x) q)^(2/q))≤
      ENNReal.ofReal ((variationScale q*angularTotalJumpBudget K J)^2):=by
  let w:Option (Fin n)→ℝ:=fun i=>variationScale q*angularPieceJumpBudget K J i
  have hw:∀i,0<w i:=fun i=>mul_pos (variationScale_pos q) (angularPieceJumpBudget_pos K hJ i)
  have hW:0<∑i,w i:=Finset.sum_pos (fun i _=>hw i) ⟨none,Finset.mem_univ _⟩
  have hM:∀i:Option (Fin n),(∫⁻x,(finiteVariationPower (fun k:Time N=>annularTail (angularPiece K i) S (l k) f x) q)^(2/q))≤
      ENNReal.ofReal (w i)^2:=by
    intro i
    rw [←ENNReal.ofReal_pow (hw i).le]
    cases i with
    | none=>
      have hmE:=angularLowBand_measurable hmK
      have h:=actual_annular_tail_variation_atom_L2 (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
        (angularAtom_zero hK hmE) 0 (show 0<(8:ℝ) by norm_num)
        (angularJumpLow_cost_bounds hmK hK).1 (angularJumpLow_cost_bounds hmK hK).2 S l hl hq hf hJ hBudget
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      change (variationScale q*offsetSumBudget 0 8 J)^2≤(variationScale q*(7*offsetSumBudget 0 8 J))^2
      nlinarith only [sq_nonneg (variationScale q*offsetSumBudget 0 8 J)]
    | some m=>
      have hmE:=angularDyadicBand_measurable hmK m.1
      have h:=actual_annular_tail_variation_atom_L2 (angularAtom_measurable hmK hmE) (angularAtom_integrable hK hmE)
        (angularAtom_zero hK hmE) (4*m.1+4) (angularJumpAtomA_pos K m.1)
        (angularJumpAtom_cost_bounds hmK hK m.1).1 (angularJumpAtom_cost_bounds hmK hK m.1).2 S l hl hq hf hJ hBudget
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      change (variationScale q*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)^2≤
        (variationScale q*(7*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J))^2
      nlinarith only [sq_nonneg (variationScale q*offsetSumBudget (4*m.1+4) (angularJumpAtomA K m.1) J)]
  have h:=actual_finite_weighted_sum_variation_L2 volume
    (fun (i:Option (Fin n)) x k=>annularTail (angularPiece K i) S (l k) f x)
    (fun i k=>(hf.annularTail (angularPiece_measurable hmK i) (angularPiece_integrable hmK hK i) S (l k)).continuous.measurable)
    w hw (show 1≤q by linarith) hW rfl hM
  simp_rw [←actual_annularTail_cutoff_eq hmK hK S _ n hf] at h
  rw [←ENNReal.ofReal_pow hW.le] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hW.le ?_ 2))
  unfold w
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (angularPieceJumpBudget_sum hmK hK hFin hJ n) (variationScale_pos q).le

theorem actual_LlogL_annularTail_variation_L2 {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:StrictMono l){q:ℝ}(hq:2<q)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>annularTail K S (l i) f x) q)^(2/q))≤
      ENNReal.ofReal ((variationScale q*angularTotalJumpBudget K J)^2):=by
  exact actual_finite_variation_L2_ae_limit volume
    (fun n x i=>annularTail (angularAtom K (angularCutoff K n)) S (l i) f x)
    (fun x i=>annularTail K S (l i) f x)
    (fun n i=>(hf.annularTail (angularAtom_measurable hmK (angularCutoff_measurable hmK n))
      (angularAtom_integrable hK (angularCutoff_measurable hmK n)) S (l i)).continuous.measurable)
    (by linarith:0<q)
    (Eventually.of_forall fun x i=>actual_annularTail_cutoff_tendsto hmK hK hZero S (l i) hf x) _
    (fun n=>actual_angular_cutoff_annularTail_variation_L2 hmK hK hFin S n l hl hq hf hJ hBudget)

set_option maxHeartbeats 12000000 in
theorem actual_LlogL_annularTail_variation_L2_monotone {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(hFin:orliczModular circleProb K 1<⊤)(S:Finset ℤ)
    {N:ℕ}(l:Time N→ℤ)(hl:Monotone l){q:ℝ}(hq:2<q)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J:ℝ}(hJ:0<J)
    (hBudget:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>annularTail K S (l i) f x) q)^(2/q))≤
      ENNReal.ofReal ((variationScale q*angularTotalJumpBudget K J)^2):=by
  let M:ℕ:=(l (Fin.last N)-l 0).toNat
  have hM:(M:ℤ)=l (Fin.last N)-l 0:=Int.toNat_of_nonneg (sub_nonneg.mpr (hl (Fin.zero_le _)))
  let L:Time M→ℤ:=fun i=>l 0+(i.1:ℤ)
  have hL:StrictMono L:=by intro i j hij;change l 0+(i.1:ℤ)<l 0+(j.1:ℤ);exact add_lt_add_right (by exact_mod_cast hij) _
  have h1:∀i:Time N,0≤l i-l 0:=fun i=>sub_nonneg.mpr (hl (Fin.zero_le _))
  have h2:∀i:Time N,l i-l 0≤M:=fun i=>by rw [hM];exact sub_le_sub_right (hl (Fin.le_last _)) _
  let e:Time N→Time M:=fun i=>⟨(l i-l 0).toNat,by have h:=h2 i;omega⟩
  have hEq:∀i,L (e i)=l i:=by
    intro i
    change l 0+((l i-l 0).toNat:ℤ)=l i
    rw [Int.toNat_of_nonneg (h1 i)]
    ring
  have h:=actual_LlogL_annularTail_variation_L2 hmK hK hZero hFin S L hL hq hf hJ hBudget
  have he:Monotone e:=fun i j hij=>show (l i-l 0).toNat≤(l j-l 0).toNat from Int.toNat_le_toNat (sub_le_sub_right (hl hij) _)
  have hPt:∀x:Plane,finiteVariationPower (fun i:Time N=>annularTail K S (l i) f x) q≤finiteVariationPower (fun i:Time M=>annularTail K S (L i) f x) q:=by
    intro x
    have hE:(fun i:Time N=>annularTail K S (l i) f x)=(fun i:Time N=>annularTail K S (L (e i)) f x):=funext (fun i=>by rw [hEq i])
    rw [hE]
    let b:Time M→ℂ:=fun i=>annularTail K S (L i) f x
    change finiteVariationPower (fun i=>b (e i)) q≤finiteVariationPower b q
    exact finiteVariationPower_monotone_reindex b e he (by linarith:0<q)
  exact (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPt x) (show 0≤2/q by positivity))).trans h
end
end R324

end

/-! ## R324.ActualShortErrorVariation -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem actual_shortError_variation_pointwise {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M){N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    (S:Finset ℤ)(hS:∀i,dyadicFloor (r i)∈S)(x:Plane){q:ℝ}(hq:2≤q):
    (finiteVariationPower (fun i=>radialShortError K f (r i) x) q)^(2/q)≤
      5*∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x:=by
  let k:=fun i=>dyadicFloor (r i)
  let a:=fun i=>radialShortError K f (r i) x
  have hk:Monotone k:=fun i q h=>dyadicFloor_mono (hr0 i) (hr h)
  apply finiteVariationSquared_family_bound a hq
  intro W hW
  apply finiteBlock_path_square_budget a k hk S hS (fun j=>spatialCircularEnergy K ((2:ℝ)^j) f x)
    (fun i=>radialShortError_one hmK hmf (hr0 i) x) _ W hW
  intro j hj T hT hSame
  have hU:∀p∈T,(2:ℝ)^j≤r p.1:=by
    intro p hp
    rw [←(hSame p hp).1]
    exact (dyadicFloor_bounds (hr0 p.1)).1
  have hV:∀p∈T,r p.2≤(2:ℝ)^(j+1):=by
    intro p hp
    rw [←(hSame p hp).2]
    exact (dyadicFloor_bounds (hr0 p.2)).2.le
  have hUV:∀p∈T,r p.1≤r p.2:=fun p hp=>hr (hT.1 p hp).le
  have hD:Set.PairwiseDisjoint (↑T:Set (Interval N)) (fun p=>Set.Ioc (r p.1) (r p.2)):=by
    intro p hp q hq hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    rcases hT.2 p hp q hq hne with h|h
    · exact (not_lt_of_ge (hz.2.trans (hr h))) hz'.1
    · exact (not_lt_of_ge (hz'.2.trans (hr h))) hz.1
  have he:∀p∈T,a p.2-a p.1=euclideanPlaneAnnulus K f (r p.1) (r p.2) x:=by
    intro p hp
    unfold a radialShortError
    change euclideanPlaneAnnulus K f ((2:ℝ)^(k p.2)) (r p.2) x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k p.1)) (r p.1) x=_
    rw [(hSame p hp).1,(hSame p hp).2]
    rw [←actual_radial_annulus_add hmK hK hmf hM x (show 0<(2:ℝ)^j by positivity) (hU p hp) (hUV p hp)]
    ring
  rw [Finset.sum_congr rfl (fun p hp=>by rw [he p hp])]
  exact actual_physical_short_shell_bound hmK hmf j x T (fun p=>r p.1) (fun p=>r p.2) hU hV hUV hD
end
end R324

end

/-! ## R324.ActualPlanarAllRadiiVariationL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2300000
def planarUnitVariationBudget (q:ℝ):ℝ≥0∞:=4*(ENNReal.ofReal ((variationScale q*longUnitJumpBudget)^2)+5*shortUnitBudget^2)
lemma planarUnitVariationBudget_ne_top (q:ℝ):planarUnitVariationBudget q≠⊤:=by
  unfold planarUnitVariationBudget
  apply ENNReal.mul_ne_top (by norm_num)
  apply ENNReal.add_ne_top.mpr
  exact ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_ne_top (by
    unfold shortUnitBudget
    exact ENNReal.mul_ne_top shortAtomConstant_ne_top (ENNReal.add_ne_top.mpr ⟨by norm_num,ENNReal.ofReal_ne_top⟩)))⟩
lemma planarUnitVariationBudget_pos (q:ℝ):0<planarUnitVariationBudget q:=by
  unfold planarUnitVariationBudget
  have h:=longUnitJumpBudget_pos
  have hv:=variationScale_pos q
  exact pos_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (ne_of_gt ((ENNReal.ofReal_pos.mpr (show 0<(variationScale q*longUnitJumpBudget)^2 by positivity)).trans_le le_self_add)))

theorem actual_planar_unit_variation_all_radii_class_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {f:Plane→ℂ}(hf:FourierFunctionClass f){J q:ℝ}(hJ:0<J)(hq:2<q)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) q)^(2/q))≤
      planarUnitVariationBudget q*ENNReal.ofReal (J^2):=by
  have hFin:=hMod.trans_lt ENNReal.one_lt_top
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) hFin
  obtain ⟨M,hM⟩:=hf.bounded
  let k:=fun i=>dyadicFloor (r i)
  have hk:Monotone k:=fun i j hij=>dyadicFloor_mono (hr0 i) (hr hij)
  let a:=k 0
  let b:=k (Fin.last N)+1
  let S:=Finset.Ico a b
  have hS:∀i,k i∈S:=fun i=>Finset.mem_Ico.mpr ⟨hk (Fin.zero_le _),lt_of_le_of_lt (hk (Fin.le_last _)) (by unfold b;omega)⟩
  let B:ℝ:=(2:ℝ)^b
  have hB:∀i,r i≤B:=by
    intro i
    have hb:dyadicFloor (r i)+1≤b:=show k i+1≤k (Fin.last N)+1 from add_le_add_left (hk (Fin.le_last i)) 1
    exact (dyadicFloor_bounds (hr0 i)).2.le.trans (zpow_le_zpow_right₀ (by norm_num) hb)
  let long:Plane→Time N→ℂ:=fun x i=>annularTail K S (k i) f x
  let short:Plane→Time N→ℂ:=fun x i=>radialShortError K f (r i) x
  let U:Plane→ℝ≥0∞:=fun x=>(finiteVariationPower (long x) q)^(2/q)
  let V:Plane→ℝ≥0∞:=fun x=>∑j∈S,spatialCircularEnergy K ((2:ℝ)^j) f x
  have hU:Measurable U:=(finiteVariationPower_measurable _ (fun i=>(hf.annularTail hmK hK S (k i)).continuous.measurable) _).pow_const _
  have hV:Measurable V:=S.measurable_sum (fun j _=>spatialCircularEnergy_measurable hmK hf.continuous.measurable _)
  have he:∀x i,euclideanPlaneAnnulus K f (r i) B x=long x i-short x i:=by
    intro x i
    unfold long short radialShortError S
    change euclideanPlaneAnnulus K f (r i) B x=annularTail K (Finset.Ico a b) (k i) f x-
      euclideanPlaneAnnulus K f ((2:ℝ)^(k i)) (r i) x
    rw [actual_annularTail_Ico_eq hmK hK hf.continuous.measurable hM x (Finset.mem_Ico.mp (hS i)).1 (Finset.mem_Ico.mp (hS i)).2.le]
    unfold B
    rw [←actual_radial_annulus_add hmK hK hf.continuous.measurable hM x (show 0<(2:ℝ)^(k i) by positivity) (dyadicFloor_bounds (hr0 i)).1 (hB i)]
    ring
  have hPt:∀x,(finiteVariationPower (fun i=>euclideanPlaneAnnulus K f (r i) R x) q)^(2/q)≤4*(U x+5*V x):=by
    intro x
    have hD:∀i j:Time N,i<j→‖euclideanPlaneAnnulus K f (r j) R x-euclideanPlaneAnnulus K f (r i) R x‖=
      ‖euclideanPlaneAnnulus K f (r j) B x-euclideanPlaneAnnulus K f (r i) B x‖:=by
      intro i j hij
      have h1:=actual_radial_annulus_add hmK hK hf.continuous.measurable hM x (hr0 i) (hr hij.le) (hR j)
      have h2:=actual_radial_annulus_add hmK hK hf.continuous.measurable hM x (hr0 i) (hr hij.le) (hB j)
      rw [←h1,←h2]
      congr 1
      ring
    rw [finiteVariationPower_congr_differences _ _ q hD]
    have h:=finiteVariationSquared_triangle_gate (fun i=>euclideanPlaneAnnulus K f (r i) B x) (long x) (short x) hq.le
      (fun i j=>by
        change ‖euclideanPlaneAnnulus K f (r j) B x-euclideanPlaneAnnulus K f (r i) B x‖≤_
        rw [he x i,he x j,show long x j-short x j-(long x i-short x i)=(long x j-long x i)-(short x j-short x i) by ring]
        exact norm_sub_le _ _)
    exact h.trans (mul_le_mul_right (add_le_add_right (actual_shortError_variation_pointwise hmK hK hf.continuous.measurable hM r hr hr0 S hS x hq.le) _) _)
  refine (lintegral_mono hPt).trans ?_
  rw [lintegral_const_mul _ (hU.fun_add (measurable_const.fun_mul hV)),lintegral_add_left hU,lintegral_const_mul _ hV]
  have hLong:(∫⁻x,U x)≤ENNReal.ofReal ((variationScale q*longUnitJumpBudget*J)^2):=by
    refine (actual_LlogL_annularTail_variation_L2_monotone hmK hK hZero hFin S k hk hq hf hJ hInput).trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine pow_le_pow_left₀ (mul_nonneg (variationScale_pos q).le (by unfold angularTotalJumpBudget;have hlog:=Real.log_pos (by norm_num:1<(2:ℝ));positivity)) ?_ 2
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (angularTotalJumpBudget_unit hMod hJ) (variationScale_pos q).le
  have hShort:(∫⁻x,V x) ≤ shortUnitBudget^2*ENNReal.ofReal (J^2):=
    (actual_LlogL_unit_short_energy_class hmK hZero hMod S hf).trans (mul_le_mul_right hInput _)
  refine (mul_le_mul_right (add_le_add hLong (mul_le_mul_right hShort 5)) 4).trans_eq ?_
  have hE:ENNReal.ofReal ((variationScale q*longUnitJumpBudget*J)^2)=ENNReal.ofReal ((variationScale q*longUnitJumpBudget)^2)*ENNReal.ofReal (J^2):=by
    rw [←ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  rw [hE]
  unfold planarUnitVariationBudget
  ring
end
end R324

end

/-! ## R324.ActualPlanarBoundedVariationL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 2200000

theorem actual_planar_unit_variation_bounded_budget_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    {J q:ℝ}(hJ:0<J)(hq:2<q)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (J^2)):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) q)^(2/q))≤
      planarUnitVariationBudget q*ENNReal.ofReal (J^2):=by
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) (hMod.trans_lt ENNReal.one_lt_top)
  have hg:∀n,Measurable (inputMollified f n):=fun n=>(inputMollified_smooth hmf hM n).continuous.measurable
  have hBound:∀n x,‖inputMollified f n x‖≤M:=fun n x=>inputMollified_bound hmf hM n x
  have hAE:∀ᵐx:Plane∂volume,∀i:Time N,Tendsto
      (fun n=>euclideanPlaneAnnulus K (inputMollified f n) (r i) R x) atTop
      (𝓝 (euclideanPlaneAnnulus K f (r i) R x)):=by
    rw [Filter.eventually_all]
    exact fun i=>actual_inputMollified_annulus_ae_limit hmK hK hmf hM (hr0 i)
  apply actual_finite_variation_L2_ae_limit volume (fun n x i=>euclideanPlaneAnnulus K (inputMollified f n) (r i) R x)
    (fun x i=>euclideanPlaneAnnulus K f (r i) R x)
    (fun n i=>euclideanPlaneAnnulus_measurable hmK hK (hg n) (hBound n) (hr0 i)) (by linarith:0<q) hAE (planarUnitVariationBudget q*ENNReal.ofReal (J^2))
  intro n
  have hI:∫⁻x,ENNReal.ofReal (‖inputMollifiedSchwartz hmf hM n x‖^2)≤ENNReal.ofReal (J^2):=
    (actual_inputMollified_L2_contraction hmf n).trans hInput
  exact actual_planar_unit_variation_all_radii_class_L2 hmK hZero hMod r hr hr0 R hR (fourierFunction_schwartz (inputMollifiedSchwartz hmf hM n)) hJ hq hI

/-- Actual uniform estimate with the exact input squared norm and no
auxiliary positive budget, for all bounded measurable planar data. -/
theorem actual_planar_unit_variation_bounded_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {f:Plane→ℂ}(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    {q:ℝ}(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) q)^(2/q))≤
      planarUnitVariationBudget q*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  let F:ℝ≥0∞:=∫⁻x,ENNReal.ofReal (‖f x‖^2)
  have hP:=planarUnitVariationBudget_pos q
  by_cases hF:F=⊤
  · change _≤planarUnitVariationBudget q*F
    rw [hF,ENNReal.mul_top hP.ne']
    exact le_top
  let J:ℕ→ℝ:=fun n=>Real.sqrt (F.toReal+1/((n:ℝ)+1))
  have hJ:∀n,0<J n:=fun n=>Real.sqrt_pos.mpr (by positivity)
  have hEq:∀n,J n^2=F.toReal+1/((n:ℝ)+1):=fun n=>Real.sq_sqrt (by positivity)
  have hI:∀n,F≤ENNReal.ofReal (J n^2):=by
    intro n
    rw [hEq,←ENNReal.ofReal_toReal hF,ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (show 0≤1/((n:ℝ)+1) by positivity))
  have hAll:∀n,(∫⁻x,(finiteVariationPower (fun i:Time N=>euclideanPlaneAnnulus K f (r i) R x) q)^(2/q))≤
      planarUnitVariationBudget q*ENNReal.ofReal (J n^2):=fun n=>
    actual_planar_unit_variation_bounded_budget_L2 hmK hZero hMod r hr hr0 R hR hmf hM (hJ n) hq (hI n)
  have hT:Tendsto (fun n=>planarUnitVariationBudget q*ENNReal.ofReal (J n^2)) atTop (𝓝 (planarUnitVariationBudget q*F)):=by
    simp_rw [hEq]
    have ht:Tendsto (fun n:ℕ=>F.toReal+1/((n:ℝ)+1)) atTop (𝓝 F.toReal):=by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add F.toReal
    have hh:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    rw [ENNReal.ofReal_toReal hF] at hh
    exact ENNReal.Tendsto.const_mul hh (Or.inr (planarUnitVariationBudget_ne_top q))
  exact ge_of_tendsto hT (Eventually.of_forall hAll)
end
end R324

end

/-! ## R324.ActualDimFreeVariationTransfer -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {n N:ℕ}

theorem actual_planar_variation_slice {p q C:ℝ}(hPlane:PlanarFiniteVariationAt p q C)
    (ε:Time N→ℝ)(R:ℝ)(hε:Monotone ε)(hR:∀i,0<ε i∧ε i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (Q:O (n+2))(hKzero:(∫z,frameKernelComplex Ω Q z ∂circleProb)=0)
    {A:ℝ}(hA:0<A)(hMod:orliczModular circleProb (frameKernelComplex Ω Q) A≤1):
    (∫⁻x,(finiteVariationPower (fun i=>planarTruncation Ω f Q (ε i) R x) q)^(p/q) ∂volume)≤
      ENNReal.ofReal ((C*A)^p)*(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂volume):=by
  let F:Vec (n+2)→ℝ≥0∞:=fun x=>(finiteVariationPower (fun i=>planarTruncation Ω f Q (ε i) R x) q)^(p/q)
  let G:Vec (n+2)→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖f x‖^p)
  have hF:Measurable F:=(finiteVariationPower_measurable _
    (fun i=>(planarTruncation_joint_measurable hmΩ hmf (ε i) R).comp (measurable_const.prodMk measurable_id)) q).pow_const (p/q)
  have hG:Measurable G:=(hmf.norm.pow_const _).ennreal_ofReal
  have hMP:=frameChart_volume_preserving Q
  have hEqF:(∫⁻x,F x ∂(volume:Measure (Vec (n+2))))=
      ∫⁻z:Vec 2×Vec n,F (frameChart Q z) ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)):=by
    rw [←hMP.map_eq,lintegral_map hF hMP.measurable]
  have hEqG:(∫⁻x,G x ∂(volume:Measure (Vec (n+2))))=
      ∫⁻z:Vec 2×Vec n,G (frameChart Q z) ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)):=by
    rw [←hMP.map_eq,lintegral_map hG hMP.measurable]
  change (∫⁻x,F x ∂volume)≤ENNReal.ofReal ((C*A)^p)*(∫⁻x,G x ∂volume)
  rw [hEqF,hEqG]
  change (∫⁻z,(F ∘ frameChart Q) z ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)))≤
    ENNReal.ofReal ((C*A)^p)*(∫⁻z,(G ∘ frameChart Q) z ∂(volume:Measure (Vec 2)).prod (volume:Measure (Vec n)))
  rw [lintegral_prod_symm _ (hF.comp hMP.measurable).aemeasurable,
      lintegral_prod_symm _ (hG.comp hMP.measurable).aemeasurable]
  rw [←lintegral_const_mul'' _ (Measurable.lintegral_prod_left' (hG.comp hMP.measurable)).aemeasurable]
  apply lintegral_mono
  intro y
  have hKP:Measurable (frameKernelComplex Ω Q):=
    (frameKernel_joint_measurable hmΩ).comp (measurable_const.prodMk measurable_id)
  have hGP:Measurable (sliceFunction Q f y):=frame_slice_measurable Q hmf y
  have hB:∃M:ℝ,∀x:Vec 2,‖sliceFunction Q f y x‖≤M:=⟨M,fun x=>hM _⟩
  have hh:=hPlane N ε R hε hR (frameKernelComplex Ω Q) (sliceFunction Q f y) hKP hGP hKzero hB A hA hMod
  simpa only [F,G,Function.comp_apply,actual_slice_planarTruncation,sliceFunction] using hh

/-- Actual M/V transfer for finite physical truncations is direct via
tilted Haar averages and genuine variation Minkowski. The sole outstanding
analytic premise is literal planar variation. -/
theorem actual_dim_free_finite_variation_transfer {p q C:ℝ}(hp:1≤p)(hq:1≤q)
    (hC:0<C)(hPlane:PlanarFiniteVariationAt p q C)
    (ε:Time N→ℝ)(R:ℝ)(hε:Monotone ε)(hR:∀i,0<ε i∧ε i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){M:ℝ}(hM:∀x,‖f x‖≤M)
    {A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^p) ∂volume)≤ENNReal.ofReal (L^p)):
    (∫⁻x,(finiteVariationPower (fun i=>angularTruncation Ω f (ε i) R x) q)^(p/q) ∂volume)≤
      ENNReal.ofReal ((4*C*A*L)^p):=by
  have hp0:0<p:=zero_lt_one.trans_le hp
  have hq0:0<q:=zero_lt_one.trans_le hq
  have hΩ:Integrable Ω (sphereLaw n):=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:O (n+2)×Vec (n+2)→Time N→ℂ:=fun p i=>planarTruncation Ω f p.1 (ε i) R p.2
  have ha:∀i,Measurable (fun p=>a p i):=fun i=>planarTruncation_joint_measurable hmΩ hmf _ _
  have hai:∀x i,Integrable (fun Q=>a (Q,x) i) (orthoHaar (n+2)):=fun x i=>
    planarTruncation_integrable_frame hmΩ hΩ hmf hM x (hR i).1 (hR i).2
  let w:O (n+2)→ℝ:=fun Q=>C*frameScale Ω A Q*L
  have hw:Measurable w:=(measurable_const.mul (frameScale_measurable hmΩ hA)).mul_const L
  have hwP:∀Q,0<w Q:=fun Q=>mul_pos (mul_pos hC (frameScale_pos Ω hA Q)) hL
  have hwI:Integrable w (orthoHaar (n+2)):=
    ((frameScale_integrable hmΩ hA hMod).const_mul C).mul_const L
  let H:ℝ:=∫Q,w Q ∂orthoHaar (n+2)
  have hH:0<H:=by
    have hLower:∀Q,C*(2*A)*L≤w Q:=by
      intro Q
      unfold w frameScale
      apply mul_le_mul_of_nonneg_right _ hL.le
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    have hh:=integral_mono (integrable_const (C*(2*A)*L)) hwI hLower
    simp only [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at hh
    exact (by positivity:0<C*(2*A)*L).trans_le hh
  have hHB:H≤4*C*A*L:=by
    unfold H w
    rw [integral_mul_const,integral_const_mul]
    have hh:∫Q,frameScale Ω A Q ∂orthoHaar (n+2)≤4*A:=(frame_actual_orlicz_budget hmΩ hA hMod).2.2.2
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le) hL.le).trans_eq (by ring)
  have hInt:(∫⁻Q,ENNReal.ofReal (w Q) ∂orthoHaar (n+2))=ENNReal.ofReal H:=
    (ofReal_integral_eq_lintegral_ofReal hwI (Eventually.of_forall fun Q=>(hwP Q).le)).symm
  have hqs:q*(p/q)=p:=by field_simp [hq0.ne']
  have hJ:∀ᵐQ∂orthoHaar (n+2),∫⁻x,(finiteVariationPower (a (Q,x)) q)^(p/q) ∂volume≤
      ENNReal.ofReal ((w Q)^(q*(p/q))):=by
    filter_upwards [actual_frame_kernel_mean_zero hmΩ hΩ,frameScale_admissible_ae hmΩ hA hMod] with Q hQ hS
    rw [hqs]
    refine (actual_planar_variation_slice hPlane ε R hε hR hmΩ hmf hM Q hQ.2 (frameScale_pos Ω hA Q) hS).trans ?_
    refine (mul_le_mul_right hInput _).trans_eq ?_
    rw [←ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg hC.le (frameScale_pos Ω hA Q).le) _),
      ←Real.mul_rpow (mul_nonneg hC.le (frameScale_pos Ω hA Q).le) hL.le]
  have hAvg:=actual_weighted_finite_variation_average volume (orthoHaar (n+2)) a ha hai w hw hwP H hH hInt hq
    (div_pos hp0 hq0) (by rw [hqs];exact hp) hJ
  have hEq:∀x i,angularTruncation Ω f (ε i) R x=∫Q,a (Q,x) i ∂orthoHaar (n+2):=fun x i=>
    actual_radial_annulus_representation hmΩ hΩ hZero hmf hM x (hR i).1 (hR i).2
  simp_rw [hEq]
  rw [hqs] at hAvg
  exact hAvg.trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hH.le hHB hp0.le))
end
end R324

end

/-! ## R324.ActualPlanarRawVariationL2 -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 2400000

theorem actual_planar_unit_variation_raw_L2 {K:Circle→ℂ}(hmK:Measurable K)
    (hZero:∫z,K z ∂circleProb=0)(hMod:orliczModular circleProb K 1≤1)
    {N:ℕ}(r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)(R:ℝ)(hR:∀i,r i≤R)
    {g:Vec 2→ℂ}(hmg:Measurable g){M:ℝ}(hM:∀x,‖g x‖≤M)
    {q:ℝ}(hq:2<q):
    (∫⁻x,(finiteVariationPower (fun i:Time N=>planeAnnulus K g (r i) R x) q)^(2/q))≤
      planarUnitVariationBudget q*(∫⁻x,ENNReal.ofReal (‖g x‖^2)):=by
  let e:Plane≃Vec 2:=WithLp.equiv 2 (Fin 2→ℝ)
  have hMP:MeasurePreserving e (volume:Measure Plane) (volume:Measure (Vec 2)):=PiLp.volume_preserving_ofLp (Fin 2)
  let f:Plane→ℂ:=fun x=>g (e x)
  have hmf:Measurable f:=hmg.comp hMP.measurable
  have hfB:∀x,‖f x‖≤M:=fun x=>hM _
  have hK:=orlicz_g_integrable hmK (by norm_num:0<(1:ℝ)) (hMod.trans_lt ENNReal.one_lt_top)
  have he:∀i x,euclideanPlaneAnnulus K f (r i) R x=planeAnnulus K g (r i) R (e x):=by
    intro i x
    rw [actual_euclideanPlaneAnnulus_eq hmK hK hmf hfB (hr0 i) (hR i)]
    congr 1
  have h:=actual_planar_unit_variation_bounded_L2 hmK hZero hMod r hr hr0 R hR hmf hfB hq
  simp_rw [he] at h
  let F:Vec 2→ℝ≥0∞:=fun x=>(finiteVariationPower (fun i=>planeAnnulus K g (r i) R x) q)^(2/q)
  let G:Vec 2→ℝ≥0∞:=fun x=>ENNReal.ofReal (‖g x‖^2)
  have hF:Measurable F:=(finiteVariationPower_measurable _ (fun i=>planeAnnulus_measurable hmK hmg (r i) R) _).pow_const _
  have hG:Measurable G:=hmg.norm.pow_const 2 |>.ennreal_ofReal
  change (∫⁻x:Plane,F (e x))≤planarUnitVariationBudget q*(∫⁻x:Plane,G (e x)) at h
  rw [←lintegral_map hF hMP.measurable,←lintegral_map hG hMP.measurable,hMP.map_eq] at h
  exact h


def planarVariationC2 (q:ℝ):ℝ:=Real.sqrt (planarUnitVariationBudget q).toReal
lemma planarVariationC2_pos (q:ℝ):0<planarVariationC2 q:=
  Real.sqrt_pos.mpr (ENNReal.toReal_pos (planarUnitVariationBudget_pos q).ne' (planarUnitVariationBudget_ne_top q))
lemma planarVariationC2_squared (q:ℝ):ENNReal.ofReal ((planarVariationC2 q)^2)=planarUnitVariationBudget q:=by
  unfold planarVariationC2
  rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (planarUnitVariationBudget_ne_top q)]

/-- The literal planar variation premise fully discharged at p=2. -/
theorem actual_PlanarFiniteVariationAt_two {q:ℝ}(hq:2<q):PlanarFiniteVariationAt 2 q (planarVariationC2 q):=by
  intro N r R hr hR K g hmK hmg hZero hB A hA hMod
  obtain ⟨M,hM⟩:=hB
  let c:=A⁻¹
  have hc:0<c:=inv_pos.mpr hA
  let Q:Circle→ℂ:=fun z=>c•K z
  have hmQ:Measurable Q:=by exact hmK.const_smul c
  have hQ0:∫z,Q z ∂circleProb=0:=by unfold Q;rw [integral_smul,hZero,smul_zero]
  have hQM:orliczModular circleProb Q 1≤1:=by
    unfold orliczModular at *
    simpa only [Q,c,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hA),div_one,div_eq_mul_inv,inv_one,mul_one,mul_comm] using hMod
  have h:=actual_planar_unit_variation_raw_L2 hmQ hQ0 hQM r hr (fun i=>(hR i).1) R (fun i=>(hR i).2.le) hmg hM hq
  have he:∀x i,planeAnnulus Q g (r i) R x=c•planeAnnulus K g (r i) R x:=fun x i=>planeAnnulus_kernel_smul K g c _ _ _
  have hq0:0<q:=by linarith
  have hs:0≤2/q:=by positivity
  have hSq:∀x:Vec 2,(finiteVariationPower (fun i=>planeAnnulus Q g (r i) R x) q)^(2/q)=
      ENNReal.ofReal (c^2)*(finiteVariationPower (fun i=>planeAnnulus K g (r i) R x) q)^(2/q):=by
    intro x
    simp_rw [he,finiteVariationPower_smul _ hc.le hq0.le]
    rw [ENNReal.mul_rpow_of_nonneg _ _ hs,ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc.le _) hs,←Real.rpow_mul hc.le,
      show q*(2/q)=2 by field_simp,Real.rpow_two]
  simp_rw [hSq] at h
  let V:=fun x:Vec 2=>(finiteVariationPower (fun i=>planeAnnulus K g (r i) R x) q)^(2/q)
  have hV:Measurable V:=(finiteVariationPower_measurable _ (fun i=>planeAnnulus_measurable hmK hmg (r i) R) _).pow_const _
  rw [lintegral_const_mul _ hV] at h
  simp only [Real.rpow_two]
  change (∫⁻x,V x)≤ENNReal.ofReal ((planarVariationC2 q*A)^2)*(∫⁻x,ENNReal.ofReal (‖g x‖^2))
  apply (ENNReal.mul_le_mul_iff_right (ne_of_gt (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hc))) ENNReal.ofReal_ne_top).1
  rw [←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)]
  have hE:c^2*(planarVariationC2 q*A)^2=(planarVariationC2 q)^2:=by unfold c;field_simp <;> ring
  rw [hE,planarVariationC2_squared]
  exact h

/-- Actual dimensional result p=2, every q>2, all finite physical radial
sample lists and arbitrary bounded measurable input. -/
theorem actual_dim_free_finite_variation_L2 {n N:ℕ}{q:ℝ}(hq:2<q)
    (r:Time N→ℝ)(R:ℝ)(hr:Monotone r)(hR:∀i,0<r i∧r i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){M:ℝ}(hM:∀x,‖f x‖≤M)
    {A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂volume)≤ENNReal.ofReal (L^2)):
    (∫⁻x,(finiteVariationPower (fun i=>angularTruncation Ω f (r i) R x) q)^(2/q) ∂volume)≤
      ENNReal.ofReal ((4*planarVariationC2 q*A*L)^2):=by
  simpa only [Real.rpow_two] using actual_dim_free_finite_variation_transfer (p:=2) (q:=q)
    (by norm_num) (by linarith) (planarVariationC2_pos q) (actual_PlanarFiniteVariationAt_two hq)
    r R hr hR hmΩ hmf hZero hM hA hL hMod (by simpa only [Real.rpow_two] using hInput)
end
end R324

end

/-! ## R324.ActualAngularClip -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {n N:ℕ}

def angularClip (f:Vec (n+2)→ℂ)(m:ℕ)(x:Vec (n+2)):ℂ:=if ‖f x‖≤(m:ℝ) then f x else 0
lemma angularClip_measurable {f:Vec (n+2)→ℂ}(hmf:Measurable f)(m:ℕ):Measurable (angularClip f m):=
  Measurable.ite (measurableSet_le hmf.norm measurable_const) hmf measurable_const
lemma angularClip_bound (f:Vec (n+2)→ℂ)(m:ℕ)(x:Vec (n+2)):‖angularClip f m x‖≤(m:ℝ):=by
  unfold angularClip
  split_ifs <;> simp_all
lemma angularClip_norm_le (f:Vec (n+2)→ℂ)(m:ℕ)(x:Vec (n+2)):‖angularClip f m x‖≤‖f x‖:=by
  unfold angularClip
  split_ifs <;> simp
lemma angularClip_tendsto (f:Vec (n+2)→ℂ)(x:Vec (n+2)):Tendsto (fun m=>angularClip f m x) atTop (𝓝 (f x)):=by
  obtain ⟨k,hk⟩:=exists_nat_ge ‖f x‖
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop k] with m hm
  unfold angularClip
  rw [if_pos (hk.trans (by exact_mod_cast hm))]
lemma angularClip_L2_le (f:Vec (n+2)→ℂ)(m:ℕ):
    (∫⁻x,ENNReal.ofReal (‖angularClip f m x‖^2))≤∫⁻x,ENNReal.ofReal (‖f x‖^2):=
  lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (angularClip_norm_le f m x) 2)

theorem angularClip_annulus_ae_limit {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hmf:Measurable f)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤){u v:ℝ}(hu:0<u):
    ∀ᵐx:Vec (n+2)∂volume,Tendsto (fun m=>angularTruncation Ω (angularClip f m) u v x) atTop
      (𝓝 (angularTruncation Ω f u v x)):=by
  let ν:=angularAnnulusMeasure n u v
  filter_upwards [actual_angularJoint_integrable_ae hmΩ hΩ hmf hF (v:=v) hu] with x hx
  let g:ℕ→Vec (n+2)×ℝ→ℂ:=fun m p=>angularAnnulusWeight Ω p*angularClip f m (x-angularAnnulusShift p)
  let G:Vec (n+2)×ℝ→ℂ:=fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)
  have hg:∀m,Measurable (g m):=fun m=>(angularAnnulusWeight_measurable hmΩ).mul
    ((angularClip_measurable hmf m).comp (measurable_const.sub angularAnnulusShift_measurable))
  have hB:∀m p,‖g m p‖≤‖G p‖:=by
    intro m p
    unfold g G
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (angularClip_norm_le _ _ _) (norm_nonneg _)
  have hi:∀m,Integrable (g m) ν:=fun m=>hx.norm.mono' (hg m).aestronglyMeasurable (Eventually.of_forall (hB m))
  have he:∀m,angularTruncation Ω (angularClip f m) u v x=angularJointConvolution Ω (angularClip f m) u v x:=
    fun m=>angularTruncation_eq_joint x (hi m)
  simp_rw [he]
  rw [angularTruncation_eq_joint x hx]
  change Tendsto (fun m=>∫p,g m p ∂ν) atTop (𝓝 (∫p,G p ∂ν))
  apply tendsto_integral_of_dominated_convergence (bound:=fun p=>‖G p‖)
  · exact fun m=>(hg m).aestronglyMeasurable
  · exact hx.norm
  · exact fun m=>Eventually.of_forall (hB m)
  · exact Eventually.of_forall fun p=>(angularClip_tendsto f (x-angularAnnulusShift p)).const_mul (angularAnnulusWeight Ω p)

lemma angularTruncation_any_measurable {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(u v:ℝ):
    Measurable (fun x=>angularTruncation Ω f u v x):=by
  have h:Measurable (fun p:(Vec (n+2)×Vec (n+2))×ℝ=>p.2⁻¹•f (p.1.1-p.2•p.1.2)):=
    measurable_snd.inv.smul (hmf.comp (measurable_fst.fst.sub (measurable_snd.smul measurable_fst.snd)))
  have h':Measurable (fun p:Vec (n+2)×Vec (n+2)=>radialResponse f p.1 u v p.2):=
    (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc u v))).measurable
  unfold angularTruncation
  exact (((hmΩ.comp measurable_snd).mul h').stronglyMeasurable.integral_prod_right' (ν:=sphereLaw n)).measurable

/-- All actual L² data, no uniform pointwise bound. -/
theorem actual_L2_finite_max (r:Time N→ℝ)(hr:Monotone r)(hr0:∀i,0<r i)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){A:ℝ}(hA:0<A)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤):
    (∫⁻x,finiteAngularMaxSq Ω f r x)≤
      ENNReal.ofReal ((4*A)^2)*planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let F:ℕ→Vec (n+2)→ℝ≥0∞:=fun m=>finiteAngularMaxSq Ω (angularClip f m) r
  have hM:∀m,Measurable (F m):=fun m=>familyMaxSq_measurable _ (fun p=>angularTruncation_any_measurable hmΩ (angularClip_measurable hmf m) (r p.1) (r p.2))
  have hAE:∀ᵐx:Vec (n+2)∂volume,∀p:Interval N,Tendsto
      (fun m=>angularTruncation Ω (angularClip f m) (r p.1) (r p.2) x) atTop
      (𝓝 (angularTruncation Ω f (r p.1) (r p.2) x)):=by
    rw [Filter.eventually_all]
    exact fun p=>angularClip_annulus_ae_limit hmΩ hΩ hmf hF (hr0 p.1)
  have hPt:∀ᵐx:Vec (n+2)∂volume,finiteAngularMaxSq Ω f r x≤liminf (fun m=>F m x) atTop:=by
    filter_upwards [hAE] with x hx
    apply familyMaxSq_le
    intro p
    have hT:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((hx p).norm.pow 2)
    rw [←hT.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall fun m=>familyMaxSq_ge (fun p:Interval N=>angularTruncation Ω (angularClip f m) (r p.1) (r p.2) x) p)
  refine (lintegral_mono_ae hPt).trans ((lintegral_liminf_le hM).trans ?_)
  have hAll:∀m,(∫⁻x,F m x)≤ENNReal.ofReal ((4*A)^2)*planarUnitMaxBudget*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=fun m=>
    (actual_dim_free_finite_max_L2 r hr hr0 hmΩ (angularClip_measurable hmf m) hZero (angularClip_bound f m) hA hMod).trans
      (mul_le_mul_right (angularClip_L2_le f m) _)
  exact (liminf_le_liminf (Eventually.of_forall hAll)).trans_eq (liminf_const _)

theorem actual_L2_finite_variation {q:ℝ}(hq:2<q)(r:Time N→ℝ)(R:ℝ)(hr:Monotone r)(hR:∀i,0<r i∧r i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(hZero:(∫z,Ω z ∂sphereLaw n)=0)
    {A L:ℝ}(hA:0<A)(hL:0<L)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    (∫⁻x,(finiteVariationPower (fun i=>angularTruncation Ω f (r i) R x) q)^(2/q))≤
      ENNReal.ofReal ((4*planarVariationC2 q*A*L)^2):=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hF:=hInput.trans_lt ENNReal.ofReal_lt_top
  have hAE:∀ᵐx:Vec (n+2)∂volume,∀i:Time N,Tendsto
      (fun m=>angularTruncation Ω (angularClip f m) (r i) R x) atTop (𝓝 (angularTruncation Ω f (r i) R x)):=by
    rw [Filter.eventually_all]
    exact fun i=>angularClip_annulus_ae_limit hmΩ hΩ hmf hF (hR i).1
  exact actual_finite_variation_L2_ae_limit volume
    (fun m x i=>angularTruncation Ω (angularClip f m) (r i) R x)
    (fun x i=>angularTruncation Ω f (r i) R x)
    (fun m i=>angularTruncation_any_measurable hmΩ (angularClip_measurable hmf m) (r i) R)
    (by linarith:0<q) hAE _ (fun m=>actual_dim_free_finite_variation_L2 hq r R hr hR hmΩ
      (angularClip_measurable hmf m) hZero (angularClip_bound f m) hA hL hMod ((angularClip_L2_le f m).trans hInput))

theorem actual_L2_finite_jump (r:Time N→ℝ)(R:ℝ)(hr:Monotone r)(hR:∀i,0<r i∧r i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(hZero:(∫z,Ω z ∂sphereLaw n)=0)
    {A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^2))≤ENNReal.ofReal (L^2)):
    (∫⁻x,(finiteJumpCount (fun i=>angularTruncation Ω f (r i) R x) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((4*planarJumpC2*A*L/lam)^2)*geometricJumpFactor 1 1:=by
  have hΩ:=orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  have hF:=hInput.trans_lt ENNReal.ofReal_lt_top
  have hAE:∀ᵐx:Vec (n+2)∂volume,∀i:Time N,Tendsto
      (fun m=>angularTruncation Ω (angularClip f m) (r i) R x) atTop (𝓝 (angularTruncation Ω f (r i) R x)):=by
    rw [Filter.eventually_all]
    exact fun i=>angularClip_annulus_ae_limit hmΩ hΩ hmf hF (hR i).1
  let B:=ENNReal.ofReal ((4*planarJumpC2*A*L/lam)^2)*geometricJumpFactor 1 1
  let c:=ENNReal.ofReal ((4*lam)^2)
  have hc:0<c:=ENNReal.ofReal_pos.mpr (by positivity)
  have h:=actual_jump_L2_ae_limit volume
    (fun m x i=>angularTruncation Ω (angularClip f m) (r i) R x)
    (fun x i=>angularTruncation Ω f (r i) R x)
    (fun m i=>angularTruncation_any_measurable hmΩ (angularClip_measurable hmf m) (r i) R)
    hAE (show 0<4*lam by positivity) (c*B) (fun m=>mul_le_mul_right (by
      have h:=actual_dim_free_finite_jump_L2 r R hr hR hmΩ (angularClip_measurable hmf m) hZero
        (angularClip_bound f m) hA hL hlam hMod ((angularClip_L2_le f m).trans hInput)
      simpa [positiveMoment,B] using h) c)
  exact (ENNReal.mul_le_mul_iff_right hc.ne' ENNReal.ofReal_ne_top).1 h
end
end R324

end

/-! ## R324.ActualAngularUnboundedLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {n:ℕ}
theorem actual_weighted_shift_Lp_integrable_ae {P:Type*}[MeasurableSpace P](ν:Measure P)[SigmaFinite ν]
    {w:P→ℂ}{z:P→Vec (n+2)}(hmw:Measurable w)(hw:Integrable w ν)(hmz:Measurable z)
    {f:Vec (n+2)→ℂ}(hmf:Measurable f){s:ℝ}(hp:1<s)(hF:(∫⁻x,ENNReal.ofReal (‖f x‖^s))<⊤):
    ∀ᵐx:Vec (n+2) ∂volume,Integrable (fun p=>‖w p‖*‖f (x-z p)‖) ν:=by
  let A:P→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖w p‖
  let B:Vec (n+2)×P→ℝ≥0∞:=fun t=>A t.2*ENNReal.ofReal (‖f (t.1-z t.2)‖^s)
  have hA:Measurable A:=hmw.norm.ennreal_ofReal
  have hAi:(∫⁻p,A p ∂ν)<⊤:=by
    unfold A
    simp_rw [ofReal_norm]
    exact hw.hasFiniteIntegral
  have hB:Measurable B:=(hA.comp measurable_snd).mul
    ((hmf.comp (measurable_fst.sub (hmz.comp measurable_snd))).norm.pow_const s).ennreal_ofReal
  have hEq:∀p:P,(∫⁻x:Vec (n+2),ENNReal.ofReal (‖f (x-z p)‖^s))=∫⁻x,ENNReal.ofReal (‖f x‖^s):=by
    intro p
    have hMap:Measure.map (fun x:Vec (n+2)=>x-z p) volume=volume:=by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self (μ:=(volume:Measure (Vec (n+2)))) (-z p)
    have h:=lintegral_map (μ:=volume) (hmf.norm.pow_const s).ennreal_ofReal
      (show Measurable (fun x:Vec (n+2)=>x-z p) from measurable_id.sub_const _)
    rw [hMap] at h
    exact h.symm
  have hInt:(∫⁻x:Vec (n+2),∫⁻p,B (x,p) ∂ν)<⊤:=by
    rw [←lintegral_prod _ hB.aemeasurable,lintegral_prod_symm _ hB.aemeasurable]
    have he:∀p:P,(∫⁻x:Vec (n+2),B (x,p))=A p*(∫⁻x,ENNReal.ofReal (‖f x‖^s)):=by
      intro p
      change (∫⁻x:Vec (n+2),A p*ENNReal.ofReal (‖f (x-z p)‖^s))=_
      have hM:Measurable (fun x:Vec (n+2)=>ENNReal.ofReal (‖f (x-z p)‖^s)):=((hmf.comp (measurable_id.sub_const (z p))).norm.pow_const s).ennreal_ofReal
      rw [lintegral_const_mul _ hM,hEq]
    simp_rw [he]
    rw [lintegral_mul_const _ hA]
    exact ENNReal.mul_lt_top hAi hF
  have hAEB:∀ᵐx:Vec (n+2)∂volume,(∫⁻p,B (x,p) ∂ν)<⊤:=
    ae_lt_top (hB.lintegral_prod_right') hInt.ne
  filter_upwards [hAEB] with x hx
  have hMe:Measurable (fun p=>‖w p‖*‖f (x-z p)‖):=hmw.norm.mul ((hmf.comp (measurable_const.sub hmz)).norm)
  refine ⟨hMe.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (lintegral_mono (g:=fun p=>A p+B (x,p)) fun p=>?_) ?_
  · rw [←ofReal_norm,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),ENNReal.ofReal_mul (norm_nonneg _)]
    change ENNReal.ofReal ‖w p‖*ENNReal.ofReal ‖f (x-z p)‖≤ENNReal.ofReal ‖w p‖+ENNReal.ofReal ‖w p‖*ENNReal.ofReal (‖f (x-z p)‖^s)
    calc
      _≤ENNReal.ofReal ‖w p‖*ENNReal.ofReal (1+‖f (x-z p)‖^s):=mul_le_mul_right (ENNReal.ofReal_le_ofReal (by
        by_cases h:‖f (x-z p)‖≤1
        · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
        · have hh:=Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hp.le
          rw [Real.rpow_one] at hh
          exact hh.trans (le_add_of_nonneg_left (by norm_num)))) _
      _=_:=by rw [ENNReal.ofReal_add (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _),ENNReal.ofReal_one,mul_add,mul_one]
  · rw [lintegral_add_left hA]
    exact ENNReal.add_lt_top.mpr ⟨hAi,hx⟩

theorem actual_angularJoint_integrable_ae_Lp {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hmf:Measurable f)
    {s:ℝ}(hp:1<s)(hF:(∫⁻x,ENNReal.ofReal (‖f x‖^s))<⊤){u v:ℝ}(hu:0<u):
    ∀ᵐx:Vec (n+2)∂volume,Integrable (fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)) (angularAnnulusMeasure n u v):=by
  let ν:=angularAnnulusMeasure n u v
  haveI:SigmaFinite ν:=by unfold ν angularAnnulusMeasure;infer_instance
  filter_upwards [actual_weighted_shift_Lp_integrable_ae ν (angularAnnulusWeight_measurable hmΩ)
    (angularAnnulusWeight_integrable hΩ hu) angularAnnulusShift_measurable hmf hp hF] with x hx
  exact weighted_shift_integrable_from_norm ν (angularAnnulusWeight_measurable hmΩ) angularAnnulusShift_measurable hmf x hx

theorem angularClip_annulus_ae_limit_Lp {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hmf:Measurable f)
    {s:ℝ}(hp:1<s)(hF:(∫⁻x,ENNReal.ofReal (‖f x‖^s))<⊤){u v:ℝ}(hu:0<u):
    ∀ᵐx:Vec (n+2)∂volume,Tendsto (fun m=>angularTruncation Ω (angularClip f m) u v x) atTop
      (𝓝 (angularTruncation Ω f u v x)):=by
  let ν:=angularAnnulusMeasure n u v
  filter_upwards [actual_angularJoint_integrable_ae_Lp hmΩ hΩ hmf hp hF (v:=v) hu] with x hx
  let g:ℕ→Vec (n+2)×ℝ→ℂ:=fun m p=>angularAnnulusWeight Ω p*angularClip f m (x-angularAnnulusShift p)
  let G:Vec (n+2)×ℝ→ℂ:=fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)
  have hg:∀m,Measurable (g m):=fun m=>(angularAnnulusWeight_measurable hmΩ).mul
    ((angularClip_measurable hmf m).comp (measurable_const.sub angularAnnulusShift_measurable))
  have hB:∀m p,‖g m p‖≤‖G p‖:=by
    intro m p
    unfold g G
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (angularClip_norm_le _ _ _) (norm_nonneg _)
  have hi:∀m,Integrable (g m) ν:=fun m=>hx.norm.mono' (hg m).aestronglyMeasurable (Eventually.of_forall (hB m))
  have he:∀m,angularTruncation Ω (angularClip f m) u v x=angularJointConvolution Ω (angularClip f m) u v x:=
    fun m=>angularTruncation_eq_joint x (hi m)
  simp_rw [he]
  rw [angularTruncation_eq_joint x hx]
  change Tendsto (fun m=>∫p,g m p ∂ν) atTop (𝓝 (∫p,G p ∂ν))
  apply tendsto_integral_of_dominated_convergence (bound:=fun p=>‖G p‖)
  · exact fun m=>(hg m).aestronglyMeasurable
  · exact hx.norm
  · exact fun m=>Eventually.of_forall (hB m)
  · exact Eventually.of_forall fun p=>(angularClip_tendsto f (x-angularAnnulusShift p)).const_mul (angularAnnulusWeight Ω p)


lemma angularClip_Lp_le (f:Vec (n+2)→ℂ)(m:ℕ){p:ℝ}(hp:0<p):
    (∫⁻x,ENNReal.ofReal (‖angularClip f m x‖^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=
  lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (angularClip_norm_le f m x) hp.le)
end
end R324

end

/-! ## R324.ActualAngularLocalGood -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators Interval
noncomputable section
set_option maxHeartbeats 2600000
variable {n:ℕ}

def angularLocalGood (Ω f:Vec (n+2)→ℂ)(x:Vec (n+2)):Prop:=
  ∀u v:ℝ,0<u→Integrable (fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)) (angularAnnulusMeasure n u v)

lemma angularAnnulusMeasure_eq_restrict (u v:ℝ):
    angularAnnulusMeasure n u v=((sphereLaw n).prod volume).restrict (Set.univ×ˢSet.Ioc u v):=by
  unfold angularAnnulusMeasure
  simpa only [Measure.restrict_univ] using (Measure.prod_restrict (μ:=sphereLaw n) (ν:=volume) Set.univ (Set.Ioc u v))

theorem actual_angularLocalGood_ae {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hmf:Measurable f)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤):
    ∀ᵐx:Vec (n+2)∂volume,angularLocalGood Ω f x:=by
  have hAE:∀ᵐx:Vec (n+2)∂volume,∀m:ℕ,Integrable
      (fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)) (angularAnnulusMeasure n (1/((m:ℝ)+1)) (m+1)):=by
    rw [ae_all_iff]
    exact fun m=>actual_angularJoint_integrable_ae hmΩ hΩ hmf hF (by positivity)
  filter_upwards [hAE] with x hx
  intro u v hu
  obtain ⟨m,hm⟩:=exists_nat_ge (max u⁻¹ v)
  have hInv:1/((m:ℝ)+1)≤u:=by
    have h1:u⁻¹≤(m:ℝ)+1:=(le_max_left _ _).trans (hm.trans (by linarith))
    rw [one_div,(inv_le_comm₀ (by positivity:0<(m:ℝ)+1) hu)]
    exact h1
  have hV:v≤(m:ℝ)+1:=(le_max_right _ _).trans (hm.trans (by linarith))
  apply (hx m).mono_measure
  rw [angularAnnulusMeasure_eq_restrict,angularAnnulusMeasure_eq_restrict]
  apply Measure.restrict_mono
  · exact Set.prod_mono (fun _ h=>h) (Set.Ioc_subset_Ioc hInv hV)
  · exact le_rfl

def angularRadialDensity (Ω f:Vec (n+2)→ℂ)(x:Vec (n+2))(r:ℝ):ℂ:=
  ∫θ,angularAnnulusWeight Ω (θ,r)*f (x-angularAnnulusShift (θ,r)) ∂sphereLaw n

lemma angularRadialDensity_integrableOn {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x)
    {u v:ℝ}(hu:0<u):IntegrableOn (angularRadialDensity Ω f x) (Set.Ioc u v) volume:=
  (h u v hu).integral_prod_right

lemma angularTruncation_eq_radialDensity {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x)
    {u v:ℝ}(hu:0<u):angularTruncation Ω f u v x=∫r in Set.Ioc u v,angularRadialDensity Ω f x r:=by
  rw [angularTruncation_eq_joint x (h u v hu)]
  unfold angularJointConvolution angularAnnulusMeasure
  exact integral_prod_symm _ (h u v hu)

lemma angularRadialDensity_intervalIntegrable {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x)
    {u v:ℝ}(hu:0<u)(hv:0<v):IntervalIntegrable (angularRadialDensity Ω f x) volume u v:=by
  rcases le_total u v with hUV|hVU
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hUV]
    exact angularRadialDensity_integrableOn h hu
  · apply IntervalIntegrable.symm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hVU]
    exact angularRadialDensity_integrableOn h hv

lemma angularSignedTail_eq_primitive {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x)
    {r:ℝ}(hr:0<r):angularSignedTail Ω f r x=-(∫t in (1:ℝ)..r,angularRadialDensity Ω f x t):=by
  unfold angularSignedTail
  split_ifs with h1
  · rw [angularTruncation_eq_radialDensity h hr,←intervalIntegral.integral_of_le h1,intervalIntegral.integral_symm]
  · rw [angularTruncation_eq_radialDensity h (by norm_num:0<(1:ℝ)),intervalIntegral.integral_of_le (le_of_not_ge h1)]

lemma angularSignedTail_sub_good {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x)
    {u v:ℝ}(hu:0<u)(huv:u≤v):angularSignedTail Ω f u x-angularSignedTail Ω f v x=angularTruncation Ω f u v x:=by
  have hv:=hu.trans_le huv
  rw [angularSignedTail_eq_primitive h hu,angularSignedTail_eq_primitive h hv,angularTruncation_eq_radialDensity h hu,
    ←intervalIntegral.integral_of_le huv,←intervalIntegral.integral_add_adjacent_intervals
      (angularRadialDensity_intervalIntegrable h (by norm_num:0<(1:ℝ)) hu) (angularRadialDensity_intervalIntegrable h hu hv)]
  ring

theorem actual_angularSignedTail_good_continuousOn {Ω f:Vec (n+2)→ℂ}{x:Vec (n+2)}(h:angularLocalGood Ω f x):
    ContinuousOn (fun r:ℝ=>angularSignedTail Ω f r x) (Set.Ioi 0):=by
  intro r hr
  have hr0:0<r:=hr
  let a:=min (1:ℝ) (r/2)
  let b:=max (1:ℝ) (2*r)
  have ha:0<a:=lt_min (by norm_num) (by positivity)
  have hb:0<b:=lt_of_lt_of_le (by norm_num:0<(1:ℝ)) (le_max_left _ _)
  have har:a<r:=(min_le_right _ _).trans_lt (by linarith)
  have hrb:r<b:=(show r<2*r by linarith).trans_le (le_max_right _ _)
  have hab:a≤b:=har.le.trans hrb.le
  have hI:IntervalIntegrable (angularRadialDensity Ω f x) volume a b:=angularRadialDensity_intervalIntegrable h ha hb
  have hOne:(1:ℝ)∈ Set.uIcc a b:=by rw [Set.uIcc_of_le hab];exact ⟨min_le_left _ _,le_max_left _ _⟩
  have hCont:ContinuousOn (fun t=>-(∫s in (1:ℝ)..t,angularRadialDensity Ω f x s)) (Set.Icc a b):=by
    change ContinuousOn (-(fun t : ℝ => ∫ s in (1:ℝ)..t,angularRadialDensity Ω f x s)) (Set.Icc a b)
    simpa only [Set.uIcc_of_le hab] using (intervalIntegral.continuousOn_primitive_interval' hI hOne).neg
  have hC:ContinuousOn (fun t=>angularSignedTail Ω f t x) (Set.Icc a b):=
    hCont.congr (fun t ht=>angularSignedTail_eq_primitive h (ha.trans_le ht.1))
  exact ((hC r ⟨har.le,hrb.le⟩).continuousAt (Icc_mem_nhds har hrb)).continuousWithinAt

lemma angularSignedTail_measurable {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(r:ℝ):
    Measurable (fun x=>angularSignedTail Ω f r x):=by
  unfold angularSignedTail
  split_ifs
  · exact angularTruncation_any_measurable hmΩ hmf r 1
  · exact (angularTruncation_any_measurable hmΩ hmf 1 r).neg
end
end R324

end

/-! ## R324.ActualAngularLocalGoodLp -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Complex Real Metric
open scoped ENNReal NNReal Topology Classical BigOperators Interval
noncomputable section
variable {n:ℕ}
theorem actual_angularLocalGood_ae_Lp {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hmf:Measurable f)
    {p:ℝ}(hp:1<p)(hF:(∫⁻x,ENNReal.ofReal (‖f x‖^p))<⊤):
    ∀ᵐx:Vec (n+2)∂volume,angularLocalGood Ω f x:=by
  have hAE:∀ᵐx:Vec (n+2)∂volume,∀m:ℕ,Integrable
      (fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)) (angularAnnulusMeasure n (1/((m:ℝ)+1)) (m+1)):=by
    rw [ae_all_iff]
    exact fun m=>actual_angularJoint_integrable_ae_Lp hmΩ hΩ hmf hp hF (by positivity)
  filter_upwards [hAE] with x hx
  intro u v hu
  obtain ⟨m,hm⟩:=exists_nat_ge (max u⁻¹ v)
  have hInv:1/((m:ℝ)+1)≤u:=by
    have h1:u⁻¹≤(m:ℝ)+1:=(le_max_left _ _).trans (hm.trans (by linarith))
    rw [one_div,(inv_le_comm₀ (by positivity:0<(m:ℝ)+1) hu)]
    exact h1
  have hV:v≤(m:ℝ)+1:=(le_max_right _ _).trans (hm.trans (by linarith))
  apply (hx m).mono_measure
  rw [angularAnnulusMeasure_eq_restrict,angularAnnulusMeasure_eq_restrict]
  apply Measure.restrict_mono
  · exact Set.prod_mono (fun _ h=>h) (Set.Ioc_subset_Ioc hInv hV)
  · exact le_rfl

end
end R324

end

/-! ## R324.ActualPredictablePowerMax -/

@[expose] public section
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000

def runningPowerIncrement (a:ℕ→ℝ)(p:ℝ):ℕ→ℝ
  | 0=>|a 0|^(p-1)
  | k+1=>(runningAbsMax a (k+1))^(p-1)-(runningAbsMax a k)^(p-1)
def powerPayCoeff (a:ℕ→ℝ)(p:ℝ)(k:ℕ):ℝ:=runningPowerIncrement a p k*(if 0≤ a k then 1 else -1)

lemma runningPowerIncrement_nonneg (a:ℕ→ℝ){p:ℝ}(hp:1<p)(k:ℕ):0≤ runningPowerIncrement a p k:=by
  cases k with
  | zero=>exact Real.rpow_nonneg (abs_nonneg _) _
  | succ k=>exact sub_nonneg.mpr (Real.rpow_le_rpow (runningAbsMax_nonneg _ _) (le_max_left _ _) (by linarith))
lemma runningPowerIncrement_le (a:ℕ→ℝ)(p:ℝ)(k:ℕ):runningPowerIncrement a p k≤(runningAbsMax a k)^(p-1):=by
  cases k with
  | zero=>rfl
  | succ k=>exact sub_le_self _ (Real.rpow_nonneg (runningAbsMax_nonneg _ _) _)
lemma powerPayCoeff_abs (a:ℕ→ℝ){p:ℝ}(hp:1<p)(k:ℕ):|powerPayCoeff a p k|=runningPowerIncrement a p k:=by
  unfold powerPayCoeff
  rw [abs_mul,abs_of_nonneg (runningPowerIncrement_nonneg _ hp _)]
  split_ifs <;> simp
lemma powerPayCoeff_mul (a:ℕ→ℝ)(p:ℝ)(k:ℕ):powerPayCoeff a p k*a k=runningPowerIncrement a p k*|a k|:=by
  unfold powerPayCoeff
  split_ifs with h
  · rw [abs_of_nonneg h,mul_one]
  · rw [abs_of_neg (lt_of_not_ge h)];ring
lemma runningPowerIncrement_sum (a:ℕ→ℝ)(p:ℝ)(k:ℕ):
    ∑j∈Finset.range (k+1),runningPowerIncrement a p j=(runningAbsMax a k)^(p-1):=by
  induction k with
  | zero=>simp [runningPowerIncrement,runningAbsMax]
  | succ k ih=>rw [Finset.sum_range_succ,ih,runningPowerIncrement];ring

lemma power_increment_tangent {a b p:ℝ}(ha:0≤ a)(hb:a≤ b)(hp:1<p):
    b^p-a^p≤(p/(p-1))*b*(b^(p-1)-a^(p-1)):=by
  have hb0:=ha.trans hb
  have hp0:0<p:=by linarith
  have hpp:0<p-1:=by linarith
  have hY:=Real.young_inequality_of_nonneg hb0 (Real.rpow_nonneg ha (p-1)) (Real.HolderConjugate.conjExponent hp)
  rw [←Real.rpow_mul ha,Real.conjExponent,show (p-1)*(p/(p-1))=p by field_simp] at hY
  have hbPow:b*b^(p-1)=b^p:=by
    calc
      _=b^(1:ℝ)*b^(p-1):=by rw [Real.rpow_one]
      _=b^(1+(p-1)):=(Real.rpow_add_of_nonneg hb0 (by norm_num) hpp.le).symm
      _=_:=by congr 1;ring
  have h1:b*a^(p-1)*p≤ b^p+(p-1)*a^p:=by
    have hh:=(mul_le_mul_of_nonneg_right hY hp0.le)
    field_simp at hh ⊢
    nlinarith
  calc
    _≤(p*b*(b^(p-1)-a^(p-1)))/(p-1):=by
      apply (le_div_iff₀ hpp).2
      conv_rhs=>rw [mul_sub,show p*b*b^(p-1)=p*(b*b^(p-1)) by ring,hbPow]
      nlinarith only [h1]
    _=_:=by ring

lemma runningAbsMax_power_payment (a:ℕ→ℝ){p:ℝ}(hp:1<p)(k:ℕ):
    (runningAbsMax a k)^p≤(p/(p-1))*∑j∈Finset.range (k+1),runningPowerIncrement a p j*|a j|:=by
  have hC:1≤ p/(p-1):=(le_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
  induction k with
  | zero=>
    simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,runningAbsMax,runningPowerIncrement]
    have he:|a 0|^p=|a 0|^(p-1)*|a 0|:=by
      calc
        _=|a 0|^(p-1+1):=by congr 1;ring
        _=|a 0|^(p-1)*|a 0|^(1:ℝ):=Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by norm_num)
        _=_:=by rw [Real.rpow_one]
    rw [he]
    exact le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) hC
  | succ k ih=>
    rw [Finset.sum_range_succ,mul_add]
    by_cases h:|a (k+1)|≤ runningAbsMax a k
    · rw [show runningPowerIncrement a p (k+1)=runningAbsMax a (k+1)^(p-1)-runningAbsMax a k^(p-1) from rfl,
        show runningAbsMax a (k+1)=max (runningAbsMax a k) |a (k+1)| from rfl,max_eq_left h,sub_self,zero_mul,mul_zero,add_zero]
      exact ih
    · have h' := le_of_not_ge h
      rw [show runningPowerIncrement a p (k+1)=runningAbsMax a (k+1)^(p-1)-runningAbsMax a k^(p-1) from rfl,
        show runningAbsMax a (k+1)=max (runningAbsMax a k) |a (k+1)| from rfl,max_eq_right h']
      have hPay:=power_increment_tangent (runningAbsMax_nonneg a k) h' hp
      linarith only [hPay,ih]

lemma powerPayCoeff_prefix_congr {a b:ℕ→ℝ}(p:ℝ)(k:ℕ)(h:∀j≤ k,a j=b j):
    powerPayCoeff a p k=powerPayCoeff b p k:=by
  unfold powerPayCoeff
  rw [h k le_rfl]
  cases k with
  | zero=>simp [runningPowerIncrement,h 0 le_rfl]
  | succ k=>rw [runningPowerIncrement,runningPowerIncrement,runningAbsMax_prefix_congr (k+1) h,
      runningAbsMax_prefix_congr k (fun j hj=>h j (hj.trans (Nat.le_succ _)))]

variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
lemma runningPowerIncrement_measurable (hm:∀k,Measurable (f k))(p:ℝ)(k:ℕ):
    Measurable (fun x=>runningPowerIncrement (fun j=>f j x) p k):=by
  cases k with
  | zero=>exact (hm 0).abs.pow_const _
  | succ k=>exact ((runningAbsMax_measurable hm (k+1)).pow_const _).sub ((runningAbsMax_measurable hm k).pow_const _)
lemma powerPayCoeff_measurable (hm:∀k,Measurable (f k))(p:ℝ)(k:ℕ):
    Measurable (fun x=>powerPayCoeff (fun j=>f j x) p k):=
  (runningPowerIncrement_measurable hm p k).mul (Measurable.ite (measurableSet_le measurable_const (hm k)) measurable_const measurable_const)

lemma integrable_power_of_bounded {g:X→ℝ}(hg:Integrable g μ){M p:ℝ}(hM:∀x,|g x|≤ M)(hM0:0≤ M)(hp:1≤ p):
    Integrable (fun x=>|g x|^p) μ:=by
  apply (hg.abs.const_mul (M^(p-1))).mono' ((hg.abs.aemeasurable.pow_const _).aestronglyMeasurable)
  filter_upwards with x
  change ‖|g x|^p‖≤ M^(p-1)*|g x|
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    _=|g x|^(p-1)*|g x|:=by
      calc
        _=|g x|^(p-1+1):=by congr 1;ring
        _=|g x|^(p-1)*|g x|^(1:ℝ):=Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by norm_num)
        _=_:=by rw [Real.rpow_one]
    _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hM _) (by linarith)) (abs_nonneg _)
end
end R324

end

