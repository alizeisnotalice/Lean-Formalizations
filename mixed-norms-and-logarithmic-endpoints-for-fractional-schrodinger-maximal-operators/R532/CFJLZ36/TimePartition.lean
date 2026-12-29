module
public import R532.CFJLZ36.TimeStrata
public import R532.CFJLZ36.LowAdjoint

@[expose] public section
namespace R532.CFJLZ36
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000

theorem timeCell_exists {T:ℝ→ℝ}{y:ℝ}(hT:|T y| ≤1)(hT0:0< |T y|):
    ∃h:ℕ,y∈timeCell T h:=by
  let u:=|T y|
  have hu:0<u:=hT0
  have h' : ∃h:ℕ,(2:ℝ)^(-(h:ℝ)-1)<u:=by
    obtain ⟨k,hk⟩:=pow_unbounded_of_one_lt (1/u) (show (1:ℝ)<2 by norm_num)
    refine ⟨k,?_⟩
    rw [show -(k:ℝ)-1= -((k:ℝ)+1) by ring,Real.rpow_neg (by norm_num:0≤(2:ℝ)),Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_natCast,Real.rpow_one]
    have hh:(1/u)<(2:ℝ)^k*2:=hk.trans_le (by linarith [pow_nonneg (by norm_num:0≤(2:ℝ)) k])
    have hP:0<(2:ℝ)^k*2:=by positivity
    rw [←one_div]
    exact (div_lt_iff₀ hP).2 (by have H:1<(2:ℝ)^k*2*u:=(div_lt_iff₀ hu).mp hh; nlinarith)
  let h:=Nat.find h'
  refine ⟨h,Nat.find_spec h',?_⟩
  by_cases hn:h=0
  · rw [hn,Nat.cast_zero,neg_zero,Real.rpow_zero];exact hT
  · have hp:¬(2:ℝ)^(-((h-1:ℕ):ℝ)-1)<u:=Nat.find_min h' (by omega:h-1<h)
    have he:-((h-1:ℕ):ℝ)-1=-(h:ℝ):=by rw [Nat.cast_sub (by omega:1≤h)];norm_num
    rw [he] at hp
    exact le_of_not_gt hp

theorem timeCell_disjoint (T:ℝ→ℝ){h k:ℕ}(hh:h≠k):Disjoint (timeCell T h) (timeCell T k):=by
  rw [Set.disjoint_left]
  intro y hy hy'
  rcases lt_or_gt_of_ne hh with hlt|hlt
  · have H:((h:ℝ)+1)≤(k:ℝ):=by exact_mod_cast (show h+1≤k by omega)
    have hb:(2:ℝ)^(-(k:ℝ))≤2^(-(h:ℝ)-1):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact (not_lt_of_ge (hy'.2.trans hb)) hy.1
  · have H:((k:ℝ)+1)≤(h:ℝ):=by exact_mod_cast (show k+1≤h by omega)
    have hb:(2:ℝ)^(-(h:ℝ))≤2^(-(k:ℝ)-1):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact (not_lt_of_ge (hy.2.trans hb)) hy'.1

def highTimes (α:ℝ)(j:ℕ):Finset ℕ:=(Finset.range (j+1)).filter (fun h=>(h:ℝ)<(j:ℝ)*α)

def lowTimeCell (α:ℝ)(j:ℕ)(T:ℝ→ℝ):Set ℝ:=(⋃h∈highTimes α j,timeCell T h)ᶜ

theorem lowTimeCell_measurable (α:ℝ)(j:ℕ){T:ℝ→ℝ}(hT:Measurable T):
    MeasurableSet (lowTimeCell α j T):=
  (MeasurableSet.biUnion (highTimes α j).countable_toSet (fun h _=>timeCell_measurable hT h)).compl

theorem lowTimeCell_small {α:ℝ}(hα:0<α)(hα1:α<1){j:ℕ}{T:ℝ→ℝ}{y:ℝ}(hT:|T y| ≤1)(hy:y∈lowTimeCell α j T):
    (freqN j)^α*|T y| ≤1:=by
  by_cases hz:|T y|=0
  · simp [hz]
  obtain ⟨h,hh⟩:=timeCell_exists hT (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz))
  have hH:(j:ℝ)*α≤(h:ℝ):=by
    by_contra! hno
    have hlt:(h:ℝ)<(j:ℝ):=hno.trans_le (mul_le_of_le_one_right (Nat.cast_nonneg j) hα1.le)
    have hh':h∈highTimes α j:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by exact_mod_cast (show (h:ℝ)<(j:ℝ)+1 by linarith)),hno⟩
    apply hy
    exact mem_iUnion.mpr ⟨h,mem_iUnion.mpr ⟨hh',hh⟩⟩
  have hT':|T y| ≤(2:ℝ)^(-(h:ℝ)):=hh.2
  have hB:(2:ℝ)^(-(h:ℝ))≤2^(-(j:ℝ)*α):=Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  refine (mul_le_mul_of_nonneg_left (hT'.trans hB) (Real.rpow_nonneg (zero_le_one.trans (freqN_ge_one j)) _)).trans_eq ?_
  unfold freqN
  rw [←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),←Real.rpow_add (by norm_num:0<(2:ℝ)),show (j:ℝ)*α+(-(j:ℝ)*α)=0 by ring,Real.rpow_zero]

theorem time_decomposition {α:ℝ}(j:ℕ)(T:ℝ→ℝ)(g:ℝ→ℂ)(y:ℝ):
    g y=(lowTimeCell α j T).indicator g y+
      ∑h∈highTimes α j,(timeCell T h).indicator g y:=by
  by_cases h:y∈lowTimeCell α j T
  · rw [indicator_of_mem h]
    have hh:∀i∈highTimes α j,y∉timeCell T i:=by
      intro i hi hy
      exact h (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hy⟩⟩)
    have H:(∑i∈highTimes α j,(timeCell T i).indicator g y)=0:=
      Finset.sum_eq_zero (fun i hi=>indicator_of_notMem (hh i hi) _)
    rw [H,add_zero]
  · rw [indicator_of_notMem h,zero_add]
    have hh: y∈⋃k∈highTimes α j,timeCell T k:=by simpa [lowTimeCell] using h
    obtain ⟨i,hi⟩:=mem_iUnion.mp hh
    obtain ⟨hI,hy⟩:=mem_iUnion.mp hi
    rw [Finset.sum_eq_single_of_mem i hI (fun k hk he=>indicator_of_notMem
      (fun hy'=>Set.disjoint_left.mp (timeCell_disjoint T he) hy' hy) _),indicator_of_mem hy]

theorem annulusAdj_time_split {α s:ℝ}(hα:0<α)(hα1:α<1)(hs:0<s)
    (j:ℕ){T:ℝ→ℝ}(hT:Measurable T){g:ℝ→ℂ}(hg:Measurable g)(hI:Integrable g)(x:ℝ):
    annulusAdj α s s (freqN j) T g x=
      annulusAdj α s s (freqN j) T ((lowTimeCell α j T).indicator g) x+
      ∑h∈highTimes α j,annulusAdj α s s (freqN j) T ((timeCell T h).indicator g) x:=by
  let N:=freqN j
  have hN:1≤N:=freqN_ge_one j
  let F:=fun y=>annulusKernel α s N (-T y) (x-y)
  have hSmall:Integrable (fun y=>F y*((lowTimeCell α j T).indicator g y)):=
    annulusAdj_integrable hα hα1 hs hN hT (hg.indicator (lowTimeCell_measurable α j hT))
      (hI.indicator (lowTimeCell_measurable α j hT)) x
  have hLarge:∀h:ℕ,Integrable (fun y=>F y*((timeCell T h).indicator g y)):=
    fun h=>annulusAdj_integrable hα hα1 hs hN hT (hg.indicator (timeCell_measurable hT h))
      (hI.indicator (timeCell_measurable hT h)) x
  unfold annulusAdj
  rw [sub_self,Real.rpow_zero,Complex.ofReal_one,one_mul,one_mul]
  simp only [one_mul]
  change (∫y,F y*g y)=(∫y,F y*((lowTimeCell α j T).indicator g y))+
    ∑h∈highTimes α j,∫y,F y*((timeCell T h).indicator g y)
  rw [←integral_finsetSum _ (fun h _=>hLarge h),←integral_add hSmall (integrable_finsetSum _ (fun h _=>hLarge h))]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [←Finset.mul_sum,←mul_add,←time_decomposition]

end
end R532.CFJLZ36
