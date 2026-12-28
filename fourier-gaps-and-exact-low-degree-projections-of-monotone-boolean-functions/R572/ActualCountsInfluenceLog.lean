module
public import R572.ActualIndicatorProjection
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology Asymptotics
open scoped BigOperators Classical

theorem balanced_low_high {n t:ℕ} {f:BoolFunction n} (hb:balanced f) :
    (∑ S∈Finset.univ.filter (fun S:Finset (Fin n)=>1 ≤ S.card ∧ S.card ≤ t),coeff (signReal f) S^2)
       +highMass f t=1 := by
  rw [←signReal_energy f]
  unfold highMass
  rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases he:S=∅
  · subst S; simp [coeff_empty,mean_signReal_balanced hb]
  · have hp:=Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    by_cases H:S.card ≤ t <;> simp [H,hp,he,show t < S.card↔¬S.card ≤ t by omega]

theorem influence_low_mass_equal {n t:ℕ} (hn:0 < n) {f:BoolFunction n} (hf:Monotone f)
    {J:ℝ} (hJ:0 < J) (he:equalInfluence f J) :
    (∑ S∈Finset.univ.filter (fun S:Finset (Fin n)=>1 ≤ S.card ∧ S.card ≤ t),coeff (signReal f) S^2)
       ≤  (3:ℝ)^(t-1)*J*Real.sqrt (J/n) := by
  have h:=actual_low_mass_bound (t:=t) hf
  have he' : ∀ i:Fin n,influence f i=J/n := he
  simp_rw [he'] at h
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at h
  convert h using 1
  field_simp

theorem eventually_log_rpow_eighth :
    ∀ᶠ n:ℕ in atTop, Real.log n ≤ (n:ℝ)^(1/8:ℝ) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : 0 < (1/8:ℝ))).bound (by norm_num : 0 < (1:ℝ))
  have h' := tendsto_natCast_atTop_atTop.eventually h
  filter_upwards [h'] with n hn
  have hN:0 ≤ (n:ℝ) := by positivity
  have hp:0 ≤ (n:ℝ)^(1/8:ℝ) := by positivity
  have hh : |Real.log n| ≤ (n:ℝ)^(1/8:ℝ) := by
    simp only [Real.norm_eq_abs,one_mul] at hn
    rw [abs_of_nonneg hp] at hn
    exact hn
  exact (le_abs_self _).trans hh

theorem three_power_log_floor {n:ℕ} (hn:1 ≤ n) :
    (3:ℝ)^((⌊Real.log n/(4*Real.log 3)⌋₊:ℕ)-1) ≤ (n:ℝ)^(1/4:ℝ) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hN:0 < (n:ℝ) := by positivity
  let t:ℕ:=⌊Real.log n/(4*Real.log 3)⌋₊
  have hq : 0 ≤ Real.log n/(4*Real.log 3) := div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)
  have hf : (t:ℝ) ≤ Real.log n/(4*Real.log 3) := Nat.floor_le hq
  have ht : ((t-1:ℕ):ℝ) ≤ (t:ℝ) := by exact_mod_cast Nat.sub_le t 1
  have hL:((t-1:ℕ):ℝ)*Real.log 3 ≤  (1/4:ℝ)*Real.log n := by
    have h1 := mul_le_mul_of_nonneg_right (ht.trans hf) hlog3.le
    have he : Real.log n/(4*Real.log 3)*Real.log 3=(1/4:ℝ)*Real.log n := by field_simp
    rwa [he] at h1
  rw [←Real.rpow_natCast,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<3),Real.rpow_def_of_pos hN]
  apply Real.exp_le_exp.mpr
  linarith

theorem low_mass_eventual_small :
    ∃ N:ℕ,2 ≤ N ∧ ∀ n ≥ N,∀ J:ℝ,0 < J → J ≤ Real.log n → 
      (3:ℝ)^((⌊Real.log n/(4*Real.log 3)⌋₊:ℕ)-1)*J*Real.sqrt (J/n) ≤ 1/2 := by
  have hLim : Tendsto (fun n:ℕ=>(n:ℝ)^(-(1/16:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : 0 < (1/16:ℝ))).comp tendsto_natCast_atTop_atTop
  have hSmall : ∀ᶠ n:ℕ in atTop,(n:ℝ)^(-(1/16:ℝ)) ≤ 1/2 :=
    (hLim.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono (fun _ h=>h.le)
  obtain ⟨N,hN⟩:=eventually_atTop.mp (eventually_log_rpow_eighth.and hSmall)
  refine ⟨max N 2,le_max_right _ _,?_⟩
  intro n hn J hJ hLog
  have hN1:1 ≤ n := (by omega : 1 ≤ max N 2).trans hn
  have hNp:0 < (n:ℝ) := by positivity
  have hB:=hN n ((le_max_left _ _).trans hn)
  have hJb:J ≤ (n:ℝ)^(1/8:ℝ) := hLog.trans hB.1
  have hSq : Real.sqrt (J/n) ≤ (n:ℝ)^(-(7/16:ℝ)) := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [Real.sq_sqrt (by positivity),←Real.rpow_mul_natCast hNp.le]
    have he : (n:ℝ)^(1/8:ℝ)/n=(n:ℝ)^(-(7/16:ℝ)*2) := by
      conv_lhs=>arg 2;rw [←Real.rpow_one (n:ℝ)]
      rw [←Real.rpow_sub hNp]
      norm_num
    norm_num only [Nat.cast_ofNat] at *
    rw [←he]
    exact div_le_div_of_nonneg_right hJb hNp.le
  calc
    _ ≤ (n:ℝ)^(1/4:ℝ)*(n:ℝ)^(1/8:ℝ)*(n:ℝ)^(-(7/16:ℝ)) := by
      apply mul_le_mul _ hSq (by positivity) (by positivity)
      exact mul_le_mul (three_power_log_floor hN1) hJb hJ.le (by positivity)
    _=(n:ℝ)^(-(1/16:ℝ)) := by rw [←Real.rpow_add hNp,←Real.rpow_add hNp];norm_num
    _ ≤ _ := hB.2

theorem balanced_equal_influence_log_lower :
    ∃ c:ℝ,0 < c ∧ ∀ n:ℕ,2 ≤ n → ∀ J:ℝ,0 < J → ∀ f:BoolFunction n,Monotone f → balanced f → 
      equalInfluence f J → c*Real.log n ≤ J := by
  obtain ⟨N,hN,hSmall⟩:=low_mass_eventual_small
  have hlog3:0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlogN:0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let c:=min (1/(8*Real.log 3)) (min 1 (1/Real.log N))
  have hc:0 < c := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  refine ⟨c,hc,?_⟩
  intro n hn J hJ f hf hb he
  have hn1:1 ≤ n := by omega
  have hNp:0 < (n:ℝ) := by positivity
  have hlog:0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have htotal:=totalInfluence_equal (by omega : 0 < n) he
  have hJ1:=totalInfluence_ge_one f hb
  rw [htotal] at hJ1
  by_cases hs:n < N
  · have hlogN' : Real.log n ≤ Real.log N := Real.log_le_log hNp (by exact_mod_cast hs.le)
    have hC:c ≤ 1/Real.log N := (min_le_right _ _).trans (min_le_right _ _)
    calc c*Real.log n ≤ c*Real.log N := mul_le_mul_of_nonneg_left hlogN' hc.le
      _ ≤ (1/Real.log N)*Real.log N := mul_le_mul_of_nonneg_right hC hlogN.le
      _=1 := by field_simp
      _ ≤ _ := hJ1
  · by_cases hj:J ≤ Real.log n
    · let t:ℕ:=⌊Real.log n/(4*Real.log 3)⌋₊
      have hB:=influence_low_mass_equal (t:=t) (by omega) hf hJ he
      have hU:=hSmall n (by omega) J hJ hj
      have hV:=balanced_low_high (t:=t) hb
      have hVhalf:1/2 ≤ highMass f t := by linarith [hB.trans hU]
      have hU' := highMass_influence (d:=t) f
      rw [htotal] at hU'
      have hT : (((t+1:ℕ):ℝ)/2) ≤ J := by
        have hh:=mul_le_mul_of_nonneg_left hVhalf (show 0 ≤ ((t+1:ℕ):ℝ) by positivity)
        linarith
      have hFloor : Real.log n/(4*Real.log 3) ≤ ((t+1:ℕ):ℝ) := by
        rw [Nat.cast_add,Nat.cast_one]
        exact (Nat.lt_floor_add_one _).le
      have hC:c ≤ 1/(8*Real.log 3) := min_le_left _ _
      calc c*Real.log n ≤ (1/(8*Real.log 3))*Real.log n := mul_le_mul_of_nonneg_right hC hlog
        _= (Real.log n/(4*Real.log 3))/2 := by ring
        _ ≤ _ := (div_le_div_of_nonneg_right hFloor (by norm_num)).trans hT
    · have hC:c ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have :=mul_le_mul_of_nonneg_right hC hlog
      linarith

theorem actual_counts_necessary :
    ∃ c C:ℝ,0 < c ∧ 0 < C ∧ ∀ n d:ℕ,2 ≤ n → 1 ≤ d → ∀ J:ℝ,0 < J → ∀ f:BoolFunction n,
    Monotone f → balanced f → equalInfluence f J → gap f d → 
    c*((d:ℝ)+Real.log n) ≤ J ∧ J ≤ C*Real.sqrt ((n:ℝ)/d) := by
  obtain ⟨k,hk,hLog⟩:=balanced_equal_influence_log_lower
  let c:=min k (1/12:ℝ)/2
  refine ⟨c,3,by unfold c;positivity,by norm_num,?_⟩
  intro n d hn hd J hJ f hf hb he hg
  refine ⟨?_,balanced_equal_influence_upper hn hd hJ hf hb he hg⟩
  have h1:=hLog n hn J hJ f hf hb he
  have h2:=balanced_equal_influence_degree_lower hn hd hJ hf hb he hg
  have hlog:0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hL:=mul_le_mul_of_nonneg_right (min_le_left k (1/12:ℝ)) hlog
  have hD:=mul_le_mul_of_nonneg_right (min_le_right k (1/12:ℝ)) (show 0 ≤ (d:ℝ) by positivity)
  unfold c
  linarith
end R572
