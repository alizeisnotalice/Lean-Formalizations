module

public import R339.ActualRetained
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! ## R339.ActualSpread -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def singularScales {D:ℕ}(Θ:Set (Param D))(x:Param D)(j:ℕ)(β:ℝ):Finset ℕ:=
  (Finset.range (j+1)).filter fun i=>actualSingular Θ x (dyScale i) β

lemma spreadBeta_pos {D B M:ℕ}(hD:0<D)(hB:0<B):0< spreadBeta D B M:=by
  unfold spreadBeta geomBeta dyScale scaleBudgetK
  have hL:1<(2:ℝ)^D:=one_lt_pow₀ (by norm_num) hD.ne'
  have hp:0<1-((2:ℝ)^D)⁻¹:=sub_pos.mpr (inv_lt_one_of_one_lt₀ hL)
  have hp1:1-((2:ℝ)^D)⁻¹<1:=sub_lt_self _ (by positivity)
  have hlog:0< -Real.log (1-((2:ℝ)^D)⁻¹):=neg_pos.mpr (Real.log_neg hp hp1)
  have hden:0<Real.log 2*((B*(M+1):ℕ):ℝ):=mul_pos (Real.log_pos (by norm_num)) (by exact_mod_cast Nat.mul_pos hB (Nat.succ_pos M))
  exact lt_min (by positivity) (lt_min (div_pos hlog hden) (by norm_num))
lemma spreadBeta_le_geom(D B M:ℕ):spreadBeta D B M ≤ geomBeta D B M:=min_le_left _ _
lemma spreadBeta_le_rate(D B M:ℕ):spreadBeta D B M ≤ (-Real.log (1-((2:ℝ)^D)⁻¹))/(Real.log 2*(scaleBudgetK B M:ℝ)):=
  (min_le_right _ _).trans (min_le_left _ _)

lemma actual_scale_marks {D B:ℕ}(hB:3 ≤ B)(m:ℕ→ℕ)(hm:∀j,1 ≤ m j)(hm_mono:Monotone m)
    (N:ℕ)(Θ:Set (Param D))(ω:Paths D):
    let n:=fun a=>activeLevel B m (a+1)
    let hn:StrictMono n:=(activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)
    let A:=prefixCount n hn N
    let M:=m (B*N)
    (singularScales Θ (digitPoint (2^B) n ω) (B*N) (spreadBeta D B M)).card ≤ 
      scaleBudgetH D B M+scaleBudgetK B M*treeMarks (retained (2^B) n Θ A) (pathRestrict A ω):=by
  dsimp only
  let n:=fun a=>activeLevel B m (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)
  let A:=prefixCount n hn N
  let M:=m (B*N)
  let T:=retained (2^B) n Θ A
  let w:=pathRestrict A ω
  let S:=singularScales Θ (digitPoint (2^B) n ω) (B*N) (spreadBeta D B M)
  let early:=S.filter fun i=>singularDepth D B i ≤ N-M
  let late:=S.filter fun i=>N-M< singularDepth D B i
  have hSplit:S.card=early.card+late.card:=by
    unfold early late
    simpa only [not_le] using (Finset.card_filter_add_card_filter_not (s:=S)
      (fun i=>singularDepth D B i ≤ N-M)).symm
  have hLate:late.card ≤ scaleBudgetH D B M:=by
    apply (Finset.card_le_card (show late⊆(Finset.range (B*N+1)).filter (fun i=>N-M< singularDepth D B i) from ?_)).trans
      (depth_late_count D B M N (by omega))
    intro i hi
    have H:=Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H.1).1,H.2⟩
  have hb:8 ≤ 2^B:=by exact (show 8=2^3 by norm_num).le.trans (Nat.pow_le_pow_right (by norm_num) hB)
  have hNext:∀i∈early, n (prefixCount n hn (singularDepth D B i)) ≤ N :=by
    intro i hi
    have hh:singularDepth D B i ≤ N-M:=(Finset.mem_filter.mp hi).2
    have H:=nextActive_le hm hm_mono (j:=B*N) (N:=N) (h:=singularDepth D B i) le_rfl (hh.trans (Nat.sub_le _ _))
    have hM: M ≤ N:=by
      apply le_of_not_gt
      intro h
      have hzero:N-M=0:=Nat.sub_eq_zero_of_le h.le
      rw [hzero] at hh
      have hd:0< singularDepth D B i:=Nat.succ_pos _
      exact not_le_of_gt hd hh
    change n (prefixCount n hn (singularDepth D B i)) ≤ N
    change n (prefixCount n hn (singularDepth D B i)) ≤ singularDepth D B i+M at H
    exact H.trans (Nat.add_le_of_le_sub hM hh)
  have hIn:∀i∈early,prefixCount n hn (singularDepth D B i)<A:=by
    intro i hi
    apply lt_of_not_ge
    intro h
    exact (Nat.not_le_of_lt (prefixCount_spec n hn N)) ((hn.monotone h).trans (hNext i hi))
  have hEarly:early.card ≤ scaleBudgetK B M*treeMarks T w:=by
    by_cases hA:0<A
    · let f:ℕ→Fin A:=fun i=> if hi:prefixCount n hn (singularDepth D B i)<A then ⟨_,hi⟩ else ⟨0,hA⟩
      have hf:∀i∈early,(f i).val=prefixCount n hn (singularDepth D B i):=fun i hi=>by simp [f,hIn i hi]
      apply charge_budget T w early f
      · intro i hi
        apply retained_mark
        have hDepth:singularDepth D B i<n (f i).val:=by rw [hf i hi];exact prefixCount_spec n hn _
        have hBall:=depth_inside_ball D B i (by omega)
        have hBeta:spreadBeta D B M*dyScale i ≤ (baseInv (2^B))^(n (f i).val):=by
          apply (mul_le_mul_of_nonneg_right (spreadBeta_le_geom D B M) (by unfold dyScale;positivity)).trans
          apply beta_le_child_scale D B i M _ (by omega)
          rw [hf i hi]
          exact nextActive_le hm hm_mono (j:=B*N) (N:=N) (h:=singularDepth D B i) le_rfl
            ((Finset.mem_filter.mp hi).2.trans (Nat.sub_le _ _))
        have hSing:actualSingular Θ (digitPoint (2^B) n ω) (dyScale i) (spreadBeta D B M):=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        exact actual_missing_child hb n hn Θ ω hDepth hBall hBeta hSing
      · intro a
        apply depth_fiber_count D B M (n a.val) (by omega)
        intro i hi
        have hi':i∈early:=(Finset.mem_filter.mp hi).1
        have he: f i=a:=(Finset.mem_filter.mp hi).2
        have hEq: a.val=prefixCount n hn (singularDepth D B i):=by rw [←he,hf i hi']
        rw [hEq]
        exact ⟨prefixCount_spec n hn _,nextActive_le hm hm_mono (j:=B*N) (N:=N) (h:=singularDepth D B i) le_rfl
          ((Finset.mem_filter.mp hi').2.trans (Nat.sub_le _ _))⟩
    · have he:early=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun i hi=>hA (Nat.zero_lt_of_lt (hIn i hi))
      simp [he]
  change S.card ≤ scaleBudgetH D B M+scaleBudgetK B M*treeMarks T w
  omega

end
end R339.Actual

end

/-! ## R339.ActualSpreadMass -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

lemma spread_mass_rate {D B M ℓ s:ℕ}(hD:0<D)(hB:0<B)
    (h:ℓ ≤ scaleBudgetH D B M+scaleBudgetK B M*s):
    (1-((2:ℝ)^D)⁻¹)^s ≤ spreadConst D B M*(2:ℝ)^(-spreadBeta D B M*(ℓ:ℝ)):=by
  let p:=1-((2:ℝ)^D)⁻¹
  let β:=spreadBeta D B M
  let K:ℝ:=scaleBudgetK B M
  let H:ℝ:=scaleBudgetH D B M
  have hL:1<(2:ℝ)^D:=one_lt_pow₀ (by norm_num) hD.ne'
  have hp:0<p:=sub_pos.mpr (inv_lt_one_of_one_lt₀ hL)
  have hβ:0<β:=spreadBeta_pos hD hB
  have hK:0<K:=by unfold K scaleBudgetK; exact_mod_cast Nat.mul_pos hB (Nat.succ_pos M)
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hRate:β*(Real.log 2*K) ≤ -Real.log p:=
    (le_div_iff₀ (mul_pos hlog hK)).mp (spreadBeta_le_rate D B M)
  have hh:(ℓ:ℝ) ≤ H+K*(s:ℝ):=by unfold H K;exact_mod_cast h
  have h1:β*Real.log 2*((ℓ:ℝ)-H) ≤ β*Real.log 2*K*(s:ℝ):=by nlinarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hβ.le hlog.le)]
  have h2:β*Real.log 2*K*(s:ℝ) ≤ -Real.log p*(s:ℝ):=by
    rw [mul_assoc β (Real.log 2) K]
    exact mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg _)
  have hExp:(s:ℝ)*Real.log p ≤ (β*H-β*(ℓ:ℝ))*Real.log 2:=by nlinarith [h1,h2]
  change p^s≤(2:ℝ)^(β*H)*(2:ℝ)^(-β*(ℓ:ℝ))
  rw [←Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_def_of_pos (by norm_num:0<(2:ℝ)),
     ←Real.exp_log (pow_pos hp s),Real.log_pow]
  apply Real.exp_le_exp.mpr
  nlinarith [hExp]

/-- Actual geometric spread-out theorem for the compact product-digit law.
All missing-child events charged to genuine prefixes; arbitrary Borel
subset, all singular dyadic radii through the base-b scale B*N. -/
theorem actual_spread_mass {D B:ℕ}(hD:0<D)(hB:3≤B)(m:ℕ→ℕ)(hm:∀j,1 ≤ m j)(hmono:Monotone m)
    (N ℓ:ℕ)(Θ:Set (Param D))(hΘ:MeasurableSet Θ)
    (hSing:∀x∈Θ,ℓ≤(singularScales Θ x (B*N) (spreadBeta D B (m (B*N)))).card):
    digitLaw (2^B) (fun a=>activeLevel B m (a+1)) Θ ≤
      ENNReal.ofReal (spreadConst D B (m (B*N))*(2:ℝ)^(-spreadBeta D B (m (B*N))*(ℓ:ℝ))):=by
  let n:=fun a=>activeLevel B m (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)
  let M:=m (B*N)
  let A:=prefixCount n hn N
  let T:=retained (2^B) n Θ A
  have hb:8≤2^B:=by exact (show 8=2^3 by norm_num).le.trans (Nat.pow_le_pow_right (by norm_num) hB)
  have hMass:=retained_measure_le (by omega:5≤2^B) n hn Θ hΘ N
  change digitLaw (2^B) n Θ ≤ _ 
  refine hMass.trans ?_
  change (T.card:ℝ≥0∞)*(((2:ℝ≥0∞)^D)⁻¹)^A ≤ _
  by_cases hT:T.Nonempty
  · obtain ⟨w,hw,hmin⟩:=Finset.exists_min_image T (treeMarks T) hT
    let s:=treeMarks T w
    obtain ⟨ω,hω,he⟩:=retained_mem.mp hw
    have hMarks:=actual_scale_marks hB m hm hmono N Θ ω
    change (singularScales Θ (digitPoint (2^B) n ω) (B*N) (spreadBeta D B M)).card ≤
      scaleBudgetH D B M+scaleBudgetK B M*treeMarks T (pathRestrict A ω) at hMarks
    rw [he] at hMarks
    have hℓ:= (hSing (digitPoint (2^B) n ω) hω).trans hMarks
    have hL:2≤Fintype.card (Word D):=by simp [Word,Fintype.card_fun]; exact (show 2=2^1 by norm_num).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hC:=actual_branching_card hL T hmin
    have hFac:(Fintype.card (Word D):ℝ)=(2:ℝ)^D:=by simp [Word,Fintype.card_fun]
    rw [hFac] at hC
    have hp:0<((2:ℝ)^D):=by positivity
    have hR: (T.card:ℝ)*(((2:ℝ)^D)⁻¹)^A ≤ (1-((2:ℝ)^D)⁻¹)^s :=by
      have hh:=mul_le_mul_of_nonneg_right hC (pow_nonneg (inv_nonneg.mpr hp.le) A)
      refine hh.trans_eq ?_
      change ((2:ℝ)^D)^A*(1-((2:ℝ)^D)⁻¹)^s*(((2:ℝ)^D)⁻¹)^A=(1-((2:ℝ)^D)⁻¹)^s
      simp only [inv_pow]
      field_simp [hp.ne'] <;> ring
    have hRate:= spread_mass_rate hD (by omega:0<B) hℓ
    have hFin: (T.card:ℝ≥0∞)*(((2:ℝ≥0∞)^D)⁻¹)^A ≠ ⊤:=ENNReal.mul_ne_top (by simp)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero D (by norm_num))))
    apply (ENNReal.toReal_le_toReal hFin ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_pow]
    norm_num only [ENNReal.toReal_ofNat]
    rw [ENNReal.toReal_ofReal (by unfold spreadConst;positivity)]
    exact hR.trans hRate
  · have hEmpty:T=∅:=Finset.not_nonempty_iff_eq_empty.mp hT
    simp [hEmpty]

end
end R339.Actual

end

/-! ## R339.ActualSpreadSubfamily -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def cellUnion {D:ℕ}(b N:ℕ)(T:Finset (Fin D→ℕ)):Set (Param D):=⋃u∈T,baseCell b N u
def positiveCells {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)(U:Set (Param D)):Finset (Fin D→ℕ):=
    (baseFamily b n hn N).filter fun u=>0<digitLaw b n (baseCell b N u∩U)

lemma cellUnion_measurable {D:ℕ}(b N:ℕ)(T:Finset (Fin D→ℕ)):MeasurableSet (cellUnion b N T):=
    MeasurableSet.biUnion T.countable_toSet (fun u _=>baseCell_measurable b N u)

lemma actual_support_mass_inter {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(U:Set (Param D)):
    digitLaw b n (U∩digitSupport b n)=digitLaw b n U:=by
  haveI:=digitLaw_probability (D:=D) hb n hn
  have hNull:digitLaw (D:=D) b n (digitSupport b n)ᶜ=0:=by
    rw [measure_compl (digitSupport_compact hb n hn).measurableSet (by simp),measure_univ,digitSupport_full hb n hn,tsub_self]
  exact measure_inter_conull hNull

lemma actual_positive_cells_mass {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)(U:Set (Param D)):
    digitLaw b n U≤ (digitLaw b n (cellUnion b N (positiveCells b n hn N U))):=by
  let F:=baseFamily (D:=D) b n hn N
  let T:=positiveCells b n hn N U
  have hSupp:=baseFamily_cover (D:=D) (by omega:4≤b) n hn N
  have hSub:U∩digitSupport b n⊆⋃u∈F,(baseCell b N u∩U):=by
    intro x hx
    obtain ⟨u,hu⟩:=mem_iUnion.mp (hSupp hx.2)
    obtain ⟨hu1,hu2⟩:=mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu1,hu2,hx.1⟩⟩
  rw [←actual_support_mass_inter (by omega:4≤b) n hn U]
  refine (measure_mono hSub).trans ?_
  refine (measure_biUnion_finset_le _ _).trans ?_
  have he:∑u∈F,digitLaw b n (baseCell b N u∩U)=∑u∈T,digitLaw b n (baseCell b N u∩U):=by
    symm
    apply Finset.sum_subset (show T⊆F from Finset.filter_subset _ _)
    intro u hu hnot
    have h:¬0<digitLaw b n (baseCell b N u∩U):=fun h=>hnot (Finset.mem_filter.mpr ⟨hu,h⟩)
    exact le_antisymm (le_of_not_gt h) (zero_le)
  rw [he]
  unfold cellUnion
  rw [measure_biUnion_finset (fun u hu v hv hne=>baseCell_disjoint (by omega:4≤b) hne)
    (fun u _=>baseCell_measurable _ _ _)]
  exact Finset.sum_le_sum (fun u _=>measure_mono Set.inter_subset_left)

lemma actual_measure_subfamily_ratio {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)
    (T:Finset (Fin D→ℕ))(hT:T⊆baseFamily b n hn N):
    (digitLaw b n (cellUnion b N T)).toReal=(T.card:ℝ)/(baseFamily (D:=D) b n hn N).card:=by
  rw [cellUnion,baseFamily_measure hb n hn N hT,ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,
    ENNReal.toReal_inv,ENNReal.toReal_pow,ENNReal.toReal_ofNat,baseFamily_card hb n hn N]
  push_cast
  rw [inv_pow,div_eq_mul_inv]

/-- Actual relative-cardinality consequence after restricting to any
positive mass set. The subfamily need only have singular scales at
its own points. The exact equal cylinder masses give the ratio. -/
theorem actual_spread_subfamily {D B:ℕ}(hD:0<D)(hB:3≤B)(m:ℕ→ℕ)(hm:∀j,1 ≤ m j)(hmono:Monotone m)
    (N ℓ:ℕ)(U:Set (Param D))
    (hU:0<digitLaw (2^B) (fun a=>activeLevel B m (a+1)) U)
    (T:Finset (Fin D→ℕ))
    (hT:T⊆positiveCells (2^B) (fun a=>activeLevel B m (a+1))
      ((activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)) N U)
    (hSing:∀x∈cellUnion (2^B) N T,ℓ≤ (singularScales (cellUnion (2^B) N T) x (B*N)
      (spreadBeta D B (m (B*N)))).card):
    (T.card:ℝ)/(positiveCells (2^B) (fun a=>activeLevel B m (a+1))
      ((activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)) N U).card≤
      (spreadConst D B (m (B*N))/(digitLaw (2^B) (fun a=>activeLevel B m (a+1)) U).toReal)*
        (2:ℝ)^(-spreadBeta D B (m (B*N))*(ℓ:ℝ)):=by
  let n:=fun a=>activeLevel B m (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)
  let F:=baseFamily (D:=D) (2^B) n hn N
  let P:=positiveCells (2^B) n hn N U
  let μ:=digitLaw (D:=D) (2^B) n
  have hb:5≤2^B:=(show 5≤2^3 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) hB)
  haveI:IsProbabilityMeasure μ:=digitLaw_probability (by omega:4≤2^B) n hn
  have hUF:U=U:=rfl
  have hP:P⊆F:=Finset.filter_subset _ _
  have hT':T⊆F:=hT.trans hP
  have hMuP:=actual_positive_cells_mass hb n hn N U
  have H1:= (ENNReal.toReal_le_toReal (measure_ne_top μ U) (measure_ne_top μ _)).mpr hMuP
  change (μ U).toReal ≤ _ at H1
  rw [actual_measure_subfamily_ratio hb n hn N P hP] at H1
  have hMass:=actual_spread_mass hD hB m hm hmono N ℓ (cellUnion (2^B) N T)
    (cellUnion_measurable _ _ _) hSing
  have H2:= (ENNReal.toReal_le_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hMass
  rw [actual_measure_subfamily_ratio hb n hn N T hT',ENNReal.toReal_ofReal (by unfold spreadConst;positivity)] at H2
  have hμ:0<(μ U).toReal:=ENNReal.toReal_pos hU.ne' (measure_ne_top μ U)
  have hF:0<(F.card:ℝ):=by
    unfold F
    rw [baseFamily_card hb n hn N]
    positivity
  have hPc:0<(P.card:ℝ):=by
    by_contra! h
    have hp:(P.card:ℝ)=0:=le_antisymm h (Nat.cast_nonneg _)
    change (μ U).toReal≤ (P.card:ℝ)/(F.card:ℝ) at H1
    rw [hp,zero_div] at H1
    linarith
  change (T.card:ℝ)/(P.card:ℝ)≤ (spreadConst D B (m (B*N))/(μ U).toReal)*(2:ℝ)^(-spreadBeta D B (m (B*N))*(ℓ:ℝ))
  change (μ U).toReal≤ (P.card:ℝ)/(F.card:ℝ) at H1
  change (T.card:ℝ)/(F.card:ℝ)≤ _ at H2
  have hPos:0≤ (T.card:ℝ)/(F.card:ℝ):=by positivity
  have hRatio:0<(P.card:ℝ)/(F.card:ℝ):=div_pos hPc hF
  calc
    (T.card:ℝ)/(P.card:ℝ)=((T.card:ℝ)/(F.card:ℝ))/((P.card:ℝ)/(F.card:ℝ)):=by field_simp [hF.ne',hPc.ne']
    _≤ ((T.card:ℝ)/(F.card:ℝ))/(μ U).toReal:=div_le_div_of_nonneg_left hPos hμ H1
    _≤ _ :=by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right H2 hμ.le

end
end R339.Actual

end

/-! ## R339.ActualHighMass -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 2500000

def lowerMeasureDim {X:Type*}[EMetricSpace X][MeasurableSpace X](μ:Measure X):ℝ≥0∞:=
    ⨅ (F:Set X) (_:MeasurableSet F) (_:0<μ F),dimH F

lemma lowerMeasureDim_le {X:Type*}[EMetricSpace X][MeasurableSpace X](μ:Measure X)
    {F:Set X}(hm:MeasurableSet F)(hF:0<μ F):lowerMeasureDim μ≤dimH F:=
  iInf_le_of_le F (iInf_le_of_le hm (iInf_le _ hF))

def highMass {D:ℕ}(σ:Measure (Param D))(t:ℝ)(j:ℕ):Set (Param D):=
    {x|ENNReal.ofReal ((dyScale j)^t)<σ (ball x (dyScale j))}

lemma highMass_measurable {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:ℝ)(j:ℕ):
    MeasurableSet (highMass σ t j):=by
  let E:Set (Param D×Param D):={p| dist p.2 p.1<dyScale j}
  have hE:MeasurableSet E:=((continuous_snd.dist continuous_fst).isOpen_preimage _ isOpen_Iio).measurableSet
  have h:=measurable_measure_prodMk_left (ν:=σ) hE
  change Measurable (fun x:Param D=>σ (Prod.mk x ⁻¹' E)) at h
  have hEq:(fun x:Param D=>σ (Prod.mk x ⁻¹' E))=(fun x=>σ (ball x (dyScale j))):=rfl
  rw [hEq] at h
  exact measurableSet_lt measurable_const h

lemma highMass_cover {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:ℝ)(j:ℕ):
    ∃T:Finset (Param D),(highMass σ t j⊆⋃x∈T,ball x (2*dyScale j)) ∧
      (T.card:ℝ≥0∞)*ENNReal.ofReal ((dyScale j)^t)≤σ Set.univ:=by
  let r:=dyScale j
  have hr:0<r:=by unfold r dyScale;positivity
  let A:=highMass σ t j
  obtain ⟨W,hW,hDis,hHit⟩:=Vitali.exists_disjoint_subfamily_covering_enlargement
    (fun x:Param D=>ball x r) A (fun _=>r) 2 (by norm_num)
    (fun _ _=>hr.le) r (fun _ _=>le_rfl) (fun x _=>⟨x,mem_ball_self hr⟩)
  have hDis':Pairwise (fun x y:W=>Disjoint (ball x.val r) (ball y.val r)):=fun x y hxy=>
    hDis x.property y.property (fun h=>hxy (Subtype.ext h))
  have hPos:0<ENNReal.ofReal (r^t):=ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)
  have hFinite:=Measure.finite_const_le_meas_of_disjoint_iUnion σ hPos
    (fun x:W=>measurableSet_ball (x:=x.val) (ε:=r)) hDis' (measure_ne_top σ _)
  have hAll:{x:W|ENNReal.ofReal (r^t)≤σ (ball x.val r)}=univ:=by
    ext x
    simp only [mem_setOf_eq,mem_univ,iff_true]
    exact (hW x.property).le
  rw [hAll] at hFinite
  haveI:Finite W:=Set.finite_univ_iff.mp hFinite
  have hWF:W.Finite:=Set.toFinite W
  let T:=hWF.toFinset
  have hTW:(T:Set (Param D))=W:=Set.Finite.coe_toFinset _
  refine ⟨T,?_ ,?_⟩
  · intro x hx
    obtain ⟨y,hy,⟨z,hz1,hz2⟩,_⟩:=hHit x hx
    have hdist:dist x y<2*r:=by
      have h1:dist x z<r:=by rw [dist_comm];exact hz1
      linarith [dist_triangle x z y,show dist z y<r from hz2]
    exact mem_iUnion.mpr ⟨y,mem_iUnion.mpr ⟨by rw [←hTW] at hy;exact hy,hdist⟩⟩
  calc
    (T.card:ℝ≥0∞)*ENNReal.ofReal (r^t)=∑x∈T,ENNReal.ofReal (r^t):=by simp [nsmul_eq_mul]
    _≤∑x∈T,σ (ball x r):=Finset.sum_le_sum fun x hx=>(hW (by rw [←hTW];exact hx)).le
    _=σ (⋃x∈T,ball x r):=(measure_biUnion_finset (fun x hx y hy hxy=>hDis (by rw [←hTW];exact hx) (by rw [←hTW];exact hy) hxy) (fun _ _=>measurableSet_ball)).symm
    _≤σ univ:=measure_mono (subset_univ _)

end
end R339.Actual

end

/-! ## R339.ActualHighMassDim -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def highMassLimsup {D:ℕ}(σ:Measure (Param D))(t:ℝ):Set (Param D):=
    ⋂J:ℕ,⋃j:ℕ,highMass σ t (J+j)
lemma highMassLimsup_measurable {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:ℝ):
    MeasurableSet (highMassLimsup σ t):=
    MeasurableSet.iInter fun J=>MeasurableSet.iUnion fun j=>highMass_measurable σ t (J+j)
lemma dyScale_pos (j:ℕ):0<dyScale j:=by unfold dyScale;positivity
lemma dyScale_le (j k:ℕ)(h:j≤k):dyScale k≤dyScale j:=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
lemma dyScale_mul (j k:ℕ):dyScale (j+k)=dyScale j*dyScale k:=by unfold dyScale;rw [pow_add]
lemma dyScale_rpow (j:ℕ)(s:ℝ):(ENNReal.ofReal (dyScale j))^s=((ENNReal.ofReal ((2:ℝ)⁻¹))^s)^j:=by
  rw [dyScale,ENNReal.ofReal_pow (by positivity),←ENNReal.rpow_natCast_mul, mul_comm,
    ENNReal.rpow_mul,ENNReal.rpow_natCast]
lemma diam_ball_two {D:ℕ}(x:Param D)(r:ℝ)(hr:0≤r):Metric.ediam (ball x (2*r))≤ENNReal.ofReal (4*r):=by
  apply Metric.ediam_le
  intro y hy z hz
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have hy':dist y x<2*r:=hy
  have hz':dist x z<2*r:=by rw [dist_comm];exact hz
  linarith [dist_triangle y x z]

lemma actual_highMass_dim {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:NNReal):
    dimH (highMassLimsup σ t)≤(t:ℝ≥0∞):=by
  apply le_of_not_gt
  intro h
  obtain ⟨s,hts,hs⟩:=ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hsR:(t:ℝ)<(s:ℝ):=by exact_mod_cast hts
  have hsPos:0<(s:ℝ):=lt_of_le_of_lt t.coe_nonneg hsR
  let q:=ENNReal.ofReal ((2:ℝ)⁻¹)
  let ρ:=q^((s:ℝ)-(t:ℝ))
  have hq0:q≠0:=by unfold q;norm_num
  have hqT:q≠⊤:=ENNReal.ofReal_ne_top
  have hρ:ρ<1:=by
    unfold ρ
    calc
      q^((s:ℝ)-(t:ℝ)) < (1:ℝ≥0∞)^((s:ℝ)-(t:ℝ)):=ENNReal.rpow_lt_rpow (by unfold q;norm_num) (sub_pos.mpr hsR)
      _=1:=ENNReal.one_rpow _
  have hρT:ρ≠⊤:=hρ.ne_top
  choose T hCover hCard using highMass_cover σ (t:ℝ)
  let I:ℕ→Type:=fun J=>Σj:ℕ,↥(T (J+j))
  let C:∀J:ℕ,I J→Set (Param D):=fun J p=>ball p.2.val (2*dyScale (J+p.1))
  let rad:ℕ→ℝ≥0∞:=fun J=>ENNReal.ofReal (4*dyScale J)
  have hRad:Tendsto rad atTop (nhds 0):=by
    unfold rad dyScale
    have H:Tendsto (fun j:ℕ=>4*(((2:ℝ)⁻¹)^j)) atTop (nhds (0:ℝ)):=by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num:0≤((2:ℝ)⁻¹)) (by norm_num:((2:ℝ)⁻¹)<1)).const_mul (4:ℝ)
    have HH:=ENNReal.tendsto_ofReal H
    rw [ENNReal.ofReal_zero] at HH
    exact HH
  have hDiam:∀ᶠ J in atTop,∀p:I J,Metric.ediam (C J p)≤rad J:=Eventually.of_forall fun J p=>
    (diam_ball_two p.2.val _ (dyScale_pos _).le).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (dyScale_le J (J+p.1) (Nat.le_add_right _ _)) (by norm_num)))
  have hCov:∀ᶠ J in atTop,highMassLimsup σ t⊆⋃p:I J,C J p:=Eventually.of_forall fun J x hx=>by
    obtain ⟨j,hj⟩:=mem_iUnion.mp (mem_iInter.mp hx J)
    obtain ⟨c,hc⟩:=mem_iUnion.mp (hCover (J+j) hj)
    obtain ⟨hcT,hxc⟩:=mem_iUnion.mp hc
    exact mem_iUnion.mpr ⟨⟨j,⟨c,hcT⟩⟩,hxc⟩
  have hHaus:=Measure.hausdorffMeasure_le_liminf_tsum (s:ℝ) (highMassLimsup σ t) rad hRad C hDiam hCov
  let constant:ℝ≥0∞:=σ univ * (4:ℝ≥0∞)^(s:ℝ)
  have hconst:constant≠⊤:=ENNReal.mul_ne_top (measure_ne_top σ _) (ENNReal.rpow_ne_top_of_nonneg hsPos.le (by norm_num))
  have hBound:∀J:ℕ,(∑'p:I J,(Metric.ediam (C J p))^(s:ℝ))≤constant*(1-ρ)⁻¹*ρ^J:=by
    intro J
    change (∑'p:(Σj:ℕ,↥(T (J+j))),(Metric.ediam (C J p))^(s:ℝ))≤_
    rw [ENNReal.tsum_sigma (fun j c=>(Metric.ediam (C J ⟨j,c⟩))^(s:ℝ))]
    have hStep:∀j:ℕ,(∑'c:↥(T (J+j)),(Metric.ediam (C J ⟨j,c⟩))^(s:ℝ))≤constant*ρ^(J+j):=by
      intro j
      let k:=J+j
      let e:=ENNReal.ofReal (dyScale k)
      have he0:e≠0:=(ENNReal.ofReal_pos.mpr (dyScale_pos k)).ne'
      have heT:e≠⊤:=ENNReal.ofReal_ne_top
      have hBudget:(T k).card*(e^(t:ℝ))≤σ univ:=by
        rw [ENNReal.ofReal_rpow_of_nonneg (dyScale_pos k).le t.coe_nonneg]
        exact hCard k
      calc
        _≤∑'c:↥(T k),(ENNReal.ofReal (4*dyScale k))^(s:ℝ):=
          ENNReal.tsum_le_tsum fun c=>ENNReal.rpow_le_rpow (diam_ball_two c.val _ (dyScale_pos _).le) hsPos.le
        _=((T k).card:ℝ≥0∞)*((4:ℝ≥0∞)^(s:ℝ)*e^(s:ℝ)):=by
          rw [tsum_fintype,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_coe,ENNReal.ofReal_mul (by norm_num),
            ENNReal.mul_rpow_of_nonneg _ _ hsPos.le]
          norm_num
          rfl
        _=((T k).card*(e^(t:ℝ)))*((4:ℝ≥0∞)^(s:ℝ)*e^((s:ℝ)-(t:ℝ))):=by
          have heP:e^(s:ℝ)=e^(t:ℝ)*e^((s:ℝ)-(t:ℝ)):=by
            rw [←ENNReal.rpow_add _ _ he0 heT]
            congr 1;ring
          rw [heP]
          ring
        _≤constant*ρ^k:=by
          unfold constant
          rw [←dyScale_rpow k ((s:ℝ)-(t:ℝ))]
          calc
            _ ≤ σ univ * ((4:ℝ≥0∞)^(s:ℝ)*e^((s:ℝ)-(t:ℝ))):=mul_le_mul_left hBudget _
            _ = _ := by rw [mul_assoc]
    refine (ENNReal.tsum_le_tsum hStep).trans_eq ?_
    simp_rw [pow_add,←mul_assoc]
    rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
    ring
  have hTend:Tendsto (fun J:ℕ=>constant*(1-ρ)⁻¹*ρ^J) atTop (nhds 0):=by
    have hInv:(1-ρ)⁻¹≠⊤:=ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hρ).ne'
    have hCT:constant*(1-ρ)⁻¹≠⊤:=ENNReal.mul_ne_top hconst hInv
    have H:=ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hρ
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul H (Or.inr hCT)
  have hLim:=liminf_le_liminf (f:=atTop) (Eventually.of_forall hBound)
  rw [hTend.liminf_eq] at hLim
  have hh:μH[(s:ℝ)] (highMassLimsup σ t)=0:=le_antisymm (hHaus.trans hLim) (zero_le)
  rw [hausdorffMeasure_of_lt_dimH hs] at hh
  exact ENNReal.top_ne_zero hh

end
end R339.Actual

end

/-! ## R339.ActualRestriction -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def goodRestriction {D:ℕ}(σ:Measure (Param D))(t:ℝ)(J M:ℕ):Set (Param D):=
    ball 0 M \ (⋃j:ℕ,highMass σ t (J+j))

lemma goodRestriction_measurable {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:ℝ)(J M:ℕ):
    MeasurableSet (goodRestriction σ t J M):=
    measurableSet_ball.diff (MeasurableSet.iUnion fun j=>highMass_measurable σ t (J+j))

lemma highMassLimsup_null {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:NNReal)
    (ht:(t:ℝ≥0∞)<lowerMeasureDim σ):
    σ (highMassLimsup σ t)=0:=by
  by_contra h
  have H:=lowerMeasureDim_le σ (highMassLimsup_measurable σ t) (pos_iff_ne_zero.mpr h)
  exact not_le_of_gt ht (H.trans (actual_highMass_dim σ t))

lemma goodRestriction_cover {D:ℕ}(σ:Measure (Param D))(t:ℝ):
    (highMassLimsup σ t)ᶜ=⋃p:ℕ×ℕ,goodRestriction σ t p.1 p.2:=by
  ext x
  constructor
  · intro hx
    have hx':x∉highMassLimsup σ t:=hx
    simp only [highMassLimsup,mem_iInter,mem_iUnion,not_forall,not_exists] at hx'
    obtain ⟨J,hJ⟩:=hx'
    obtain ⟨M,hM⟩:=exists_nat_gt (dist x (0:Param D))
    refine mem_iUnion.mpr ⟨(J,M),hM,?_⟩
    exact fun h=>by obtain ⟨j,hj⟩:=mem_iUnion.mp h;exact hJ j hj
  · intro hx h
    obtain ⟨⟨J,M⟩,hJM⟩:=mem_iUnion.mp hx
    exact hJM.2 (mem_iInter.mp h J)

lemma goodRestriction_small_ball {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:NNReal)
    (J M:ℕ)(y:Param D){r:ℝ}(hr:0<r)(hsmall:2*r<dyScale J):
    σ.restrict (goodRestriction σ t J M) (ball y r)≤ENNReal.ofReal ((4*r)^(t:ℝ)):=by
  rw [Measure.restrict_apply measurableSet_ball]
  by_cases hN:(ball y r∩goodRestriction σ t J M).Nonempty
  · obtain ⟨x,hx,hgood⟩:=hN
    have hr1:2*r<1:=hsmall.trans_le (pow_le_one₀ (by norm_num) (by norm_num))
    obtain ⟨j,hjlo,hjhi⟩:=exists_power_bracket (q:=((2:ℝ)⁻¹)) (r:=2*r) (by norm_num) (by norm_num)
      (mul_pos (by norm_num) hr) hr1
    change dyScale (j+1)<2*r at hjlo
    change 2*r≤dyScale j at hjhi
    have hJ:J≤j:=by
      apply le_of_not_gt
      intro h
      have hdy:=dyScale_le (j+1) J (by omega)
      exact not_le_of_gt (hsmall.trans_le hdy) hjlo.le
    have hxhigh:x∉highMass σ t j:=by
      intro h
      apply hgood.2
      apply mem_iUnion.mpr
      refine ⟨j-J,?_⟩
      rwa [Nat.add_sub_of_le hJ]
    have hxbound:σ (ball x (dyScale j))≤ENNReal.ofReal ((dyScale j)^(t:ℝ)):=le_of_not_gt hxhigh
    have hSub:ball y r∩goodRestriction σ t J M⊆ball x (dyScale j):=by
      intro z hz
      have h1:dist y x<r:=by rw [dist_comm];exact hx
      have h2:dist z y<r:=hz.1
      exact (show dist z x<2*r by linarith [dist_triangle z y x]).trans_le hjhi
    have hdy:dyScale j<4*r:=by
      rw [dyScale_mul j 1] at hjlo
      have h1:dyScale 1=1/2:=by norm_num [dyScale]
      rw [h1] at hjlo
      linarith
    exact (measure_mono hSub).trans (hxbound.trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow (dyScale_pos j).le hdy.le t.coe_nonneg)))
  · rw [Set.not_nonempty_iff_eq_empty.mp hN,measure_empty];exact zero_le

def Frostman {D:ℕ}(σ:Measure (Param D))(t:NNReal):Prop:=
    ∃C:ℝ≥0∞,C≠⊤ ∧ ∀x:Param D,∀r:ℝ,0<r→σ (ball x r)≤C*ENNReal.ofReal (r^(t:ℝ))

theorem actual_restriction_frostman {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:NNReal)(J M:ℕ):
    Frostman (σ.restrict (goodRestriction σ t J M)) t:=by
  let a:=dyScale J/2
  have ha:0<a:=div_pos (dyScale_pos J) (by norm_num)
  let C:ℝ≥0∞:=ENNReal.ofReal ((4:ℝ)^(t:ℝ))+σ univ*(ENNReal.ofReal (a^(t:ℝ)))⁻¹
  refine ⟨C,?_ ,?_⟩
  · refine ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.mul_ne_top (measure_ne_top σ _) ?_⟩
    exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha _)).ne'
  · intro x r hr
    by_cases h:2*r<dyScale J
    · refine (goodRestriction_small_ball σ t J M x hr h).trans ?_
      rw [Real.mul_rpow (by norm_num:0≤(4:ℝ)) hr.le,ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
      exact mul_le_mul_left (le_self_add:ENNReal.ofReal ((4:ℝ)^(t:ℝ))≤C) _
    · have hra:a≤r:=by unfold a;linarith
      have H1:ENNReal.ofReal (a^(t:ℝ))≤ENNReal.ofReal (r^(t:ℝ)):=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow ha.le hra t.coe_nonneg)
      have hInv:ENNReal.ofReal (a^(t:ℝ))≠0:=(ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ha _)).ne'
      have H2:σ univ*(ENNReal.ofReal (a^(t:ℝ)))⁻¹*ENNReal.ofReal (a^(t:ℝ))=σ univ:=by
        rw [mul_assoc,ENNReal.inv_mul_cancel hInv ENNReal.ofReal_ne_top,mul_one]
      calc
        _≤σ univ:=(Measure.restrict_apply_le _ _).trans (measure_mono (subset_univ _))
        _=σ univ*(ENNReal.ofReal (a^(t:ℝ)))⁻¹*ENNReal.ofReal (a^(t:ℝ)):=H2.symm
        _≤σ univ*(ENNReal.ofReal (a^(t:ℝ)))⁻¹*ENNReal.ofReal (r^(t:ℝ)):=mul_le_mul_right H1 _
        _≤C*ENNReal.ofReal (r^(t:ℝ)):=mul_le_mul_left le_add_self _
end
end R339.Actual

end

/-! ## R339.ActualMeasureTransfer -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def BoundedMeasure {D:ℕ}(σ:Measure (Param D)):Prop:=
    ∃M:ℕ,σ (ball 0 (M:ℝ))ᶜ=0

lemma lowerMeasureDim_nonzero_map_le {D k:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ]
    (hσ:0<σ univ)(f:Param D→Param k){K:ℝ≥0}(hLip:LipschitzWith K f):
    lowerMeasureDim (σ.map f)≤ min (k:ℝ≥0∞) (lowerMeasureDim σ):=by
  have hF:Measurable f:=hLip.continuous.measurable
  apply le_min
  · have hmap:0<σ.map f univ:=by rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ];exact hσ
    exact (lowerMeasureDim_le _ MeasurableSet.univ hmap).trans_eq (Real.dimH_univ_pi_fin k)
  · unfold lowerMeasureDim
    refine le_iInf fun F=>le_iInf fun hF₀=>le_iInf fun hPos=>?_
    obtain ⟨C,hCF,hComp,hC⟩:=innerRegular_isCompact_isClosed_measurableSet_of_finite σ hF₀ 0 hPos
    have hImg:IsCompact (f '' C):=hComp.1.image hLip.continuous
    have hμImg:0<σ.map f (f '' C):=by
      rw [Measure.map_apply hF hImg.measurableSet]
      exact hC.trans_le (measure_mono (subset_preimage_image _ _))
    exact (lowerMeasureDim_le _ hImg.measurableSet hμImg).trans ((hLip.dimH_image_le C).trans (dimH_mono hCF))

lemma positive_restriction_exists {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ]
    (t:NNReal)(ht:(t:ℝ≥0∞)<lowerMeasureDim σ)
    {F:Set (Param D)}(hF:MeasurableSet F)(hσ:0<σ F):
    ∃J M:ℕ,0<σ.restrict (goodRestriction σ t J M) F:=by
  have hNull:=highMassLimsup_null σ t ht
  have hMass:σ (F∩(highMassLimsup σ t)ᶜ)=σ F:=by
    apply measure_inter_conull
    simpa using hNull
  rw [goodRestriction_cover] at hMass
  have hEq:F∩(⋃p:ℕ×ℕ,goodRestriction σ t p.1 p.2)=
    ⋃p:ℕ×ℕ,F∩goodRestriction σ t p.1 p.2:=by rw [Set.inter_iUnion]
  rw [hEq] at hMass
  obtain ⟨⟨J,M⟩,hJM⟩:∃p:ℕ×ℕ,0<σ (F∩goodRestriction σ t p.1 p.2):=by
    by_contra! h
    have hzero:σ (⋃p:ℕ×ℕ,F∩goodRestriction σ t p.1 p.2)=0:=measure_iUnion_null fun p=>le_antisymm (h p) (zero_le)
    rw [hMass] at hzero
    exact hσ.ne' hzero
  exact ⟨J,M,by rwa [Measure.restrict_apply hF]⟩

lemma bounded_goodRestriction {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:NNReal)(J M:ℕ):
    BoundedMeasure (σ.restrict (goodRestriction σ t J M)):=by
  refine ⟨M,?_⟩
  rw [Measure.restrict_apply measurableSet_ball.compl]
  have h: (ball (0:Param D) (M:ℝ))ᶜ∩goodRestriction σ t J M=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1 hx.2.1
  rw [h,measure_empty]

/-- The passage from bounded true Frostman sources to arbitrary finite
positive Borel measures, at a fixed exponent. The single input is the
actual projection assertion for bounded Frostman sources; no
unverified concentration or covering bridge is hidden. -/
theorem actual_fixed_exponent_measure_transfer {Ω:Type*}[MeasurableSpace Ω]{D k:ℕ}
    (ν:Measure Ω)(f:Ω→Param D→Param k)(hf:∀θ,Measurable (f θ))(t:NNReal)
    (hFrost:∀σ:Measure (Param D),IsFiniteMeasure σ→BoundedMeasure σ→0<σ univ→Frostman σ t→
      ∀ᵐ θ∂ν,(t:ℝ≥0∞)≤ lowerMeasureDim (σ.map (f θ)))
    (σ:Measure (Param D))[IsFiniteMeasure σ](ht:(t:ℝ≥0∞)<lowerMeasureDim σ):
    ∀ᵐ θ∂ν,(t:ℝ≥0∞)≤ lowerMeasureDim (σ.map (f θ)):=by
  have hOne:∀p:ℕ×ℕ,∀ᵐ θ∂ν,
      0<σ.restrict (goodRestriction σ t p.1 p.2) univ →
      (t:ℝ≥0∞)≤ lowerMeasureDim ((σ.restrict (goodRestriction σ t p.1 p.2)).map (f θ)):=by
    intro ⟨J,M⟩
    by_cases h:0<σ.restrict (goodRestriction σ t J M) univ
    · exact (hFrost _ inferInstance (bounded_goodRestriction σ t J M) h
        (actual_restriction_frostman σ t J M)).mono fun _ hθ _=>hθ
    · exact Eventually.of_forall fun θ H=>(h H).elim
  have hAll:∀ᵐ θ∂ν,∀p:ℕ×ℕ,
      0<σ.restrict (goodRestriction σ t p.1 p.2) univ →
      (t:ℝ≥0∞)≤ lowerMeasureDim ((σ.restrict (goodRestriction σ t p.1 p.2)).map (f θ)):=ae_all_iff.mpr hOne
  filter_upwards [hAll] with θ H
  unfold lowerMeasureDim
  refine le_iInf fun F=>le_iInf fun hF=>le_iInf fun hMass=>?_
  have hFpre:MeasurableSet (f θ ⁻¹' F):=hF.preimage (hf θ)
  rw [Measure.map_apply (hf θ) hF] at hMass
  obtain ⟨J,M,hJM⟩:=positive_restriction_exists σ t ht hFpre hMass
  let τ:=σ.restrict (goodRestriction σ t J M)
  have hτ:0<τ univ:=hJM.trans_le (measure_mono (subset_univ _))
  have hR:=H (J,M) hτ
  have hτF:0<τ.map (f θ) F:=by rw [Measure.map_apply (hf θ) hF];exact hJM
  exact hR.trans (lowerMeasureDim_le _ hF hτF)

theorem actual_full_measure_transfer {Ω:Type*}[MeasurableSpace Ω]{D k:ℕ}
    (ν:Measure Ω)(f:Ω→Param D→Param k)(hf:∀θ,∃K:ℝ≥0,LipschitzWith K (f θ))
    (hFrost:∀t:ℚ,0 ≤ t→(Real.toNNReal t:ℝ≥0∞)<k→∀σ:Measure (Param D),IsFiniteMeasure σ→
      BoundedMeasure σ→0<σ univ→Frostman σ (Real.toNNReal t)→
      ∀ᵐ θ∂ν,(Real.toNNReal t:ℝ≥0∞)≤ lowerMeasureDim (σ.map (f θ)))
    (σ:Measure (Param D))[IsFiniteMeasure σ](hσ:0<σ univ):
    ∀ᵐ θ∂ν,lowerMeasureDim (σ.map (f θ))=min (k:ℝ≥0∞) (lowerMeasureDim σ):=by
  have hm:∀θ,Measurable (f θ):=fun θ=>(hf θ).choose_spec.continuous.measurable
  have hOne:∀t:ℚ,∀ᵐ θ∂ν,0 ≤ t→(Real.toNNReal t:ℝ≥0∞)< min (k:ℝ≥0∞) (lowerMeasureDim σ)→
      (Real.toNNReal t:ℝ≥0∞)≤ lowerMeasureDim (σ.map (f θ)):=by
    intro t
    by_cases ht:0 ≤ t
    · by_cases htk:(Real.toNNReal t:ℝ≥0∞)< min (k:ℝ≥0∞) (lowerMeasureDim σ)
      · exact (actual_fixed_exponent_measure_transfer ν f hm (Real.toNNReal t)
          (hFrost t ht (htk.trans_le (min_le_left _ _))) σ (htk.trans_le (min_le_right _ _))).mono fun _ H _ _=>H
      · exact Eventually.of_forall fun θ _ H=>(htk H).elim
    · exact Eventually.of_forall fun θ H _=>(ht H).elim
  have hAll:=ae_all_iff.mpr hOne
  filter_upwards [hAll] with θ H
  have hUpper:=lowerMeasureDim_nonzero_map_le σ hσ (f θ) (hf θ).choose_spec
  refine le_antisymm hUpper (le_of_not_gt fun h=>?_ )
  obtain ⟨q,hq,hqLo,hqHi⟩:=ENNReal.lt_iff_exists_rat_btwn.mp h
  exact not_le_of_gt hqLo (H q hq hqHi)
end
end R339.Actual

end

/-! ## R339.ActualGrid -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000
abbrev Lattice(D:ℕ):=Fin D→ℤ

def gridIndex {D:ℕ}(δ:ℝ)(x:Param D):Lattice D:=fun i=>⌊x i/δ⌋
def gridCenter {D:ℕ}(δ:ℝ)(u:Lattice D):Param D:=fun i=>(u i:ℝ)*δ
def gridCell {D:ℕ}(δ:ℝ)(u:Lattice D):Set (Param D):={x|∀i,(u i:ℝ)*δ≤x i∧x i<((u i:ℝ)+1)*δ}
lemma gridCell_iff {D:ℕ}{δ:ℝ}(hδ:0<δ)(x:Param D)(u:Lattice D):
    x∈gridCell δ u↔gridIndex δ x=u:=by
  constructor
  · intro h
    funext i
    exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hδ).mpr (h i).1,(div_lt_iff₀ hδ).mpr (h i).2⟩
  · intro h i
    have hi:=Int.floor_eq_iff.mp (congrFun h i)
    exact ⟨(le_div_iff₀ hδ).mp hi.1,(div_lt_iff₀ hδ).mp hi.2⟩
lemma gridCell_measurable {D:ℕ}(δ:ℝ)(u:Lattice D):MeasurableSet (gridCell δ u):=by
  have H:gridCell δ u=⋂i:Fin D,{x|(u i:ℝ)*δ≤x i∧x i<((u i:ℝ)+1)*δ}:=by ext x;simp [gridCell]
  rw [H]
  exact MeasurableSet.iInter fun i=>(measurableSet_le measurable_const (continuous_apply i).measurable).inter
    (measurableSet_lt (continuous_apply i).measurable measurable_const)
lemma gridCell_disjoint {D:ℕ}{δ:ℝ}(hδ:0<δ){u v:Lattice D}(h:u≠v):Disjoint (gridCell δ u) (gridCell δ v):=by
  rw [Set.disjoint_left]
  exact fun x hx hy=>h (((gridCell_iff hδ x u).mp hx).symm.trans ((gridCell_iff hδ x v).mp hy))
lemma grid_dist_center {D:ℕ}{δ:ℝ}(hδ:0<δ){x:Param D}{u:Lattice D}(hx:x∈gridCell δ u):
    dist x (gridCenter δ u)≤δ:=by
  apply (dist_pi_le_iff hδ.le).mpr
  intro i
  rw [Real.dist_eq,gridCenter,abs_of_nonneg (sub_nonneg.mpr (hx i).1)]
  have H:=(hx i).2
  linarith
lemma gridCenter_dist {D:ℕ}{δ:ℝ}(hδ:0<δ){u v:Lattice D}(h:u≠v):
    δ≤dist (gridCenter δ u) (gridCenter δ v):=by
  obtain ⟨i,hi⟩:∃i:Fin D,u i≠v i:=Function.ne_iff.mp h
  have h1:1≤|(u i:ℝ)-(v i:ℝ)|:=by
    have hZ:1≤|u i-v i|:=Int.one_le_abs (sub_ne_zero.mpr hi)
    exact_mod_cast hZ
  have hL:=dist_le_pi_dist (gridCenter δ u) (gridCenter δ v) i
  rw [gridCenter,gridCenter,Real.dist_eq,←sub_mul,abs_mul,abs_of_pos hδ] at hL
  exact (show δ≤|(u i:ℝ)-(v i:ℝ)| *δ by nlinarith).trans hL
lemma gridCenter_injective {D:ℕ}{δ:ℝ}(hδ:0<δ):Function.Injective (gridCenter (D:=D) δ):=by
  intro u v h
  by_contra ne
  have H:=gridCenter_dist hδ ne
  rw [h,dist_self] at H
  linarith
-- Definition through Fintype.fromFinite is unnecessary; actual
-- finitely many lattice tuples are the image of the finite interval product.
def latticeBox (D:ℕ)(R:ℤ):Finset (Lattice D):=
  Finset.univ.image (fun u:Fin D→↥(Finset.Icc (-R) R)=>fun i=>(u i).val)
lemma latticeBox_mem {D:ℕ}{R:ℤ}{u:Lattice D}:u∈latticeBox D R↔∀i,-R≤u i∧u i≤R:=by
  constructor
  · intro h i
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
    exact Finset.mem_Icc.mp (v i).property
  · intro h
    exact Finset.mem_image.mpr ⟨fun i=>⟨u i,Finset.mem_Icc.mpr (h i)⟩,Finset.mem_univ _,rfl⟩
lemma latticeBox_card {D:ℕ}{R:ℤ}(hR:0≤R):
    (latticeBox D R).card=(2*R+1).toNat^D:=by
  unfold latticeBox
  rw [Finset.card_image_of_injective _ (fun u v h=>funext fun i=>Subtype.ext (congrFun h i))]
  simp [Fintype.card_fun,Int.card_Icc]
  congr 1
  ring_nf
lemma gridIndex_mem_box {D:ℕ}{δ:ℝ}(hδ:0<δ){x:Param D}{R:ℤ}(hR:0≤R)
    (hx:∀i,|x i|≤(R:ℝ)*δ):
    gridIndex δ x∈latticeBox D R:=by
  apply latticeBox_mem.mpr
  intro i
  have h:=abs_le.mp (hx i)
  change -R≤⌊x i/δ⌋∧⌊x i/δ⌋≤R
  exact ⟨Int.le_floor.mpr (by push_cast;apply (le_div_iff₀ hδ).mpr;linarith),
      Int.floor_le_iff.mpr (by linarith [(div_le_iff₀ hδ).mpr h.2])⟩

def gridUnion {D:ℕ}(δ:ℝ)(F:Finset (Lattice D)):Set (Param D):=⋃u∈F,gridCell δ u
lemma gridUnion_measurable {D:ℕ}(δ:ℝ)(F:Finset (Lattice D)):MeasurableSet (gridUnion δ F):=
  MeasurableSet.biUnion F.countable_toSet fun u _=>gridCell_measurable _ _
lemma gridUnion_measure {D:ℕ}(σ:Measure (Param D)){δ:ℝ}(hδ:0<δ)(F:Finset (Lattice D)):
    σ (gridUnion δ F)=∑u∈F,σ (gridCell δ u):=
    measure_biUnion_finset (fun u hu v hv hn=>gridCell_disjoint hδ hn) (fun u _=>gridCell_measurable _ _)

-- Bounds on points within an expanded target cube: each coordinate
-- may occupy only finitely many adjacent δ-cubes.
lemma gridIndex_near {D:ℕ}{δ:ℝ}(hδ:0<δ)(x y:Param D)(J:ℕ)(h:dist x y≤J*δ):
    ∀i,|gridIndex δ x i-gridIndex δ y i|≤(J:ℤ)+1:=by
  intro i
  have hxy:dist (x i) (y i)≤J*δ:=(dist_le_pi_dist x y i).trans h
  rw [Real.dist_eq] at hxy
  have hxy': |x i/δ-y i/δ|≤J:=by
    rw [←sub_div,abs_div,abs_of_pos hδ]
    exact (div_le_iff₀ hδ).mpr hxy
  have h1:=Int.floor_le (x i/δ)
  have h2:=Int.lt_floor_add_one (x i/δ)
  have h3:=Int.floor_le (y i/δ)
  have h4:=Int.lt_floor_add_one (y i/δ)
  have h5:=abs_le.mp hxy'
  apply abs_le.mpr
  constructor
  · exact_mod_cast (show -((J:ℝ)+1)≤((gridIndex δ x i:ℤ):ℝ)-((gridIndex δ y i:ℤ):ℝ) from by unfold gridIndex;linarith)
  · exact_mod_cast (show ((gridIndex δ x i:ℤ):ℝ)-((gridIndex δ y i:ℤ):ℝ)≤(J:ℝ)+1 from by unfold gridIndex;linarith)
end
end R339.Actual

end

/-! ## R339.ActualCoordinateProjection -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def paramEntry {k m:ℕ}(θ:Param (k*m))(i:Fin k)(j:Fin m):ℝ:=θ (finProdFinEquiv (i,j))
def coordinateProjection {k m:ℕ}(θ:Param (k*m))(x:Param (k+m)):Param k:=
    fun i=>x (Fin.castAdd m i)+∑j:Fin m,paramEntry θ i j*x (Fin.natAdd k j)

def unitCube (d:ℕ):Set (Param d):={x|∀i,0≤x i∧x i≤1}
lemma unitCube_measurable (d:ℕ):MeasurableSet (unitCube d):=by
  have H:unitCube d=⋂i:Fin d,{x|0≤x i∧x i≤1}:=by ext x;simp [unitCube]
  rw [H]
  exact MeasurableSet.iInter fun i=>(measurableSet_le measurable_const (continuous_apply i).measurable).inter
     (measurableSet_le (continuous_apply i).measurable measurable_const)
lemma coordinateProjection_joint_continuous (k m:ℕ):
    Continuous (fun p:Param (k*m)×Param (k+m)=>coordinateProjection p.1 p.2):=by
  apply continuous_pi fun i=>?_
  unfold coordinateProjection paramEntry
  exact ((continuous_apply _).comp continuous_snd).add (continuous_finsetSum _ fun j _=>
    ((continuous_apply _).comp continuous_fst).mul ((continuous_apply _).comp continuous_snd))

lemma coordinateProjection_add {k m:ℕ}(θ:Param (k*m))(x y:Param (k+m)):
    coordinateProjection θ (x+y)=coordinateProjection θ x+coordinateProjection θ y:=by
  ext i
  simp only [coordinateProjection,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  ring
lemma coordinateProjection_smul {k m:ℕ}(θ:Param (k*m))(c:ℝ)(x:Param (k+m)):
    coordinateProjection θ (c•x)=c•coordinateProjection θ x:=by
  ext i
  simp only [coordinateProjection,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [show (∑j:Fin m,paramEntry θ i j*(c*x (Fin.natAdd k j)))=
    ∑j:Fin m,c*(paramEntry θ i j*x (Fin.natAdd k j)) by
      apply Finset.sum_congr rfl;intro j _;ring]
  rw [←Finset.mul_sum]
  ring

def coordinateProjectionLinear {k m:ℕ}(θ:Param (k*m)):Param (k+m)→ₗ[ℝ] Param k where
  toFun:=coordinateProjection θ
  map_add':=coordinateProjection_add θ
  map_smul':=coordinateProjection_smul θ
lemma coordinateProjection_lipschitz {k m:ℕ}(θ:Param (k*m)):∃K:ℝ≥0,LipschitzWith K (coordinateProjection θ):=
  ⟨‖(coordinateProjectionLinear θ).toContinuousLinearMap‖₊,
    (coordinateProjectionLinear θ).toContinuousLinearMap.lipschitz⟩
lemma coordinateProjection_unit_bound {k m:ℕ}{θ:Param (k*m)}{x:Param (k+m)}
    (hθ:θ∈unitCube (k*m))(hx:x∈unitCube (k+m))(i:Fin k):
    0≤coordinateProjection θ x i∧coordinateProjection θ x i≤(m:ℝ)+1:=by
  unfold coordinateProjection paramEntry
  constructor
  · exact add_nonneg (hx _).1 (Finset.sum_nonneg fun j _=>mul_nonneg (hθ _).1 (hx _).1)
  · have H: (∑j:Fin m,θ (finProdFinEquiv (i,j))*x (Fin.natAdd k j))≤∑j:Fin m,(1:ℝ):=
      Finset.sum_le_sum fun j _=>mul_le_one₀ (hθ _).2 (hx _).1 (hx _).2
    simp at H
    linarith [(hx (Fin.castAdd m i)).2]

lemma coordinateProjection_dist_input {k m:ℕ}{θ:Param (k*m)}(hθ:θ∈unitCube (k*m))
    (x y:Param (k+m)):dist (coordinateProjection θ x) (coordinateProjection θ y)≤((m:ℝ)+1)*dist x y:=by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq,coordinateProjection,coordinateProjection,add_sub_add_comm,←Finset.sum_sub_distrib]
  have H:∀j:Fin m, |paramEntry θ i j*x (Fin.natAdd k j)-paramEntry θ i j*y (Fin.natAdd k j)|≤dist x y:=by
    intro j
    rw [←mul_sub,abs_mul]
    have h0:0≤paramEntry θ i j:=hθ _ |>.1
    rw [abs_of_nonneg h0]
    exact (mul_le_mul_of_nonneg_left (dist_le_pi_dist x y (Fin.natAdd k j)) (hθ _).1).trans
      (mul_le_of_le_one_left dist_nonneg (hθ _).2)
  calc
    _≤|x (Fin.castAdd m i)-y (Fin.castAdd m i)|+|∑j:Fin m,(paramEntry θ i j*x (Fin.natAdd k j)-paramEntry θ i j*y (Fin.natAdd k j))|:=abs_add_le _ _
    _≤dist x y+∑j:Fin m,|paramEntry θ i j*x (Fin.natAdd k j)-paramEntry θ i j*y (Fin.natAdd k j)|:=
      add_le_add (dist_le_pi_dist x y _) (Finset.abs_sum_le_sum_abs _ _)
    _≤dist x y+∑j:Fin m,dist x y:=add_le_add_right (Finset.sum_le_sum fun j _=>H j) _
    _=_:=by simp;ring
lemma coordinateProjection_dist_parameter {k m:ℕ}{x:Param (k+m)}(hx:x∈unitCube (k+m))
    (θ φ:Param (k*m)):dist (coordinateProjection θ x) (coordinateProjection φ x)≤(m:ℝ)*dist θ φ:=by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq,coordinateProjection,coordinateProjection,add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
  have H:∀j:Fin m, |paramEntry θ i j*x (Fin.natAdd k j)-paramEntry φ i j*x (Fin.natAdd k j)|≤dist θ φ:=by
    intro j
    rw [←sub_mul,abs_mul,abs_of_nonneg (hx _).1]
    exact (mul_le_mul_of_nonneg_right (dist_le_pi_dist θ φ (finProdFinEquiv (i,j))) (hx _).1).trans
      (mul_le_of_le_one_right dist_nonneg (hx _).2)
  calc
    _≤∑j:Fin m,|paramEntry θ i j*x (Fin.natAdd k j)-paramEntry φ i j*x (Fin.natAdd k j)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j:Fin m,dist θ φ:=Finset.sum_le_sum fun j _=>H j
    _=_:=by simp

end
end R339.Actual

end

/-! ## R339.ActualMassBins -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def massBin {ι:Type*}[DecidableEq ι](P:Finset ι)(m:ι→ℝ)(j:ℕ):Finset ι:=
  P.filter fun p=>dyScale (j+1)< m p∧m p≤ dyScale j

lemma massBin_mem {ι:Type*}[DecidableEq ι]{P:Finset ι}{m:ι→ℝ}{j:ℕ}{p:ι}:
  p∈massBin P m j↔p∈P∧dyScale (j+1)< m p∧m p≤ dyScale j:=Finset.mem_filter
lemma dyScale_succ_eq (j:ℕ):dyScale j=2*dyScale (j+1):=by unfold dyScale;rw [pow_succ];ring
lemma massBin_find {a:ℝ}{J:ℕ}(h0:dyScale J<a)(h1:a≤ 1):
    ∃j<J,dyScale (j+1)<a∧a≤ dyScale j:=by
  have ha:0<a:=(dyScale_pos J).trans h0
  by_cases he:a=1
  · have hJ:0<J:=by
      apply Nat.pos_of_ne_zero
      intro h
      simp [h,dyScale,he] at h0
    refine ⟨0,hJ,?_⟩
    rw [he]
    norm_num [dyScale]
  · have ha1:a<1:=lt_of_le_of_ne h1 he
    obtain ⟨j,hlo,hup⟩:=exists_power_bracket (q:=((2:ℝ)⁻¹)) (r:=a) (by norm_num) (by norm_num) ha ha1
    refine ⟨j,?_ ,hlo,hup⟩
    apply lt_of_not_ge
    intro hj
    exact not_le_of_gt (h0.trans_le hup) (dyScale_le J j hj)
lemma massBin_disjoint {ι:Type*}[DecidableEq ι](P:Finset ι)(m:ι→ℝ){j k:ℕ}(h:j≠k):
    Disjoint (massBin P m j) (massBin P m k):=by
  apply Finset.disjoint_left.mpr
  intro p hj hk
  have hJ:=massBin_mem.mp hj
  have hK:=massBin_mem.mp hk
  rcases lt_or_gt_of_ne h with H|H
  · exact not_le_of_gt hJ.2.1 (hK.2.2.trans (dyScale_le (j+1) k H))
  · exact not_le_of_gt hK.2.1 (hJ.2.2.trans (dyScale_le (k+1) j H))

/-- Finite mass binning for actual nonnegative cell masses and captured
submasses. At most card(P)*2^{-J} is lost; one of J disjoint dyadic
mass bins captures at least the remaining mass divided by J. -/
theorem actual_mass_bin_pigeonhole {ι:Type*}[DecidableEq ι](P:Finset ι)(m w:ι→ℝ)(J:ℕ)
    (hm:∀p∈P,0≤ w p∧w p≤ m p∧m p≤ 1)(hJ:0<J):
    ∃j<J, ((∑p∈P,w p)-(P.card:ℝ)*dyScale J)/(J:ℝ)≤∑p∈massBin P m j,w p:=by
  let low:=P.filter fun p=>m p≤ dyScale J
  let high:=P.filter fun p=>dyScale J< m p
  have hSplit:(∑p∈P,w p)=∑p∈low,w p+∑p∈high,w p:=by
    simpa [low,high,not_le] using (Finset.sum_filter_add_sum_filter_not P (fun p=>m p≤ dyScale J) w).symm
  have hLow:∑p∈low,w p≤(P.card:ℝ)*dyScale J:=by
    calc
      _≤∑p∈low,dyScale J:=Finset.sum_le_sum fun p hp=>(hm p (Finset.mem_filter.mp hp).1).2.1.trans (Finset.mem_filter.mp hp).2
      _=(low.card:ℝ)*dyScale J:=by simp [nsmul_eq_mul]
      _≤ _:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (dyScale_pos J).le
  have hHigh:high=(Finset.range J).biUnion (massBin P m):=by
    ext p
    simp only [high,Finset.mem_filter,Finset.mem_biUnion,Finset.mem_range,massBin_mem]
    constructor
    · intro h
      obtain ⟨j,hj,ha,hb⟩:=massBin_find h.2 (hm p h.1).2.2
      exact ⟨j,hj,h.1,ha,hb⟩
    · rintro ⟨j,hj,hp,ha,hb⟩
      exact ⟨hp,(dyScale_le (j+1) J hj).trans_lt ha⟩
  have hSum:(∑p∈high,w p)=∑j∈Finset.range J,∑p∈massBin P m j,w p:=by
    rw [hHigh,Finset.sum_biUnion]
    exact fun j hj k hk hne=>massBin_disjoint P m hne
  let a:=((∑p∈P,w p)-(P.card:ℝ)*dyScale J)/(J:ℝ)
  by_contra! h
  have hSumLt:(∑j∈Finset.range J,∑p∈massBin P m j,w p)<∑j∈Finset.range J,a:=by
    apply Finset.sum_lt_sum_of_nonempty
    · exact ⟨0,Finset.mem_range.mpr hJ⟩
    · intro j hj
      exact h j (Finset.mem_range.mp hj)
  have hJa:0<(J:ℝ):=by exact_mod_cast hJ
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hSumLt
  unfold a at hSumLt
  rw [mul_comm (J:ℝ),div_mul_cancel₀ _ hJa.ne'] at hSumLt
  linarith

lemma actual_mass_bin_subset {ι:Type*}[DecidableEq ι](P:Finset ι)(m w:ι→ℝ)(j:ℕ)
    (hm:∀p∈P,0≤ w p∧w p≤ m p∧m p≤ 1)
    (hmTotal:∑p∈P,m p≤ 1):
    let Q:=massBin P m j
    let R:=Q.filter fun p=>0<w p
    let a:=dyScale (j+1)
    (∑p∈Q,w p)≤ 2*a*(R.card:ℝ) ∧ a*(Q.card:ℝ)≤ 1:=by
  dsimp only
  let Q:=massBin P m j
  let R:=Q.filter fun p=>0<w p
  let a:=dyScale (j+1)
  have ha:0<a:=dyScale_pos _
  have hQ:Q⊆P:=Finset.filter_subset _ _
  have hNon:∀p∈P,0≤ m p:=fun p hp=>(hm p hp).1.trans (hm p hp).2.1
  have hEq:∑p∈Q,w p=∑p∈R,w p:=by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro p hp hnot
    have H:¬0<w p:=fun h=>hnot (Finset.mem_filter.mpr ⟨hp,h⟩)
    exact le_antisymm (le_of_not_gt H) (hm p (hQ hp)).1
  constructor
  · rw [hEq]
    calc
      _≤∑p∈R,2*a:=Finset.sum_le_sum fun p hp=>by
        have H:=massBin_mem.mp (Finset.mem_filter.mp hp).1
        exact (hm p H.1).2.1.trans (H.2.2.trans_eq (dyScale_succ_eq j))
      _=2*a*(R.card:ℝ):=by simp [nsmul_eq_mul];ring
  · calc
      a*(Q.card:ℝ)=∑p∈Q,a:=by simp [nsmul_eq_mul];ring
      _≤∑p∈Q,m p:=Finset.sum_le_sum fun p hp=>(massBin_mem.mp hp).2.1.le
      _≤∑p∈P,m p:=Finset.sum_le_sum_of_subset_of_nonneg hQ (fun p hp _=>hNon p hp)
      _≤ 1:=hmTotal
end
end R339.Actual

end

/-! ## R339.ActualBadEvents -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

def projectionCoverCount {D:ℕ}(δ:ℝ)(P:Finset (Param D)):ℕ:=(P.image (gridIndex δ)).card

def captured {k m:ℕ}(δ:ℝ)(θ:Param (k*m))(F:Finset (Lattice k)):Set (Param (k+m)):=
    coordinateProjection θ ⁻¹'gridUnion δ F

lemma captured_measurable {k m:ℕ}(δ:ℝ)(θ:Param (k*m))(F:Finset (Lattice k)):
    MeasurableSet (captured δ θ F):=
    (gridUnion_measurable δ F).preimage (coordinateProjection_lipschitz θ).choose_spec.continuous.measurable

lemma captured_mass_measurable {k m:ℕ}(σ:Measure (Param (k+m)))[IsFiniteMeasure σ]
    (δ:ℝ)(F:Finset (Lattice k))(C:Set (Param (k+m)))(hC:MeasurableSet C):
    Measurable (fun θ:Param (k*m)=>σ (captured δ θ F∩C)):=by
  let E:Set (Param (k*m)×Param (k+m)):=
    ((fun p=>coordinateProjection p.1 p.2) ⁻¹' gridUnion δ F)∩Prod.snd ⁻¹' C
  have hE:MeasurableSet E:=((gridUnion_measurable δ F).preimage
    (coordinateProjection_joint_continuous k m).measurable).inter (hC.preimage measurable_snd)
  exact measurable_measure_prodMk_left (ν:=σ) hE

def badProjectionEvent {k m:ℕ}(σ:Measure (Param (k+m)))(δ u threshold:ℝ):Set (Param (k*m)):=
    {θ|∃ F:Finset (Lattice k),(F.card:ℝ)≤ δ^(-u) ∧ ENNReal.ofReal threshold≤ σ (captured δ θ F)}

lemma badProjectionEvent_measurable {k m:ℕ}(σ:Measure (Param (k+m)))[IsFiniteMeasure σ]
    (δ u threshold:ℝ):MeasurableSet (badProjectionEvent σ δ u threshold):=by
  let E:Finset (Lattice k)→Set (Param (k*m)):=fun F=>if (F.card:ℝ)≤ δ^(-u) then
    {θ|ENNReal.ofReal threshold≤ σ (captured δ θ F)} else ∅
  have he:badProjectionEvent σ δ u threshold=⋃ F:Finset (Lattice k),E F:=by
    ext θ
    simp [badProjectionEvent,E,Set.mem_iUnion,apply_ite]
  rw [he]
  apply MeasurableSet.iUnion fun F=>?_
  by_cases h:(F.card:ℝ)≤ δ^(-u)
  · simp only [E,h,if_true]
    exact measurableSet_le measurable_const (by simpa using captured_mass_measurable σ δ F Set.univ MeasurableSet.univ)
  · simp [E,h]

def sourceCells (d j:ℕ):Finset (Lattice d):=latticeBox d ((2:ℤ)^j)
lemma sourceCells_cover {d j:ℕ}:unitCube d⊆gridUnion (dyScale j) (sourceCells d j):=by
  intro x hx
  let u:=gridIndex (dyScale j) x
  have hδ:=dyScale_pos j
  have hu:u∈sourceCells d j:=by
    apply gridIndex_mem_box hδ (by positivity)
    intro i
    have H:|x i|≤1:=by rw [abs_of_nonneg (hx i).1];exact (hx i).2
    convert H using 1
    unfold dyScale
    push_cast
    rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  exact mem_iUnion.mpr ⟨u,mem_iUnion.mpr ⟨hu,(gridCell_iff hδ x u).mpr rfl⟩⟩
lemma sourceCells_card (d j:ℕ):(sourceCells d j).card≤3^d*(2^j)^d:=by
  rw [sourceCells,latticeBox_card (by positivity)]
  have hZ:((2*(2:ℤ)^j+1).toNat)=(2*(2:ℕ)^j+1):=by
    exact_mod_cast (Int.toNat_of_nonneg (show 0≤2*(2:ℤ)^j+1 by positivity))
  rw [hZ,←mul_pow]
  have H:1≤(2:ℕ)^j:=Nat.one_le_pow _ _ (by norm_num)
  exact Nat.pow_le_pow_left (by omega) _
lemma sourceCells_mass_sum {d j:ℕ}(σ:Measure (Param d))[IsProbabilityMeasure σ]
    (hσ:σ (unitCube d)ᶜ=0):
    ∑p∈sourceCells d j,σ (gridCell (dyScale j) p)=1:=by
  rw [←gridUnion_measure σ (dyScale_pos j)]
  have h:σ (unitCube d)=1:=by
    simpa using (measure_inter_conull (μ:=σ) (s:=Set.univ) hσ)
  exact le_antisymm (by simpa using measure_mono (μ:=σ) (subset_univ (gridUnion (dyScale j) (sourceCells d j))))
    (h.symm ▸ measure_mono sourceCells_cover)

def sourceMass {d:ℕ}(σ:Measure (Param d))(j:ℕ)(p:Lattice d):ℝ:=(σ (gridCell (dyScale j) p)).toReal
def sourceBin {d:ℕ}(σ:Measure (Param d))(j v:ℕ):Finset (Lattice d):=massBin (sourceCells d j) (sourceMass σ j) v

def capturedMassInBin {k m:ℕ}(σ:Measure (Param (k+m)))(j v:ℕ)
    (θ:Param (k*m))(F:Finset (Lattice k)):ℝ:=
    (σ (captured (dyScale j) θ F∩gridUnion (dyScale j) (sourceBin σ j v))).toReal

def binEvent {k m:ℕ}(σ:Measure (Param (k+m)))(j v:ℕ)(u threshold:ℝ):Set (Param (k*m)):=
    {θ|∃ F:Finset (Lattice k),(F.card:ℝ)≤(dyScale j)^(-u) ∧ threshold≤ capturedMassInBin σ j v θ F}

lemma binEvent_measurable {k m:ℕ}(σ:Measure (Param (k+m)))[IsFiniteMeasure σ]
    (j v:ℕ)(u threshold:ℝ):MeasurableSet (binEvent σ j v u threshold):=by
  let E:Finset (Lattice k)→Set (Param (k*m)):=fun F=>if (F.card:ℝ)≤(dyScale j)^(-u) then
    {θ|threshold≤ capturedMassInBin σ j v θ F} else ∅
  have he:binEvent σ j v u threshold=⋃ F:Finset (Lattice k),E F:=by
    ext θ
    simp [binEvent,E,Set.mem_iUnion,apply_ite]
  rw [he]
  apply MeasurableSet.iUnion fun F=>?_
  by_cases h:(F.card:ℝ)≤(dyScale j)^(-u)
  · simp only [E,h,if_true]
    exact measurableSet_le measurable_const ((captured_mass_measurable σ (dyScale j) F
      (gridUnion _ (sourceBin σ j v)) (gridUnion_measurable _ _)).ennreal_toReal)
  · simp [E,h]

lemma captured_mass_sum {k m:ℕ}(σ:Measure (Param (k+m)))[IsFiniteMeasure σ](j:ℕ)
    (Q:Finset (Lattice (k+m)))(θ:Param (k*m))(F:Finset (Lattice k)):
    (σ (captured (dyScale j) θ F∩gridUnion (dyScale j) Q)).toReal=
      ∑p∈Q,(σ (captured (dyScale j) θ F∩gridCell (dyScale j) p)).toReal:=by
  unfold gridUnion
  rw [Set.inter_iUnion]
  simp_rw [Set.inter_iUnion]
  rw [measure_biUnion_finset (fun u hu v hv hne=>Disjoint.mono Set.inter_subset_right Set.inter_subset_right
    (gridCell_disjoint (dyScale_pos j) hne)) (fun u _=>(captured_measurable _ _ _).inter (gridCell_measurable _ _))]
  exact ENNReal.toReal_sum (fun p _=>measure_ne_top σ _)

lemma source_capture_total {k m:ℕ}(σ:Measure (Param (k+m)))[IsProbabilityMeasure σ]
    (hσ:σ (unitCube (k+m))ᶜ=0)(j:ℕ)(θ:Param (k*m))(F:Finset (Lattice k)):
    (σ (captured (dyScale j) θ F)).toReal=
      ∑p∈sourceCells (k+m) j,(σ (captured (dyScale j) θ F∩gridCell (dyScale j) p)).toReal:=by
  have hFull:σ (gridUnion (dyScale j) (sourceCells (k+m) j))ᶜ=0:=
    measure_mono_null (compl_subset_compl.mpr sourceCells_cover) hσ
  rw [←measure_inter_conull (s:=captured (dyScale j) θ F) hFull,captured_mass_sum]
end
end R339.Actual

end

/-! ## R339.ActualBinExtraction -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

lemma real_measure_le_of_subset {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ]{S T:Set (Param D)}(h:S⊆T):
    (σ S).toReal≤(σ T).toReal:=ENNReal.toReal_mono (measure_ne_top σ T) (measure_mono h)
lemma actual_bad_subset_bin_events {k m:ℕ}(σ:Measure (Param (k+m)))[IsProbabilityMeasure σ]
    (hσ:σ (unitCube (k+m))ᶜ=0)(j J:ℕ)(hJ:0<J)(u threshold loss:ℝ)(hth:0≤threshold)
    (hLoss:(sourceCells (k+m) j).card*dyScale J≤ loss):
    badProjectionEvent σ (dyScale j) u threshold⊆
      ⋃v∈Finset.range J,binEvent σ j v u ((threshold-loss)/(J:ℝ)):=by
  intro θ hθ
  obtain ⟨F,hF,hCapture⟩:=hθ
  let P:=sourceCells (k+m) j
  let w:Lattice (k+m)→ℝ:=fun p=>(σ (captured (dyScale j) θ F∩gridCell (dyScale j) p)).toReal
  let a:=sourceMass σ j
  have hm:∀p∈P,0≤ w p∧w p≤ a p∧a p≤ 1:=by
    intro p hp
    exact ⟨ENNReal.toReal_nonneg,real_measure_le_of_subset σ Set.inter_subset_right,
      by unfold a sourceMass;simpa using real_measure_le_of_subset σ (subset_univ (gridCell (dyScale j) p))⟩
  have hC:threshold≤∑p∈P,w p:=by
    have H:=ENNReal.toReal_mono (measure_ne_top σ _) hCapture
    rw [ENNReal.toReal_ofReal hth,source_capture_total σ hσ j θ F] at H
    exact H
  obtain ⟨v,hv,hbin⟩:=actual_mass_bin_pigeonhole P a w J hm hJ
  have hPos:0<(J:ℝ):=by exact_mod_cast hJ
  have hC':(threshold-loss)/(J:ℝ)≤∑p∈massBin P a v,w p:=
    (div_le_div_of_nonneg_right (sub_le_sub hC hLoss) hPos.le).trans hbin
  refine mem_iUnion.mpr ⟨v,mem_iUnion.mpr ⟨Finset.mem_range.mpr hv,?_⟩⟩
  refine ⟨F,hF,?_⟩
  change (threshold-loss)/(J:ℝ)≤(σ (captured (dyScale j) θ F∩gridUnion (dyScale j) (sourceBin σ j v))).toReal
  rw [captured_mass_sum]
  exact hC'

lemma positive_mass_center_unit {d j:ℕ}(σ:Measure (Param d))[IsProbabilityMeasure σ]
    (hσ:σ (unitCube d)ᶜ=0)(p:Lattice d)(hp:0<σ (gridCell (dyScale j) p)):
    gridCenter (dyScale j) p∈unitCube d:=by
  have hMass:0<σ (gridCell (dyScale j) p∩unitCube d):=by rwa [measure_inter_conull hσ]
  have hN:(gridCell (dyScale j) p∩unitCube d).Nonempty:=nonempty_of_measure_ne_zero hMass.ne'
  obtain ⟨x,hx,hxu⟩:=hN
  have hδ:=dyScale_pos j
  intro i
  refine ⟨?_ ,(hx i).1.trans (hxu i).2⟩
  change 0≤(p i:ℝ)*dyScale j
  apply mul_nonneg _ hδ.le
  by_contra! h
  have hZ:p i<0:=by exact_mod_cast h
  have h1:((p i:ℝ)+1)≤0:=by exact_mod_cast (show p i+1≤0 by omega)
  exact (not_lt_of_ge (hxu i).1) ((hx i).2.trans_le (mul_nonpos_of_nonpos_of_nonneg h1 hδ.le))

def selectedCapturedCells {k m:ℕ}(σ:Measure (Param (k+m)))(j v:ℕ)
    (θ:Param (k*m))(F:Finset (Lattice k)):Finset (Lattice (k+m)):=
    (sourceBin σ j v).filter fun p=>0<σ (captured (dyScale j) θ F∩gridCell (dyScale j) p)
def centersOf {d:ℕ}(δ:ℝ)(Q:Finset (Lattice d)):Finset (Param d):=Q.image (gridCenter δ)
lemma centersOf_card {d:ℕ}{δ:ℝ}(hδ:0<δ)(Q:Finset (Lattice d)):
    (centersOf δ Q).card=Q.card:=Finset.card_image_of_injective _ (gridCenter_injective hδ)
lemma centersOf_separated {d:ℕ}{δ:ℝ}(hδ:0<δ)(Q:Finset (Lattice d)):
    ∀x∈centersOf δ Q,∀y∈centersOf δ Q,x≠y→δ≤ dist x y:=by
  intro x hx y hy h
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
  exact gridCenter_dist hδ (fun he=>h (congrArg _ he))
lemma source_bin_centers_unit {d:ℕ}(σ:Measure (Param d))[IsProbabilityMeasure σ]
    (hσ:σ (unitCube d)ᶜ=0)(j v:ℕ):∀x∈centersOf (dyScale j) (sourceBin σ j v),x∈unitCube d:=by
  intro x hx
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  have hm:= (massBin_mem.mp hp).2.1
  have hreal:0<(σ (gridCell (dyScale j) p)).toReal:=(dyScale_pos (v+1)).trans hm
  exact positive_mass_center_unit σ hσ p (ENNReal.toReal_pos_iff.mp hreal).1

lemma actual_bin_capture_counts {k m:ℕ}(σ:Measure (Param (k+m)))[IsProbabilityMeasure σ]
    (hσ:σ (unitCube (k+m))ᶜ=0)(j v:ℕ)(θ:Param (k*m))(F:Finset (Lattice k)):
    let a:=dyScale (v+1)
    let P:=sourceBin σ j v
    let Q:=selectedCapturedCells σ j v θ F
    capturedMassInBin σ j v θ F≤ 2*a*(Q.card:ℝ) ∧ a*(P.card:ℝ)≤ 1:=by
  dsimp only
  let P:=sourceCells (k+m) j
  let w:Lattice (k+m)→ℝ:=fun p=>(σ (captured (dyScale j) θ F∩gridCell (dyScale j) p)).toReal
  let a:=sourceMass σ j
  have hm:∀p∈P,0≤ w p∧w p≤ a p∧a p≤ 1:=by
    intro p hp
    exact ⟨ENNReal.toReal_nonneg,real_measure_le_of_subset σ Set.inter_subset_right,
      by unfold a sourceMass;simpa using real_measure_le_of_subset σ (subset_univ (gridCell (dyScale j) p))⟩
  have hTotal:∑p∈P,a p≤ 1:=by
    unfold P a sourceMass
    rw [←ENNReal.toReal_sum (fun _ _=>measure_ne_top σ _),sourceCells_mass_sum σ hσ,ENNReal.toReal_one]
  have H:=actual_mass_bin_subset P a w v hm hTotal
  dsimp only at H
  have hEq:(massBin P a v).filter (fun p=>0<w p)=selectedCapturedCells σ j v θ F:=by
    ext p
    simp only [Finset.mem_filter,selectedCapturedCells]
    unfold P a w sourceBin
    rw [ENNReal.toReal_pos_iff]
    simp
  rw [hEq] at H
  unfold capturedMassInBin
  rw [captured_mass_sum]
  exact H
end
end R339.Actual

end

/-! ## R339.ActualSelectedGeometry -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

lemma real_source_bin_count_ball {d:ℕ}(σ:Measure (Param d))[IsProbabilityMeasure σ](j v:ℕ)
    (t:NNReal)(C:ℝ≥0∞)(hC:C≠⊤)
    (hFrost:∀x:Param d,∀r:ℝ,0<r→σ (ball x r)≤ C*ENNReal.ofReal (r^(t:ℝ)))
    (y:Param d){r:ℝ}(hr:dyScale j≤ r):
    (dyScale (v+1))*(((centersOf (dyScale j) (sourceBin σ j v)).filter fun p=>p∈ball y r).card:ℝ)
      ≤ C.toReal*(2*r)^(t:ℝ):=by
  let P:=sourceBin σ j v
  let Q:=P.filter fun p=>gridCenter (dyScale j) p∈ball y r
  let a:=dyScale (v+1)
  have hδ:=dyScale_pos j
  have hr':0<r:=hδ.trans_le hr
  have hEq:(centersOf (dyScale j) P).filter (fun p=>p∈ball y r)=centersOf (dyScale j) Q:=by
    ext p
    simp only [centersOf,Finset.mem_filter,Finset.mem_image,Q]
    constructor
    · rintro ⟨⟨u,hu,rfl⟩,hball⟩
      exact ⟨u,⟨hu,hball⟩,rfl⟩
    · rintro ⟨u,⟨hu,hball⟩,rfl⟩
      exact ⟨⟨u,hu,rfl⟩,hball⟩
  have hSub:gridUnion (dyScale j) Q⊆ball y (2*r):=by
    intro x hx
    obtain ⟨p,hp⟩:=mem_iUnion.mp hx
    obtain ⟨hpQ,hpx⟩:=mem_iUnion.mp hp
    have H1:=grid_dist_center hδ hpx
    have H2:dist (gridCenter (dyScale j) p) y<r:=(Finset.mem_filter.mp hpQ).2
    have H:=dist_triangle x (gridCenter (dyScale j) p) y
    exact show dist x y<2*r by linarith
  have hL:a*(Q.card:ℝ)≤(σ (gridUnion (dyScale j) Q)).toReal:=by
    rw [gridUnion_measure σ hδ,ENNReal.toReal_sum (fun _ _=>measure_ne_top σ _)]
    calc
      _=∑p∈Q,a:=by simp [nsmul_eq_mul];ring
      _≤_:=Finset.sum_le_sum fun p hp=>(massBin_mem.mp (Finset.mem_filter.mp hp).1).2.1.le
  have hB:=ENNReal.toReal_mono (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (hFrost y (2*r) (by positivity))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.rpow_nonneg (by positivity) _)] at hB
  change a*(((centersOf (dyScale j) P).filter (fun p=>p∈ball y r)).card:ℝ)≤_
  rw [hEq,centersOf_card hδ]
  exact hL.trans ((real_measure_le_of_subset σ hSub).trans hB)

def gridNeighbors {d:ℕ}(R:ℤ)(u:Lattice d):Finset (Lattice d):=
    (latticeBox d R).image (fun v=>u+v)
lemma gridNeighbors_mem {d:ℕ}{R:ℤ}{u v:Lattice d}(h:∀i,|v i-u i|≤ R):
    v∈gridNeighbors R u:=by
  refine Finset.mem_image.mpr ⟨v-u,latticeBox_mem.mpr (fun i=>abs_le.mp (h i)),?_⟩
  exact add_sub_cancel _ _
lemma gridNeighbors_card {d:ℕ}{R:ℤ}(hR:0≤ R)(u:Lattice d):
    (gridNeighbors R u).card=(2*R+1).toNat^d:=by
  rw [gridNeighbors,Finset.card_image_of_injective _ (fun a b h=>add_left_cancel h),latticeBox_card hR]
def gridExpand {d:ℕ}(R:ℤ)(F:Finset (Lattice d)):Finset (Lattice d):=F.biUnion (gridNeighbors R)
lemma gridExpand_card {d:ℕ}{R:ℤ}(hR:0≤ R)(F:Finset (Lattice d)):
    (gridExpand R F).card≤ F.card*(2*R+1).toNat^d:=by
  unfold gridExpand
  refine Finset.card_biUnion_le.trans_eq ?_
  simp [gridNeighbors_card hR]

lemma actual_projected_selected_bound {k m:ℕ}(σ:Measure (Param (k+m)))[IsProbabilityMeasure σ]
    (hσ:σ (unitCube (k+m))ᶜ=0)(j v:ℕ)(θ:Param (k*m))(hθ:θ∈unitCube (k*m))
    (F:Finset (Lattice k)):
    projectionCoverCount (dyScale j) ((centersOf (dyScale j) (selectedCapturedCells σ j v θ F)).image
      (coordinateProjection θ))≤ F.card*(2*(m+2)+1)^k:=by
  let δ:=dyScale j
  let Q:=selectedCapturedCells σ j v θ F
  let P:=centersOf δ Q
  have hδ:=dyScale_pos j
  have hSub:((P.image (coordinateProjection θ)).image (gridIndex δ))⊆gridExpand (m+2:ℤ) F:=by
    intro u hu
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    have hMass:0<σ ((captured δ θ F∩gridCell δ p)∩unitCube (k+m)):=by
      rw [measure_inter_conull hσ]
      exact (Finset.mem_filter.mp hp).2
    obtain ⟨z,⟨hzF,hzP⟩,hzU⟩:=nonempty_of_measure_ne_zero hMass.ne'
    have hDist:=coordinateProjection_dist_input hθ (gridCenter δ p) z
    have hD:dist (gridCenter δ p) z≤ δ:=by rw [dist_comm];exact grid_dist_center hδ hzP
    have hClose:dist (coordinateProjection θ (gridCenter δ p)) (coordinateProjection θ z)≤((m+1:ℕ):ℝ)*δ:=by
      push_cast
      exact hDist.trans (mul_le_mul_of_nonneg_left hD (by positivity))
    obtain ⟨w,hw⟩:=mem_iUnion.mp hzF
    obtain ⟨hwF,hwcell⟩:=mem_iUnion.mp hw
    have hwEq: gridIndex δ (coordinateProjection θ z)=w:=(gridCell_iff hδ _ _).mp hwcell
    have H:=gridIndex_near hδ _ _ (m+1) hClose
    rw [hwEq] at H
    have hN:gridIndex δ (coordinateProjection θ (gridCenter δ p))∈gridNeighbors (m+2:ℤ) w:=by
      apply gridNeighbors_mem
      intro i
      exact_mod_cast H i
    exact Finset.mem_biUnion.mpr ⟨w,hwF,hN⟩
  have hC:= (Finset.card_le_card hSub).trans (gridExpand_card (show (0:ℤ)≤(m:ℤ)+2 by positivity) F)
  change projectionCoverCount δ (P.image (coordinateProjection θ))≤_
  unfold projectionCoverCount
  convert hC using 2
  congr 1
end
end R339.Actual

end

/-! ## R339.ActualHausdorffGridCover -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

def baseScale (B j:ℕ):ℝ:=dyScale (B*j)
lemma baseScale_pos (B j:ℕ):0<baseScale B j:=dyScale_pos _
lemma baseScale_eq_pow (B j:ℕ):baseScale B j=(dyScale B)^j:=by unfold baseScale dyScale;rw [pow_mul]
lemma baseScale_lt_one {B:ℕ}(hB:0<B):dyScale B<1:=pow_lt_one₀ (by norm_num) (by norm_num) hB.ne'
lemma baseScale_tendsto_zero {B:ℕ}(hB:0<B):Tendsto (baseScale B) atTop (nhds 0):=by
  convert tendsto_pow_atTop_nhds_zero_of_lt_one (dyScale_pos B).le (baseScale_lt_one hB) using 1
  funext j;exact baseScale_eq_pow B j

lemma exists_small_diameter_cover {d:ℕ}(E:Set (Param d))(u:NNReal)
    (hdim:dimH E<(u:ℝ≥0∞)){r e:ℝ≥0∞}(hr:0<r)(he:0<e):
    ∃S:ℕ→Set (Param d),E⊆⋃n,S n∧(∀n,Metric.ediam (S n)≤ r)∧
      (∑'n,(⨆_:(S n).Nonempty,(Metric.ediam (S n))^(u:ℝ)))<e:=by
  have h:=hausdorffMeasure_of_dimH_lt hdim
  rw [Measure.hausdorffMeasure_apply] at h
  have H:(⨅ (S:ℕ→Set (Param d)) (_:E⊆⋃n,S n) (_:∀n,Metric.ediam (S n)≤ r),
      ∑'n,⨆_:(S n).Nonempty,(Metric.ediam (S n))^(u:ℝ))<e:=by
    apply lt_of_le_of_lt _ he
    rw [←h]
    exact le_iSup_of_le r (le_iSup_of_le hr le_rfl)
  simp only [iInf_lt_iff,exists_prop] at H
  obtain ⟨S,hS,hD,hCost⟩:=H
  exact ⟨S,hS,hD,hCost⟩

lemma small_set_grid_cover {d:ℕ}{δ:ℝ}(hδ:0<δ)(S:Set (Param d))(hD:Metric.ediam S≤ ENNReal.ofReal δ):
    ∃F:Finset (Lattice d),S⊆gridUnion δ F∧F.card≤ 5^d:=by
  by_cases h:S.Nonempty
  · obtain ⟨x,hx⟩:=h
    let F:=gridNeighbors 2 (gridIndex δ x)
    refine ⟨F,?_ ,?_⟩
    · intro y hy
      have hDist:dist y x≤δ:=by
        have hd:edist y x≤ ENNReal.ofReal δ:=(Metric.edist_le_ediam_of_mem hy hx).trans hD
        rw [edist_dist] at hd
        exact (ENNReal.ofReal_le_ofReal_iff hδ.le).mp hd
      have hN:gridIndex δ y∈F:=gridNeighbors_mem (by exact gridIndex_near hδ y x 1 (by simpa using hDist))
      exact mem_iUnion.mpr ⟨gridIndex δ y,mem_iUnion.mpr ⟨hN,(gridCell_iff hδ y _).mpr rfl⟩⟩
    · unfold F
      rw [gridNeighbors_card (by norm_num)]
      change 5^d≤5^d
      exact le_rfl
  · refine ⟨∅,?_,by simp⟩
    rw [Set.not_nonempty_iff_eq_empty.mp h]
    exact empty_subset _

lemma choose_scale_for_diameter {B J:ℕ}(hB:0<B){D:ℝ}(hD:0<D)(hJ:D≤ baseScale B J):
    ∃j≥J,D≤ baseScale B j∧baseScale B j<D/(dyScale B):=by
  by_cases he:D=1
  · have hJ0:J=0:=by
      by_contra! h
      have hlt:baseScale B J<1:=by rw [baseScale_eq_pow];exact pow_lt_one₀ (dyScale_pos B).le (baseScale_lt_one hB) (by omega)
      exact not_le_of_gt hlt (he ▸ hJ)
    refine ⟨0,by omega,?_ ,?_⟩
    · simp [baseScale,dyScale,he]
    · simp [baseScale,dyScale,he,one_div]
      exact one_lt_pow₀ (by norm_num) hB.ne'
  · have h1:baseScale B J≤1:=by rw [baseScale_eq_pow];exact pow_le_one₀ (dyScale_pos B).le (baseScale_lt_one hB).le
    have hD1:D<1:=lt_of_le_of_ne (hJ.trans h1) he
    obtain ⟨j,hlo,hup⟩:=exists_power_bracket (dyScale_pos B) (baseScale_lt_one hB) hD hD1
    have hj:J≤j:=by
      apply le_of_not_gt
      intro h
      have H:baseScale B J≤(dyScale B)^(j+1):=by rw [baseScale_eq_pow];exact pow_le_pow_of_le_one (dyScale_pos B).le (baseScale_lt_one hB).le h
      exact not_le_of_gt hlo (hJ.trans H)
    refine ⟨j,hj,by simpa only [baseScale_eq_pow] using hup,?_⟩
    rw [baseScale_eq_pow]
    apply (lt_div_iff₀ (dyScale_pos B)).mpr
    simpa only [pow_succ] using hlo

lemma small_cover_with_cost {d B J:ℕ}(hB:0<B)(u:NNReal)(hu:0<(u:ℝ))
    (S:Set (Param d))(hS:Metric.ediam S≤ ENNReal.ofReal (baseScale B J))
    (e:ℝ)(he:0<e):
    ∃j≥J,∃F:Finset (Lattice d),S⊆gridUnion (baseScale B j) F∧
      (F.card:ℝ≥0∞)*(ENNReal.ofReal (baseScale B j))^(u:ℝ)≤
      (5:ℝ≥0∞)^d*((ENNReal.ofReal ((dyScale B)⁻¹))^(u:ℝ))*
        (⨆_ : S.Nonempty,(Metric.ediam S)^(u:ℝ)) + ENNReal.ofReal e:=by
  by_cases hN:S.Nonempty
  · let D:ℝ:= (Metric.ediam S).toReal
    have hTop:Metric.ediam S≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS
    have hDE:ENNReal.ofReal D=Metric.ediam S:=ENNReal.ofReal_toReal hTop
    have hD:J=J:=rfl
    by_cases h0:0<D
    · have hDJ:D≤ baseScale B J:=by
        have H:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hS
        rwa [ENNReal.toReal_ofReal (baseScale_pos B J).le] at H
      obtain ⟨j,hj,hjD,hjU⟩:=choose_scale_for_diameter hB h0 hDJ
      have hD':Metric.ediam S≤ ENNReal.ofReal (baseScale B j):=by rw [←hDE];exact ENNReal.ofReal_le_ofReal hjD
      obtain ⟨F,hF,hCard⟩:=small_set_grid_cover (baseScale_pos B j) S hD'
      refine ⟨j,hj,F,hF,?_⟩
      have H:ENNReal.ofReal (baseScale B j)≤ ENNReal.ofReal (dyScale B)⁻¹*Metric.ediam S:=by
        rw [←hDE,←ENNReal.ofReal_mul (inv_nonneg.mpr (dyScale_pos B).le)]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_comm,←div_eq_mul_inv]
        exact hjU.le
      have hInf:(⨆_ : S.Nonempty,(Metric.ediam S)^(u:ℝ))=(Metric.ediam S)^(u:ℝ):=by simp [hN]
      rw [hInf]
      refine (mul_le_mul' (show (F.card:ℝ≥0∞)≤(5:ℝ≥0∞)^d by exact_mod_cast hCard) (ENNReal.rpow_le_rpow H hu.le)).trans ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ hu.le,←mul_assoc]
      exact le_self_add
    · have hZero:Metric.ediam S=0:=by
        have H:D=0:=le_antisymm (le_of_not_gt h0) ENNReal.toReal_nonneg
        rw [←hDE,H,ENNReal.ofReal_zero]
      have hT:Tendsto (fun j=>5^d*(baseScale B j)^(u:ℝ)) atTop (nhds 0):=by
        have H:ContinuousAt (fun x:ℝ=>x^(u:ℝ)) 0:=Real.continuousAt_rpow_const _ _ (Or.inr hu.le)
        have hF:=H.tendsto.comp (baseScale_tendsto_zero hB)
        rw [Real.zero_rpow hu.ne'] at hF
        simpa only [Function.comp_apply, mul_zero] using hF.const_mul ((5:ℝ)^d)
      obtain ⟨j,hj,heJ⟩:∃j≥J,(5:ℝ)^d*(baseScale B j)^(u:ℝ)<e:=
        ((eventually_ge_atTop J).and (hT.eventually (Iio_mem_nhds he))).exists
      have hD':Metric.ediam S≤ ENNReal.ofReal (baseScale B j):=by rw [hZero];exact zero_le
      obtain ⟨F,hF,hCard⟩:=small_set_grid_cover (baseScale_pos B j) S hD'
      refine ⟨j,hj,F,hF,?_⟩
      have H: (F.card:ℝ≥0∞)*(ENNReal.ofReal (baseScale B j))^(u:ℝ)≤ ENNReal.ofReal ((5:ℝ)^d*(baseScale B j)^(u:ℝ)):=by
        rw [ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_rpow_of_nonneg (baseScale_pos B j).le hu.le,
          ENNReal.ofReal_pow (by norm_num),show ENNReal.ofReal (5:ℝ)=5 by norm_num]
        exact mul_le_mul_left (by exact_mod_cast hCard) _
      exact H.trans ((ENNReal.ofReal_le_ofReal heJ.le).trans le_add_self)
  · refine ⟨J,le_rfl,∅,?_,?_⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp hN];exact empty_subset _
    · simp
end
end R339.Actual

end

/-! ## R339.ActualScaleGridCover -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

/-- The genuine Hausdorff-to-dyadic-cover bridge. Arbitrary set of
dimension <u, all sufficiently fine base-b dyadic scales; grouped
families are finite and each cardinal satisfies the required threshold,
with no assumed existence of finite dyadic covers. -/
theorem actual_dimension_grid_cover {d B:ℕ}(hB:0<B)(E:Set (Param d))(u:NNReal)
    (hdim:dimH E<(u:ℝ≥0∞))(J:ℕ):
    ∃F:ℕ→Finset (Lattice d),E⊆⋃j,gridUnion (baseScale B (J+j)) (F j) ∧
      ∀j,(F j).card ≤ (baseScale B (J+j))^(-(u:ℝ)):=by
  have hu:0<(u:ℝ):=by
    have H:0<(u:ℝ≥0∞):=(zero_le).trans_lt hdim
    exact_mod_cast H
  let C:ℝ≥0∞:=(5:ℝ≥0∞)^d*(ENNReal.ofReal ((dyScale B)⁻¹))^(u:ℝ)
  have hC0:C≠0:=by
    unfold C
    exact mul_ne_zero (pow_ne_zero _ (by norm_num))
      ((ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (dyScale_pos B))) ENNReal.ofReal_ne_top).ne')
  have hCT:C≠⊤:=by
    unfold C
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by norm_num)) (ENNReal.rpow_ne_top_of_nonneg hu.le ENNReal.ofReal_ne_top)
  let ε:ℝ≥0∞:=((4:ℝ≥0∞)*C)⁻¹
  have hε:0<ε:=ENNReal.inv_pos.mpr (ENNReal.mul_ne_top (by norm_num) hCT)
  obtain ⟨S,hS,hD,hCost⟩:=exists_small_diameter_cover E u hdim
    (ENNReal.ofReal_pos.mpr (baseScale_pos B J)) hε
  let e:ℕ→ℝ:=fun n=>dyScale (n+3)
  have he:∀n,0<e n:=fun n=>dyScale_pos _
  choose v hv Q hQ hQC using fun n=>small_cover_with_cost hB u hu (S n) (hD n) (e n) (he n)
  let cost:ℕ→ℝ≥0∞:=fun n=>(Q n).card*(ENNReal.ofReal (baseScale B (v n)))^(u:ℝ)
  have hESum:(∑'n,ENNReal.ofReal (e n))=1/4:=by
    have hES:Summable e:=by
      unfold e dyScale
      simp_rw [pow_add]
      exact (summable_geometric_of_lt_one (by norm_num:0≤((2:ℝ)⁻¹)) (by norm_num:((2:ℝ)⁻¹)<1)).mul_right _
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>(he n).le) hES]
    unfold e dyScale
    simp_rw [pow_add]
    rw [tsum_mul_right,tsum_geometric_of_lt_one (by norm_num:0≤((2:ℝ)⁻¹)) (by norm_num:((2:ℝ)⁻¹)<1)]
    norm_num
    rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num:0<(4:ℝ))]
    norm_num
  have hTot:(∑'n,cost n)≤ 1:=by
    refine (ENNReal.tsum_le_tsum hQC).trans ?_
    rw [ENNReal.tsum_add,ENNReal.tsum_mul_left,hESum]
    have h1:C*ε=1/4:=by
      unfold ε
      rw [ENNReal.mul_inv (Or.inr hCT) (Or.inr hC0),←mul_assoc,mul_comm C ((4:ℝ≥0∞)⁻¹),mul_assoc,
        ENNReal.mul_inv_cancel hC0 hCT,mul_one]
      norm_num
    calc
      _≤ C*ε+1/4:=add_le_add_left (mul_le_mul_right hCost.le _) _
      _≤ 1:=by
        rw [h1]
        have h:ENNReal.ofReal (1/4:ℝ)=1/4:=by
          rw [one_div,ENNReal.ofReal_inv_of_pos (by norm_num:0<(4:ℝ))]
          norm_num
        rw [←h,←ENNReal.ofReal_add (by norm_num:0≤(1/4:ℝ)) (by norm_num:0≤(1/4:ℝ)),←ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hTotFin:(∑'n,cost n)≠⊤:=ne_top_of_le_ne_top (by norm_num) hTot
  let I:ℕ→Set ℕ:=fun j=>{n|v n=J+j ∧ (Q n).Nonempty}
  have hIF:∀j,(I j).Finite:=by
    intro j
    have hp:0<(ENNReal.ofReal (baseScale B (J+j)))^(u:ℝ):=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (baseScale_pos B (J+j))) ENNReal.ofReal_ne_top
    refine (ENNReal.finite_const_le_of_tsum_ne_top hTotFin hp.ne').subset ?_
    intro n hn
    change _≤ cost n
    unfold cost
    rw [hn.1]
    have hcard:1≤((Q n).card:ℝ≥0∞):=by exact_mod_cast Finset.card_pos.mpr hn.2
    exact le_mul_of_one_le_left' hcard
  let F:ℕ→Finset (Lattice d):=fun j=>(hIF j).toFinset.biUnion Q
  refine ⟨F,?_ ,?_⟩
  · intro x hx
    obtain ⟨n,hn⟩:=mem_iUnion.mp (hS hx)
    obtain ⟨p,hp⟩:=mem_iUnion.mp (hQ n hn)
    obtain ⟨hpQ,hpCell⟩:=mem_iUnion.mp hp
    let j:=v n-J
    have he:v n=J+j:=(Nat.add_sub_of_le (hv n)).symm
    have hnI:n∈(hIF j).toFinset:=(Set.Finite.mem_toFinset (hIF j)).mpr ⟨he,⟨p,hpQ⟩⟩
    have hpF:p∈F j:=Finset.mem_biUnion.mpr ⟨n,hnI,hpQ⟩
    rw [he] at hpCell
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨hpF,hpCell⟩⟩⟩
  · intro j
    let q:ℝ≥0∞:=ENNReal.ofReal (baseScale B (J+j))
    have hq0:q≠0:=(ENNReal.ofReal_pos.mpr (baseScale_pos B _)).ne'
    have hqT:q≠⊤:=ENNReal.ofReal_ne_top
    have hqPow0:q^(u:ℝ)≠0:=(ENNReal.rpow_pos (pos_iff_ne_zero.mpr hq0) hqT).ne'
    have hqPowT:q^(u:ℝ)≠⊤:=ENNReal.rpow_ne_top_of_nonneg hu.le hqT
    have hCard:((F j).card:ℝ≥0∞)*q^(u:ℝ)≤ 1:=by
      calc
        _≤((∑n∈(hIF j).toFinset,(Q n).card:ℕ):ℝ≥0∞)*q^(u:ℝ):=
          mul_le_mul_left (by exact_mod_cast Finset.card_biUnion_le) _
        _=∑n∈(hIF j).toFinset,cost n:=by
          push_cast
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro n hn
          unfold cost
          rw [((Set.Finite.mem_toFinset (hIF j)).mp hn).1]
        _≤∑'n,cost n:=ENNReal.sum_le_tsum _
        _≤ 1:=hTot
    have hC':((F j).card:ℝ≥0∞)≤(q^(u:ℝ))⁻¹:=
      (ENNReal.le_div_iff_mul_le (Or.inl hqPow0) (Or.inl hqPowT)).mpr hCard |>.trans_eq (one_div _)
    rw [←ENNReal.rpow_neg] at hC'
    have hFin:q^(-(u:ℝ))≠⊤:=by rw [ENNReal.rpow_neg,ENNReal.inv_ne_top];exact hqPow0
    have hReal:=ENNReal.toReal_mono hFin hC'
    rw [ENNReal.toReal_natCast,←ENNReal.toReal_rpow,ENNReal.toReal_ofReal (baseScale_pos B _).le] at hReal
    exact hReal

end
end R339.Actual

end

/-! ## R339.ActualBadLimsup -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

def captureThreshold (N:ℕ):ℝ:=((N:ℝ)^2)⁻¹
lemma captureThreshold_nonneg (N:ℕ):0≤captureThreshold N:=by unfold captureThreshold;positivity
lemma captureThreshold_summable:Summable captureThreshold:=Real.summable_nat_pow_inv.mpr (by norm_num)
lemma captureThreshold_ennreal_tail:
    Tendsto (fun J:ℕ=>∑'j:ℕ,ENNReal.ofReal (captureThreshold (J+j))) atTop (nhds 0):=by
  have hSum:(∑'n,ENNReal.ofReal (captureThreshold n))≠⊤:=by
    rw [←ENNReal.ofReal_tsum_of_nonneg captureThreshold_nonneg captureThreshold_summable]
    exact ENNReal.ofReal_ne_top
  convert ENNReal.tendsto_sum_nat_add (fun n=>ENNReal.ofReal (captureThreshold n)) hSum using 1
  funext J
  simp_rw [Nat.add_comm J]

def scaleBad {k m:ℕ}(σ:Measure (Param (k+m)))(B:ℕ)(u:NNReal)(N:ℕ):Set (Param (k*m)):=
    badProjectionEvent σ (baseScale B N) u (captureThreshold N)
def badLimsup {k m:ℕ}(σ:Measure (Param (k+m)))(B:ℕ)(u:NNReal):Set (Param (k*m)):=
    ⋂J:ℕ,⋃j:ℕ,scaleBad σ B u (J+j)
lemma badLimsup_measurable {k m:ℕ}(σ:Measure (Param (k+m)))[IsFiniteMeasure σ](B:ℕ)(u:NNReal):
    MeasurableSet (badLimsup σ B u):=
    MeasurableSet.iInter fun J=>MeasurableSet.iUnion fun j=>badProjectionEvent_measurable _ _ _ _

lemma badLimsup_null {k m:ℕ}(μ:Measure (Param (k*m)))(σ:Measure (Param (k+m)))(B:ℕ)(u:NNReal)
    (h:∀ᶠ N:ℕ in atTop,μ (scaleBad σ B u N)≤ENNReal.ofReal (captureThreshold N)):
    μ (badLimsup σ B u)=0:=by
  obtain ⟨J₀,hJ₀⟩:=eventually_atTop.mp h
  have hBound:∀J≥J₀, μ (badLimsup σ B u)≤∑'j:ℕ,ENNReal.ofReal (captureThreshold (J+j)):=by
    intro J hJ
    have hSub:badLimsup σ B u⊆⋃j:ℕ,scaleBad σ B u (J+j):=fun x hx=>mem_iInter.mp hx J
    exact (measure_mono hSub).trans ((measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun j=>hJ₀ _ (hJ.trans (Nat.le_add_right _ _))))
  exact le_antisymm (ge_of_tendsto captureThreshold_ennreal_tail (eventually_atTop.mpr ⟨J₀,hBound⟩)) (zero_le)

/-- Any true low Hausdorff dimension positive projected mass set
forces the actual bad-grid event at infinitely many base-b scales. -/
theorem actual_low_dimension_bad_limsup {k m B:ℕ}(hB:0<B)(σ:Measure (Param (k+m)))[IsFiniteMeasure σ]
    (u:NNReal)(θ:Param (k*m))
    (h:lowerMeasureDim (σ.map (coordinateProjection θ))<(u:ℝ≥0∞)):
    θ∈badLimsup σ B u:=by
  unfold lowerMeasureDim at h
  simp only [iInf_lt_iff,exists_prop] at h
  obtain ⟨E,hE,hMu,hDim⟩:=h
  let τ:=σ.map (coordinateProjection θ)
  have hProj:Measurable (coordinateProjection θ):=(coordinateProjection_lipschitz θ).choose_spec.continuous.measurable
  have hμ:0<τ E:=hMu
  obtain ⟨J₀,hJ₀⟩:=eventually_atTop.mp (captureThreshold_ennreal_tail.eventually (Iio_mem_nhds hμ))
  apply mem_iInter.mpr
  intro J
  let J₁:=max J J₀
  obtain ⟨F,hCover,hCard⟩:=actual_dimension_grid_cover hB E u hDim J₁
  have hExist:∃j:ℕ,θ∈scaleBad σ B u (J₁+j):=by
    by_contra! hNo
    have hMassBound:∀j:ℕ, τ (gridUnion (baseScale B (J₁+j)) (F j))≤
       ENNReal.ofReal (captureThreshold (J₁+j)):=by
      intro j
      rw [Measure.map_apply hProj (gridUnion_measurable _ _)]
      apply le_of_not_gt
      intro hBad
      exact hNo j ⟨F j,hCard j,hBad.le⟩
    have hTotal:τ E≤∑'j:ℕ,ENNReal.ofReal (captureThreshold (J₁+j)):=
      (measure_mono hCover).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hMassBound))
    exact not_le_of_gt (hJ₀ J₁ (le_max_right _ _)) hTotal
  obtain ⟨j,hj⟩:=hExist
  refine mem_iUnion.mpr ⟨J₁-J+j,?_⟩
  rwa [←Nat.add_assoc,Nat.add_sub_of_le (le_max_left J J₀)]

theorem actual_badLimsup_receiver {k m B:ℕ}(hB:0<B)(μ:Measure (Param (k*m)))
    (σ:Measure (Param (k+m)))[IsFiniteMeasure σ](u:NNReal)
    (h:∀ᶠ N:ℕ in atTop,μ (scaleBad σ B u N)≤ENNReal.ofReal (captureThreshold N)):
    ∀ᵐ θ∂μ,(u:ℝ≥0∞)≤lowerMeasureDim (σ.map (coordinateProjection θ)):=by
  have hNull:=badLimsup_null μ σ B u h
  have hA:∀ᵐ θ∂μ,θ∉badLimsup σ B u:=ae_iff.mpr (by simpa using hNull)
  filter_upwards [hA] with θ H
  apply le_of_not_gt
  exact fun h=>H (actual_low_dimension_bad_limsup hB σ u θ h)
end
end R339.Actual

end

/-! ## R339.ExternalCSWZInput -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section

/-- Actual finite-scale all-hyperplane spread-out condition, expressed
on the original finite direction cubes and all singular dyadic scales
through j=B*N. The chosen sup-norm neighborhood is contained in the
Euclidean neighborhood tested in CSWZ, so this is a sufficient
(stronger) hypothesis once one translates normalized normals. -/
def DiscreteSpread {D:ℕ}(B N:ℕ)(F:Finset (Fin D→ℕ))(β C:ℝ):Prop:=
    ∀T⊆F,∀ℓ:ℕ,(∀x∈cellUnion (2^B) N T,ℓ≤(singularScales (cellUnion (2^B) N T) x (B*N) β).card)→
      (T.card:ℝ)/(F.card:ℝ)≤ C*(2:ℝ)^(-β*(ℓ:ℝ))

def DiscreteFrostman {d:ℕ}(P:Finset (Param d))(δ t C:ℝ):Prop:=
    ∀x:Param d,∀r:ℝ,δ≤r→
      ((P.filter fun y=>y∈ball x r).card:ℝ)≤ C*r^t*(P.card:ℝ)

def Separated {d:ℕ}(P:Finset (Param d))(δ:ℝ):Prop:=
    ∀x∈P,∀y∈P,x≠y→δ≤ dist x y

/-- Exact external finite projection receiver needed by this manuscript.
This is a named PROPOSITION, not an axiom or a proved theorem. It is
the coordinate-chart version of Cohen–Shmerkin–Wang–Zakharov,
arXiv:2610.13682v1, Definition 1.5/Theorem 1.7 after lattice/metric
normalization and harmless covering constants. It is intentionally
left as an explicit premise of the receiver until the deep external
proof itself has been formalized. This statement does NOT assume the
paper's projection-law conclusion. -/
def CSWZDiscreteInput (B k m:ℕ):Prop:=
  ∀ β t η:ℝ,0<β→0<t→t<k→0<η→
    ∃ ε c:ℝ,∃J:ℕ,0<ε∧0<c∧
      ∀ N≥J,∀F:Finset (Fin (k*m)→ℕ),
        F.Nonempty→(cellUnion (2^B) N F⊆unitCube (k*m))→
        DiscreteSpread B N F β ((baseScale B N)^(-ε))→
        ∀P:Finset (Param (k+m)),P.Nonempty→
          (∀p∈P,p∈unitCube (k+m))→Separated P (baseScale B N)→
          DiscreteFrostman P (baseScale B N) t ((baseScale B N)^(-ε))→
          ∃g∈F,∀θ∈baseCell (2^B) N g,∀Q⊆P,
            (baseScale B N)^ε*(P.card:ℝ)≤ Q.card→
            c*(baseScale B N)^(η-t)≤(projectionCoverCount (baseScale B N) (Q.image (coordinateProjection θ)):ℝ)
end
end R339.Actual

end

/-! ## R339.CSWZLiteralGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

-- Euclidean distance in the original slope coordinates, rather than
-- the sup metric used by R339's internal cube refinement arguments.
def euclideanDist {D:ℕ}(x y:Param D):ℝ:=Real.sqrt (∑i:Fin D,(x i-y i)^2)
lemma euclideanDist_nonneg {D:ℕ}(x y:Param D):0≤euclideanDist x y:=Real.sqrt_nonneg _
lemma euclideanDist_eq {D:ℕ}(x y:Param D):
    euclideanDist x y=dist ((WithLp.equiv 2 (Param D)).symm x : EuclideanSpace ℝ (Fin D)) ((WithLp.equiv 2 (Param D)).symm y):=by
  rw [EuclideanSpace.dist_eq]
  simp [euclideanDist,Real.dist_eq,sq_abs]
lemma dist_le_euclideanDist {D:ℕ}(x y:Param D):dist x y≤euclideanDist x y:=by
  apply (dist_pi_le_iff (euclideanDist_nonneg x y)).mpr
  intro i
  rw [Real.dist_eq]
  have H:(x i-y i)^2≤∑j:Fin D,(x j-y j)^2:=Finset.single_le_sum (f:=fun j:Fin D=>(x j-y j)^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
  unfold euclideanDist
  rw [←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt H
lemma euclideanDist_le_mul_dist {D:ℕ}(x y:Param D):euclideanDist x y≤((D:ℝ)+1)*dist x y:=by
  unfold euclideanDist
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  calc
    _≤∑i:Fin D,(dist x y)^2:=Finset.sum_le_sum fun i _=>by
      have H:=dist_le_pi_dist x y i
      rw [Real.dist_eq] at H
      exact sq_le_sq.mpr (H.trans_eq (abs_of_nonneg dist_nonneg).symm)
    _=(D:ℝ)*(dist x y)^2:=by simp
    _≤(((D:ℝ)+1)*dist x y)^2:=by
      have h0:0≤(D:ℝ):=by positivity
      nlinarith [mul_nonneg h0 (sq_nonneg (dist x y)),sq_nonneg ((D:ℝ)*dist x y)]

/-- Literal rank-one model normal x⊗y, with actual matrix coordinates. -/
def modelNormal {k m:ℕ}(x:Param k)(y:Param m):Param (k*m):=
  fun h=>x (finProdFinEquiv.symm h).1*y (finProdFinEquiv.symm h).2
lemma modelNormal_ne_zero {k m:ℕ}{x:Param k}{y:Param m}(hx:x≠0)(hy:y≠0):modelNormal x y≠0:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hx
  obtain ⟨j,hj⟩:=Function.ne_iff.mp hy
  intro h
  have H:=congrFun h (finProdFinEquiv (i,j))
  simp [modelNormal] at H
  exact H.elim hi hj

def normalL1 {D:ℕ}(v:Param D):ℝ:=∑i,|v i|
lemma normalL1_pos {D:ℕ}{v:Param D}(hv:v≠0):0<normalL1 v:=by
  obtain ⟨i,hi⟩:=Function.ne_iff.mp hv
  exact (abs_pos.mpr hi).trans_le (Finset.single_le_sum (fun j _=>abs_nonneg (v j)) (Finset.mem_univ i))
def normalizedNormal {D:ℕ}(v:Param D):Param D:=fun i=>v i/normalL1 v
lemma normalizedNormal_unit {D:ℕ}{v:Param D}(hv:v≠0):unitL1 (normalizedNormal v):=by
  unfold unitL1 normalizedNormal
  simp_rw [abs_div,abs_of_pos (normalL1_pos hv)]
  rw [←Finset.sum_div]
  exact div_self (normalL1_pos hv).ne'
lemma normalizedNormal_dot {D:ℕ}(v y:Param D):scalarDot (normalizedNormal v) y=scalarDot v y/normalL1 v:=by
  unfold scalarDot normalizedNormal
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring
lemma dot_le_dist {D:ℕ}(v x y:Param D)(hv:unitL1 v):|scalarDot v x-scalarDot v y|≤dist x y:=by
  rw [←scalarDot_sub]
  unfold scalarDot
  calc
    _≤∑i,|v i*((x-y) i)|:=Finset.abs_sum_le_sum_abs _ _
    _=∑i,|v i| *|x i-y i|:=by simp [abs_mul]
    _≤∑i,|v i| *dist x y:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (by simpa [Real.dist_eq] using dist_le_pi_dist x y i) (abs_nonneg _)
    _=dist x y:=by rw [←Finset.sum_mul,hv,one_mul]

/-- Literal Euclidean open tube around a real rank-one model
hyperplane, expressed by its actual point witness. Exact equivalence
to dist-to-H < width follows from the metric infimum. -/
def EuclideanModelTube {k m:ℕ}(a:Param k)(b:Param m)(u w:ℝ)(θ:Param (k*m)):Prop:=
  ∃p:Param (k*m),scalarDot (modelNormal a b) p=u∧euclideanDist θ p<w

def LiteralSingular {k m:ℕ}(Θ:Set (Param (k*m)))(x:Param (k*m))(r β:ℝ):Prop:=
  ∃a:Param k,∃b:Param m,∃u:ℝ,a≠0∧b≠0∧∀y∈Θ,euclideanDist y x<r→EuclideanModelTube a b u (β*r) y

theorem literalSingular_imp_actual {k m:ℕ}{Θ:Set (Param (k*m))}{x:Param (k*m)}{r β γ:ℝ}
    (hr:0<r)(hβ:β≤γ)(h:LiteralSingular Θ x r β):actualSingular Θ x r γ:=by
  obtain ⟨a,b,u,ha,hb,h⟩:=h
  let v:=modelNormal a b
  have hv:v≠0:=modelNormal_ne_zero ha hb
  let n:=normalizedNormal v
  have hn:unitL1 n:=normalizedNormal_unit hv
  refine ⟨n,u/normalL1 v,hn,?_⟩
  intro y hy hDist
  have hEu:euclideanDist y x<r:= (euclideanDist_le_mul_dist y x).trans_lt (by
    have H:0<((k*m:ℕ):ℝ)+1:=by positivity
    have H' := (lt_div_iff₀ H).mp hDist
    linarith)
  obtain ⟨p,hp,hTube⟩:=h y hy hEu
  have hDot:scalarDot n p=u/normalL1 v:=by rw [normalizedNormal_dot]; exact congrArg (fun z:ℝ=>z/normalL1 v) hp
  rw [←hDot]
  exact (dot_le_dist n y p hn).trans ((dist_le_euclideanDist y p).trans (hTube.le.trans (mul_le_mul_of_nonneg_right hβ hr.le)))

def literalSingularScales {k m:ℕ}(Θ:Set (Param (k*m)))(x:Param (k*m))(j:ℕ)(β:ℝ):Finset ℕ:=
  (Finset.range (j+1)).filter fun i=>LiteralSingular Θ x (dyScale i) β
lemma literalSingularScales_subset {k m:ℕ}(Θ:Set (Param (k*m)))(x:Param (k*m))(j:ℕ){β γ:ℝ}(hβ:β≤γ):
    literalSingularScales Θ x j β⊆singularScales Θ x j γ:=by
  intro i hi
  obtain ⟨hi,hS⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hi,literalSingular_imp_actual (dyScale_pos i) hβ hS⟩

def LiteralSpread {k m:ℕ}(B N:ℕ)(F:Finset (Fin (k*m)→ℕ))(β C:ℝ):Prop:=
  ∀T⊆F,∀ℓ:ℕ,(∀x∈cellUnion (2^B) N T,ℓ≤(literalSingularScales (cellUnion (2^B) N T) x (B*N) β).card)→
    (T.card:ℝ)≤C*(2:ℝ)^(-β*(ℓ:ℝ))*(F.card:ℝ)

theorem discreteSpread_literal {B N k m:ℕ}{F:Finset (Fin (k*m)→ℕ)}(hF:F.Nonempty)
    {γ β C:ℝ}(hγ:γ≥β)(hC:0≤C)(h:DiscreteSpread B N F γ C):LiteralSpread B N F β C:=by
  intro T hT ℓ hSing
  have hSing':∀x∈cellUnion (2^B) N T,ℓ≤(singularScales (cellUnion (2^B) N T) x (B*N) γ).card:=
    fun x hx=>(hSing x hx).trans (Finset.card_le_card (literalSingularScales_subset _ _ _ hγ))
  have hBound: (T.card:ℝ)≤C*(2:ℝ)^(-γ*(ℓ:ℝ))*(F.card:ℝ):=
    (div_le_iff₀ (by exact_mod_cast hF.card_pos:0<(F.card:ℝ))).mp (h T hT ℓ hSing')
  exact hBound.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith [mul_nonneg (sub_nonneg.mpr hγ) (Nat.cast_nonneg ℓ)])) hC) (Nat.cast_nonneg _))
end
end R339.CSWZ

end

/-! ## R339.CSWZLiteralProjection -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def LiteralGridFrostman {d:ℕ}(δ t C:ℝ)(J:ℕ)(P:Finset (Param d)):Prop:=
  ∀i≤J,∀u:Lattice d,
    (projectionCoverCount δ (P.filter fun x=>x∈gridCell (dyScale i) u):ℝ)≤
      C*(dyScale i)^t*(projectionCoverCount δ P:ℝ)

lemma separated_gridIndex_inj {d:ℕ}{P:Finset (Param d)}{δ:ℝ}(hδ:0<δ)(hSep:Separated P δ):
    Set.InjOn (gridIndex δ) (P:Set (Param d)):=by
  intro x hx y hy he
  by_contra! hne
  have hxC: x∈gridCell δ (gridIndex δ x):=(gridCell_iff hδ _ _).mpr rfl
  have hyC: y∈gridCell δ (gridIndex δ x):=(gridCell_iff hδ _ _).mpr he.symm
  have H:dist x y<δ:=by
    apply (dist_pi_lt_iff hδ).mpr
    intro i
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [(hxC i).1,(hyC i).2],by linarith [(hyC i).1,(hxC i).2]⟩
  exact not_le_of_gt H (hSep x hx y hy hne)
lemma separated_projectionCoverCount {d:ℕ}{P:Finset (Param d)}{δ:ℝ}(hδ:0<δ)(hSep:Separated P δ):
    projectionCoverCount δ P=P.card:=Finset.card_image_of_injOn (separated_gridIndex_inj hδ hSep)
lemma separated_subset {d:ℕ}{P Q:Finset (Param d)}{δ:ℝ}(h:Separated P δ)(hQ:Q⊆P):Separated Q δ:=
  fun x hx y hy hn=>h x (hQ hx) y (hQ hy) hn

lemma gridCell_subset_ball {d:ℕ}{r:ℝ}(hr:0<r)(u:Lattice d):
    gridCell r u⊆ball (gridCenter r u) (2*r):=fun x hx=>
      (grid_dist_center hr hx).trans_lt (by linarith)

theorem discreteFrostman_literal {d B N:ℕ}{P:Finset (Param d)}{t C:ℝ}
    (hSep:Separated P (baseScale B N))(hDF:DiscreteFrostman P (baseScale B N) t C):
    LiteralGridFrostman (baseScale B N) t (C*(2:ℝ)^t) (B*N) P:=by
  intro i hi u
  let r:=dyScale i
  let δ:=baseScale B N
  have hδ:0<δ:=baseScale_pos B N
  have hr:0<r:=dyScale_pos i
  have hδr:δ≤r:=dyScale_le i (B*N) hi
  have hQ:P.filter (fun x=>x∈gridCell r u)⊆P.filter (fun x=>x∈ball (gridCenter r u) (2*r)):=by
    intro x hx
    obtain ⟨hxP,hxC⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxP,gridCell_subset_ball hr u hxC⟩
  have hCard:((P.filter fun x=>x∈gridCell r u).card:ℝ)≤((P.filter fun x=>x∈ball (gridCenter r u) (2*r)).card:ℝ):=by exact_mod_cast Finset.card_le_card hQ
  rw [separated_projectionCoverCount (baseScale_pos B N) hSep,
    separated_projectionCoverCount hδ (separated_subset hSep (Finset.filter_subset _ _))]
  refine hCard.trans ((hDF (gridCenter r u) (2*r) (by linarith)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num) hr.le]
  ring
lemma literalFrostman_mono {d J:ℕ}{δ t C C':ℝ}{P:Finset (Param d)}(h:C≤C')
    (hF:LiteralGridFrostman δ t C J P):LiteralGridFrostman δ t C' J P:=by
  intro i hi u
  exact (hF i hi u).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (dyScale_pos i).le _)) (Nat.cast_nonneg _))

/-- CSWZ Theorem 1.7's literal Euclidean-model-hyperplane and dyadic
counting form restricted to the positive chart cube and scales j=B*N.
No assertion of this proposition is made. Later a genuine theorem
would have to establish it from the Furstenberg estimate. -/
def LiteralProjectionInput (B k m:ℕ):Prop:=
  ∀s t η:ℝ,0< s→s≤1→0<t→t≤k→0<η→
  ∃ε:ℝ,∃J:ℕ,0<ε∧∀N≥J,∀F:Finset (Fin (k*m)→ℕ),
    F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
    LiteralSpread B N F s ((baseScale B N)^(-ε))→
    ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,p∈unitCube (k+m))→
      LiteralGridFrostman (baseScale B N) t ((baseScale B N)^(-ε)) (B*N) P→
      ∃G⊆F,((1-(baseScale B N)^ε)*(F.card:ℝ))≤G.card∧
        ∀g∈G,∀θ∈baseCell (2^B) N g,∀Q⊆P,
          (baseScale B N)^ε*(projectionCoverCount (baseScale B N) P:ℝ)≤projectionCoverCount (baseScale B N) Q→
          (baseScale B N)^(η-t)≤(projectionCoverCount (baseScale B N) (Q.image (coordinateProjection θ)):ℝ)

lemma baseScale_positive_power_tendsto {B:ℕ}(hB:0<B){ε:ℝ}(he:0<ε):
    Tendsto (fun N:ℕ=>(baseScale B N)^ε) atTop (𝓝 0):=by
  have hq:=dyScale_pos B
  have hq1:=baseScale_lt_one hB
  have hbase:0<(dyScale B)^ε:=Real.rpow_pos_of_pos hq _
  have hbase1:(dyScale B)^ε<1:=by
    calc
      _<(1:ℝ)^ε:=Real.rpow_lt_rpow hq.le hq1 he
      _=1:=Real.one_rpow _
  have hEq:(fun N:ℕ=>(baseScale B N)^ε)=(fun N:ℕ=>((dyScale B)^ε)^N):=by
    funext N
    rw [baseScale_eq_pow,←Real.rpow_natCast,←Real.rpow_mul hq.le,mul_comm,Real.rpow_mul hq.le,Real.rpow_natCast]
  rw [hEq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hbase.le hbase1

/-- Exact relation from the literal Theorem 1.7 to the R339 receiver.
Actual Euclidean spread singular scales, ball→grid Frostman, cardinal
counts of separated finite sets and the constant/exponent loss are
all verified. The external theorem remains an explicit proposition. -/
theorem literalProjection_imp_discrete (B k m:ℕ)(hB:0<B)(hInput:LiteralProjectionInput B k m):CSWZDiscreteInput B k m:=by
  intro β t η hβ ht htk hη
  let s:=min β 1
  have hs:0< s:=lt_min hβ (by norm_num)
  obtain ⟨ε0,J0,he0,hInput⟩:=hInput s t η hs (min_le_right _ _) ht htk.le hη
  let ε:=ε0/2
  have he:0<ε:=by dsimp [ε];linarith
  have hc:0<(2:ℝ)^(-t):=Real.rpow_pos_of_pos (by norm_num) _
  have hT:=baseScale_positive_power_tendsto hB he
  have hTail:∀ᶠ N:ℕ in atTop,(baseScale B N)^ε<(2:ℝ)^(-t):=hT.eventually (gt_mem_nhds hc)
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨ε,1,max (max J0 J1) 1,he,by norm_num,?_⟩
  intro N hN F hF hCube hSpread P hP hPunit hSep hDF
  have hN0:0<N:=by omega
  let δ:=baseScale B N
  have hδ:0<δ:=baseScale_pos B N
  have hδ1:δ<1:=baseScale_lt_one (Nat.mul_pos hB hN0)
  have hBudget:δ^ε<(2:ℝ)^(-t):=hJ1 N (by omega)
  have hExp:ε≤ε0:=by dsimp [ε];linarith
  have hComp:δ^(-ε)≤δ^(-ε0):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
  have hLost:δ^(-ε)*(2:ℝ)^t≤δ^(-ε0):=by
    rw [Real.rpow_neg hδ.le,Real.rpow_neg hδ.le]
    have hPos:0<δ^ε:=Real.rpow_pos_of_pos hδ _
    have hPos':0<δ^ε0:=Real.rpow_pos_of_pos hδ _
    have hEq:δ^ε0=δ^ε*δ^ε:=by rw [←Real.rpow_add hδ];congr 1;dsimp [ε];ring
    rw [hEq,mul_comm ((δ^ε)⁻¹),←div_eq_mul_inv,←one_div,div_le_div_iff₀ hPos (mul_pos hPos hPos)]
    have H:(2:ℝ)^t*δ^ε≤1:=by
      calc
        _≤(2:ℝ)^t*(2:ℝ)^(-t):=mul_le_mul_of_nonneg_left hBudget.le (Real.rpow_nonneg (by norm_num) _)
        _=1:=by rw [←Real.rpow_add (by norm_num:0<(2:ℝ)),add_neg_cancel,Real.rpow_zero]
    nlinarith [mul_le_mul_of_nonneg_right H hPos.le]
  have hLiteralSpread:LiteralSpread B N F s (δ^(-ε0)):=by
    have H:=discreteSpread_literal hF (min_le_left β 1) (Real.rpow_nonneg hδ.le _) hSpread
    intro T hT ℓ hSing
    exact (H T hT ℓ hSing).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hComp (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _))
  obtain ⟨G,hGF,hGCard,hGood⟩:=hInput N (by omega) F hF hCube hLiteralSpread P hP hPunit
    (literalFrostman_mono hLost (discreteFrostman_literal hSep hDF))
  have hGPos:0<(G.card:ℝ):=(mul_pos (sub_pos.mpr (by
      calc
        δ^ε0 < (1:ℝ)^ε0:=Real.rpow_lt_rpow hδ.le hδ1 he0
        _=1:=Real.one_rpow _)) (by exact_mod_cast hF.card_pos)).trans_le hGCard
  have hG:G.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hGPos)
  obtain ⟨g,hg⟩:=hG
  refine ⟨g,hGF hg,?_⟩
  intro θ hθ Q hQP hCard
  have hPCount:=separated_projectionCoverCount hδ hSep
  have hQCount:=separated_projectionCoverCount hδ (separated_subset hSep hQP)
  have hMul:δ^ε0*(P.card:ℝ)≤δ^ε*(P.card:ℝ):=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le hExp) (Nat.cast_nonneg _)
  have H:=hGood g hg θ hθ Q hQP (by rw [hPCount,hQCount];exact hMul.trans hCard)
  simpa using H
end
end R339.CSWZ

end
