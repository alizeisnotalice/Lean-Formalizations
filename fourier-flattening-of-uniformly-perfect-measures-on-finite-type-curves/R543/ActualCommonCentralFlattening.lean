module

public import R543.ActualANCCommonSpread

@[expose] public section

/-! Shared rather than point-dependent singular marks in the actual finite
CSWZ pair inverse theorem. The proof reuses the R339 verified geometry and
keeps the geometric slab width independent of the measure's exponent. -/

namespace R543.Actual
open R339.Actual R339.CSWZ Finset Filter MeasureTheory Set
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

theorem low_blocks_common_singular {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (hL:12 ≤ L)(P:Finset (Param d))(hP:P.Nonempty)(t:Param d)
    (J:Finset ℕ)(hJ:J⊆Finset.range n)(β:ℝ)(hβ:0 < β)
    (hβL:dyScale (L/2) ≤ β)
    (hCent:∀x∈t+ᵥP,∀i < n,centralAt L i x)
    (hPlane:∀i∈J,∀u∈cubeParent L i (t+ᵥP),planeHitChildren b (baseScale L (i+1))
      (cubeChildren L i (cubeParent L (i+1) (t+ᵥP)) u)):
    ∃I:Finset ℕ, I⊆Finset.range (L*n+1) ∧
      (∀i∈I,∀x∈P,actualSingular (P:Set (Param d)) x (dyScale i) β) ∧
      (J.card:ℝ)*(L:ℝ)/3 ≤ (I.card:ℝ) := by
  let K := Finset.Icc 2 (L/2)
  let f := fun p:ℕ×ℕ=>L*p.1+p.2
  have hInj:Set.InjOn f (J×ˢK:Finset (ℕ×ℕ)) := by
    intro p hp q hq he
    have hp':p.2∈K := (Finset.mem_product.mp hp).2
    have hq':q.2∈K := (Finset.mem_product.mp hq).2
    have hpk:p.2 < L := by have H: p.2 ≤ L/2 := (Finset.mem_Icc.mp hp').2;omega
    have hqk:q.2 < L := by have H:q.2 ≤ L/2 := (Finset.mem_Icc.mp hq').2;omega
    change L*p.1+p.2=L*q.1+q.2 at he
    have h2 := congrArg (fun z:ℕ=>z%L) he
    have he2:p.2=q.2 := by simpa [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt hpk,Nat.mod_eq_of_lt hqk] using h2
    apply Prod.ext
    · rw [he2] at he
      exact Nat.eq_of_mul_eq_mul_left (by omega:0 < L) (Nat.add_right_cancel he)
    · exact he2
  have hAll:∀x∈P,(J×ˢK).image f⊆singularScales (P:Set (Param d)) x (L*n) β := by
    intro x hx a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hpJ,hpK⟩ := Finset.mem_product.mp hp
    have hi:p.1 < n := Finset.mem_range.mp (hJ hpJ)
    obtain ⟨hq2,hqL⟩ := Finset.mem_Icc.mp hpK
    have hq:p.2 ≤ L := by omega
    have hj:L*p.1+p.2 ≤ L*n := by
      calc
        _ ≤ L*(p.1+1) := by rw [Nat.mul_succ];omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by unfold f;omega),?_⟩
    let r := dyScale (L*p.1+p.2)
    have hr:0 < r := dyScale_pos _
    have hrS:r ≤ baseScale L p.1/4 := by
      unfold r baseScale
      rw [show L*p.1+p.2=p.2+L*p.1 by omega]
      unfold dyScale
      rw [pow_add]
      have H:((2:ℝ)⁻¹)^p.2 ≤ 1/4 := by
        have H:=dyScale_le 2 p.2 hq2
        norm_num [dyScale] at H ⊢
        exact H
      nlinarith [mul_le_mul_of_nonneg_right H (pow_nonneg (by norm_num:(0:ℝ) ≤ 2⁻¹) (L*p.1))]
    have hChild:baseScale L (p.1+1) ≤ β*r := by
      have he:baseScale L (p.1+1)=dyScale (L-p.2)*r := by
        unfold baseScale r dyScale
        rw [←pow_add,Nat.mul_succ]
        congr 1
        omega
      rw [he]
      have H:dyScale (L-p.2) ≤ β := (dyScale_le (L/2) (L-p.2) (by omega)).trans hβL
      exact mul_le_mul_of_nonneg_right H hr.le
    have hx':x+t∈t+ᵥP := Finset.mem_vadd_finset.mpr ⟨x,hx,by simp [vadd_eq_add,add_comm]⟩
    exact translate_singular_back P t x r β (central_plane_parent_singular b (t+ᵥP) (x+t) hx' (hCent _ hx' _ hi) (hPlane _ hpJ) r β hr hrS hChild)
  let I := (J×ˢK).image f
  have hK:K.card=L/2-1 := by simp [K,Nat.card_Icc]
  have hcard : I.card=J.card*(L/2-1) := by
    unfold I
    rw [Finset.card_image_of_injOn hInj,Finset.card_product,hK]
  obtain ⟨x,hx⟩ := hP
  refine ⟨I,?_,?_,?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp (hAll x hx hi)).1
  · intro i hi z hz
    exact (Finset.mem_filter.mp (hAll z hz hi)).2
  have hRate:(L:ℝ)/3 ≤ ((L/2-1:ℕ):ℝ) := by
    have H':L ≤ 2*(L/2)+1 := by omega
    have H'':(L:ℝ) ≤ 2*((L/2:ℕ):ℝ)+1 := by exact_mod_cast H'
    rw [Nat.cast_sub (by omega:1 ≤ L/2)]
    have hR:(12:ℝ) ≤ L := by exact_mod_cast hL
    linarith
  rw [hcard]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left hRate (Nat.cast_nonneg J.card)]


theorem actual_central_common_flattening {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0 < d)(b:OrthonormalBasis (Fin d) ℝ E)
    (α β κ:ℝ)(hα:0 ≤ α)(hαd:α < d)(hβ:0 < β)(hκ:0 < κ)(Lmin:ℕ):
    ∃L:ℕ,Lmin ≤ L∧12 ≤ L∧∃ε:ℝ,0 < ε∧∃n0:ℕ,∀n ≥ n0,
      ∀A B:Finset (Param d),A.Nonempty→B.Nonempty→
      GridPoints (baseScale L n) A→GridPoints (baseScale L n) B→
      (∀x∈A,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3)→
      (∀x∈B,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3)→
      (A.card:ℝ) ≤ (baseScale L n)^(-α)→
      ∀u v:Param d→ℝ,(∀x∈A,0 ≤ u x)→(∀x∈B,0 ≤ v x)→
      (∑x∈A,u x=1)→(∑x∈B,v x=1)→
      commonSpread B v (L*n) β κ ((baseScale L n)^(-2*ε))→
      finiteL2 (A+B) (finiteConv A B u v) < (baseScale L n)^ε*finiteL2 A u := by
  have hd':0 < (d:ℝ) := by exact_mod_cast hd0
  let g := ((d:ℝ)-α)/(2*d)
  have hg:0 < g := div_pos (sub_pos.mpr hαd) (by positivity)
  have he:α=(1-2*g)*(d:ℝ) := by unfold g;field_simp [hd'.ne'] <;> ring
  have hg1:g ≤ 1/2 := by
    have H:0 ≤ (1-2*g)*(d:ℝ) := he ▸ hα
    have H':0 ≤ 1-2*g := nonneg_of_mul_nonneg_left H hd'
    linarith
  let ζ := min g (min (κ*g/12) (1/4))
  have hζ:0 < ζ := lt_min hg (lt_min (by positivity) (by norm_num))
  have hζg:ζ ≤ g := min_le_left _ _
  have hζs:ζ ≤ κ*g/12 := (min_le_right _ _).trans (min_le_left _ _)
  have hζ1:ζ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  have hTail:∀ᶠ m:ℕ in atTop,dyScale m < β := by
    simpa only [Real.rpow_one] using (dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).eventually (gt_mem_nhds hβ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hTail
  let L0 := max Lmin (max 12 (2*M))
  obtain ⟨L,hL0,hL4,ε0,hε0,n0,H⟩ := actual_CSWZ_pair hd hd0 b ζ hζ hζ1 L0
  have hLmin:Lmin ≤ L := (le_max_left _ _).trans hL0
  have hL12:12 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL0)
  have hL:0 < L := by omega
  have hLM:M ≤ L/2 := by
    have H':2*M ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL0)
    omega
  let ε := min ε0 (κ*g/24)
  have hε:0 < ε := lt_min hε0 (by positivity)
  have hεa:ε ≤ ε0 := min_le_left _ _
  have hεb:ε ≤ κ*g/24 := min_le_right _ _
  refine ⟨L,hLmin,hL12,ε,hε,n0+1,?_⟩
  intro n hn A B hA hB hAg hBg hAH hBH hAc u v hu hv hmu hmv hSpread
  let δ := baseScale L n
  have hδ:0 < δ := baseScale_pos _ _
  have hδ1:δ < 1 := baseScale_lt_one (Nat.mul_pos hL (by omega:0 < n))
  have hLog:0 < blockLog L := blockLog_pos hL
  apply lt_of_not_ge
  intro hConv
  have hFail:δ^ε0*finiteL2 A u ≤ finiteL2 (A+B) (finiteConv A B u v) := 
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le hεa) (by unfold finiteL2;positivity)).trans hConv
  obtain ⟨P,hPA,Q,hQB,t,hPn,hQn,huP,hvQ,ht,hQH,hCent,hMass,R,hR,hAlt⟩ := H n (by omega) A B hA hB hAg hBg hAH hBH u v hu hv hmu hmv hFail
  have hPg := gridPoint_subset hAg hPA
  have hPHalf:∀x∈P,∀i,0 ≤ x i∧x i < 1 := fun x hx i=>⟨by linarith only [(hAH x (hPA hx) i).1],by linarith only [(hAH x (hPA hx) i).2]⟩
  have hPsize:(P.card:ℝ) ≤ δ^(-α) := (by exact_mod_cast Finset.card_le_card hPA:(P.card:ℝ) ≤ A.card).trans hAc
  have hPlog := Real.log_le_log (by exact_mod_cast hPn.card_pos : 0 < (P.card:ℝ)) hPsize
  change Real.log P.card ≤ Real.log (dyScale (L*n)^(-α)) at hPlog
  rw [dyScale_pow_exp,Real.log_exp] at hPlog
  have hPlog':Real.log P.card ≤ α*(n:ℝ)*blockLog L := by linarith only [hPlog,nat_block_exp L n α]
  let J := (Finset.range n).filter (fun i=>Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L)
  have hJ:g*(n:ℝ) ≤ (J.card:ℝ) := actual_branch_low_count hL hd0 P hPg hPHalf R hR α ζ g hα hζ.le hg hζg he hPlog'
  have hPlane:∀i∈J,∀z∈cubeParent L i (t+ᵥQ),
      planeHitChildren b (baseScale L (i+1)) (cubeChildren L i (cubeParent L (i+1) (t+ᵥQ)) z) := by
    intro i hi
    have hi':i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    refine (hAlt i hi').resolve_left ?_
    intro HA
    have Hlog := Real.log_le_log (Real.rpow_pos_of_pos (dyScale_pos L) _) HA
    rw [dyScale_pow_exp,Real.log_exp] at Hlog
    have HJ:Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L := (Finset.mem_filter.mp hi).2
    rw [blockLog_eq] at HJ
    linarith only [Hlog,HJ]
  obtain ⟨I,hI,hSing,hSize⟩ := low_blocks_common_singular b hL12 Q hQn t J
    (Finset.filter_subset _ _) β hβ (hM _ hLM).le hCent hPlane
  have hRate : (g*(n:ℝ))*L/3 ≤ (I.card:ℝ) :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg _)) (by norm_num)).trans hSize
  have hSM := hSpread Q hQB I hI hSing
  have hExp:ζ < κ*g/3-2*ε := by linarith only [hζs,hεb,mul_pos hκ hg]
  have hFinal:(2:ℝ)^(-κ*(I.card:ℝ)) ≤ δ^(κ*g/3) := by
    change (2:ℝ)^(-κ*(I.card:ℝ)) ≤ dyScale (L*n)^(κ*g/3)
    rw [dyScale_pow_exp,Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hRate (mul_nonneg hκ.le (Real.log_nonneg (by norm_num:1 ≤ (2:ℝ))))]
  have hU:δ^ζ ≤ δ^(κ*g/3-2*ε) := by
    calc
      _ ≤ ∑x∈Q,v x := hMass
      _ ≤ δ^(-2*ε)*(2:ℝ)^(-κ*(I.card:ℝ)) := hSM
      _ ≤ δ^(-2*ε)*δ^(κ*g/3) := mul_le_mul_of_nonneg_left hFinal (Real.rpow_nonneg hδ.le _)
      _=_ := by rw [←Real.rpow_add hδ];congr 1;ring
  exact not_le_of_gt (Real.rpow_lt_rpow_of_exponent_gt hδ hδ1 hExp) hU
end
end R543.Actual
