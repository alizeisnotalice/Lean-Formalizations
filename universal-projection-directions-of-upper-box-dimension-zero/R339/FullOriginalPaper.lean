module

public import R339.CSWZRankTreeEntropyInput
public import R339.CSWZUniformZoomProfile
public import R339.CSWZSlabletGainProduct
public import R339.CSWZSlabletMidGeometry
public import R339.CSWZUniformCriticalImprove
public import R339.CSWZGaussianQuadratic
public import R339.CSWZProjectionFromFurst
public import R339.CSWZAffineNormalization
public import R339.ActualRetained
public import R339.CSWZLiteralProjection

/-! ## R339.CSWZCriticalStrictCube -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Strict half-open variant of the actual critical theorem. It is
equivalent to the original closed unit cube version, since the
boundary portions can be selected and translated by integer unit
vectors before applying the estimate. -/
def StrictCriticalFurst (B k m:ℕ)(s η:ℝ):Prop:=
  ∀ρ:ℝ,0 < ρ→∃ε:ℝ,∃J:ℕ,0 < ε∧
    ∀N ≥ J,∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
    ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,∀i,0 ≤ p i∧p i < 1)→GridPoints (baseScale B N) P→
    LiteralGridFrostman (baseScale B N) (k:ℝ) ((baseScale B N)^(-ε)) (B*N) P→
    ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Fin (k*m)→ℕ),
    (∀p∈P,S p⊆F∧(S p).card=M∧LiteralSpread B N (S p) s ((baseScale B N)^(-ε)))→
    (baseScale B N)^(η+ρ-(k:ℝ))*(M:ℝ) ≤ (affineCellCount (B:=B) (N:=N) F P S).card

lemma critical_to_strict {B k m:ℕ}{s η:ℝ}(h:CriticalFurst B k m s η):StrictCriticalFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε,J,hε,H⟩:=h ρ hρ
  refine ⟨ε,J,hε,?_⟩
  intro N hN F hF hFC P hP hHalf hPg hPF M hM S hS
  exact H N hN F hF hFC P hP (fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩) hPg hPF M hM S hS

/-- A large selected strict unit cube, normalized by an actual
integer translation. The Frostman constant changes only by 5^d,
and every physical dyadic grid count transfers exactly. -/
theorem actual_strict_cube_frostman {d J:ℕ}{P:Finset (Param d)}(hP:P.Nonempty)
    (hPg:GridPoints (dyScale J) P)(hBox:∀p∈P,∀i,0 ≤ p i∧p i < 2)
    {t C:ℝ}(hC:0 ≤ C)(hF:LiteralGridFrostman (dyScale J) t C J P):
    ∃u:Lattice d,let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
      Q.Nonempty ∧ (∀q∈Q,∀i,0 ≤ q i∧q i < 1) ∧ GridPoints (dyScale J) Q ∧
      (P.card:ℝ) ≤ (5:ℝ)^d*Q.card ∧
      LiteralGridFrostman (dyScale J) t ((5:ℝ)^d*C) J Q ∧
      (∀q∈Q,q+unitOrigin u∈P):=by
  obtain ⟨u,hu⟩:=large_unit_cell hP hBox
  let W:=P.filter fun p=>p∈gridCell 1 u
  let Q:=W.image (fun p=>p-unitOrigin u)
  have hInj:Function.Injective (fun p:Param d=>p-unitOrigin u):=fun a b h=>by
    have H:=congrArg (fun z:Param d=>z+unitOrigin u) h
    simpa only [sub_add_cancel] using H
  have hCard:Q.card=W.card:=Finset.card_image_of_injective _ hInj
  have hCardP:(P.card:ℝ) ≤ (5:ℝ)^d*Q.card:=by rw [hCard];exact_mod_cast hu
  have hQN:Q.Nonempty:=Finset.card_pos.mp (by
    by_contra! H
    rw [show Q.card=0 by omega,Nat.cast_zero,mul_zero] at hCardP
    exact (not_le_of_gt (show 0 < (P.card:ℝ) by exact_mod_cast hP.card_pos)) hCardP)
  have hQG:GridPoints (dyScale J) Q:=by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact unitShift_gridPoint J u (hPg p (Finset.mem_filter.mp hp).1)
  refine ⟨u,hQN,?_,hQG,hCardP,?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact unitShift_half u (Finset.mem_filter.mp hp).2
  · intro i hi v
    have HSub:Q.filter (fun x=>x∈gridCell (dyScale i) v)⊆
        (P.filter (fun x=>x∈gridCell (dyScale i) (v+unitShiftCode i u))).image (fun p=>p-unitOrigin u):=by
      intro q hq
      obtain ⟨hqQ,hqC⟩:=Finset.mem_filter.mp hq
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hqQ
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(unitShift_grid_iff i u v p).mp hqC⟩,rfl⟩
    have H:=hF i hi (v+unitShiftCode i u)
    rw [gridPoint_card (dyScale_pos J) hPg,gridPoint_card (dyScale_pos J) (gridPoint_subset hPg (Finset.filter_subset _ _))] at H
    rw [gridPoint_card (dyScale_pos J) hQG,gridPoint_card (dyScale_pos J) (gridPoint_subset hQG (Finset.filter_subset _ _))]
    exact (show ((Q.filter fun x=>x∈gridCell (dyScale i) v).card:ℝ) ≤ _ by exact_mod_cast (Finset.card_le_card HSub).trans_eq (Finset.card_image_of_injective _ hInj)).trans
      (H.trans ((mul_le_mul_of_nonneg_left hCardP (mul_nonneg hC (Real.rpow_nonneg (dyScale_pos i).le _))).trans_eq (by ring)))
  · intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    rw [sub_add_cancel]
    exact (Finset.mem_filter.mp hp).1

/-- True boundary removal, preserving all original critical
quantifiers and incurring only fixed dimensional loss. -/
theorem strict_to_critical {B k m:ℕ}(hB:0 < B){s η:ℝ}
    (h:StrictCriticalFurst B k m s η):CriticalFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨e0,J0,he0,H⟩:=h (ρ/2) (by linarith)
  let ε:=e0/2
  let K:ℝ:=max ((5:ℝ)^(k+m)) ((5:ℝ)^k)
  have hK:0 < K:=lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let a:=min ε (ρ/2)
  have ha:0 < a:=lt_min (by unfold ε;positivity) (by positivity)
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp ((baseScale_positive_power_tendsto hB ha).eventually (gt_mem_nhds (inv_pos.mpr hK)))
  refine ⟨ε,max J0 J1,by unfold ε;positivity,?_⟩
  intro N hN F hF hFC P hP hBox hPg hPF M hM S hS
  let δ:=baseScale B N
  have hδ:=baseScale_pos B N
  have hδ1:=dyScale_le_one (B*N)
  have hSmall:K*δ^a ≤ 1:=by
    have hh:=mul_lt_mul_of_pos_left (hJ1 N ((le_max_right _ _).trans hN)) hK
    change K*δ^a < K*K⁻¹ at hh
    rw [mul_inv_cancel₀ hK.ne'] at hh
    exact hh.le
  have hAbs:(5:ℝ)^(k+m) ≤ δ^(-ε):=by
    rw [Real.rpow_neg hδ.le,←one_div]
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hδ ε)).mpr
    exact (mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (min_le_left _ _)) (by positivity) hK.le).trans hSmall
  obtain ⟨u,hQn,hQhalf,hQG,hQD,hQF,hQrep⟩:=
    actual_strict_cube_frostman hP hPg (fun p hp i=>⟨(hBox p hp i).1,lt_of_le_of_lt (hBox p hp i).2 (by norm_num)⟩)
      (by positivity) hPF
  let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
  let S':=fun q=>S (q+unitOrigin u)
  have hF':LiteralGridFrostman δ (k:ℝ) (δ^(-e0)) (B*N) Q:=by
    apply literalFrostman_mono _ hQF
    exact (mul_le_mul_of_nonneg_right hAbs (by positivity)).trans_eq (by
      rw [←Real.rpow_add hδ]
      congr 1
      unfold ε;ring)
  have hS':∀q∈Q,S' q⊆F∧(S' q).card=M∧LiteralSpread B N (S' q) s (δ^(-e0)):=by
    intro q hq
    have HH:=hS _ (hQrep q hq)
    refine ⟨HH.1,HH.2.1,?_⟩
    intro T hT l hSing
    exact (HH.2.2 T hT l hSing).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by unfold ε;linarith)) (by positivity)) (Nat.cast_nonneg _))
  have hLow:=H N ((le_max_left _ _).trans hN) F hF hFC Q hQn hQhalf hQG hF' M hM S' hS'
  let ω:Fin 1→ShiftGrid (k+m) (B*N):=fun _ _=>⟨0,pow_pos (by norm_num) _⟩
  have hShift:∀l:Fin 1,shiftPoint (ω l)=0:=by intro l;funext i;simp [ω,shiftPoint,gridCenter]
  have hRep:∀q∈Q,q+unitOrigin u∈P∧q=(q+unitOrigin u)+shiftPoint (ω 0)-unitOrigin u:=
    fun q hq=>⟨hQrep q hq,by rw [hShift 0,add_zero,add_sub_cancel_right]⟩
  have hHigh:((affineCellCount (B:=B) (N:=N) F Q S').card:ℝ) ≤ (5:ℝ)^k*(affineCellCount (B:=B) (N:=N) F P S).card:=by
    exact_mod_cast (show _ ≤ _ from (translated_affine_count_bound F P Q ω u (fun q=>q+unitOrigin u) (fun _=>0) hRep S).trans_eq (by simp))
  have hAbs':(5:ℝ)^k*δ^(ρ/2) ≤ 1:=
    (mul_le_mul (le_max_right _ _) (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (min_le_right _ _)) (by positivity) hK.le).trans hSmall
  have hFinal:(5:ℝ)^k*(δ^(η+ρ-(k:ℝ))*(M:ℝ)) ≤ δ^(η+ρ/2-(k:ℝ))*(M:ℝ):=by
    rw [show δ^(η+ρ-(k:ℝ))=δ^(ρ/2)*δ^(η+ρ/2-(k:ℝ)) by rw [←Real.rpow_add hδ];congr 1;ring]
    calc
      _=((5:ℝ)^k*δ^(ρ/2))*(δ^(η+ρ/2-(k:ℝ))*(M:ℝ)):=by ring
      _ ≤ _:=mul_le_of_le_one_left (by positivity) hAbs'
  exact le_of_mul_le_mul_left (hFinal.trans (hLow.trans hHigh)) (by positivity:0 < (5:ℝ)^k)
end
end R339.CSWZ

end

/-! ## R339.CSWZCriticalReflectionReverse -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma intDirection_literalSpread {B j k m:ℕ}{F:Finset (Fin (k*m)→ℕ)}{s C:ℝ}
    (hF:cellUnion (2^B) j F⊆unitCube (k*m))(h:LiteralSpread B j F s C):
    directionGridSpread (B*j) (F.image intDirection) s C:=by
  intro T hT l hSing
  have ht:∀g∈T,StrictGridDirection (B*j) g:=by
    intro g hg
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp (hT hg)
    exact literalDirection_strict hF hu
  let V:=T.image natDirection
  have hV:V⊆F:=by
    intro u hu
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp (hT hg)
    simpa only [natDirection_intDirection] using hw
  have hCell:cellUnion (2^B) j V=indexedCellUnion (gridCell (dyScale (B*j))) T:=natDirection_cellUnion T ht
  have H:=h V hV l (fun x hx=>by rw [hCell] at hx ⊢;exact hSing x hx)
  rw [show V.card=T.card from Finset.card_image_of_injOn (natDirection_injOn ht)] at H
  rw [Finset.card_image_of_injective _ intDirection_injective]
  exact H

lemma coordinateProjection_halfReflect {k m:ℕ}(δ:ℝ)(θ:Param (k*m))(p:Param (k+m)):
    coordinateProjection θ (halfReflectOutput δ p)=reflectOffset δ (graphOffset θ p):=by
  funext i
  simp only [coordinateProjection,halfReflect_left,halfReflect_right,reflectOffset,graphOffset]
  ring

/-- The reverse actual reflected incidence count, from literal
natural direction labels into positive integer affine-cell labels. -/
theorem reflected_positive_affine_count {B j k m:ℕ}
    (F:Finset (Fin (k*m)→ℕ))(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Fin (k*m)→ℕ))(hS:∀p∈P,S p⊆F):
    let δ:=baseScale B j
    let R:=halfReflectOutput (k:=k) (m:=m) δ
    let S':=fun p=>(S (R p)).image intDirection
    (affineGridFamily (B*j) (P.image R) S').card≤
      (5:ℕ)^k*(affineCellCount (B:=B) (N:=j) F P S).card:=by
  let δ:=baseScale B j
  let R:=halfReflectOutput (k:=k) (m:=m) δ
  let S':=fun p=>(S (R p)).image intDirection
  let A:=affineCellCount (B:=B) (N:=j) F P S
  let N:=fun c:(Fin (k*m)→ℕ)×Lattice k=>
    (gridNeighbors 2 (gridIndex δ (reflectOffset δ (gridCenter δ c.2)))).image (fun v=>(intDirection c.1,v))
  have hδ:=baseScale_pos B j
  have hSub:affineGridFamily (B*j) (P.image R) S'⊆A.biUnion N:=by
    intro z hz
    obtain ⟨q,hq,v,hv,rfl⟩:=affineGridFamily_mem.mp hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    unfold S' at hv
    rw [show R (R p)=p from halfReflect_invol δ p] at hv
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hv
    let θ:=directionCenter B j g
    let c:=(g,gridIndex δ (graphOffset θ p))
    have hc:c∈A:=by
      unfold A affineCellCount c
      exact Finset.mem_biUnion.mpr ⟨g,hS p hp hg,Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr
        ⟨_,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hg⟩,rfl⟩,rfl⟩,rfl⟩⟩
    refine Finset.mem_biUnion.mpr ⟨c,hc,?_⟩
    unfold N
    refine Finset.mem_image.mpr ⟨_,?_ ,rfl⟩
    change gridIndex δ (coordinateProjection (gridCenter (dyScale (B*j)) (intDirection g)) (R p))∈
      gridNeighbors 2 (gridIndex δ (reflectOffset δ (gridCenter δ (gridIndex δ (graphOffset θ p)))))
    rw [gridCenter_intDirection,coordinateProjection_halfReflect]
    refine gridNeighbors_mem (fun i=>?_ )
    have hD:dist (reflectOffset δ (graphOffset θ p))
        (reflectOffset δ (gridCenter δ (gridIndex δ (graphOffset θ p)))) ≤ (1:ℕ)*δ:=by
      rw [reflectOffset_dist]
      change dist (graphOffset θ p) (snap δ (graphOffset θ p))≤(1:ℕ)*δ
      simpa only [Nat.cast_one,one_mul] using (show dist (graphOffset θ p) (snap δ (graphOffset θ p))≤δ from snap_dist hδ _)
    exact_mod_cast gridIndex_near hδ _ _ 1 hD i
  have hN:∀c∈A,(N c).card=5^k:=by
    intro c hc
    unfold N
    rw [Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h),gridNeighbors_card (by norm_num:0 ≤ (2:ℤ))]
    rfl
  calc
    _ ≤ ∑c∈A,(N c).card:=(Finset.card_le_card hSub).trans Finset.card_biUnion_le
    _=∑_c∈A,5^k:=Finset.sum_congr rfl hN
    _=_:=by simp;ring

theorem PositiveCriticalFurst_strict {B k m:ℕ}(hB:0 < B){s η:ℝ}(H:PositiveCriticalFurst B k m s η):
    StrictCriticalFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε,J0,he,hEst⟩:=H (ρ/2) (by linarith)
  have hTail:∀ᶠ j:ℕ in atTop,(baseScale B j)^(ρ/2) < ((5:ℝ)^k)⁻¹:=
    (baseScale_positive_power_tendsto hB (by linarith:0 < ρ/2)).eventually (gt_mem_nhds (by positivity))
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨ε,max J0 J1,he,?_⟩
  intro j hj F hF hFC P hP hHalf hPg hPF M hM S hS
  let δ:=baseScale B j
  let R:=halfReflectOutput (k:=k) (m:=m) δ
  let Q:=P.image R
  let S':=fun p=>(S (R p)).image intDirection
  have hδ:=baseScale_pos B j
  have hQ:Q.Nonempty:=hP.image _
  have hQG:GridPoints δ Q:=halfReflect_grid hPg
  have hQHalf:∀p∈Q,∀i,0 ≤ p i∧p i < 1:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact halfReflect_half (hPg x hx) (hHalf x hx)
  have hQF:LiteralGridFrostman δ (k:ℝ) (δ^(-ε)) (B*j) Q:=halfReflect_Frostman_exact hPg hPF
  have hSc:∀p∈Q,(S' p).card=M:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    unfold S'
    rw [show R (R x)=x from halfReflect_invol δ x,Finset.card_image_of_injective _ intDirection_injective,(hS x hx).2.1]
  have hDir:∀p∈Q,∀g∈S' p,StrictGridDirection (B*j) g:=by
    intro p hp g hg
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    unfold S' at hg
    rw [show R (R x)=x from halfReflect_invol δ x] at hg
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hg
    exact literalDirection_strict hFC ((hS x hx).1 hv)
  have hSp:∀p∈Q,directionGridSpread (B*j) (S' p) s (δ^(-ε)):=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    unfold S'
    rw [show R (R x)=x from halfReflect_invol δ x]
    exact intDirection_literalSpread ((by
      intro θ hθ
      obtain ⟨v,hv,hθv⟩:=Set.mem_iUnion₂.mp hθ
      exact hFC (Set.mem_iUnion₂.mpr ⟨v,(hS x hx).1 hv,hθv⟩))) (hS x hx).2.2
  have hLow:=hEst j ((le_max_left _ _).trans hj) Q hQ hQHalf hQG hQF M hM S' hSc hDir hSp
  have hUp:((affineGridFamily (B*j) Q S').card:ℝ) ≤ (5:ℝ)^k*(affineCellCount (B:=B) (N:=j) F P S).card:=by
    exact_mod_cast reflected_positive_affine_count F P S (fun p hp=>(hS p hp).1)
  have hSmall:(5:ℝ)^k*δ^(ρ/2) ≤ 1:=by
    have H0:=hJ1 j ((le_max_right _ _).trans hj)
    change δ^(ρ/2) < ((5:ℝ)^k)⁻¹ at H0
    exact (lt_of_lt_of_le (mul_lt_mul_of_pos_left H0 (by positivity)) (by rw [mul_inv_cancel₀ (by positivity)])).le
  have hFinal:(5:ℝ)^k*(δ^(η+ρ-(k:ℝ))*(M:ℝ)) ≤ δ^(η+ρ/2-(k:ℝ))*(M:ℝ):=by
    rw [show δ^(η+ρ-(k:ℝ))=δ^(ρ/2)*δ^(η+ρ/2-(k:ℝ)) by rw [←Real.rpow_add hδ];congr 1;ring]
    calc
      _=((5:ℝ)^k*δ^(ρ/2))*(δ^(η+ρ/2-(k:ℝ))*(M:ℝ)):=by ring
      _ ≤ _:=mul_le_of_le_one_left (by positivity) hSmall
  exact le_of_mul_le_mul_left (hFinal.trans (hLow.trans hUp)) (by positivity:0 < (5:ℝ)^k)

theorem PositiveCriticalFurst_to_actual {B k m:ℕ}(hB:0 < B){s η:ℝ}(H:PositiveCriticalFurst B k m s η):
    CriticalFurst B k m s η:=strict_to_critical hB (PositiveCriticalFurst_strict hB H)
end
end R339.CSWZ

end

/-! ## R339.CSWZActualCriticalImprove -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6500000

/-- Remove all macro-depth and uniformity restrictions from the actual
critical improvement. Exact bounded last-level coarsening, relative
Frostman density, and the actual uniform extraction are paid explicitly. -/
theorem actual_positive_critical_improvement {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hη:0 < η)(hηk:η ≤ (k:ℝ))
    (hCrit:PositiveCriticalFurst 1 k m s η)(hKT:PositiveKTFurst 1 k m s η):
    ∃η':ℝ,0 ≤ η'∧η' < η∧PositiveCriticalFurst 1 k m s η':=by
  obtain ⟨eU,rU,heU,hrU,hrUη,HAll⟩:=actual_uniform_critical_gain_allB hk hm hs hs1 hη hCrit hKT
  let ε:=eU/4
  let ζ:=eU/4
  let r:=rU/2
  have hε:0 < ε:=by unfold ε;positivity
  have hζ:0 < ζ:=by unfold ζ;positivity
  have hr:0 < r:=by unfold r;positivity
  have hgap:0 < rU-r:=by unfold r;linarith only [hrU]
  have hη':0 ≤ η-r:=by unfold r;linarith only [hrUη,hη]
  have hq:0 ≤ (k:ℝ)-η+r:=by linarith only [hηk,hr]
  obtain ⟨B,hB,hLoss⟩:=actual_macro_extract_budget (k+m) hζ
  obtain ⟨J0,Hgain⟩:=HAll B hB
  let Kp:ℝ:=(2:ℝ)^((B+2)*(k+m))
  let Kd:ℝ:=(2:ℝ)^((B+2)*(k*m))
  let Kf:ℝ:=((4*m+5:ℕ)^k:ℝ)
  let Cp:=Kp*(dyScale B)^(-ε)
  let Cd:=Kd^2*(dyScale B)^(-ε)
  let Kδ:ℝ:=(dyScale B)^(-((k:ℝ)-η+r))
  have hKp:0 < Kp:=by unfold Kp;positivity
  have hKd:0 < Kd:=by unfold Kd;positivity
  have hKf:0 < Kf:=by unfold Kf;positivity
  have hCp:0 ≤ Cp:=mul_nonneg hKp.le (Real.rpow_nonneg (dyScale_pos B).le _)
  have hCd:0 ≤ Cd:=mul_nonneg (sq_nonneg Kd) (Real.rpow_nonneg (dyScale_pos B).le _)
  have hKδ:0 ≤ Kδ:=Real.rpow_nonneg (dyScale_pos B).le _
  have hEp:0 < eU-ε-ζ:=by unfold ε ζ;linarith only [heU]
  have hEd:0 < eU-ε:=by unfold ε;linarith only [heU]
  have hEvt:∀ᶠ n:ℕ in atTop,J0 ≤ n∧Cp ≤ (baseScale B n)^(-(eU-ε-ζ))∧Cd ≤ (baseScale B n)^(-(eU-ε))∧
      Kf*Kδ*Kd ≤ (baseScale B n)^(-(rU-r)):=by
    filter_upwards [eventually_ge_atTop J0,baseScale_fixed_budget hB hCp hEp,
      baseScale_fixed_budget hB hCd hEd,baseScale_fixed_budget hB (mul_nonneg (mul_nonneg hKf.le hKδ) hKd.le) hgap] with n h0 h1 h2 h3
    exact ⟨h0,h1,h2,h3⟩
  obtain ⟨J,hJ⟩:=eventually_atTop.mp hEvt
  refine ⟨η-r,hη',by linarith only [hr],?_⟩
  unfold PositiveCriticalFurst
  simp only [baseScale,one_mul]
  intro ρ hρ
  refine ⟨ε,J*B,hε,?_⟩
  intro j hj P hP hHalf hPg hPF M hM S hS hDir hSp
  let n:=j/B
  let N:=B*n
  let δ:=baseScale B n
  have hδ:0 < δ:=baseScale_pos B n
  have hδ1:δ ≤ 1:=dyScale_le_one _
  have hn:J ≤ n:=(Nat.le_div_iff_mul_le hB).mpr hj
  obtain ⟨hJ0,hB1,hB2,hB3⟩:=hJ n hn
  obtain ⟨hN,hGap,hScale⟩:=macro_depth_decomp (j:=j) hB
  change N ≤ j at hN
  change j-N < B at hGap
  have hKbound:∀d:ℕ,(depthFiberBound d j N:ℝ) ≤ (2:ℝ)^((B+2)*d):=by
    intro d
    unfold depthFiberBound
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega : j-N+2 ≤ B+2))
  let Q:=P.image (snap (dyScale N))
  have hQn:Q.Nonempty:=hP.image _
  have hQg:GridPoints δ Q:=snap_grid _ _
  have hQHalf:∀p∈Q,∀i,0 ≤ p i∧p i < 1:=by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=mem_image_actual.mp hq
    exact actual_snap_half (hHalf p hp)
  obtain ⟨U,hUQ,hU,hLossU⟩:=cube_uniform_extract (B:=B) n Q hQn hQg hQHalf
  have hUn:=cubeUniform_nonempty hU
  have hUg:=gridPoint_subset hQg hUQ
  have hUHalf:∀p∈U,∀i,0 ≤ p i∧p i < 1:=fun p hp=>hQHalf p (hUQ hp)
  have hQF:=actual_depth_frostman hN hPg (Real.rpow_nonneg (dyScale_pos j).le (-ε)) hPF
  have hQDen:(Q.card:ℝ) ≤ δ^(-ζ)*U.card:=by
    have H:(Q.card:ℝ) ≤ (((2*(B*(k+m)+1):ℕ):ℝ)^n)*(U.card:ℝ):=by exact_mod_cast hLossU
    exact H.trans (mul_le_mul_of_nonneg_right (hLoss n) (Nat.cast_nonneg _))
  have hQconst:(depthFiberBound (k+m) j N:ℝ)*dyScale j^(-ε) ≤ Cp*δ^(-ε):=by
    exact (mul_le_mul (hKbound _) (macro_depth_negPower hB hε.le) (Real.rpow_nonneg (dyScale_pos j).le _) hKp.le).trans_eq (by unfold Cp;ring)
  have hUconst:((depthFiberBound (k+m) j N:ℝ)*dyScale j^(-ε))*δ^(-ζ) ≤ δ^(-eU):=by
    calc
      _ ≤ Cp*δ^(-ε)*δ^(-ζ):=mul_le_mul_of_nonneg_right hQconst (Real.rpow_nonneg hδ.le _)
      _=Cp*δ^(-(ε+ζ)):=by rw [mul_assoc,←Real.rpow_add hδ];congr 2;ring
      _ ≤ δ^(-(ε+ζ+(eU-ε-ζ))):=baseScale_mul_negPower_le hB1
      _=_:=by congr 1;ring
  have hUF:LiteralGridFrostman δ (k:ℝ) (δ^(-eU)) N U:=by
    intro i hi v
    have H:=hQF i hi v
    change (projectionCoverCount δ (Q.filter fun x=>x∈gridCell (dyScale i) v):ℝ) ≤
      (depthFiberBound (k+m) j N:ℝ)*dyScale j^(-ε)*dyScale i^(k:ℝ)*(projectionCoverCount δ Q:ℝ) at H
    rw [gridPoint_card hδ hQg,gridPoint_card hδ (gridPoint_subset hQg (Finset.filter_subset _ _))] at H
    rw [gridPoint_card hδ hUg,gridPoint_card hδ (gridPoint_subset hUg (Finset.filter_subset _ _))]
    have hSub:U.filter (fun x=>x∈gridCell (dyScale i) v)⊆Q.filter (fun x=>x∈gridCell (dyScale i) v):=Finset.filter_subset_filter _ hUQ
    have hCard:((U.filter fun x=>x∈gridCell (dyScale i) v).card:ℝ) ≤ ((Q.filter fun x=>x∈gridCell (dyScale i) v).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    have hNN:0 ≤ (depthFiberBound (k+m) j N:ℝ)*dyScale j^(-ε):=mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (dyScale_pos j).le _)
    refine hCard.trans (H.trans ?_)
    calc
      _ ≤ ((depthFiberBound (k+m) j N:ℝ)*dyScale j^(-ε))*dyScale i^(k:ℝ)*(δ^(-ζ)*U.card):=mul_le_mul_of_nonneg_left hQDen (mul_nonneg hNN (Real.rpow_nonneg (dyScale_pos i).le _))
      _=((depthFiberBound (k+m) j N:ℝ)*dyScale j^(-ε)*δ^(-ζ))*dyScale i^(k:ℝ)*U.card:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUconst (Real.rpow_nonneg (dyScale_pos i).le _)) (Nat.cast_nonneg _)
  have hLow:∀i ≤ n,(k:ℝ)*(i:ℝ)-eU*(n:ℝ) ≤ cubeBranchLog B U i:=by
    intro i hi
    have H:=cubeBranchLog_frostman hB hUg hU (Real.rpow_pos_of_pos hδ _) hUF i hi
    rw [Real.log_rpow hδ,show Real.log δ=-(macroLog B)*(n:ℝ) from baseScale_log B n,show (-eU)*(-(macroLog B)*(n:ℝ))=eU*(n:ℝ)*macroLog B by ring,mul_div_cancel_right₀ _ (macroLog_pos hB).ne'] at H
    exact H
  have hBox:∀p∈P,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  obtain ⟨M',hM',hMM',T,hT,hTd,hTsp,hCount⟩:=actual_depth_shading_coarsen hN P hP hBox M hM S s ((dyScale j)^(-ε))
    (Real.rpow_nonneg (dyScale_pos j).le _) hS hDir hSp
  have hMle:(M:ℝ) ≤ Kd*M':=hMM'.trans (mul_le_mul_of_nonneg_right (hKbound _) (Nat.cast_nonneg _))
  have hTconst:((depthFiberBound (k*m) j N:ℝ)^2)*(dyScale j)^(-ε) ≤ δ^(-eU):=by
    calc
      _ ≤ Kd^2*((dyScale B)^(-ε)*δ^(-ε)):=mul_le_mul (pow_le_pow_left₀ (by positivity) (hKbound _) 2) (macro_depth_negPower hB hε.le) (Real.rpow_nonneg (dyScale_pos j).le _) (by positivity)
      _=Cd*δ^(-ε):=by unfold Cd;ring
      _ ≤ δ^(-(ε+(eU-ε))):=baseScale_mul_negPower_le hB2
      _=_:=by congr 1;ring
  have HG:=Hgain n hJ0 U hUg hU hUHalf hLow M' hM' T (fun p hp=>hT p (hUQ hp)) (fun p hp=>hTd p (hUQ hp))
    (fun p hp=>directionGridSpread_mono_constant hTconst (hTsp p (hUQ hp)))
  have hFmono:(affineGridFamily N U T).card ≤ (affineGridFamily N Q T).card:=Finset.card_le_card (affineGridFamily_mono hUQ (fun _ _=>Finset.Subset.rfl))
  have hGF:δ^(η-(k:ℝ)-rU)*(M':ℝ) ≤ Kf*(affineGridFamily j P S).card:=HG.trans (show _ ≤ _ by unfold Kf;exact_mod_cast hFmono.trans hCount)
  have hDepth:dyScale j^(η-(k:ℝ)-r) ≤ Kδ*δ^(η-(k:ℝ)-r):=by
    have H:=macro_depth_negPower (j:=j) hB hq
    simpa only [show -((k:ℝ)-η+r)=η-(k:ℝ)-r by ring,Kδ,δ,n] using H
  have hMain:dyScale j^(η-r-(k:ℝ))*(M:ℝ) ≤ (affineGridFamily j P S).card:=by
    apply (le_of_mul_le_mul_left ?_ hKf)
    calc
      _ ≤ Kf*((Kδ*δ^(η-(k:ℝ)-r))*(Kd*M')):=by
        rw [show η-r-(k:ℝ)=η-(k:ℝ)-r by ring]
        exact mul_le_mul_of_nonneg_left (mul_le_mul hDepth hMle (Nat.cast_nonneg _) (mul_nonneg hKδ (Real.rpow_nonneg hδ.le _))) hKf.le
      _=(Kf*Kδ*Kd)*δ^(η-(k:ℝ)-r)*(M':ℝ):=by ring
      _ ≤ δ^(-(rU-r))*δ^(η-(k:ℝ)-r)*(M':ℝ):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB3 (Real.rpow_nonneg hδ.le _)) (Nat.cast_nonneg _)
      _=δ^(η-(k:ℝ)-rU)*(M':ℝ):=by rw [←Real.rpow_add hδ];congr 2;ring
      _ ≤ _:=hGF
  exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by linarith only [hρ])) (Nat.cast_nonneg _)).trans hMain

/-- Actual self-improvement for the original minus-chart critical
predicate, using only the actual prior critical exponent. -/
theorem actual_critical_selfImprovement (k m:ℕ)(hk:0 < k)(hm:0 < m){s:ℝ}(hs:0 < s)(hs1:s ≤ 1):
    ∀η:ℝ,0 < η→η ≤ (k:ℝ)→CriticalFurst 1 k m s η→∃η':ℝ,0 ≤ η'∧η' < η∧CriticalFurst 1 k m s η':=by
  intro η hη hηk H
  have hCrit:=CriticalFurst_positive (B:=1) (by norm_num) H
  have hKT0:=critical_to_KT (B:=1) (by norm_num) hk hm H
  have hKT:=KTFurst_positive (B:=1) (by norm_num) hKT0
  obtain ⟨η',hη'0,hη',H'⟩:=actual_positive_critical_improvement hk hm hs hs1 hη hηk hCrit hKT
  exact ⟨η',hη'0,hη',PositiveCriticalFurst_to_actual (B:=1) (by norm_num) H'⟩
end
end R339.CSWZ

end

/-! ## R339.CSWZCriticalReblock -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

lemma baseScale_one_mul (B j:ℕ):baseScale 1 (B*j)=baseScale B j:=by simp [baseScale]

lemma baseCell_reblock {d:ℕ}(B j:ℕ)(g:Fin d→ℕ):
    baseCell (2^B) j g=baseCell 2 (B*j) g:=by
  have H:(baseInv (2^B))^j=(baseInv 2)^(B*j):=by
    rw [←dyScale_eq_base B j,←show (baseInv 2)^(B*j)=dyScale (B*j) by
      simpa only [pow_one,one_mul] using (dyScale_eq_base 1 (B*j)).symm]
  ext x
  simp only [baseCell,H]
lemma cellUnion_reblock {d:ℕ}(B j:ℕ)(F:Finset (Fin d→ℕ)):
    cellUnion (2^B) j F=cellUnion 2 (B*j) F:=by
  unfold cellUnion
  simp only [baseCell_reblock]

lemma literalSpread_reblock {B j k m:ℕ}{F:Finset (Fin (k*m)→ℕ)}{s C:ℝ}:
    LiteralSpread B j F s C↔LiteralSpread 1 (B*j) F s C:=by
  unfold LiteralSpread
  simp only [pow_one,one_mul,cellUnion_reblock]

lemma affineCellCount_reblock {B j k m:ℕ}(F:Finset (Fin (k*m)→ℕ))(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Fin (k*m)→ℕ)):
    affineCellCount (B:=B) (N:=j) F P S=affineCellCount (B:=1) (N:=B*j) F P S:=by
  unfold affineCellCount directionCenter
  simp only [baseScale_one_mul]

/-- A genuine critical bound at ordinary dyadic scales yields exactly
the same bound on every fixed macro block size, with no extra cost. -/
theorem actual_critical_reblock {B k m:ℕ}(hB:0 < B){s η:ℝ}(H:CriticalFurst 1 k m s η):
    CriticalFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε,J,he,hH⟩:=H ρ hρ
  refine ⟨ε,J,he,?_⟩
  intro j hj F hF hFC P hP hBox hPg hPF M hM S hS
  have hj':J ≤ B*j:=hj.trans (by simpa using Nat.mul_le_mul_right j (show 1 ≤ B by omega))
  rw [affineCellCount_reblock]
  have H:=hH (B*j) hj' F hF (by simpa only [pow_one,←cellUnion_reblock B j] using hFC)
    P hP hBox (by rwa [baseScale_one_mul]) (by rwa [baseScale_one_mul,one_mul]) M hM S (fun p hp=>by
      rw [baseScale_one_mul,←literalSpread_reblock]
      exact hS p hp)
  simpa only [baseScale_one_mul] using H

theorem PositiveKTFurst_reblock {B k m:ℕ}(hB:0 < B){s η:ℝ}(H:PositiveKTFurst 1 k m s η):
    PositiveKTFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε,J,he,hH⟩:=H ρ hρ
  refine ⟨ε,J,he,?_⟩
  intro j hj P hP hHalf hPg hPF M hM S hS hDir hSp
  have hj':J ≤ B*j:=hj.trans (by simpa using Nat.mul_le_mul_right j (show 1 ≤ B by omega))
  have H:=hH (B*j) hj' P hP hHalf (by rwa [baseScale_one_mul]) (by rwa [baseScale_one_mul,one_mul])
    M hM S hS (by simpa only [one_mul] using hDir) (by simpa only [one_mul,baseScale_one_mul] using hSp)
  simpa only [baseScale_one_mul,one_mul] using H

theorem PositiveCriticalFurst_reblock {B k m:ℕ}(hB:0 < B){s η:ℝ}(H:PositiveCriticalFurst 1 k m s η):
    PositiveCriticalFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε,J,he,hH⟩:=H ρ hρ
  refine ⟨ε,J,he,?_⟩
  intro j hj P hP hHalf hPg hPF M hM S hS hDir hSp
  have hj':J ≤ B*j:=hj.trans (by simpa using Nat.mul_le_mul_right j (show 1 ≤ B by omega))
  have H:=hH (B*j) hj' P hP hHalf (by rwa [baseScale_one_mul]) (by rwa [baseScale_one_mul,one_mul])
    M hM S hS (by simpa only [one_mul] using hDir) (by simpa only [one_mul,baseScale_one_mul] using hSp)
  simpa only [baseScale_one_mul,one_mul] using H
end
end R339.CSWZ

end

/-! ## R339.CSWZFrostmanSample -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

lemma tail_term_zero (d:ℕ){ε:ℝ}(he:0<ε):
    Tendsto (fun J:ℕ=>(5:ℝ)^d*(dyScale J)^(-((d:ℝ)+1))*Real.exp (2*(Real.exp 1-1)-(dyScale J)^(-ε))) atTop (𝓝 0):=by
  have h2:= (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (((d:ℝ)+1)/ε) 1 (by norm_num)).comp (dyScale_neg_power_atTop he)
  have h2':Tendsto (fun J:ℕ=>(5:ℝ)^d*Real.exp (2*(Real.exp 1-1))*(((dyScale J)^(-ε))^(((d:ℝ)+1)/ε)*Real.exp (-(1:ℝ)*(dyScale J)^(-ε)))) atTop (𝓝 0):=by simpa [Function.comp_def] using h2.const_mul ((5:ℝ)^d*Real.exp (2*(Real.exp 1-1)))
  have hEq:(fun J:ℕ=>(5:ℝ)^d*(dyScale J)^(-((d:ℝ)+1))*Real.exp (2*(Real.exp 1-1)-(dyScale J)^(-ε)))=
      (fun J:ℕ=>(5:ℝ)^d*Real.exp (2*(Real.exp 1-1))*(((dyScale J)^(-ε))^(((d:ℝ)+1)/ε)*Real.exp (-(1:ℝ)*(dyScale J)^(-ε)))):=by
    funext J
    have H:(-ε)*(((d:ℝ)+1)/ε)=-((d:ℝ)+1):=by field_simp [he.ne'] <;> ring
    rw [←Real.rpow_mul (dyScale_pos J).le,H,Real.exp_sub,div_eq_mul_inv,←Real.exp_neg,neg_mul,one_mul]
    ring
  rwa [hEq]

/-- Genuine random thinning with replacement, controlled by actual
collisions rather than assuming independent distinct samples. For
arbitrary finite Frostman source sets (not uniform trees), select a
subset of size δ^{ε-t}/32 with a true all-dyadic-scale Katz–Tao bound.
This supplies the actual finite thinning step of CSWZ II Lemma 3.3. -/
theorem sample_frostman_to_KT (d:ℕ){t ε:ℝ}(ht:0<t)(he:0<ε)(het:ε<t):
    ∃J0:ℕ,∀J≥J0,∀P:Finset (Param d),P.Nonempty→GridPoints (dyScale J) P→
      (∀p∈P,p∈unitCube d)→LiteralGridFrostman (dyScale J) t ((dyScale J)^(-ε)) J P→
      ∃Q⊆P,(dyScale J)^(ε-t)/32≤(Q.card:ℝ)∧Q.Nonempty∧
        LiteralGridKatzTao (dyScale J) t ((dyScale J)^(-ε)) J Q:=by
  have hA:=dyScale_neg_power_atTop (show 0<t-ε by linarith)
  have hLarge:∀ᶠ J:ℕ in atTop,16≤(dyScale J)^(ε-t):=by
    have H:=hA.eventually (eventually_ge_atTop (16:ℝ))
    simpa [show -(t-ε)=ε-t by ring] using H
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hLarge
  have hTail:= (tail_term_zero d he).eventually (gt_mem_nhds (by norm_num:0<(1/2:ℝ)))
  obtain ⟨J2,hJ2⟩:=eventually_atTop.mp hTail
  refine ⟨max J1 J2,?_⟩
  intro J hJ P hP hPg hCube hPF
  letI:Nonempty P:=⟨⟨hP.choose,hP.choose_spec⟩⟩
  let δ:=dyScale J
  let C:=δ^(-ε)
  have hδ:=dyScale_pos J
  have hδ1:δ≤1:=by unfold δ dyScale;exact pow_le_one₀ (by norm_num) (by norm_num)
  have hC:0<C:=Real.rpow_pos_of_pos hδ _
  have hP0:0<(P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hPlo:δ^(ε-t)≤(P.card:ℝ):=by
    obtain ⟨p,hp⟩:=hP
    let u:=gridIndex δ p
    have hOne:1≤(P.filter fun x=>x∈gridCell δ u).card:=Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,(gridCell_iff hδ _ _).mpr rfl⟩⟩
    have H:=hPF J le_rfl u
    rw [gridPoint_card hδ (gridPoint_subset hPg (Finset.filter_subset _ _)),gridPoint_card hδ hPg] at H
    have H':(1:ℝ)≤C*δ^t*(P.card:ℝ):=(show (1:ℝ)≤((P.filter fun x=>x∈gridCell δ u).card:ℝ) by exact_mod_cast hOne).trans H
    have hCoeff:0<C*δ^t:=mul_pos hC (Real.rpow_pos_of_pos hδ _)
    have hE:δ^(ε-t)*(C*δ^t)=1:=by
      unfold C
      rw [←Real.rpow_add hδ,←Real.rpow_add hδ,show ε-t+(-ε+t)=0 by ring,Real.rpow_zero]
    apply le_of_mul_le_mul_right _ hCoeff
    rw [hE,mul_comm]
    exact H'
  let R:=⌊δ^(ε-t)/8⌋₊
  have hRupper:(R:ℝ)≤δ^(ε-t)/8:=Nat.floor_le (by positivity)
  have hRlower:δ^(ε-t)/16≤(R:ℝ):=by
    have H:=Nat.lt_floor_add_one (δ^(ε-t)/8)
    have H':16≤δ^(ε-t):=hJ1 J (by omega:J1≤J)
    change δ^(ε-t)/8<(R:ℝ)+1 at H
    linarith
  have hR:0<R:=by exact_mod_cast (div_pos (Real.rpow_pos_of_pos hδ _) (by norm_num:0<(16:ℝ))).trans_le hRlower
  let P0:Finset (Param d):={0}
  have hP0N:P0.Nonempty:=⟨0,Finset.mem_singleton_self _⟩
  let T:Finset (Fin (J+1)×Lattice d):=Finset.univ.product (latticeBox d (2*(2:ℤ)^J))
  let X:=fun v:Fin (J+1)×Lattice d=>fun p:P=>if p.val∈gridCell (dyScale v.1.val) v.2 then (1:ℝ) else 0
  let L:=fun v:Fin (J+1)×Lattice d=>(dyScale v.1.val/δ)^t
  let μ:=fun v:Fin (J+1)×Lattice d=>C*(dyScale v.1.val)^t
  have hL1:∀v:Fin (J+1)×Lattice d,1≤L v:=fun v=>Real.one_le_rpow ((le_div_iff₀ hδ).mpr (by simpa using dyScale_le v.1.val J (Nat.le_of_lt_succ v.1.isLt))) ht.le
  have hL:∀v∈T,0<L v:=fun v _=>zero_lt_one.trans_le (hL1 v)
  have hX:∀v∈T,∀p,0≤X v p∧X v p≤L v:=by
    intro v hv p
    unfold X
    split <;> constructor <;> try norm_num
    · exact hL1 v
    · exact (hL v hv).le
  have hμ:∀v∈T,∑p,X v p≤(Fintype.card P:ℝ)*μ v:=by
    intro v hv
    have H:=hPF v.1.val (Nat.le_of_lt_succ v.1.isLt) v.2
    rw [gridPoint_card hδ (gridPoint_subset hPg (Finset.filter_subset _ _)),gridPoint_card hδ hPg] at H
    have he:(∑p:P,X v p)=((P.filter fun x=>x∈gridCell (dyScale v.1.val) v.2).card:ℝ):=by
      unfold X
      rw [Finset.sum_boole]
      congr 1
      -- Count the subtype of P satisfying the cell predicate.
      have Hmap:((Finset.univ.filter (fun p:P=>p.val∈gridCell (dyScale v.1.val) v.2)).image Subtype.val)=(P.filter fun x=>x∈gridCell (dyScale v.1.val) v.2):=by
        ext x
        simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun ⟨p,hp,he⟩=>⟨he ▸ p.property,he ▸ hp⟩,fun h=>⟨⟨x,h.1⟩,h.2,rfl⟩⟩
      rw [←Hmap,Finset.card_image_of_injective _ Subtype.val_injective]
    rw [he,Fintype.card_coe]
    exact H.trans_eq (mul_comm _ _)
  have hMean:∀v∈T,(R:ℝ)*μ v/L v≤2:=by
    intro v hv
    apply (div_le_iff₀ (hL v hv)).mpr
    have hRmul:(R:ℝ)*C≤δ^(-t)/8:=by
      have H:=mul_le_mul_of_nonneg_right hRupper hC.le
      have hEq:δ^(ε-t)/8*C=δ^(-t)/8:=by unfold C;rw [div_mul_eq_mul_div,←Real.rpow_add hδ,show ε-t + -ε = -t by ring]
      exact H.trans_eq hEq
    unfold μ L
    have H:δ^(-t)/8*(dyScale v.1.val)^t≤2*(dyScale v.1.val/δ)^t:=by
      have hEq:(dyScale v.1.val/δ)^t=(dyScale v.1.val)^t*δ^(-t):=by rw [Real.div_rpow (dyScale_pos _).le hδ.le,Real.rpow_neg hδ.le,div_eq_mul_inv]
      rw [hEq,show δ^(-t)/8*(dyScale v.1.val)^t=(1/8:ℝ)*((dyScale v.1.val)^t*δ^(-t)) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (Real.rpow_nonneg (dyScale_pos _).le _) (Real.rpow_nonneg hδ.le _))
    exact (show _≤δ^(-t)/8*(dyScale v.1.val)^t by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hRmul (Real.rpow_nonneg (dyScale_pos _).le _)).trans H
  have hColl:2*((R*P0.card:ℕ):ℝ)/(Fintype.card P:ℝ)≤1/4:=by
    simp [P0,Fintype.card_coe]
    apply (div_le_iff₀ hP0).mpr
    linarith
  have hFail:2*((R*P0.card:ℕ):ℝ)/(Fintype.card P:ℝ)+(T.card:ℝ)*Real.exp (2*(Real.exp 1-1)-C)<1:=by
    have H: (T.card:ℝ)*Real.exp (2*(Real.exp 1-1)-C)<1/2:=(mul_le_mul_of_nonneg_right (translate_test_card_bound d J) (Real.exp_pos _).le).trans_lt (hJ2 J (by omega:J2≤J))
    linarith
  obtain ⟨ω,hω,hGood⟩:=translate_select P0 hP0N R hR (Subtype.val (α:=Param d)) Subtype.val_injective T X L μ C hL hX hμ hMean hFail
  let Q:=translateUnion P0 R Subtype.val ω
  have hQP:Q⊆P:=by
    intro y hy
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
    have hZ:v.2.val=0:=Finset.mem_singleton.mp v.2.property
    simp [translatePosition,hZ,(ω v.1).property]
  have hQlow:δ^(ε-t)/32≤(Q.card:ℝ):=by
    have H:(R:ℝ)/2≤(Q.card:ℝ):=by simpa [P0,Q] using hω
    linarith
  have hQN:Q.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (div_pos (Real.rpow_pos_of_pos hδ _) (by norm_num:0<(32:ℝ))).trans_le hQlow)
  refine ⟨Q,hQP,hQlow,hQN,?_⟩
  intro i hi u
  let A:=Q.filter fun x=>x∈gridCell (dyScale i) u
  rw [gridPoint_card hδ (gridPoint_subset hPg ((Finset.filter_subset _ _).trans hQP))]
  change (A.card:ℝ)≤_
  by_cases hA:A.Nonempty
  · obtain ⟨p,hp⟩:=hA
    obtain ⟨hpQ,hpC⟩:=Finset.mem_filter.mp hp
    have hu:u∈latticeBox d (2*(2:ℤ)^J):=translate_box_cell_index hi (fun l=>⟨(hCube p (hQP hpQ) l).1,by linarith [(hCube p (hQP hpQ) l).2]⟩) hpC
    let v:Fin (J+1)×Lattice d:=(⟨i,Nat.lt_succ_of_le hi⟩,u)
    have hv:v∈T:=Finset.mem_product.mpr ⟨Finset.mem_univ _,hu⟩
    have hg:=hGood v hv
    have hCount:(A.card:ℝ)≤∑l:Fin R,X v (ω l):=by
      have hSub:A⊆(Finset.univ.filter fun l:Fin R=>(ω l).val∈gridCell (dyScale i) u).image (fun l=>(ω l).val):=by
        intro y hy
        obtain ⟨hyQ,hyC⟩:=Finset.mem_filter.mp hy
        obtain ⟨rep,hrep,hrepEq⟩:=Finset.mem_image.mp hyQ
        have hZ:rep.2.val=0:=Finset.mem_singleton.mp rep.2.property
        have he:(ω rep.1).val=y:=by simpa [translatePosition,hZ] using hrepEq
        exact Finset.mem_image.mpr ⟨rep.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ hyC⟩,he⟩
      have hCard: A.card≤(Finset.univ.filter fun l:Fin R=>(ω l).val∈gridCell (dyScale i) u).card:=(Finset.card_le_card hSub).trans Finset.card_image_le
      simpa [X,v,Finset.sum_boole] using (show (A.card:ℝ)≤((Finset.univ.filter fun l:Fin R=>(ω l).val∈gridCell (dyScale i) u).card:ℝ) by exact_mod_cast hCard)
    exact hCount.trans (hg.le.trans_eq (by unfold L C;dsimp [v,δ];ring))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg (div_nonneg (dyScale_pos i).le hδ.le) _)
end
end R339.CSWZ

end

/-! ## R339.CSWZFurstRestrict -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma unit_part_frostman {d J:ℕ}{P:Finset (Param d)}(hP:P.Nonempty)
    (hPg:GridPoints (dyScale J) P)(hBox:∀p∈P,p∈unitCube d){t C:ℝ}(hC:0≤C)
    (hF:LiteralGridFrostman (dyScale J) t C J P):
    ∃u:Lattice d,let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
      Q.Nonempty∧(∀p∈Q,∀i,0≤p i∧p i<1)∧GridPoints (dyScale J) Q∧
      LiteralGridFrostman (dyScale J) t ((5:ℝ)^d*C) J Q:=by
  obtain ⟨u,hu⟩:=large_unit_cell hP (fun p hp i=>⟨(hBox p hp i).1,by linarith [(hBox p hp i).2]⟩)
  refine ⟨u,?_⟩
  dsimp
  let Y:=P.filter fun p=>p∈gridCell 1 u
  let Q:=Y.image (fun p=>p-unitOrigin u)
  have hCard:Q.card=Y.card:=Finset.card_image_of_injective _ (fun x y h=>by have H:=congrArg (fun z:Param d=>z+unitOrigin u) h;simpa using H)
  have hLow:P.card≤5^d*Q.card:=by rwa [hCard]
  have hQ:Q.Nonempty:=Finset.card_pos.mp (by by_contra! H;rw [show Q.card=0 by omega,mul_zero] at hLow;exact (not_le_of_gt hP.card_pos) hLow)
  have hQh:∀p∈Q,∀i,0≤p i∧p i<1:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact unitShift_half u (Finset.mem_filter.mp hx).2
  have hQg:GridPoints (dyScale J) Q:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact unitShift_gridPoint J u (hPg x (Finset.mem_filter.mp hx).1)
  refine ⟨hQ,hQh,hQg,?_⟩
  intro i hi v
  have hSub:Q.filter (fun x=>x∈gridCell (dyScale i) v)⊆(P.filter fun x=>x∈gridCell (dyScale i) (v+unitShiftCode i u)).image (fun x=>x-unitOrigin u):=by
    intro y hy
    obtain ⟨hyQ,hyC⟩:=Finset.mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hyQ
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(unitShift_grid_iff i u v x).mp hyC⟩,rfl⟩
  have hCount:((Q.filter fun x=>x∈gridCell (dyScale i) v).card:ℝ)≤((P.filter fun x=>x∈gridCell (dyScale i) (v+unitShiftCode i u)).card:ℝ):=by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
  have hδ:=dyScale_pos J
  rw [gridPoint_card hδ hQg,gridPoint_card hδ (gridPoint_subset hQg (Finset.filter_subset _ _))]
  have H:=hF i hi (v+unitShiftCode i u)
  rw [gridPoint_card hδ hPg,gridPoint_card hδ (gridPoint_subset hPg (Finset.filter_subset _ _))] at H
  calc
    _≤_:=hCount
    _≤_:=H
    _≤C*(dyScale i)^t*((5:ℝ)^d*(Q.card:ℝ)):=mul_le_mul_of_nonneg_left (by exact_mod_cast hLow) (mul_nonneg hC (Real.rpow_nonneg (dyScale_pos _).le _))
    _=_:=by ring

lemma affine_count_restrict_shift {B N k m:ℕ}(F:Finset (Fin (k*m)→ℕ))(P Q:Finset (Param (k+m)))
    (u:Lattice (k+m))(hSub:∀q∈Q,q+unitOrigin u∈P)
    (S:Param (k+m)→Finset (Fin (k*m)→ℕ)):
    (affineCellCount (B:=B) (N:=N) F Q (fun q=>S (q+unitOrigin u))).card≤
      5^k*(affineCellCount (B:=B) (N:=N) F P S).card:=by
  let ω:Fin 1→ShiftGrid (k+m) (B*N):=fun _ _=>0
  have hω:shiftPoint (ω 0)=0:=by funext i;simp [shiftPoint,ω,gridCenter]
  have hRep:∀q∈Q,q+unitOrigin u∈P∧q=(q+unitOrigin u)+shiftPoint (ω 0)-unitOrigin u:=by
    intro q hq
    exact ⟨hSub q hq,by rw [hω,add_zero,add_sub_cancel_right]⟩
  simpa only [Nat.one_mul] using translated_affine_count_bound F P Q ω u (fun q=>q+unitOrigin u) (fun _=>0) hRep S

end
end R339.CSWZ

end

/-! ## R339.CSWZCriticalToGeneral -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

lemma katzTao_mono_exponent {d J:ℕ}{P:Finset (Param d)}{t k C C':ℝ}
    (hC:0≤C)(hCC:C≤C')(ht:t≤k)
    (hP:LiteralGridKatzTao (dyScale J) t C J P):
    LiteralGridKatzTao (dyScale J) k C' J P:=by
  intro i hi u
  have hScale:1≤dyScale i/dyScale J:=(le_div_iff₀ (dyScale_pos J)).mpr (by simpa using dyScale_le i J hi)
  exact (hP i hi u).trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hScale ht) hC).trans (mul_le_mul_of_nonneg_right hCC (Real.rpow_nonneg (by positivity) _)))

/-- Actual subcritical general Frostman estimate follows from the
critical exponent zero bound, via finite random thinning and
the actual affine incidence count, not a discrete substitute. -/
theorem literalAffine_of_critical_zero {B k m:ℕ}(hB:0<B)(hk:0<k)(hm:0 < m)
    (hCrit:∀s:ℝ,0< s→s≤1→CriticalFurst B k m s 0):
    LiteralAffineFurstenbergInput B k m:=by
  intro s t η hs hs1 ht htk hη
  obtain ⟨ε0,J0,he0,hKT⟩:=critical_to_KT hB hk hm (hCrit s hs hs1) (η/2) (by linarith)
  let ε:=min (ε0/4) (min (η/8) (t/4))
  have he:0<ε:=lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hE:2*ε≤ε0:=by linarith [min_le_left (ε0/4) (min (η/8) (t/4))]
  have hEt:2*ε<t:=by have H:ε≤t/4:=(min_le_right _ _).trans (min_le_right _ _);linarith
  have hEη:3*ε≤η/2:=by have H:ε≤η/8:=(min_le_right _ _).trans (min_le_left _ _);linarith
  obtain ⟨J1,hSample⟩:=sample_frostman_to_KT (k+m) ht (show 0<2*ε by linarith) hEt
  let K:ℝ:=max ((5:ℝ)^(k+m)) (32*(5:ℝ)^k)
  have hK:0<K:=lt_of_lt_of_le (by positivity:0<(5:ℝ)^(k+m)) (le_max_left _ _)
  have hKD:(5:ℝ)^(k+m)≤K:=le_max_left _ _
  have hKk:32*(5:ℝ)^k≤K:=le_max_right _ _
  have hSmall:∀ᶠ N:ℕ in atTop,(baseScale B N)^ε<K⁻¹:=(baseScale_positive_power_tendsto hB he).eventually (gt_mem_nhds (inv_pos.mpr hK))
  obtain ⟨J2,hJ2⟩:=eventually_atTop.mp hSmall
  refine ⟨ε,max (max J0 J1) (max J2 1),he,?_⟩
  intro N hN F hF hCube P hP hPC hPg hPF M hM S hS
  let δ:=baseScale B N
  have hδ:=baseScale_pos B N
  have hδ1:δ<1:=baseScale_lt_one (Nat.mul_pos hB (by omega))
  have hδE:0<δ^ε:=Real.rpow_pos_of_pos hδ _
  have hSmallK:K*δ^ε<1:=by
    have H:=hJ2 N (by omega:J2≤N)
    change δ^ε<K⁻¹ at H
    rwa [←one_div,lt_div_iff₀ hK,mul_comm] at H
  have hSmallD:(5:ℝ)^(k+m)*δ^ε≤1:=(mul_le_mul_of_nonneg_right hKD hδE.le).trans hSmallK.le
  have hSmallk:32*(5:ℝ)^k*δ^ε≤1:=(mul_le_mul_of_nonneg_right hKk hδE.le).trans hSmallK.le
  have hBudget:(5:ℝ)^(k+m)*δ^(-ε)≤δ^(-(2*ε)):=by
    have H:(5:ℝ)^(k+m)≤δ^(-ε):=by rw [Real.rpow_neg hδ.le,←one_div,le_div_iff₀ hδE];exact hSmallD
    refine (mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hδ.le _)).trans_eq ?_
    rw [←Real.rpow_add hδ,show -ε + -ε = -(2*ε) by ring]
  obtain ⟨u,hQ⟩:=unit_part_frostman hP hPg hPC (Real.rpow_nonneg hδ.le _) hPF
  let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
  obtain ⟨hQN,hQh,hQg,hQF⟩:=hQ
  have hQU:∀q∈Q,q∈unitCube (k+m):=fun q hq i=>⟨(hQh q hq i).1,(hQh q hq i).2.le⟩
  have hJ1:J1≤B*N:=(show J1≤N by omega).trans (Nat.le_mul_of_pos_left N hB)
  obtain ⟨A,hAQ,hALow,hAN,hAKT⟩:=hSample (B*N) hJ1 Q hQN hQg hQU (literalFrostman_mono hBudget hQF)
  have hAKT':LiteralGridKatzTao δ (k:ℝ) (δ^(-ε0)) (B*N) A:=katzTao_mono_exponent
    (Real.rpow_nonneg hδ.le _) (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)) htk hAKT
  have hAP:∀a∈A,a+unitOrigin u∈P:=by
    intro a ha
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (hAQ ha)
    simpa using (Finset.mem_filter.mp hp).1
  let S':=fun a=>S (a+unitOrigin u)
  have hS':∀a∈A,S' a⊆F∧(S' a).card=M∧LiteralSpread B N (S' a) s (δ^(-ε0)):=by
    intro a ha
    obtain ⟨h1,h2,h3⟩:=hS (a+unitOrigin u) (hAP a ha)
    refine ⟨h1,h2,?_⟩
    intro T hT l hSing
    have hB:δ^(-ε)≤δ^(-ε0):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
    exact (h3 T hT l hSing).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _))
  have hLower:=hKT N (by omega) F hF hCube A hAN (fun a ha=>hQh a (hAQ ha)) (gridPoint_subset hQg hAQ) hAKT' M hM S' hS'
  have hUpper:((affineCellCount (B:=B) (N:=N) F A S').card:ℝ)≤(5:ℝ)^k*((affineCellCount (B:=B) (N:=N) F P S).card:ℝ):=by exact_mod_cast affine_count_restrict_shift F P A u hAP S
  have hAbsorb:32*(5:ℝ)^k*δ^(η/2-2*ε)≤1:=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)) (by positivity)).trans hSmallk
  have hFinal:(5:ℝ)^k*(δ^(η-t)*(M:ℝ))≤δ^(0+η/2)*(A.card:ℝ)*(M:ℝ):=by
    calc
      _=(32*(5:ℝ)^k*δ^(η/2-2*ε))*(δ^(η/2)*(δ^(2*ε-t)/32)*(M:ℝ)):=by
        have H:δ^(η/2-2*ε)*δ^(η/2)*δ^(2*ε-t)=δ^(η-t):=by rw [←Real.rpow_add hδ,←Real.rpow_add hδ];congr 1;ring
        calc
          _=(5:ℝ)^k*(δ^(η/2-2*ε)*δ^(η/2)*δ^(2*ε-t))*(M:ℝ):=by rw [H];ring
          _=_:=by ring
      _≤δ^(η/2)*(δ^(2*ε-t)/32)*(M:ℝ):=mul_le_of_le_one_left (by positivity) hAbsorb
      _≤_:=by rw [zero_add];exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hALow (Real.rpow_nonneg hδ.le _)) (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_left (hFinal.trans (hLower.trans hUpper)) (by positivity:0<(5:ℝ)^k)
end
end R339.CSWZ

end

/-! ## R339.ActualProjectionTheorem -/

@[expose] public section

namespace R339.CSWZ
open R339.Actual MeasureTheory
noncomputable section

/-- Actual critical exponent zero, with no assumed improvement. -/
theorem actual_critical_zero {B k m:ℕ}(hB:0 < B)(hk:0 < k)(hm:0 < m){s:ℝ}(hs:0 < s)(hs1:s ≤ 1):
    CriticalFurst B k m s 0:=
  actual_critical_reblock hB
    (criticalFurst_zero_of_selfImprovement s (actual_critical_selfImprovement k m hk hm hs hs1))

/-- The original finite affine-plane Furstenberg estimate on any positive block size. -/
theorem actual_affine_furstenberg (B k m:ℕ)(hB:0 < B)(hk:0 < k)(hm:0 < m):
    LiteralAffineFurstenbergInput B k m:=
  literalAffine_of_critical_zero hB hk hm (fun _=>actual_critical_zero hB hk hm)

/-- Exact Theorem 1.1 of the submitted R339 manuscript: one genuine
non-atomic Grassmann probability supported on a compact set of upper
box dimension zero, universal for all finite nonzero measures and all
analytic sets. Both previously exposed literature inputs are supplied
by fully internal Lean proofs. -/
theorem actual_grassmann_full_law (k m:ℕ)(hk:0 < k)(hm:0 < m):
    ∃ν:Measure (Param ((k+m)*(k+m))),GrassmannLawSupport k m ν∧
      UniversalMeasureProperty k m ν∧UniversalAnalyticSetProperty k m ν:=
  actual_grassmann_law_of_affine_furstenberg hk hm (show 3 ≤ (3:ℕ) by decide)
    (actual_affine_furstenberg 3 k m (by decide) hk hm)
end
end R339.CSWZ

end

/-! ## R339.EndpointDigitLaw -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

/-- The literal endpoint digits in the public v2, rather than the
interior-digit alternative used for the existence theorem. -/
def endpointDigitNat (b:ℕ)(v:Bool):ℕ:=if v then b-1 else 0

def endpointTerm {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(a:ℕ):ℝ:=
  (endpointDigitNat b (ω a i):ℝ)*(baseInv b)^(n a)

def endpointPoint {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D):Param D:=fun i=>∑'a:ℕ,endpointTerm b n ω i a

lemma endpointDigit_cast_le {b:ℕ}(hb:4≤b)(v:Bool):(endpointDigitNat b v:ℝ)≤(b:ℝ)-1:=by
  cases v <;> simp [endpointDigitNat,Nat.cast_sub (show 1≤b by omega)] <;>
    exact_mod_cast (show 1≤b by omega)

lemma endpointTerm_nonneg {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(a:ℕ):
    0≤endpointTerm b n ω i a:=mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (baseInv_pos hb).le _)

lemma endpointTerm_summable {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D):
    Summable (endpointTerm b n ω i):=by
  apply Summable.of_nonneg_of_le (fun a=>endpointTerm_nonneg hb n ω i a) _
    ((summable_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)).mul_left ((b:ℝ)-1))
  intro a
  unfold endpointTerm
  exact mul_le_mul (endpointDigit_cast_le hb _) (pow_le_pow_of_le_one (baseInv_pos hb).le
    (baseInv_lt_one hb).le (hn.id_le a)) (pow_nonneg (baseInv_pos hb).le _) (sub_nonneg.mpr (by exact_mod_cast (show 1≤b by omega)))

lemma endpointTerm_continuous {D b:ℕ}(n:ℕ→ℕ)(i:Fin D)(a:ℕ):
    Continuous (fun ω:Paths D=>endpointTerm b n ω i a):=by
  unfold endpointTerm
  have H:Continuous (fun v:Bool=>(endpointDigitNat b v:ℝ)):=continuous_of_discreteTopology
  exact (H.comp ((continuous_apply i).comp (continuous_apply a))).mul continuous_const

lemma endpointPoint_continuous {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):Continuous (endpointPoint (D:=D) b n):=by
  apply continuous_pi
  intro i
  change Continuous (fun ω:Paths D=>∑'a:ℕ,endpointTerm b n ω i a)
  apply continuous_tsum (fun a=>endpointTerm_continuous n i a)
    ((summable_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)).mul_left ((b:ℝ)-1))
  intro a ω
  rw [Real.norm_eq_abs,abs_of_nonneg (endpointTerm_nonneg hb n ω i a)]
  unfold endpointTerm
  exact mul_le_mul (endpointDigit_cast_le hb _) (pow_le_pow_of_le_one (baseInv_pos hb).le
    (baseInv_lt_one hb).le (hn.id_le a)) (pow_nonneg (baseInv_pos hb).le _) (sub_nonneg.mpr (by exact_mod_cast (show 1≤b by omega)))

def endpointLaw {D:ℕ}(b:ℕ)(n:ℕ→ℕ):Measure (Param D):=(pathMeasure D).map (endpointPoint b n)
def endpointSupport {D:ℕ}(b:ℕ)(n:ℕ→ℕ):Set (Param D):=Set.range (endpointPoint (D:=D) b n)

lemma endpointLaw_probability {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    IsProbabilityMeasure (endpointLaw (D:=D) b n):=
  (Measure.isProbabilityMeasure_map_iff (endpointPoint_continuous hb n hn).measurable.aemeasurable).mpr inferInstance

lemma endpointSupport_compact {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n):
    IsCompact (endpointSupport (D:=D) b n):=isCompact_range (endpointPoint_continuous hb n hn)

def endpointTail {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(A:ℕ):ℝ:=∑'j:ℕ,endpointTerm b n ω i (A+j)
def endpointPrefix {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(A:ℕ):ℝ:=∑j∈Finset.range A,endpointTerm b n ω i j

lemma endpointPoint_split {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D)(A:ℕ):
    endpointPoint b n ω i=endpointPrefix b n ω i A+endpointTail b n ω i A:=by
  simpa [endpointPoint,endpointPrefix,endpointTail,Nat.add_comm] using ((endpointTerm_summable hb n hn ω i).sum_add_tsum_nat_add A).symm

lemma endpointTail_nonneg {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(A:ℕ):
    0≤endpointTail b n ω i A:=tsum_nonneg (fun j=>endpointTerm_nonneg hb n ω i _)

lemma endpointTail_upper {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D)(A:ℕ):
    endpointTail b n ω i A≤((b:ℝ)-1)*(baseInv b)^(n A)*(1-baseInv b)⁻¹:=by
  unfold endpointTail
  have hS:Summable (fun j=>endpointTerm b n ω i (A+j)):=(endpointTerm_summable hb n hn ω i).comp_injective (fun x y h=>Nat.add_left_cancel h)
  have hU:Summable (fun j:ℕ=>((b:ℝ)-1)*(baseInv b)^(n A)*(baseInv b)^j):=
    (summable_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)).mul_left _
  have H:=hS.tsum_le_tsum (fun j=>by
    unfold endpointTerm
    rw [mul_assoc,←pow_add]
    exact mul_le_mul (endpointDigit_cast_le hb _) (pow_le_pow_of_le_one (baseInv_pos hb).le
      (baseInv_lt_one hb).le (strictMono_add_gap hn A j)) (pow_nonneg (baseInv_pos hb).le _)
      (sub_nonneg.mpr (by exact_mod_cast (show 1≤b by omega)))) hU
  rwa [tsum_mul_left,tsum_geometric_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)] at H

/-- At endpoint digits the tail may equal the full side length.
Retain the non-strict inequality; the later half-radius margin makes
the ball containment strict even on boundary paths. -/
lemma endpointTail_le_depth {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω:Paths D)(i:Fin D)
    {A N:ℕ}(hN:N<n A):endpointTail b n ω i A≤(baseInv b)^N:=by
  have hbR:4≤(b:ℝ):=by exact_mod_cast hb
  have hB:0≤(b:ℝ)-1:=by linarith
  have H:=endpointTail_upper hb n hn ω i A
  have hQ:=pow_le_pow_of_le_one (baseInv_pos hb).le (baseInv_lt_one hb).le (show N+1≤n A by omega)
  refine H.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hB) (inv_nonneg.mpr (by linarith [baseInv_lt_one hb]))).trans_eq ?_)
  rw [pow_succ]
  unfold baseInv
  field_simp [show (b:ℝ)≠0 by positivity,show (b:ℝ)-1≠0 by linarith]
  <;> ring

lemma endpointPrefix_eq_of_prefix {D b:ℕ}(n:ℕ→ℕ)(ω ξ:Paths D)(i:Fin D)(a:ℕ)
    (hξ:ξ∈prefixCylinder a ω):endpointPrefix b n ξ i a=endpointPrefix b n ω i a:=by
  unfold endpointPrefix
  apply Finset.sum_congr rfl
  intro j hj
  unfold endpointTerm
  rw [hξ j (Finset.mem_range.mp hj)]

lemma endpoint_coord_diff_le {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω ξ:Paths D)
    {a h:ℕ}(hh:h<n a)(hξ:ξ∈prefixCylinder a ω)(i:Fin D):
    |endpointPoint b n ξ i-endpointPoint b n ω i|≤(baseInv b)^h:=by
  rw [endpointPoint_split hb n hn ξ i a,endpointPoint_split hb n hn ω i a,endpointPrefix_eq_of_prefix n ω ξ i a hξ]
  apply abs_le.mpr
  constructor <;> linarith only [endpointTail_nonneg hb n ξ i a,endpointTail_nonneg hb n ω i a,
    endpointTail_le_depth hb n hn ξ i hh,endpointTail_le_depth hb n hn ω i hh]

end
end R339.Actual

end

/-! ## R339.EndpointMissingChild -/

@[expose] public section
namespace R339.Actual
open R339.CSWZ MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Euclidean open-ball singularity with a unit Euclidean normal.
This includes every model hyperplane allowed in v2. -/
def endpointSingular {D:ℕ}(Θ:Set (Param D))(x:Param D)(r β:ℝ):Prop:=
  ∃v:Param D,∃u:ℝ,euclideanDist v 0=1 ∧
    ∀y∈Θ,euclideanDist y x<r→|scalarDot v y-u|≤β*r

def endpointSingularScales {D:ℕ}(Θ:Set (Param D))(x:Param D)(j:ℕ)(β:ℝ):Finset ℕ:=
  (Finset.range (j+1)).filter fun i=>endpointSingular Θ x (dyScale i) β

def endpointL1Norm {D:ℕ}(v:Param D):ℝ:=∑i,|v i|

lemma endpointL1_nonneg {D:ℕ}(v:Param D):0≤endpointL1Norm v:=Finset.sum_nonneg fun i _=>abs_nonneg _

lemma endpoint_unitL2_L1_ge_one {D:ℕ}(v:Param D)(hv:euclideanDist v 0=1):1≤endpointL1Norm v:=by
  have HH:∑i:Fin D,(v i)^2=1:=by
    have H:=Real.sq_sqrt (show 0≤∑i:Fin D,(v i-0)^2 from Finset.sum_nonneg (fun _ _=>sq_nonneg _))
    change Real.sqrt (∑i:Fin D,(v i-(0:Param D) i)^2)=1 at hv
    simp only [Pi.zero_apply,sub_zero] at hv
    simp only [sub_zero,hv,one_pow] at H
    exact H.symm
  let L:=endpointL1Norm v
  have hL:0≤L:=endpointL1_nonneg v
  have hsq:∑i:Fin D,(v i)^2≤L^2:=by
    calc
      _=∑i:Fin D,|v i| *|v i|:=by simp [←sq, sq_abs]
      _≤∑i:Fin D,|v i| *L:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _=>abs_nonneg (v j)) (Finset.mem_univ i)) (abs_nonneg _)
      _=L^2:=by rw [←Finset.sum_mul];unfold L endpointL1Norm;ring
  rw [HH] at hsq
  change 1≤L
  simpa only [abs_one,abs_of_nonneg hL] using (sq_le_sq.mp (show (1:ℝ)^2≤L^2 by simpa using hsq)) 

lemma endpoint_euclidean_bound {D:ℕ}(x y:Param D){e:ℝ}(he:0≤e)
    (h:∀i,|x i-y i|≤e):euclideanDist x y≤Real.sqrt (D:ℝ)*e:=by
  unfold euclideanDist
  calc
    _≤Real.sqrt ((D:ℝ)*e^2):=Real.sqrt_le_sqrt (calc
      _≤∑_:Fin D,e^2:=Finset.sum_le_sum fun i _=>by
        exact sq_le_sq.mpr ((h i).trans_eq (abs_of_nonneg he).symm)
      _=_:=by simp)
    _=_:=by rw [Real.sqrt_mul (Nat.cast_nonneg _),Real.sqrt_sq he]

lemma endpoint_dot_error_le {D:ℕ}(v x y:Param D){e:ℝ}(h:∀i,|x i-y i|≤e):
    |scalarDot v x-scalarDot v y|≤endpointL1Norm v*e:=by
  rw [←scalarDot_sub]
  unfold scalarDot endpointL1Norm
  calc
    _≤∑i,|v i*((x-y) i)|:=Finset.abs_sum_le_sum_abs _ _
    _=∑i,|v i| *|x i-y i|:=by simp [abs_mul]
    _≤∑i,|v i| *e:=Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
    _=_:=by rw [←Finset.sum_mul]

def endpointChildBase {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(ω:Paths D)(a:ℕ)(w:Word D):Param D:=
  fun i=>endpointPrefix b n ω i a+(endpointDigitNat b (w i):ℝ)*(baseInv b)^(n a)

lemma endpointPrefix_succ {D b:ℕ}(n:ℕ→ℕ)(ω:Paths D)(i:Fin D)(a:ℕ):
    endpointPrefix b n ω i (a+1)=endpointPrefix b n ω i a+endpointTerm b n ω i a:=by
  unfold endpointPrefix
  rw [Finset.sum_range_succ]

lemma endpoint_child_error {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(ω ξ:Paths D)
    (a:ℕ)(w:Word D)(hξ:ξ∈prefixCylinder a ω)(hw:ξ a=w)(i:Fin D):
    |endpointPoint b n ξ i-endpointChildBase b n ω a w i|≤(baseInv b)^(n a):=by
  rw [endpointPoint_split hb n hn ξ i (a+1),endpointPrefix_succ,endpointPrefix_eq_of_prefix n ω ξ i a hξ]
  unfold endpointChildBase endpointTerm
  rw [hw,add_sub_cancel_left,abs_of_nonneg (endpointTail_nonneg hb n ξ i (a+1))]
  exact endpointTail_le_depth hb n hn ξ i (hn (Nat.lt_succ_self a))

lemma endpoint_corner_gap {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(ω:Paths D)(a:ℕ)(v:Param D):
    scalarDot v (endpointChildBase b n ω a (cornerMax v))-
      scalarDot v (endpointChildBase b n ω a (cornerMin v))=
      ((b:ℝ)-1)*(baseInv b)^(n a)*endpointL1Norm v:=by
  rw [←scalarDot_sub]
  unfold scalarDot endpointL1Norm
  have hDigits:((b-1:ℕ):ℝ)=(b:ℝ)-1:=by simpa using (Nat.cast_sub (R:=ℝ) (show 1≤b by omega))
  have H:∀i:Fin D,v i*((endpointChildBase b n ω a (cornerMax v)-endpointChildBase b n ω a (cornerMin v)) i)
      = |v i| *(((b:ℝ)-1)*(baseInv b)^(n a)):=by
    intro i
    change v i*(endpointChildBase b n ω a (cornerMax v) i-endpointChildBase b n ω a (cornerMin v) i)=_
    by_cases h:0≤v i
    · simp [endpointChildBase,cornerMin,cornerMax,h,endpointDigitNat,hDigits,abs_of_nonneg h]
      <;> ring
    · simp [endpointChildBase,cornerMin,cornerMax,h,endpointDigitNat,hDigits,abs_of_neg (lt_of_not_ge h)]
      <;> ring
  rw [Finset.sum_congr rfl (fun i _=>H i),←Finset.sum_mul,mul_comm]

/-- A full child is absent using the actual endpoint geometry; the
hypothesis βr≤b·b^{-n}/8 is guaranteed by the original β_M. -/
theorem endpoint_missing_child {D b:ℕ}(hb:8≤b)(n:ℕ→ℕ)(hn:StrictMono n)(Θ:Set (Param D))
    (ω:Paths D){a h:ℕ}{r β:ℝ}(hh:h<n a)
    (hr:Real.sqrt (D:ℝ)*(baseInv b)^h<r)
    (hβ:β*r≤(b:ℝ)*(baseInv b)^(n a)/8)
    (hs:endpointSingular Θ (endpointPoint b n ω) r β):
    ∃w:Word D,∀ξ∈prefixCylinder a ω,ξ a=w→endpointPoint b n ξ∉Θ:=by
  have hb4:4≤b:=by omega
  have hbR:8≤(b:ℝ):=by exact_mod_cast hb
  obtain ⟨v,u,hv,hSing⟩:=hs
  let x:=endpointChildBase b n ω a (cornerMax v)
  let y:=endpointChildBase b n ω a (cornerMin v)
  let e:ℝ:=(baseInv b)^(n a)
  let L:=endpointL1Norm v
  have he:0<e:=pow_pos (baseInv_pos hb4) _
  have hL:1≤L:=endpoint_unitL2_L1_ge_one v hv
  have hL0:0<L:=by linarith only [hL]
  have hGap:scalarDot v x-scalarDot v y=((b:ℝ)-1)*e*L:=endpoint_corner_gap hb4 n ω a v
  let K:=((b:ℝ)-1)*e*L/2
  have hExist:∃w:Word D,K≤ |scalarDot v (endpointChildBase b n ω a w)-u|:=by
    by_cases hx:K≤ |scalarDot v x-u|
    · exact ⟨cornerMax v,hx⟩
    · refine ⟨cornerMin v,?_⟩
      change K≤ |scalarDot v y-u|
      by_contra! hy
      have hX:=abs_lt.mp (lt_of_not_ge hx)
      have hY:=abs_lt.mp hy
      unfold K at hX hY
      linarith only [hX.2,hY.1,hGap]
  obtain ⟨w,hw⟩:=hExist
  refine ⟨w,?_⟩
  intro ξ hξ hξw hmem
  have hball:euclideanDist (endpointPoint b n ξ) (endpointPoint b n ω)<r:=
    (endpoint_euclidean_bound _ _ (pow_nonneg (baseInv_pos hb4).le _) (endpoint_coord_diff_le hb4 n hn ω ξ hh hξ)).trans_lt hr
  have hErr:|scalarDot v (endpointPoint b n ξ)-scalarDot v (endpointChildBase b n ω a w)|≤L*e:=
    endpoint_dot_error_le v _ _ (endpoint_child_error hb4 n hn ω ξ a w hξ hξw)
  have hStrip:=hSing (endpointPoint b n ξ) hmem hball
  have hAbs:|scalarDot v (endpointChildBase b n ω a w)-u|≤
      |scalarDot v (endpointPoint b n ξ)-u|+
      |scalarDot v (endpointPoint b n ξ)-scalarDot v (endpointChildBase b n ω a w)|:=by
    have H:=abs_add_le (scalarDot v (endpointPoint b n ξ)-u)
      (scalarDot v (endpointChildBase b n ω a w)-scalarDot v (endpointPoint b n ξ))
    convert H using 1
    · ring_nf
    · rw [abs_sub_comm (scalarDot v (endpointChildBase b n ω a w)) _]
  have hMargin:(b:ℝ)*e/8<K-L*e:=by
    have h1:((b:ℝ)/4)*e≤((b:ℝ)-3)/2*e:=mul_le_mul_of_nonneg_right (by linarith only [hbR]) he.le
    have h2:((b:ℝ)-3)/2*e≤((b:ℝ)-3)/2*e*L:=by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hL (mul_nonneg (by linarith only [hbR]:0≤((b:ℝ)-3)/2) he.le)
    have h3:0<(b:ℝ)*e/8:=by positivity
    unfold K
    nlinarith only [h1,h2,h3]
  linarith only [hw,hAbs,hStrip,hErr,hβ,hMargin]

end
end R339.Actual

end

/-! ## R339.EndpointScaleBudget -/

@[expose] public section
namespace R339.Actual
open R339.CSWZ MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Exactly the constants in public v2 §3. The depth rounding below
may use one extra level on exact dyadic multiples, which fits these
printed allowances. -/
def endpointOffset (D:ℕ):ℕ:=⌈Real.log (2*Real.sqrt (D:ℝ))/Real.log 2⌉₊
def endpointDepth (D B i:ℕ):ℕ:=(i+endpointOffset D)/B+1
def endpointK (B M:ℕ):ℕ:=M*(B+1)
def endpointH (D B M:ℕ):ℕ:=B*(M+3)+endpointOffset D+3
def endpointC (D:ℕ):ℝ:=(-Real.log (1-((2:ℝ)^D)⁻¹))/Real.log 2
def endpointGeomBeta (D B M:ℕ):ℝ:=(baseInv (2^B))^M/(32*Real.sqrt (D:ℝ))
def endpointBeta (D B M:ℕ):ℝ:=
  min (endpointGeomBeta D B M) (min (endpointC D/(endpointK B M:ℝ)) (1/2))
def endpointConst (D B M:ℕ):ℝ:=(2:ℝ)^((endpointBeta D B M)*(endpointH D B M:ℝ))

lemma endpoint_offset_bounds {D:ℕ}(hD:0 < D):
    2*Real.sqrt (D:ℝ) ≤ (2:ℝ)^(endpointOffset D) ∧
    (2:ℝ)^(endpointOffset D) ≤ 4*Real.sqrt (D:ℝ):=by
  let s:=Real.sqrt (D:ℝ)
  let z:=Real.log (2*s)/Real.log 2
  have hD1:1 ≤ (D:ℝ):=by exact_mod_cast (show 1 ≤ D by omega)
  have hs:1 ≤ s:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hD1
  have hs0:0 < s:=by linarith only [hs]
  have hz:0 ≤ z:=div_nonneg (Real.log_nonneg (by linarith only [hs])) (Real.log_pos (by norm_num)).le
  have hLo:z ≤ (endpointOffset D:ℝ):=Nat.le_ceil _
  have hHi:(endpointOffset D:ℝ) < z+1:=Nat.ceil_lt_add_one hz
  have hPow:(2:ℝ)^z=2*s:=by
    rw [Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
    unfold z
    rw [mul_div_cancel₀ _ (Real.log_pos (by norm_num:1 < (2:ℝ))).ne',Real.exp_log (by positivity:0 < 2*s)]
  constructor
  · rw [←Real.rpow_natCast,←hPow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hLo
  · rw [←Real.rpow_natCast]
    calc
      _ ≤ (2:ℝ)^(z+1):=Real.rpow_le_rpow_of_exponent_le (by norm_num) hHi.le
      _=_:=by rw [Real.rpow_add (by norm_num:0 < (2:ℝ)),hPow,Real.rpow_one];ring

lemma endpoint_offset_inside {D B:ℕ}(hD:0 < D)(hB:0 < B)(i:ℕ):
    Real.sqrt (D:ℝ)*(baseInv (2^B))^(endpointDepth D B i) < dyScale i:=by
  let g:=endpointOffset D
  have hG:= (endpoint_offset_bounds hD).1
  have hg:Real.sqrt (D:ℝ)*dyScale g ≤ 1/2:=by
    unfold dyScale
    rw [inv_pow,←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hG]
  have hNat:i+g ≤ B*endpointDepth D B i:=by
    unfold endpointDepth g
    have H:=Nat.mod_lt (i+endpointOffset D) hB
    have H2:=Nat.mod_add_div (i+endpointOffset D) B
    rw [Nat.mul_add,mul_one]
    omega
  have H:dyScale (B*endpointDepth D B i) ≤ dyScale (i+g):=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hNat
  rw [←dyScale_eq_base]
  refine (mul_le_mul_of_nonneg_left H (Real.sqrt_nonneg _)).trans_lt ?_
  have hδ:0 < dyScale i:=pow_pos (by norm_num) _
  calc
    _=dyScale i*(Real.sqrt (D:ℝ)*dyScale g):=by unfold dyScale;rw [pow_add];ring
    _ ≤ dyScale i*(1/2):=mul_le_mul_of_nonneg_left hg hδ.le
    _ < _:=mul_lt_of_lt_one_right hδ (by norm_num)

lemma endpoint_beta_pos {D B M:ℕ}(hD:0 < D)(hM:0 < M):0 < endpointBeta D B M:=by
  have hL:1 < (2:ℝ)^D:=one_lt_pow₀ (by norm_num) hD.ne'
  have hp:0 < 1-((2:ℝ)^D)⁻¹:=sub_pos.mpr (inv_lt_one_of_one_lt₀ hL)
  have hp1:1-((2:ℝ)^D)⁻¹ < 1:=sub_lt_self _ (by positivity)
  have hC:0 < endpointC D:=div_pos (neg_pos.mpr (Real.log_neg hp hp1)) (Real.log_pos (by norm_num))
  unfold endpointBeta endpointGeomBeta
  exact lt_min (div_pos (pow_pos (by unfold baseInv;positivity) _) (by positivity))
    (lt_min (div_pos hC (by unfold endpointK;positivity)) (by norm_num))

lemma endpoint_beta_child {D B M i n:ℕ}(hD:0 < D)(hB:0 < B)(hn:0 < n)
    (ha:n ≤ endpointDepth D B i+M):
    endpointBeta D B M*dyScale i ≤ ((2^B:ℕ):ℝ)*(baseInv (2^B))^n/8:=by
  let g:=endpointOffset D
  let b:=2^B
  let s:=Real.sqrt (D:ℝ)
  have hs:0 < s:=Real.sqrt_pos.mpr (by exact_mod_cast hD)
  have hb:0 < (b:ℝ):=by unfold b;positivity
  have hG:(2:ℝ)^g ≤ 4*s:=(endpoint_offset_bounds hD).2
  have hg:(4*s)⁻¹ ≤ dyScale g:=by
    unfold dyScale
    rw [inv_pow]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr hG
  have hN:B*(n-1) ≤ i+g+B*M:=by
    have H0:n ≤ (i+g)/B+1+M:=ha
    have h0:n-1 ≤ (i+g)/B+M:=by omega
    have H:=Nat.mul_le_mul_left B h0
    rw [Nat.mul_add] at H
    have H2:=Nat.div_mul_le_self (i+g) B
    rw [mul_comm] at H2
    omega
  have hS:dyScale (i+g+B*M) ≤ dyScale (B*(n-1)):=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
  have hSide:dyScale (B*(n-1))=(b:ℝ)*(baseInv b)^n:=by
    rw [dyScale_eq_base]
    change (baseInv b)^(n-1)=(b:ℝ)*(baseInv b)^n
    have hnEq:n-1+1=n:=Nat.sub_add_cancel (by omega)
    conv_rhs=>rw [←hnEq,pow_succ]
    unfold baseInv
    field_simp [hb.ne'] <;> ring
  have hβ:endpointBeta D B M ≤ endpointGeomBeta D B M:=min_le_left _ _
  calc
    _ ≤ endpointGeomBeta D B M*dyScale i:=mul_le_mul_of_nonneg_right hβ (by unfold dyScale;positivity)
    _=(dyScale i*(baseInv b)^M)*(4*s)⁻¹/8:=by unfold endpointGeomBeta s b;field_simp [hs.ne'];ring
    _ ≤ (dyScale i*(baseInv b)^M)*dyScale g/8:=div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hg (by unfold dyScale baseInv;positivity)) (by norm_num)
    _=dyScale (i+g+B*M)/8:=by
      rw [←dyScale_eq_base B M]
      unfold dyScale
      rw [pow_add,pow_add]
      ring
    _ ≤ dyScale (B*(n-1))/8:=div_le_div_of_nonneg_right hS (by norm_num)
    _=_:=by rw [hSide]

/-- Printed K=M(B+1) is sufficient for every charged actual level,
using exact integer scale counts. -/
lemma endpoint_depth_fiber_count (D B M n:ℕ)(hB:0 < B)(hn:0 < n)
    (S:Finset ℕ)(h:∀i∈S,endpointDepth D B i < n ∧ n ≤ endpointDepth D B i+M):
    S.card ≤ endpointK B M:=by
  let g:=endpointOffset D
  have hInj:Function.Injective (fun i:ℕ=>i+g):=fun x y h=>Nat.add_right_cancel h
  have hsub:S.image (fun i=>i+g)⊆Finset.Ico (B*(n-(M+1))) (B*(n-1)):=by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    have H:=h i hi
    unfold endpointDepth at H
    change (i+g)/B+1 < n ∧ n ≤ (i+g)/B+1+M at H
    simp only [Finset.mem_Ico]
    have H1n:n-(M+1) ≤ (i+g)/B:=Nat.sub_le_iff_le_add.mpr (by simpa only [Nat.add_assoc,Nat.add_comm 1 M] using H.2)
    have H1:=Nat.mul_le_mul_left B H1n
    have H2:=Nat.div_mul_le_self (i+g) B
    rw [mul_comm] at H2
    have H3:B*((i+g)/B+1) ≤ B*(n-1):=Nat.mul_le_mul_left B (by simpa only [Nat.pred_eq_sub_one] using Nat.le_pred_of_lt H.1)
    have H4:=Nat.mod_lt (i+g) hB
    have H5:=Nat.mod_add_div (i+g) B
    rw [Nat.mul_add,mul_one] at H3
    exact ⟨H1.trans H2,by omega⟩
  have H:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hInj,Nat.card_Ico,←Nat.mul_sub_left_distrib] at H
  exact H.trans ((Nat.mul_le_mul_left B (show n-1-(n-(M+1)) ≤ M by omega)).trans (by unfold endpointK;rw [Nat.mul_comm B M];exact Nat.mul_le_mul_left M (Nat.le_succ B)))

/-- At any dyadic depth j (not just base-block depths), the late
radii have no more than the printed H. -/
lemma endpoint_depth_late_count (D B M j:ℕ)(hB:0 < B):
    ((Finset.range (j+1)).filter (fun i=>j/B-M < endpointDepth D B i)).card ≤ endpointH D B M:=by
  let N:=j/B
  let g:=endpointOffset D
  let S:=(Finset.range (j+1)).filter (fun i=>N-M < endpointDepth D B i)
  have hInj:Function.Injective (fun i:ℕ=>i+g):=fun x y h=>Nat.add_right_cancel h
  have hsub:S.image (fun i=>i+g)⊆Finset.Icc (B*(N-M)) (j+g):=by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hiJ,hiD⟩:=Finset.mem_filter.mp hi
    have hiJ':i ≤ j:=by have H:=Finset.mem_range.mp hiJ;omega
    change N-M < (i+g)/B+1 at hiD
    have H1:=Nat.mul_le_mul_left B (show N-M ≤ (i+g)/B by omega)
    have H2:=Nat.div_mul_le_self (i+g) B
    rw [mul_comm] at H2
    exact Finset.mem_Icc.mpr ⟨H1.trans H2,by omega⟩
  have H:=Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hInj,Nat.card_Icc] at H
  have hj:j < B*N+B:=by
    change j < B*(j/B)+B
    have H1:=Nat.mod_add_div j B
    have H2:=Nat.mod_lt j hB
    omega
  have hD:B*N ≤ B*(N-M)+B*M:=by rw [←Nat.mul_add];exact Nat.mul_le_mul_left B (by omega)
  change S.card ≤ _
  refine H.trans ?_
  unfold endpointH
  rw [Nat.mul_add]
  omega

/-- Arbitrary active sequence satisfying the literal finite block
condition: the next active level after an early depth is at most M
levels later, with no imposed spacing recurrence. -/
lemma endpoint_nextActive_le (n:ℕ→ℕ)(hn:StrictMono n){N M h:ℕ}(hh:h+M ≤ N)
    (hGap:∀a:ℕ,a+M ≤ N→∃i:ℕ,a < n i ∧ n i ≤ a+M):
    n (prefixCount n hn h) ≤ h+M:=by
  obtain ⟨i,hi,hi'⟩:=hGap h hh
  have HA:prefixCount n hn h ≤ i:=by
    by_contra! hc
    exact not_le_of_gt hi (prefixCount_inside n hn h i hc)
  exact (hn.monotone HA).trans hi'

end
end R339.Actual

end

/-! ## R339.EndpointBranching -/

@[expose] public section
namespace R339.Actual
open R339.CSWZ MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

def endpointRetained {D:ℕ}(b:ℕ)(n:ℕ→ℕ)(Θ:Set (Param D))(A:ℕ):Finset (Fin A→Word D):=
  Finset.univ.filter fun w=>∃ω:Paths D,endpointPoint b n ω∈Θ∧pathRestrict A ω=w

lemma endpointRetained_mem {D b:ℕ}{n:ℕ→ℕ}{Θ:Set (Param D)}{A:ℕ}{w:Fin A→Word D}:
    w∈endpointRetained b n Θ A↔∃ω:Paths D,endpointPoint b n ω∈Θ∧pathRestrict A ω=w:=by simp [endpointRetained]

lemma endpointRetained_mark {D b:ℕ}{n:ℕ→ℕ}{Θ:Set (Param D)}{A:ℕ}{ω:Paths D}{a:Fin A}
    (h:∃w:Word D,∀ξ∈prefixCylinder a.val ω,ξ a.val=w→endpointPoint b n ξ∉Θ):
    treeMark (endpointRetained b n Θ A) (pathRestrict A ω) a:=by
  obtain ⟨v,hv⟩:=h
  refine ⟨v,?_⟩
  intro w hw hEq hwv
  obtain ⟨ξ,hξ,he⟩:=endpointRetained_mem.mp hw
  apply hv ξ _ _ hξ
  · intro j hj
    let i:Fin A:=⟨j,hj.trans a.isLt⟩
    have H:=hEq i hj
    rw [←he] at H
    exact H
  · rwa [←he] at hwv

/-- No ambiguity from endpoint base-cell boundaries is used: the
retained cylinder count is proved directly on the independent product
path space, where prefix cylinders have their exact masses. -/
lemma endpointRetained_measure_le {D b:ℕ}(hb:4 ≤ b)(n:ℕ→ℕ)(hn:StrictMono n)(Θ:Set (Param D))
    (hΘ:MeasurableSet Θ)(A:ℕ):
    endpointLaw b n Θ ≤ ((endpointRetained b n Θ A).card:ℝ≥0∞)*(((2:ℝ≥0∞)^D)⁻¹)^A:=by
  let T:=endpointRetained b n Θ A
  have hSub:(endpointPoint b n)⁻¹'Θ⊆⋃w∈T,prefixCylinder A (pathExtend w):=by
    intro ω hω
    let w:=pathRestrict A ω
    have hw:w∈T:=endpointRetained_mem.mpr ⟨ω,hω,rfl⟩
    refine Set.mem_iUnion₂.mpr ⟨w,hw,?_⟩
    intro j hj
    simp [pathExtend,w,pathRestrict,hj]
  calc
    endpointLaw b n Θ=pathMeasure D ((endpointPoint b n)⁻¹'Θ):=
      Measure.map_apply (endpointPoint_continuous hb n hn).measurable hΘ
    _ ≤ pathMeasure D (⋃w∈T,prefixCylinder A (pathExtend w)):=measure_mono hSub
    _ ≤ ∑w∈T,pathMeasure D (prefixCylinder A (pathExtend w)):=measure_biUnion_finset_le _ _
    _=_:=by simp only [prefixCylinder_mass,Finset.sum_const,nsmul_eq_mul];rfl

/-- Actual singular-scale count at each ordinary dyadic j for any
active schedule satisfying the original finite block hypothesis. -/
lemma endpoint_scale_marks {D B M j:ℕ}(hD:0 < D)(hB:0 < B)(hb:8 ≤ 2^B)
    (n:ℕ→ℕ)(hn:StrictMono n)(hn0:0 < n 0)
    (hGap:∀a:ℕ,a+M ≤ j/B→∃i:ℕ,a < n i∧n i ≤ a+M)
    (Θ:Set (Param D))(ω:Paths D):
    let A:=prefixCount n hn (j/B)
    (endpointSingularScales Θ (endpointPoint (2^B) n ω) j (endpointBeta D B M)).card ≤ endpointH D B M+endpointK B M*treeMarks (endpointRetained (2^B) n Θ A) (pathRestrict A ω):=by
  dsimp only
  let N:=j/B
  let A:=prefixCount n hn N
  let T:=endpointRetained (2^B) n Θ A
  let w:=pathRestrict A ω
  let S:=endpointSingularScales Θ (endpointPoint (2^B) n ω) j (endpointBeta D B M)
  let early:=S.filter fun i=>endpointDepth D B i ≤ N-M
  let late:=S.filter fun i=>N-M < endpointDepth D B i
  have hSplit:S.card=early.card+late.card:=by
    unfold early late
    simpa only [not_le] using (Finset.card_filter_add_card_filter_not (s:=S)
      (fun i=>endpointDepth D B i ≤ N-M)).symm
  have hLate:late.card ≤ endpointH D B M:=by
    apply (Finset.card_le_card (show late⊆(Finset.range (j+1)).filter (fun i=>N-M < endpointDepth D B i) from ?_)).trans
      (endpoint_depth_late_count D B M j hB)
    intro i hi
    have H:=Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp H.1).1,H.2⟩
  have hNext:∀i∈early,n (prefixCount n hn (endpointDepth D B i)) ≤ endpointDepth D B i+M:=by
    intro i hi
    have hh:endpointDepth D B i ≤ N-M:=(Finset.mem_filter.mp hi).2
    have hPos:0 < endpointDepth D B i:=Nat.succ_pos _
    have hM:M ≤ N:=by
      apply le_of_not_gt
      intro H
      rw [Nat.sub_eq_zero_of_le H.le] at hh
      exact not_le_of_gt hPos hh
    exact endpoint_nextActive_le n hn (Nat.add_le_of_le_sub hM hh) hGap
  have hEnd:∀i∈early,n (prefixCount n hn (endpointDepth D B i)) ≤ N:=by
    intro i hi
    have hh:endpointDepth D B i ≤ N-M:=(Finset.mem_filter.mp hi).2
    have hPos:0 < endpointDepth D B i:=Nat.succ_pos _
    have hM:M ≤ N:=by
      apply le_of_not_gt
      intro H
      rw [Nat.sub_eq_zero_of_le H.le] at hh
      exact not_le_of_gt hPos hh
    exact (hNext i hi).trans (Nat.add_le_of_le_sub hM hh)
  have hIn:∀i∈early,prefixCount n hn (endpointDepth D B i) < A:=by
    intro i hi
    apply lt_of_not_ge
    intro h
    exact (Nat.not_le_of_lt (prefixCount_spec n hn N)) ((hn.monotone h).trans (hEnd i hi))
  have hEarly:early.card ≤ endpointK B M*treeMarks T w:=by
    by_cases hA:0 < A
    · let f:ℕ→Fin A:=fun i=>if hi:prefixCount n hn (endpointDepth D B i) < A then ⟨_,hi⟩ else ⟨0,hA⟩
      have hf:∀i∈early,(f i).val=prefixCount n hn (endpointDepth D B i):=fun i hi=>by simp [f,hIn i hi]
      apply charge_budget T w early f
      · intro i hi
        apply endpointRetained_mark
        have hDepth:endpointDepth D B i < n (f i).val:=by rw [hf i hi];exact prefixCount_spec n hn _
        have hBall:=endpoint_offset_inside hD hB i
        have hBeta:endpointBeta D B M*dyScale i ≤ ((2^B:ℕ):ℝ)*(baseInv (2^B))^(n (f i).val)/8:=by
          apply endpoint_beta_child hD hB (hn0.trans_le (hn.monotone (Nat.zero_le _)))
          rw [hf i hi]
          exact hNext i hi
        have hSing:endpointSingular Θ (endpointPoint (2^B) n ω) (dyScale i) (endpointBeta D B M):=
          (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
        exact endpoint_missing_child hb n hn Θ ω hDepth hBall hBeta hSing
      · intro a
        apply endpoint_depth_fiber_count D B M (n a.val) hB (hn0.trans_le (hn.monotone (Nat.zero_le _)))
        intro i hi
        have hi':i∈early:=(Finset.mem_filter.mp hi).1
        have he:f i=a:=(Finset.mem_filter.mp hi).2
        have hEq:a.val=prefixCount n hn (endpointDepth D B i):=by rw [←he,hf i hi']
        rw [hEq]
        exact ⟨prefixCount_spec n hn _,hNext i hi'⟩
    · have he:early=∅:=Finset.eq_empty_iff_forall_notMem.mpr fun i hi=>hA (Nat.zero_lt_of_lt (hIn i hi))
      simp [he]
  change S.card ≤ endpointH D B M+endpointK B M*treeMarks T w
  omega

lemma endpoint_mass_rate {D B M ℓ s:ℕ}(hD:0 < D)(hM:0 < M)
    (h:ℓ ≤ endpointH D B M+endpointK B M*s):
    (1-((2:ℝ)^D)⁻¹)^s ≤ endpointConst D B M*(2:ℝ)^(-endpointBeta D B M*(ℓ:ℝ)):=by
  let p:=1-((2:ℝ)^D)⁻¹
  let β:=endpointBeta D B M
  let K:ℝ:=endpointK B M
  let H:ℝ:=endpointH D B M
  have hL:1 < (2:ℝ)^D:=one_lt_pow₀ (by norm_num) hD.ne'
  have hp:0 < p:=sub_pos.mpr (inv_lt_one_of_one_lt₀ hL)
  have hβ:0 < β:=endpoint_beta_pos hD hM
  have hK:0 < K:=by unfold K endpointK;exact_mod_cast Nat.mul_pos hM (Nat.succ_pos B)
  have hlog:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hRate0:β ≤ endpointC D/K:=(min_le_right _ _).trans (min_le_left _ _)
  have hRate1:β*K ≤ endpointC D:=(le_div_iff₀ hK).mp hRate0
  have hRate:β*(Real.log 2*K) ≤ -Real.log p:=by
    have HH:=mul_le_mul_of_nonneg_right hRate1 hlog.le
    unfold endpointC at HH
    rw [div_mul_cancel₀ _ hlog.ne'] at HH
    change β*(Real.log 2*K) ≤ _
    nlinarith only [HH]
  have hh:(ℓ:ℝ) ≤ H+K*(s:ℝ):=by unfold H K;exact_mod_cast h
  have h1:β*Real.log 2*((ℓ:ℝ)-H) ≤ β*Real.log 2*K*(s:ℝ):=by nlinarith only [mul_le_mul_of_nonneg_left hh (mul_nonneg hβ.le hlog.le)]
  have h2:β*Real.log 2*K*(s:ℝ) ≤ -Real.log p*(s:ℝ):=by
    rw [mul_assoc β (Real.log 2) K]
    exact mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg _)
  have hExp:(s:ℝ)*Real.log p ≤ (β*H-β*(ℓ:ℝ))*Real.log 2:=by nlinarith only [h1,h2]
  change p^s ≤ (2:ℝ)^(β*H)*(2:ℝ)^(-β*(ℓ:ℝ))
  rw [←Real.rpow_add (by norm_num:0 < (2:ℝ)),Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ)),
     ←Real.exp_log (pow_pos hp s),Real.log_pow]
  apply Real.exp_le_exp.mpr
  nlinarith only [hExp]

/-- Literal §3 Lemma 3.1, public Hexagon 2612.07287v2: independent
endpoint digits 0,b−1 on arbitrary infinitely many active levels, all
ordinary dyadic j, the printed finite block condition, and exactly
the printed β_M,C_M. In fact the Borel set need not be restricted to
support, since the endpoint law charges only its actual path image. -/
theorem literal_finite_branching {D B M j:ℕ}(hD:0 < D)(hM:0 < M)
    (hb:(32:ℝ)*Real.sqrt (D:ℝ) ≤ ((2^B:ℕ):ℝ))
    (n:ℕ→ℕ)(hn:StrictMono n)(hn0:0 < n 0)
    (hGap:∀a:ℕ,a+M ≤ j/B→∃i:ℕ,a < n i∧n i ≤ a+M)
    (ℓ:ℕ)(Θ:Set (Param D))(hΘ:MeasurableSet Θ)
    (hSing:∀x∈Θ,ℓ ≤ (endpointSingularScales Θ x j (endpointBeta D B M)).card):
    endpointLaw (2^B) n Θ ≤ ENNReal.ofReal (endpointConst D B M*(2:ℝ)^(-endpointBeta D B M*(ℓ:ℝ))):=by
  have hD1:1 ≤ (D:ℝ):=by exact_mod_cast (show 1 ≤ D by omega)
  have hs:1 ≤ Real.sqrt (D:ℝ):=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hD1
  have hb8:8 ≤ 2^B:=by
    have H:8 ≤ ((2^B:ℕ):ℝ):=by linarith only [hb,hs]
    exact_mod_cast H
  have hB:0 < B:=by
    by_contra! H
    have HE:B=0:=by omega
    rw [HE,pow_zero] at hb8
    omega
  let N:=j/B
  let A:=prefixCount n hn N
  let T:=endpointRetained (2^B) n Θ A
  have hMass:=endpointRetained_measure_le (by omega:4 ≤ 2^B) n hn Θ hΘ A
  refine hMass.trans ?_
  change (T.card:ℝ≥0∞)*(((2:ℝ≥0∞)^D)⁻¹)^A ≤ _
  by_cases hT:T.Nonempty
  · obtain ⟨w,hw,hmin⟩:=Finset.exists_min_image T (treeMarks T) hT
    let s:=treeMarks T w
    obtain ⟨ω,hω,he⟩:=endpointRetained_mem.mp hw
    have hMarks:=endpoint_scale_marks hD hB hb8 n hn hn0 hGap Θ ω
    change (endpointSingularScales Θ (endpointPoint (2^B) n ω) j (endpointBeta D B M)).card ≤ endpointH D B M+endpointK B M*treeMarks T (pathRestrict A ω) at hMarks
    rw [he] at hMarks
    have hℓ:=(hSing _ hω).trans hMarks
    have hL:2 ≤ Fintype.card (Word D):=by simp [Word,Fintype.card_fun];exact (show 2=2^1 by norm_num).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hC:=actual_branching_card hL T hmin
    have hFac:(Fintype.card (Word D):ℝ)=(2:ℝ)^D:=by simp [Word,Fintype.card_fun]
    rw [hFac] at hC
    have hp:0 < ((2:ℝ)^D):=by positivity
    have hR:(T.card:ℝ)*(((2:ℝ)^D)⁻¹)^A ≤ (1-((2:ℝ)^D)⁻¹)^s:=by
      have hh:=mul_le_mul_of_nonneg_right hC (pow_nonneg (inv_nonneg.mpr hp.le) A)
      refine hh.trans_eq ?_
      change ((2:ℝ)^D)^A*(1-((2:ℝ)^D)⁻¹)^s*(((2:ℝ)^D)⁻¹)^A=(1-((2:ℝ)^D)⁻¹)^s
      simp only [inv_pow]
      field_simp [hp.ne'] <;> ring
    have hRate:=endpoint_mass_rate hD hM hℓ
    have hFin:(T.card:ℝ≥0∞)*(((2:ℝ≥0∞)^D)⁻¹)^A≠⊤:=ENNReal.mul_ne_top (by simp)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero D (by norm_num))))
    apply (ENNReal.toReal_le_toReal hFin ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_pow]
    norm_num only [ENNReal.toReal_ofNat]
    rw [ENNReal.toReal_ofReal (by unfold endpointConst;positivity)]
    exact hR.trans hRate
  · have hEmpty:T=∅:=Finset.not_nonempty_iff_eq_empty.mp hT
    simp [hEmpty]

end
end R339.Actual

end

/-! ## R339.ManuscriptLemma31 -/

@[expose] public section
namespace R339.Actual
open R339.CSWZ MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma endpointSupport_full {D b:ℕ}(hb:4 ≤ b)(n:ℕ→ℕ)(hn:StrictMono n):
    endpointLaw (D:=D) b n (endpointSupport b n)=1:=by
  rw [endpointLaw,Measure.map_apply (endpointPoint_continuous hb n hn).measurable
    (endpointSupport_compact hb n hn).measurableSet]
  simp [endpointSupport]

lemma endpointPoint_dist_prefix {D b:ℕ}(hb:4 ≤ b)(n:ℕ→ℕ)(hn:StrictMono n)(ω ξ:Paths D)
    {A N:ℕ}(hN:N < n A)(hEq:ξ∈prefixCylinder A ω):
    dist (endpointPoint b n ξ) (endpointPoint b n ω) ≤ (baseInv b)^N:=by
  apply (dist_pi_le_iff (pow_nonneg (baseInv_pos hb).le _)).mpr
  intro i
  rw [Real.dist_eq]
  exact endpoint_coord_diff_le hb n hn ω ξ hN hEq i

/-- The compact endpoint range really is the measure's topological
support; no hypothesis about positive support is stipulated. -/
lemma endpoint_lawSupport_eq {D b:ℕ}(hb:4 ≤ b)(n:ℕ→ℕ)(hn:StrictMono n):
    lawSupport (endpointLaw (D:=D) b n)=endpointSupport b n:=by
  ext x
  constructor
  · intro hx
    by_contra h
    have hClosed:IsClosed (endpointSupport (D:=D) b n):=(endpointSupport_compact hb n hn).isClosed
    obtain ⟨r,hr,hrx⟩:=Metric.isOpen_iff.mp hClosed.isOpen_compl x h
    haveI:=endpointLaw_probability (D:=D) hb n hn
    have hFull:=endpointSupport_full (D:=D) hb n hn
    have hNull:endpointLaw (D:=D) b n (endpointSupport b n)ᶜ=0:=by
      rw [measure_compl (endpointSupport_compact hb n hn).measurableSet (by simp),measure_univ,hFull,tsub_self]
    exact (not_lt_of_ge (measure_mono_null hrx hNull).le) (hx r hr)
  · rintro ⟨ω,rfl⟩ r hr
    have ht:=tendsto_pow_atTop_nhds_zero_of_lt_one (baseInv_pos hb).le (baseInv_lt_one hb)
    obtain ⟨N,hN⟩:=(ht.eventually (Iio_mem_nhds hr)).exists
    let A:=N+1
    have hAN:N < n A:=lt_of_lt_of_le (Nat.lt_succ_self N) (hn.id_le A)
    have hSub:prefixCylinder A ω⊆(endpointPoint b n)⁻¹' ball (endpointPoint b n ω) r:=fun ξ hξ=>
      (endpointPoint_dist_prefix hb n hn ω ξ hAN hξ).trans_lt hN
    have H:0 < pathMeasure D (prefixCylinder A ω):=by
      rw [prefixCylinder_mass]
      exact ENNReal.pow_pos (ENNReal.inv_pos.mpr (by simp)) _
    rw [endpointLaw,Measure.map_apply (endpointPoint_continuous hb n hn).measurable measurableSet_ball]
    exact H.trans_le (measure_mono hSub)

/-- The literal original numbered Lemma 3.1 of public v2, expressed
using its genuine endpoint law, ordinary dyadic radius index j,
unrestricted admissible active sequence, exact printed constants,
and its Borel subset-of-support premise. -/
theorem manuscript_lemma_3_1 {D B M j:ℕ}(hD:0 < D)(hM:0 < M)
    (hb:(32:ℝ)*Real.sqrt (D:ℝ) ≤ ((2^B:ℕ):ℝ))
    (n:ℕ→ℕ)(hn:StrictMono n)(hn0:0 < n 0)
    (hGap:∀a:ℕ,a+M ≤ j/B→∃i:ℕ,a < n i∧n i ≤ a+M)
    (ℓ:ℕ)(Θ:Set (Param D))(hΘ:MeasurableSet Θ)
    (hSupp:Θ⊆lawSupport (endpointLaw (2^B) n))
    (hSing:∀x∈Θ,ℓ ≤ (endpointSingularScales Θ x j (endpointBeta D B M)).card):
    endpointLaw (2^B) n Θ ≤ ENNReal.ofReal (endpointConst D B M*(2:ℝ)^(-endpointBeta D B M*(ℓ:ℝ))):=
  literal_finite_branching hD hM hb n hn hn0 hGap ℓ Θ hΘ hSing
end
end R339.Actual

end

/-! ## R339.FullOriginalPaper -/

@[expose] public section

end
