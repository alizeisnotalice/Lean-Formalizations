module

public import R339.CSWZCubeHierarchy
public import R339.ActualRetained
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib
public import Mathlib.Probability.Distributions.Gaussian.Basic

/-! ## R339.CSWZDescendantCounts -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

def descendants {d:ℕ}(B i j:ℕ)(P:Finset (Param d))(u:Param d):Finset (Param d):=
  (cubeParent B j P).filter fun x=>snap (baseScale B i) x=u

lemma descendants_step {d B i j:ℕ}(hij:i≤j)(P:Finset (Param d))(u:Param d){b:ℕ}
    (hb:∀v∈cubeParent B j P,(cubeChildren B j (cubeParent B (j+1) P) v).card=b):
    (descendants B i (j+1) P u).card=(descendants B i j P u).card*b:=by
  let Q:=descendants B i (j+1) P u
  let T:=descendants B i j P u
  let f:Param d→Param d:=snap (baseScale B j)
  have hMaps:∀x∈Q,f x∈T:=by
    intro x hx
    obtain ⟨hxP,hxu⟩:=Finset.mem_filter.mp hx
    have hv:f x∈cubeParent B j (cubeParent B (j+1) P):=Finset.mem_image_of_mem _ hxP
    rw [cubeParent_nested (Nat.le_succ j)] at hv
    exact Finset.mem_filter.mpr ⟨hv,by rw [show snap (baseScale B i) (f x)=snap (baseScale B i) x from snap_base_nested hij x];exact hxu⟩
  have hFiber:∀v∈T,(Q.filter fun x=>f x=v)=cubeChildren B j (cubeParent B (j+1) P) v:=by
    intro v hv
    ext x
    simp only [Q,descendants,cubeChildren,Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩;exact ⟨h1,h3⟩
    · rintro ⟨h1,h3⟩
      have hvU:snap (baseScale B i) v=u:=(Finset.mem_filter.mp hv).2
      have he:snap (baseScale B i) x=u:=by rw [←snap_base_nested hij x];change snap (baseScale B i) (snap (baseScale B j) x)=u;rw [h3];exact hvU
      exact ⟨⟨h1,he⟩,h3⟩
  change Q.card=T.card*b
  rw [Finset.card_eq_sum_card_fiberwise hMaps]
  rw [Finset.sum_congr rfl (fun v hv=>by rw [hFiber v hv,hb v (Finset.mem_filter.mp hv).1])]
  simp

lemma descendants_self {d B i:ℕ}(P:Finset (Param d)){u:Param d}(hu:u∈cubeParent B i P):
    descendants B i i P u={u}:=by
  ext x
  simp only [descendants,Finset.mem_filter,Finset.mem_singleton]
  constructor
  · intro H
    have he:snap (baseScale B i) x=x:=snap_id_grid (baseScale_pos B i) x (cubeParent_grid B i P x H.1)
    exact he.symm.trans H.2
  · intro he
    subst x
    exact ⟨hu,snap_id_grid (baseScale_pos B i) u (cubeParent_grid B i P u hu)⟩

/-- Uniform descendant counts at every pair of block scales for the
actual occupied cubes, not only an abstract multiplicative identity. -/
theorem descendants_uniform {d B n:ℕ}{P:Finset (Param d)}(hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    {i j:ℕ}(hi:i≤j)(hj:j≤n):
    ∃D:ℕ,0<D∧(∀u∈cubeParent B i P,(descendants B i j P u).card=D)∧
      (cubeParent B j P).card=(cubeParent B i P).card*D:=by
  obtain ⟨L,hjEq⟩:=Nat.exists_eq_add_of_le hi
  have hLevels:=cubeUniform_levels hPg hU
  subst j
  induction L with
  |zero=>
    refine ⟨1,by norm_num,?_,by simp⟩
    intro u hu
    simp only [Nat.add_zero]
    rw [descendants_self P hu]
    simp
  |succ L ih=>
    have hL:i+L<n:=by omega
    obtain ⟨D,hD,hDesc,hCard⟩:=ih (by omega) (by omega)
    obtain ⟨b,hb,hFib⟩:=hLevels.2 (i+L) hL
    refine ⟨D*b,Nat.mul_pos hD hb,?_,?_⟩
    · intro u hu
      rw [Nat.add_succ,descendants_step (by omega : i ≤ i + L) P u hFib,hDesc u hu]
    · rw [Nat.add_succ]
      have hStep:(cubeParent B (i+L+1) P).card=(cubeParent B (i+L) P).card*b:=by
        rw [cubeChildren_card_sum B (i+L),cubeParent_nested (Nat.le_succ _),Finset.sum_congr rfl (fun v hv=>hFib v hv)]
        simp
      rw [hStep,hCard,Nat.mul_assoc]

lemma parentCard_pos {d B n:ℕ}(P:Finset (Param d))(hP:P.Nonempty):0<(cubeParent B n P).card:=
  (hP.image _).card_pos
lemma descendant_ratio {d B n:ℕ}{P:Finset (Param d)}(hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    {i j:ℕ}(hi:i≤j)(hj:j≤n){u:Param d}(hu:u∈cubeParent B i P):
    ((descendants B i j P u).card:ℝ)=(cubeParent B j P).card/(cubeParent B i P).card:=by
  obtain ⟨D,hD,hDesc,hCard⟩:=descendants_uniform hPg hU hi hj
  have hP:=cubeUniform_nonempty hU
  rw [hDesc u hu,hCard]
  push_cast
  field_simp [show ((cubeParent B i P).card:ℝ)≠0 by exact_mod_cast (parentCard_pos P hP (n:=i)).ne']

lemma desc_eq_filter_grid {d B i j:ℕ}(P:Finset (Param d))(v:Lattice d):
    descendants B i j P (gridCenter (baseScale B i) v)=(cubeParent B j P).filter (fun x=>x∈gridCell (baseScale B i) v):=by
  ext x
  simp only [descendants,Finset.mem_filter,and_congr_right_iff]
  intro hx
  exact (show snap (baseScale B i) x=gridCenter (baseScale B i) v↔x∈gridCell (baseScale B i) v from by
    unfold snap
    rw [(gridCell_iff (baseScale_pos B i) x v)]
    exact ⟨fun h=>gridCenter_injective (baseScale_pos B i) h,fun h=>congrArg _ h⟩)

/-- Actual normalized Frostman forces a lower count at each occupied
coarse scale for a uniform configuration. This is the key lower-side
branching-function inequality, with no probability assumption. -/
theorem uniform_frostman_coarse_count {d B n:ℕ}{P:Finset (Param d)}(hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    {t C:ℝ}(hC:0<C)(hF:LiteralGridFrostman (baseScale B n) t C (B*n) P)
    {i:ℕ}(hi:i≤n):1≤C*(baseScale B i)^t*((cubeParent B i P).card:ℝ):=by
  have hP:=cubeUniform_nonempty hU
  obtain ⟨u,hu⟩:=(hP.image (snap (baseScale B i)))
  obtain ⟨v,hv⟩:=cubeParent_grid B i P u hu
  have hFD:=hF (B*i) (Nat.mul_le_mul_left B hi) v
  have hRatio:=descendant_ratio hPg hU hi le_rfl hu
  rw [hv,desc_eq_filter_grid,cubeParent_id hPg] at hRatio
  rw [gridPoint_card (baseScale_pos B n) (gridPoint_subset hPg (Finset.filter_subset _ _)),
    gridPoint_card (baseScale_pos B n) hPg] at hFD
  change ((P.filter fun x=>x∈gridCell (baseScale B i) v).card:ℝ)≤C*(baseScale B i)^t*(P.card:ℝ) at hFD
  rw [hRatio] at hFD
  have hDen:0<(cubeParent B i P).card:=parentCard_pos P hP
  have hDenR:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast hDen
  have hP0:0<(P.card:ℝ):=by exact_mod_cast hP.card_pos
  rw [div_le_iff₀ hDenR] at hFD
  apply le_of_mul_le_mul_right _ hP0
  nlinarith
end
end R339.CSWZ

end

/-! ## R339.CSWZActualRegular -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

lemma descendants_eq_empty_of_notparent {d B i j:ℕ}(hij:i≤j)(P:Finset (Param d)){u:Param d}
    (hu:u∉cubeParent B i P):descendants B i j P u=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxP,hxu⟩:=Finset.mem_filter.mp hx
  apply hu
  have H:snap (baseScale B i) x∈cubeParent B i (cubeParent B j P):=Finset.mem_image_of_mem _ hxP
  rwa [cubeParent_nested hij,hxu] at H
lemma coarse_cell_fine_count {d B n i j:ℕ}(hij:i≤j)(hj:j≤n)
    {P:Finset (Param d)}(hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)(v:Lattice d):
    (((P.filter fun x=>snap (baseScale B i) x=gridCenter (baseScale B i) v).image (snap (baseScale B j))).card:ℝ)≤
      (cubeParent B j P).card/(cubeParent B i P).card:=by
  let u:=gridCenter (baseScale B i) v
  have hSub:(P.filter fun x=>snap (baseScale B i) x=u).image (snap (baseScale B j))⊆descendants B i j P u:=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hxP,hxu⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxP,by rw [snap_base_nested hij];exact hxu⟩
  have H:((descendants B i j P u).card:ℝ)≤(cubeParent B j P).card/(cubeParent B i P).card:=by
    by_cases hu:u∈cubeParent B i P
    · exact (descendant_ratio hPg hU hij hj hu).le
    · rw [descendants_eq_empty_of_notparent hij P hu,Finset.card_empty,Nat.cast_zero];positivity
  exact (show (((P.filter fun x=>snap (baseScale B i) x=u).image (snap (baseScale B j))).card:ℝ)≤_ by exact_mod_cast Finset.card_le_card hSub).trans H

lemma snap_coverCount {d:ℕ}{δ:ℝ}(hδ:0<δ)(P:Finset (Param d)):
    projectionCoverCount δ P=(P.image (snap δ)).card:=by
  unfold projectionCoverCount
  change (P.image (gridIndex δ)).card=(P.image (gridCenter δ∘gridIndex δ)).card
  rw [←Finset.image_image,Finset.card_image_of_injective _ (gridCenter_injective hδ)]
lemma snap_coverCount_nested {d i j:ℕ}(hij:i≤j)(P:Finset (Param d)):
    projectionCoverCount (dyScale i) P≤projectionCoverCount (dyScale j) P:=by
  rw [snap_coverCount (dyScale_pos i),snap_coverCount (dyScale_pos j)]
  have he:(P.image (snap (dyScale j))).image (snap (dyScale i))=P.image (snap (dyScale i)):=by rw [Finset.image_image];exact Finset.image_congr (fun x _=>snap_nested hij x)
  rw [←he]
  exact Finset.card_image_le

/-- Exact near-coarse-level cover bound for an actual cube-uniform
configuration. It yields literal local Katz–Tao regularity when the
coarse counts have the appropriate growth ratio. -/
theorem uniform_ball_cover_blocks {d B n i j:ℕ}(hij:i≤j)(hj:j≤n)
    {P:Finset (Param d)}(hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)(x:Param d):
    (projectionCoverCount (baseScale B j) (P.filter fun y=>y∈ball x (baseScale B i)):ℝ)≤
      (5:ℝ)^d*((cubeParent B j P).card/(cubeParent B i P).card):=by
  let r:=baseScale B i
  let δ:=baseScale B j
  let V:=gridNeighbors 2 (gridIndex r x)
  let Q:=P.filter fun y=>y∈ball x r
  have hSub:Q.image (snap δ)⊆ V.biUnion (fun v=>(P.filter fun z=>snap r z=gridCenter r v).image (snap δ)):=by
    intro y hy
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hzP,hzBall⟩:=Finset.mem_filter.mp hz
    have hN:gridIndex r z∈V:=gridNeighbors_mem (fun l=>by simpa using gridIndex_near (baseScale_pos B i) z x 1 (by simpa using hzBall.le) l)
    exact Finset.mem_biUnion.mpr ⟨_,hN,Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hzP,rfl⟩,rfl⟩⟩
  have hCard:(Q.image (snap δ)).card≤∑v∈V,((P.filter fun z=>snap r z=gridCenter r v).image (snap δ)).card:=(Finset.card_le_card hSub).trans Finset.card_biUnion_le
  rw [snap_coverCount (baseScale_pos B j)]
  change ((Q.image (snap δ)).card:ℝ)≤_
  calc
    _≤∑v∈V,(((P.filter fun z=>snap r z=gridCenter r v).image (snap δ)).card:ℝ):=by exact_mod_cast hCard
    _≤∑v∈V,((cubeParent B j P).card/(cubeParent B i P).card:ℝ):=Finset.sum_le_sum fun v _=>coarse_cell_fine_count hij hj hPg hU v
    _=(V.card:ℝ)*((cubeParent B j P).card/(cubeParent B i P).card:ℝ):=by simp [nsmul_eq_mul]
    _=_:=by
      have he:V.card=5^d:=gridNeighbors_card (by norm_num:0≤(2:ℤ)) (gridIndex r x)
      rw [he];push_cast;rfl

/-- The actual regularity bound when the coarse counts stay near the
critical growth profile. This is the near-linear branching receiver
in CSWZ II §3.4, still at block scales; interpolation follows by the
monotonicity of the ball and dyadic covers. -/
theorem uniform_nearlinear_block_regular {d B n:ℕ}{P:Finset (Param d)}
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    {t ξ:ℝ}(hξ:0≤ξ)
    (hNear:∀i≤n,(baseScale B n)^ξ*(baseScale B i)^(-t)≤(cubeParent B i P).card∧
      (cubeParent B i P).card≤(baseScale B n)^(-ξ)*(baseScale B i)^(-t)):
    ∀i j:ℕ,i≤j→j≤n→∀x:Param d,
      (projectionCoverCount (baseScale B j) (P.filter fun y=>y∈ball x (baseScale B i)):ℝ)≤
      (5:ℝ)^d*(baseScale B n)^(-2*ξ)*(baseScale B i/baseScale B j)^t:=by
  intro i j hij hj x
  let δ:=baseScale B n
  let r:=baseScale B i
  let s:=baseScale B j
  have hP:=cubeUniform_nonempty hU
  have hr:=baseScale_pos B i
  have hs:=baseScale_pos B j
  have hδ:=baseScale_pos B n
  have hCard:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=i)
  have hi:=hij.trans hj
  have hRat:(cubeParent B j P).card/(cubeParent B i P).card≤δ^(-2*ξ)*(r/s)^t:=by
    have hA:0<δ^ξ*r^(-t):=mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hr _)
    calc
      _≤(δ^(-ξ)*s^(-t))/(δ^ξ*r^(-t)):=div_le_div₀ (by positivity) (hNear j hj).2 hA (hNear i hi).1
      _=_:=by
        rw [Real.rpow_neg hδ.le,Real.rpow_neg hs.le,Real.rpow_neg hr.le,show -2*ξ=(-ξ)+(-ξ) by ring,
          Real.rpow_add hδ,Real.rpow_neg hδ.le,Real.div_rpow hr.le hs.le]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hδ ξ),ne_of_gt (Real.rpow_pos_of_pos hr t),ne_of_gt (Real.rpow_pos_of_pos hs t)]
        <;> ring
        change δ^ξ*(δ^ξ)⁻¹=1
        exact mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hδ ξ))
  refine (uniform_ball_cover_blocks hij hj hPg hU x).trans ?_
  exact (mul_le_mul_of_nonneg_left hRat (by positivity:(0:ℝ)≤5^d)).trans_eq (by ring)
end
end R339.CSWZ

end

/-! ## R339.CSWZRegularInterpolation -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

lemma coverCount_compare_scale {d:ℕ}{a b:ℝ}(ha:0<a)(hab:a≤b)(P:Finset (Param d)):
    projectionCoverCount b P≤projectionCoverCount a P*5^d:=by
  let A:=P.image (gridIndex a)
  let V:=A.image (fun u=>gridIndex b (gridCenter a u))
  have hb:=ha.trans_le hab
  have hSub:P.image (gridIndex b)⊆gridExpand 2 V:=by
    intro v hv
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hv
    let u:=gridIndex a x
    have hu:u∈A:=Finset.mem_image_of_mem _ hx
    have H:dist x (gridCenter a u)≤(1:ℕ)*b:=by simpa using (grid_dist_center ha ((gridCell_iff ha _ _).mpr rfl)).trans hab
    refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_image.mpr ⟨u,hu,rfl⟩,gridNeighbors_mem ?_⟩
    exact fun i=>by simpa using gridIndex_near hb _ _ 1 H i
  calc
    _≤(gridExpand 2 V).card:=Finset.card_le_card hSub
    _≤V.card*5^d:=(gridExpand_card (by norm_num:0≤(2:ℤ)) V).trans_eq (by rfl)
    _≤_:=Nat.mul_le_mul_right _ Finset.card_image_le
lemma unitCube_ball_mid {d:ℕ}:unitCube d⊆ball (fun _:Fin d=>1/2) 1:=by
  intro x hx
  apply (dist_pi_lt_iff (by norm_num:0<(1:ℝ))).mpr
  intro i
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [(hx i).1],by linarith [(hx i).2]⟩
lemma baseScale_monotone {B i j:ℕ}(h:i≤j):baseScale B j≤baseScale B i:=dyScale_le _ _ (Nat.mul_le_mul_left _ h)
lemma baseScale_strict {B i j:ℕ}(hB:0<B)(h:i<j):baseScale B j<baseScale B i:=by
  rw [baseScale_eq_pow,baseScale_eq_pow]
  exact (pow_right_strictAnti₀ (dyScale_pos B) (baseScale_lt_one hB)) h
lemma choose_coarse_block {B n:ℕ}(hB:0<B){R:ℝ}(hR:baseScale B n≤R)(hR1:R≤1):
    ∃i≤n,R≤baseScale B i∧baseScale B i≤(2:ℝ)^B*R:=by
  have hR0:0<R:=(baseScale_pos B n).trans_le hR
  by_cases h1:R=1
  · refine ⟨0,Nat.zero_le _,?_,?_⟩
    · simp [h1,baseScale,dyScale]
    · simp [h1,baseScale,dyScale,one_le_pow₀ (show 1≤(2:ℝ) by norm_num)]
  · obtain ⟨i,hlo,hhi⟩:=exists_power_bracket (dyScale_pos B) (baseScale_lt_one hB) hR0 (lt_of_le_of_ne hR1 h1)
    rw [←baseScale_eq_pow B (i+1)] at hlo
    rw [←baseScale_eq_pow B i] at hhi
    have hi:i≤n:=by
      by_contra! H
      exact not_le_of_gt (baseScale_strict hB H) (hR.trans hhi)
    refine ⟨i,hi,hhi,?_⟩
    rw [←baseScale_succ_mul B i]
    exact mul_le_mul_of_nonneg_left hlo.le (by positivity)
lemma choose_fine_block {B n:ℕ}(hB:0<B){r:ℝ}(hr:baseScale B n≤r)(hr1:r≤1):
    ∃j≤n,baseScale B j≤r∧r≤(2:ℝ)^B*baseScale B j:=by
  obtain ⟨i,hi,hri,hiR⟩:=choose_coarse_block hB hr hr1
  by_cases he:r=baseScale B i
  · refine ⟨i,hi,he.ge,?_⟩
    rw [he]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ (n:=B) (show 1≤(2:ℝ) by norm_num)) (baseScale_pos B i).le
  · have hlt:r<baseScale B i:=lt_of_le_of_ne hri he
    have hIn:i<n:=by
      apply lt_of_le_of_ne hi
      intro heq
      rw [heq] at hlt
      exact not_le_of_gt hlt hr
    refine ⟨i+1,by omega,?_,?_⟩
    · rw [←baseScale_succ_mul B i] at hiR
      exact le_of_mul_le_mul_left hiR (by positivity:(0:ℝ)<2^B)
    · rw [baseScale_succ_mul]
      exact hri

/-- Actual all-radii regularity for a cube-uniform near-linear
configuration, as required by the sticky Furstenberg hypothesis.
The grid comparison and scale interpolation costs are only explicit
dimensional/block constants. -/
theorem uniform_nearlinear_all_radii {d B n:ℕ}(hB:0<B){P:Finset (Param d)}
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)(hCube:∀p∈P,p∈unitCube d)
    {t ξ:ℝ}(ht:0≤t)(hξ:0≤ξ)
    (hNear:∀i≤n,(baseScale B n)^ξ*(baseScale B i)^(-t)≤(cubeParent B i P).card∧
      (cubeParent B i P).card≤(baseScale B n)^(-ξ)*(baseScale B i)^(-t)):
    ∀x:Param d,∀r R:ℝ,baseScale B n ≤ r → r ≤ R →
      (projectionCoverCount r (P.filter fun p=>p∈ball x R):ℝ)≤
        (5:ℝ)^(2*d)*((2:ℝ)^B)^(2*t)*(baseScale B n)^(-2*ξ)*(R/r)^t:=by
  intro x r R hr hR
  let δ:=baseScale B n
  let L:ℝ:=(2:ℝ)^B
  have hδ:=baseScale_pos B n
  have hr0:=hδ.trans_le hr
  have hR0:=hr0.trans_le hR
  have hL:0<L:=by positivity
  have hL1:1≤L:=one_le_pow₀ (by norm_num)
  let r':ℝ:=min r 1
  let R':ℝ:=min R 1
  have hδ1:δ≤1:=by unfold δ baseScale dyScale;exact pow_le_one₀ (by norm_num) (by norm_num)
  have hr':δ≤r':=le_min hr hδ1
  have hR':δ≤R':=le_min (hr.trans hR) hδ1
  obtain ⟨i,hi,hRi,hiR⟩:=choose_coarse_block hB hR' (min_le_right _ _)
  obtain ⟨j,hj,hjr,hrj⟩:=choose_fine_block hB hr' (min_le_right _ _)
  have hij:i≤j:=by
    by_contra! H
    have H1:=baseScale_strict hB H
    exact not_le_of_gt H1 (hjr.trans ((min_le_min_right 1 hR).trans hRi))
  let c:Param d:=if R≤1 then x else fun _=>1/2
  have hSub:P.filter (fun p=>p∈ball x R)⊆P.filter (fun p=>p∈ball c (baseScale B i)):=by
    intro y hy
    obtain ⟨hyP,hyB⟩:=Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨hyP,?_⟩
    by_cases h:R≤1
    · have hRi':R≤baseScale B i:=by simpa [R',min_eq_left h] using hRi
      simpa [c,h,mem_ball] using (show dist y x<R from hyB).trans_le hRi'
    · have hRi':1≤baseScale B i:=by simpa [R',min_eq_right (le_of_lt (lt_of_not_ge h))] using hRi
      have H:=unitCube_ball_mid (hCube y hyP)
      simpa [c,h,mem_ball] using (show dist y (fun _:Fin d=>1/2)<1 from H).trans_le hRi'
  have hRr:R'/r'≤R/r:=by
    by_cases h1:r≤1
    · rw [show r'=r by simp [r',min_eq_left h1]]
      exact div_le_div_of_nonneg_right (min_le_left _ _) hr0.le
    · have h2:1≤r:=le_of_lt (lt_of_not_ge h1)
      have h3:1≤R:=h2.trans hR
      simp only [r',R',min_eq_right h2,min_eq_right h3,div_one]
      exact (le_div_iff₀ hr0).mpr (by simpa using hR)
  have hRatio:baseScale B i/baseScale B j≤L^2*(R/r):=by
    have hjPos:=baseScale_pos B j
    have hr'0:=hδ.trans_le hr'
    have h1:baseScale B i/baseScale B j≤L*R'/baseScale B j:=div_le_div_of_nonneg_right hiR hjPos.le
    have h2:L*R'/baseScale B j≤L^2*(R'/r'):=by
      rw [show L^2*(R'/r')=(L^2*R')/r' by ring,div_le_div_iff₀ hjPos hr'0]
      have H: R'≥0:= (hδ.trans_le hR').le
      have H' :0≤L*R':=mul_nonneg hL.le H
      have hS:r'≤L*baseScale B j:=hrj
      nlinarith [mul_le_mul_of_nonneg_right hS H']
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hRr (sq_nonneg L)))
  have hFine:baseScale B j≤r:=hjr.trans (min_le_left _ _)
  have hProj:projectionCoverCount r (P.filter fun p=>p∈ball x R)≤
      projectionCoverCount (baseScale B j) (P.filter fun p=>p∈ball c (baseScale B i))*5^d:=by
    exact (coverCount_compare_scale (baseScale_pos B j) hFine _).trans
      (Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.image_subset_image hSub)))
  have H:=uniform_nearlinear_block_regular hPg hU hξ hNear i j hij hj c
  calc
    _≤(projectionCoverCount (baseScale B j) (P.filter fun p=>p∈ball c (baseScale B i)):ℝ)*(5:ℝ)^d:=by exact_mod_cast hProj
    _≤((5:ℝ)^d*δ^(-2*ξ)*(baseScale B i/baseScale B j)^t)*(5:ℝ)^d:=mul_le_mul_of_nonneg_right H (by positivity)
    _≤((5:ℝ)^d*δ^(-2*ξ)*(L^2*(R/r))^t)*(5:ℝ)^d:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (baseScale_pos B i).le (baseScale_pos B j).le) hRatio ht) (mul_nonneg (by positivity) (Real.rpow_nonneg hδ.le _))) (by positivity)
    _=_:=by
      rw [Real.mul_rpow (sq_nonneg L) (div_nonneg hR0.le hr0.le)]
      have he:(L^2)^t=L^(2*t):=by rw [←Real.rpow_natCast,←Real.rpow_mul hL.le];norm_num
      rw [he,show (5:ℝ)^(2*d)=(5:ℝ)^d*(5:ℝ)^d by rw [Nat.mul_comm 2 d,pow_mul];ring]
      dsimp [δ,L];ring
end
end R339.CSWZ

end

/-! ## R339.CSWZThinning -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

lemma cubeParent_half {d B n:ℕ}{P:Finset (Param d)}(hHalf:∀x∈P,∀i,0≤x i∧x i<1):
    ∀x∈cubeParent B n P,∀i,0≤x i∧x i<1:=by
  intro u hu i
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
  have hX:=hHalf x hx i
  let δ:=baseScale B n
  have hδ:=baseScale_pos B n
  have hZ:0≤gridIndex δ x i:=Int.le_floor.mpr (by simpa [Int.cast_zero] using div_nonneg hX.1 hδ.le)
  have hxC:x∈gridCell δ (gridIndex δ x):=(gridCell_iff hδ _ _).mpr rfl
  exact ⟨mul_nonneg (by exact_mod_cast hZ) hδ.le,((hxC i).1).trans_lt hX.2⟩
lemma cubeChildren_count_bound {d B n:ℕ}{P:Finset (Param d)}(hPg:GridPoints (baseScale B (n+1)) P)
    (hHalf:∀x∈P,∀i,0≤x i∧x i<1)(v:Param d)(hv:v∈cubeParent B n P):
    (cubeChildren B n P v).card≤(2^B)^d:=by
  let W:Finset (TreeWords (CubeAlphabet B d) (n+1)):=Finset.univ.filter fun w=>cubePoint (n+1) w∈P
  have hW:W.image (cubePoint (n+1))=P:=by
    ext x
    constructor
    · intro hx
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hw).2
    · intro hx
      obtain ⟨w,hw⟩:=cubePoint_surj (n+1) x (hPg x hx) (hHalf x hx)
      exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw ▸ hx⟩,hw⟩
  rw [←hW,cubeParent_image_eq] at hv
  obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hv
  rw [←hW,cubeChildren_image_eq,Finset.card_image_of_injective _ (cubePoint_inj _)]
  have H:=wordFiber_card_le W u
  simpa [CubeAlphabet,Fintype.card_fun] using H
lemma cubeParent_step_bound {d B n:ℕ}{P:Finset (Param d)}(hHalf:∀x∈P,∀i,0≤x i∧x i<1):
    (cubeParent B (n+1) P).card≤(2^B)^d*(cubeParent B n P).card:=by
  let Q:=cubeParent B (n+1) P
  have hQg:=cubeParent_grid B (n+1) P
  have hQH:=cubeParent_half (B:=B) (n:=n+1) hHalf
  change Q.card≤_
  rw [cubeChildren_card_sum B n Q]
  calc
    _≤∑v∈cubeParent B n Q,(2^B)^d:=Finset.sum_le_sum fun v hv=>cubeChildren_count_bound hQg hQH v hv
    _=_:=by rw [Finset.sum_const,Nat.nsmul_eq_mul,cubeParent_nested (Nat.le_succ n)];ring
lemma cubeParent_zero_card {d B:ℕ}{P:Finset (Param d)}(hP:P.Nonempty)(hHalf:∀x∈P,∀i,0≤x i∧x i<1):
    (cubeParent B 0 P).card=1:=by
  have H:∀x∈P,snap (baseScale B 0) x=0:=by
    intro x hx
    have hδ:baseScale B 0=1:=by simp [baseScale,dyScale]
    have he:gridIndex (baseScale B 0) x=0:=by
      funext i
      apply Int.floor_eq_iff.mpr
      simp only [hδ,Pi.zero_apply,Int.cast_zero,zero_add,div_one]
      exact hHalf x hx i
    rw [snap,he]
    funext i
    simp [gridCenter]
  have H':cubeParent B 0 P={0}:=by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
      exact Finset.mem_singleton.mpr (H y hy)
    · intro hx
      obtain ⟨y,hy⟩:=hP
      exact Finset.mem_image.mpr ⟨y,hy,(H y hy).trans (Finset.mem_singleton.mp hx).symm⟩
  rw [H']
  simp
lemma cubeParent_card_mono {d B i j:ℕ}(hij:i≤j)(P:Finset (Param d)):
    (cubeParent B i P).card≤(cubeParent B j P).card:=by
  rw [←cubeParent_nested hij]
  exact Finset.card_image_le

/-- Actual first block scale crossing a target count. The selected
set of fine-grid representatives can therefore have prescribed
cardinality up to a block constant, not an exponential loss. -/
lemma find_coarse_count {d B n:ℕ}{P:Finset (Param d)}(hP:P.Nonempty)(hPg:GridPoints (baseScale B n) P)
    (hHalf:∀x∈P,∀i,0≤x i∧x i<1){A:ℕ}(hA:0<A)(hAP:A≤P.card):
    ∃j≤n,A≤(cubeParent B j P).card∧(cubeParent B j P).card≤(2^B)^d*A:=by
  let hExists:∃j:ℕ,A≤(cubeParent B j P).card:=⟨n,by rwa [cubeParent_id hPg]⟩
  let j:=Nat.find hExists
  have hj:j≤n:=Nat.find_min' _ (by rwa [cubeParent_id hPg])
  have hjA:=Nat.find_spec hExists
  refine ⟨j,hj,hjA,?_⟩
  by_cases h0:j=0
  · rw [h0,cubeParent_zero_card hP hHalf]
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  · have hBefore:(cubeParent B (j-1) P).card<A:=lt_of_not_ge (Nat.find_min hExists (by omega:j-1<j))
    have H:=cubeParent_step_bound (B:=B) (n:=j-1) hHalf
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)] at H
    exact H.trans (Nat.mul_le_mul_left _ hBefore.le)

/-- Pick exactly one genuine original point in each occupied
coarse cube. The resulting subset has the precise occupancy count,
with all coarser/later counts unchanged or at most one respectively. -/
theorem one_per_coarse_cube {d B j:ℕ}(P:Finset (Param d)):
    ∃Q⊆P,Q.card=(cubeParent B j P).card∧cubeParent B j Q=cubeParent B j P∧
      Function.Injective (fun x:Q=>snap (baseScale B j) x.val):=by
  let U:=cubeParent B j P
  have hChoose:∀u:U,∃x∈P,snap (baseScale B j) x=u.val:=fun u=>Finset.mem_image.mp u.property
  choose f hfP hf using hChoose
  let Q:=Finset.univ.image f
  have hfInj:Function.Injective f:=fun u v h=>Subtype.ext (by rw [←hf u,←hf v,h])
  have hQcard:Q.card=U.card:=by unfold Q;rw [Finset.card_image_of_injective _ hfInj,Finset.card_univ,Fintype.card_coe]
  have hQSub:Q⊆P:=by intro x hx;obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hx;exact hfP u
  have hQimage:cubeParent B j Q=U:=by
    unfold cubeParent
    ext u
    constructor
    · intro hu
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
      exact Finset.mem_image_of_mem _ (hQSub hv)
    · intro hu
      exact Finset.mem_image.mpr ⟨f ⟨u,hu⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),hf _⟩
  have hInj:Function.Injective (fun x:Q=>snap (baseScale B j) x.val):=by
    intro x y h
    obtain ⟨u,hu,hxu⟩:=Finset.mem_image.mp x.property
    obtain ⟨v,hv,hyv⟩:=Finset.mem_image.mp y.property
    have he:u=v:=Subtype.ext (by dsimp at h;rw [←hxu,←hyv,hf,hf] at h;exact h)
    exact Subtype.ext (by rw [←hxu,←hyv,he])
  exact ⟨Q,hQSub,hQcard,hQimage,hInj⟩
end
end R339.CSWZ

end

/-! ## R339.CSWZKatzTaoThinning -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

def LiteralGridKatzTao {d:ℕ}(δ t C:ℝ)(J:ℕ)(P:Finset (Param d)):Prop:=
  ∀i≤J,∀v:Lattice d,(projectionCoverCount δ (P.filter fun x=>x∈gridCell (dyScale i) v):ℝ)≤C*(dyScale i/δ)^t

lemma thin_coarse_count_bound {d B n j i:ℕ}(hij:i≤j)(hj:j≤n)
    {P Q:Finset (Param d)}(hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)(hQP:Q⊆P)
    (hInj:Function.Injective (fun x:Q=>snap (baseScale B j) x.val))(u:Param d):
    ((Q.filter fun x=>snap (baseScale B i) x=u).card:ℝ)≤(cubeParent B j P).card/(cubeParent B i P).card:=by
  let V:=Q.filter fun x=>snap (baseScale B i) x=u
  have hf:Set.InjOn (snap (baseScale B j)) (V:Set (Param d)):=by
    intro x hx y hy h
    exact congrArg Subtype.val (hInj (a₁:=⟨x,(Finset.mem_filter.mp hx).1⟩) (a₂:=⟨y,(Finset.mem_filter.mp hy).1⟩) h)
  have hSub:V.image (snap (baseScale B j))⊆descendants B i j P u:=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hxQ,hxu⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hQP hxQ),by rw [snap_base_nested hij];exact hxu⟩
  have H:((descendants B i j P u).card:ℝ)≤(cubeParent B j P).card/(cubeParent B i P).card:=by
    by_cases hu:u∈cubeParent B i P
    · exact (descendant_ratio hPg hU hij hj hu).le
    · rw [descendants_eq_empty_of_notparent hij P hu,Finset.card_empty,Nat.cast_zero];positivity
  change (V.card:ℝ)≤_
  rw [←Finset.card_image_of_injOn hf]
  exact (show ((V.image (snap (baseScale B j))).card:ℝ)≤_ by exact_mod_cast Finset.card_le_card hSub).trans H
lemma thin_coarse_singleton {d B j i:ℕ}(hji:j ≤ i){Q:Finset (Param d)}
    (hInj:Function.Injective (fun x:Q=>snap (baseScale B j) x.val))(u:Param d):
    (Q.filter fun x=>snap (baseScale B i) x=u).card≤1:=by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxQ,hxu⟩:=Finset.mem_filter.mp hx
  obtain ⟨hyQ,hyu⟩:=Finset.mem_filter.mp hy
  have H:snap (baseScale B j) x=snap (baseScale B j) y:=by rw [←snap_base_nested hji x,←snap_base_nested hji y,hxu,hyu]
  exact congrArg Subtype.val (hInj (a₁:=⟨x,hxQ⟩) (a₂:=⟨y,hyQ⟩) H)

lemma thin_uniform_block_KT {d B n j:ℕ}{P Q:Finset (Param d)}(hj:j≤n)
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)(hQP:Q⊆P)
    (hQcard:Q.card=(cubeParent B j P).card)
    (hInj:Function.Injective (fun x:Q=>snap (baseScale B j) x.val))
    {t C A:ℝ}(ht:0≤t)(hC:1≤C)(hA:1≤A)
    (hF:LiteralGridFrostman (baseScale B n) t C (B*n) P)
    (hQupper:(Q.card:ℝ)≤A*(baseScale B n)^(-t)):
    ∀i≤n,∀u:Param d,((Q.filter fun x=>snap (baseScale B i) x=u).card:ℝ)≤C*A*(baseScale B i/baseScale B n)^t:=by
  intro i hi u
  let r:=baseScale B i
  let δ:=baseScale B n
  have hr:=baseScale_pos B i
  have hδ:=baseScale_pos B n
  have hP:=cubeUniform_nonempty hU
  have hDen:0<(cubeParent B i P).card:=parentCard_pos P hP
  have hDenR:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast hDen
  by_cases hij:i≤j
  · have H:=thin_coarse_count_bound hij hj hPg hU hQP hInj u
    rw [←hQcard] at H
    have hLow:=uniform_frostman_coarse_count hPg hU (by linarith) hF hi
    have hRat:(Q.card:ℝ)/(cubeParent B i P).card≤(Q.card:ℝ)*(C*r^t):=by
      apply (div_le_iff₀ hDenR).mpr
      nlinarith [mul_le_mul_of_nonneg_left hLow (Nat.cast_nonneg Q.card)]
    exact (H.trans hRat).trans (calc
      _≤(A*δ^(-t))*(C*r^t):=mul_le_mul_of_nonneg_right hQupper (mul_nonneg (by linarith) (Real.rpow_nonneg hr.le _))
      _=_:=by rw [Real.div_rpow hr.le hδ.le,Real.rpow_neg hδ.le,div_eq_mul_inv];ring)
  · have H:((Q.filter fun x=>snap r x=u).card:ℝ)≤1:=by exact_mod_cast thin_coarse_singleton (le_of_not_ge hij) hInj u
    have hRatio:1≤r/δ:=(le_div_iff₀ hδ).mpr (by simpa using baseScale_monotone hi)
    have hRpow:1≤(r/δ)^t:=Real.one_le_rpow hRatio ht
    exact H.trans (by nlinarith [mul_le_mul hC hA (by norm_num) (by linarith),mul_le_mul_of_nonneg_right (show 1≤C*A by nlinarith) (show 0≤(r/δ)^t by positivity)])

lemma floor_block_scale {B i:ℕ}(hB:0<B):dyScale i≤baseScale B (i/B)∧baseScale B (i/B)≤(2:ℝ)^B*dyScale i:=by
  have h1:B*(i/B) ≤ i := by simpa [Nat.mul_comm] using Nat.div_mul_le_self i B
  have h2:i≤B*(i/B+1):=by
    have H:=Nat.mod_add_div i B
    have Hmod:=Nat.mod_lt i hB
    rw [Nat.mul_add,Nat.mul_one]
    omega
  refine ⟨dyScale_le _ _ h1,?_⟩
  rw [←baseScale_succ_mul B (i/B)]
  exact mul_le_mul_of_nonneg_left (dyScale_le i (B*(i/B+1)) h2) (by positivity)
lemma block_KT_to_literal {d B n:ℕ}(hB:0<B){Q:Finset (Param d)}(hQg:GridPoints (baseScale B n) Q)
    {t C:ℝ}(ht:0≤t)(hC:0≤C)
    (hBlock:∀i≤n,∀u:Param d,((Q.filter fun x=>snap (baseScale B i) x=u).card:ℝ)≤C*(baseScale B i/baseScale B n)^t):
    LiteralGridKatzTao (baseScale B n) t (C*((2:ℝ)^B)^t) (B*n) Q:=by
  intro i hi u
  let j:=i/B
  have hj:j≤n:=Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using hi)
  let r:=dyScale i
  let δ:=baseScale B n
  let R:=baseScale B j
  have hRj:=floor_block_scale (i:=i) hB
  let v:=snap R (gridCenter r u)
  have hSub:Q.filter (fun x=>x∈gridCell r u)⊆Q.filter (fun x=>snap R x=v):=by
    intro x hx
    obtain ⟨hxQ,hxC⟩:=Finset.mem_filter.mp hx
    have hxEq:snap r x=gridCenter r u:=by unfold snap;rw [(gridCell_iff (dyScale_pos i) _ _).mp hxC]
    have hLe:B*j ≤ i := by dsimp [j];simpa [Nat.mul_comm] using Nat.div_mul_le_self i B
    have he:snap R (snap r x)=snap R x:=snap_nested hLe x
    exact Finset.mem_filter.mpr ⟨hxQ,by dsimp [v];rw [←hxEq,he]⟩
  rw [gridPoint_card (baseScale_pos B n) (gridPoint_subset hQg (Finset.filter_subset _ _))]
  calc
    _≤((Q.filter fun x=>snap R x=v).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    _≤C*(R/δ)^t:=hBlock j hj v
    _≤C*(((2:ℝ)^B*r)/δ)^t:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (baseScale_pos B j).le (baseScale_pos B n).le) (div_le_div_of_nonneg_right hRj.2 (baseScale_pos B n).le) ht) hC
    _=_:=by rw [mul_div_assoc,Real.mul_rpow (by positivity) (by exact div_nonneg (dyScale_pos i).le (baseScale_pos B n).le)];ring

/-- A genuine deterministic thinning of a cube-uniform Frostman set
at any target cardinality A0 up to δ^{-t}. The output retains at
least A0 actual fine grid points and satisfies the all-dyadic-scale
Katz–Tao count with only fixed block/ambient constant loss. -/
theorem uniform_frostman_to_KatzTao {d B n:ℕ}(hB:0<B){P:Finset (Param d)}
    (hP:P.Nonempty)(hPg:GridPoints (baseScale B n) P)(hHalf:∀x∈P,∀i,0≤x i∧x i<1)
    (hU:CubeUniform B n P){t C:ℝ}(ht:0≤t)(hC:1≤C)
    (hF:LiteralGridFrostman (baseScale B n) t C (B*n) P)
    {A0:ℕ}(hA:0<A0)(hAP:A0≤P.card)(hAr:(A0:ℝ)≤(baseScale B n)^(-t)):
    ∃Q⊆P,A0≤Q.card∧(Q.card:ℝ)≤((2:ℝ)^B)^d*(baseScale B n)^(-t)∧
      LiteralGridKatzTao (baseScale B n) t (C*((2:ℝ)^B)^d*((2:ℝ)^B)^t) (B*n) Q:=by
  obtain ⟨j,hj,hjA,hjUpper⟩:=find_coarse_count hP hPg hHalf hA hAP
  obtain ⟨Q,hQP,hQcard,hQparent,hInj⟩:=one_per_coarse_cube (B:=B) (j:=j) P
  have hUpper:(Q.card:ℝ)≤((2:ℝ)^B)^d*(baseScale B n)^(-t):=by
    rw [hQcard]
    exact (show ((cubeParent B j P).card:ℝ)≤((2:ℝ)^B)^d*(A0:ℝ) by exact_mod_cast hjUpper).trans (mul_le_mul_of_nonneg_left hAr (by positivity))
  have hA1:1≤((2:ℝ)^B)^d:=one_le_pow₀ (one_le_pow₀ (by norm_num))
  refine ⟨Q,hQP,by rwa [hQcard],hUpper,?_⟩
  have H:=thin_uniform_block_KT hj hPg hU hQP hQcard hInj ht hC hA1 hF hUpper
  exact block_KT_to_literal hB (gridPoint_subset hPg hQP) ht (by positivity) H
end
end R339.CSWZ

end

/-! ## R339.CSWZTranslateGrid -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

abbrev ShiftGrid (d J:ℕ):=Fin d→Fin (2^J)
def shiftPoint {d J:ℕ}(z:ShiftGrid d J):Param d:=gridCenter (dyScale J) (fun i=>(z i).val)
lemma shiftPoint_injective {d J:ℕ}:Function.Injective (shiftPoint (d:=d) (J:=J)):=by
  intro x y h
  have H:=gridCenter_injective (dyScale_pos J) h
  funext i
  apply Fin.ext
  exact_mod_cast congrFun H i
lemma shiftPoint_half {d J:ℕ}(z:ShiftGrid d J)(i:Fin d):0≤ shiftPoint z i∧shiftPoint z i<1:=by
  have h:(z i).val<2^J:=(z i).isLt
  have hR:((z i).val:ℝ)<(2:ℝ)^J:=by exact_mod_cast h
  change 0≤(z i).val*dyScale J∧(z i).val*dyScale J<1
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (dyScale_pos J).le,?_⟩
  have H:=mul_lt_mul_of_pos_right hR (dyScale_pos J)
  have he:(2:ℝ)^J*dyScale J=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  rwa [he] at H
lemma shiftGrid_card (d J:ℕ):Fintype.card (ShiftGrid d J)=(2^J)^d:=by simp [ShiftGrid,Fintype.card_fun]
lemma translatePoint_dist {d:ℕ}(p w y:Param d):dist w (y-p)=dist (p+w) y:=by
  rw [dist_eq_norm,dist_eq_norm,sub_sub_eq_add_sub,add_comm]
lemma translatePoint_dist_source {d:ℕ}(p w y:Param d):dist p (y-w)=dist (p+w) y:=by
  rw [dist_eq_norm,dist_eq_norm,sub_sub_eq_add_sub]

def occupancy {d J:ℕ}(P:Finset (Param d))(r:ℝ)(u:Lattice d)(z:ShiftGrid d J):ℕ:=
  (P.filter fun p=>p+shiftPoint z∈gridCell r u).card
lemma occupancy_KT_bound {d J i:ℕ}(hi:i≤J){P:Finset (Param d)}(hPg:GridPoints (dyScale J) P)
    {t C:ℝ}(hKT:LiteralGridKatzTao (dyScale J) t C J P)(z:ShiftGrid d J)(u:Lattice d):
    (occupancy P (dyScale i) u z:ℝ)≤(5:ℝ)^d*C*(dyScale i/dyScale J)^t:=by
  let r:=dyScale i
  let δ:=dyScale J
  let v:=gridIndex r (gridCenter r u-shiftPoint z)
  let V:=gridNeighbors 2 v
  have hr:=dyScale_pos i
  have hSub:P.filter (fun p=>p+shiftPoint z∈gridCell r u)⊆V.biUnion (fun q=>P.filter fun p=>p∈gridCell r q):=by
    intro p hp
    obtain ⟨hpP,hpC⟩:=Finset.mem_filter.mp hp
    have H:dist p (gridCenter r u-shiftPoint z)≤(1:ℕ)*r:=by
      rw [translatePoint_dist_source]
      simpa using grid_dist_center hr hpC
    have hN:gridIndex r p∈V:=gridNeighbors_mem (fun l=>by simpa using gridIndex_near hr _ _ 1 H l)
    exact Finset.mem_biUnion.mpr ⟨_,hN,Finset.mem_filter.mpr ⟨hpP,(gridCell_iff hr _ _).mpr rfl⟩⟩
  have hCard:(P.filter fun p=>p+shiftPoint z∈gridCell r u).card≤∑q∈V,(P.filter fun p=>p∈gridCell r q).card:=(Finset.card_le_card hSub).trans Finset.card_biUnion_le
  have hOne:∀q∈V,((P.filter fun p=>p∈gridCell r q).card:ℝ)≤C*(r/δ)^t:=by
    intro q hq
    have H:=hKT i hi q
    rwa [gridPoint_card (dyScale_pos J) (gridPoint_subset hPg (Finset.filter_subset _ _))] at H
  change _≤_
  calc
    _≤∑q∈V,((P.filter fun p=>p∈gridCell r q).card:ℝ):=by exact_mod_cast hCard
    _≤∑q∈V,C*(r/δ)^t:=Finset.sum_le_sum hOne
    _=(V.card:ℝ)*(C*(r/δ)^t):=by simp [nsmul_eq_mul]
    _=_:=by
      rw [show V.card=5^d from gridNeighbors_card (by norm_num:0≤(2:ℤ)) v]
      push_cast
      ring

lemma shift_count_bound {d J i:ℕ}(hi:i≤J)(p:Param d)(u:Lattice d):
    (Finset.univ.filter (fun z:ShiftGrid d J=>p+shiftPoint z∈gridCell (dyScale i) u)).card≤(5:ℕ)^d*(2^(J-i))^d:=by
  let r:=dyScale i
  let δ:=dyScale J
  let L:ℕ:=2^(J-i)
  let v:=gridIndex δ (gridCenter r u-p)
  let F:=Finset.univ.filter (fun z:ShiftGrid d J=>p+shiftPoint z∈gridCell r u)
  let g:=fun z:ShiftGrid d J=>gridIndex δ (shiftPoint z)
  have hδ:=dyScale_pos J
  have hg:Function.Injective g:=fun x y h=>by
    have H: (fun i:Fin d=>((x i).val:ℤ))=(fun i:Fin d=>((y i).val:ℤ)):=by
      unfold g shiftPoint at h
      change gridIndex (dyScale J) (gridCenter (dyScale J) (fun i=>((x i).val:ℤ)))=gridIndex (dyScale J) (gridCenter (dyScale J) (fun i=>((y i).val:ℤ))) at h
      rwa [R339.Frostman.gridIndex_center hδ,R339.Frostman.gridIndex_center hδ] at h
    funext i
    apply Fin.ext
    exact_mod_cast congrFun H i
  have hSub:F.image g⊆gridNeighbors ((L:ℤ)+1) v:=by
    intro w hw
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hw
    have hzC: p+shiftPoint z∈gridCell r u:=(Finset.mem_filter.mp hz).2
    have H:dist (shiftPoint z) (gridCenter r u-p)≤(L:ℝ)*δ:=by
      rw [translatePoint_dist,show (L:ℝ)*δ=r by dsimp [L,δ,r];push_cast;exact (dyScale_ratio hi).symm]
      exact grid_dist_center (dyScale_pos i) hzC
    exact gridNeighbors_mem (gridIndex_near hδ _ _ L H)
  change F.card≤_
  rw [←Finset.card_image_of_injective _ hg]
  refine (Finset.card_le_card hSub).trans ?_
  rw [gridNeighbors_card (by positivity) v]
  have hL:1≤L:=Nat.one_le_iff_ne_zero.mpr (by dsimp [L];positivity)
  have hCard: (2*((L:ℤ)+1)+1).toNat≤5*L:=by omega
  rw [←Nat.mul_pow]
  exact Nat.pow_le_pow_left hCard _

lemma occupancy_mean_bound {d J i:ℕ}(hi:i≤J)(P:Finset (Param d))(u:Lattice d):
    ∑z:ShiftGrid d J,(occupancy P (dyScale i) u z:ℝ)≤
      (Fintype.card (ShiftGrid d J):ℝ)*(5:ℝ)^d*(P.card:ℝ)*(dyScale i)^d:=by
  have H:∀z:ShiftGrid d J,(occupancy P (dyScale i) u z:ℝ)=∑p∈P,if p+shiftPoint z∈gridCell (dyScale i) u then 1 else 0:=by intro z;simp [occupancy,Finset.sum_boole]
  simp_rw [H]
  rw [Finset.sum_comm]
  have hCount:∀p∈P,(∑z:ShiftGrid d J,if p+shiftPoint z∈gridCell (dyScale i) u then (1:ℝ) else 0)≤(5:ℝ)^d*((2:ℝ)^(J-i))^d:=by
    intro p hp
    simpa [Finset.sum_boole] using (show ((Finset.univ.filter (fun z:ShiftGrid d J=>p+shiftPoint z∈gridCell (dyScale i) u)).card:ℝ)≤(5:ℝ)^d*((2:ℝ)^(J-i))^d by exact_mod_cast shift_count_bound hi p u)
  calc
    _≤∑p∈P,(5:ℝ)^d*((2:ℝ)^(J-i))^d:=Finset.sum_le_sum hCount
    _=(P.card:ℝ)*((5:ℝ)^d*((2:ℝ)^(J-i))^d):=by simp [nsmul_eq_mul]
    _=_:=by
      rw [shiftGrid_card];push_cast
      have he:(2:ℝ)^(J-i)=(2:ℝ)^J*dyScale i:=by
        have h: J=(J-i)+i:=by omega
        conv_rhs=>rw [h,pow_add,dyScale,inv_pow,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
      rw [he,mul_pow]
      ring

lemma translateUnion_occupancy_le {d J m:ℕ}(P:Finset (Param d))(r:ℝ)(u:Lattice d)(ω:Fin m→ShiftGrid d J):
    ((translateUnion P m shiftPoint ω).filter fun p=>p∈gridCell r u).card≤∑i:Fin m,occupancy P r u (ω i):=by
  let D:=Finset.univ.filter (fun v:TranslateRep P m=>translatePosition P m shiftPoint ω v∈gridCell r u)
  have he:(translateUnion P m shiftPoint ω).filter (fun p=>p∈gridCell r u)=D.image (translatePosition P m shiftPoint ω):=by
    unfold D translateUnion
    ext y
    simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨⟨v,rfl⟩,h⟩;exact ⟨v,h,rfl⟩
    · rintro ⟨v,h,rfl⟩;exact ⟨⟨v,rfl⟩,h⟩
  rw [he]
  apply Finset.card_image_le.trans
  rw [Finset.card_eq_sum_card_fiberwise (f:=fun v:TranslateRep P m=>v.1) (t:=Finset.univ) (fun _ _=>Finset.mem_univ _)]
  apply Finset.sum_le_sum
  intro i hi
  have hSub:(D.filter (fun v=>v.1=i)).image (fun v=>v.2.val) ⊆ P.filter (fun p=>p+shiftPoint (ω i)∈gridCell r u):=by
    intro p hp
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨hvD,hvi⟩:=Finset.mem_filter.mp hv
    have H:(v.2.val+shiftPoint (ω v.1))∈gridCell r u:=(Finset.mem_filter.mp hvD).2
    rw [hvi] at H
    exact Finset.mem_filter.mpr ⟨v.2.property,H⟩
  have hInj:Set.InjOn (fun v:TranslateRep P m=>v.2.val) ((D.filter fun v=>v.1=i):Set (TranslateRep P m)):=by
    intro x hx y hy hxy
    exact Prod.ext ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) (Subtype.ext hxy)
  rw [←Finset.card_image_of_injOn hInj]
  exact Finset.card_le_card hSub
end
end R339.CSWZ

end

/-! ## R339.CSWZTranslateSelect -/

@[expose] public section
namespace R339.CSWZ
open Set Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

lemma collision_bad_card {G J:Type*}[AddCommGroup G][DecidableEq G][Fintype J][DecidableEq J][Nonempty J]
    {P:Finset G}(hP:P.Nonempty){m:ℕ}(hm:0 < m)(f:J→G)(hf:Function.Injective f):
    ((Finset.univ.filter (fun ω:Fin m→J=>((m*P.card:ℕ):ℝ)/2≤(translateCollisions P m f ω:ℝ))).card:ℝ)≤
      (Fintype.card J:ℝ)^m*(2*((m*P.card:ℕ):ℝ)/(Fintype.card J:ℝ)):=by
  let U:=Finset.univ.filter (fun ω:Fin m→J=>((m*P.card:ℕ):ℝ)/2≤(translateCollisions P m f ω:ℝ))
  let V:ℝ:=(m*P.card:ℕ)
  let q:ℝ:=Fintype.card J
  have hV:0<V:=by dsimp [V];exact_mod_cast Nat.mul_pos hm hP.card_pos
  have hq:0<q:=by dsimp [q];exact_mod_cast (Fintype.card_pos (α:=J))
  have H:(U.card:ℝ)*(V/2)≤∑ω:Fin m→J,(translateCollisions P m f ω:ℝ):=by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    exact (Finset.sum_le_sum fun ω hω=>(Finset.mem_filter.mp hω).2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun _ _ _=>Nat.cast_nonneg _))
  have hTotal:(∑ω:Fin m→J,(translateCollisions P m f ω:ℝ))≤V^2*q^(m-1):=by
    dsimp [V,q]
    exact_mod_cast translate_total_collisions P m f hf
  have he:q^m*(2*V/q)*(V/2)=V^2*q^(m-1):=by
    conv_lhs=>rw [show m=m-1+1 by omega,pow_succ]
    field_simp [hq.ne'] <;> ring
  change (U.card:ℝ)≤q^m*(2*V/q)
  apply le_of_mul_le_mul_right _ (by positivity:0<V/2)
  exact (H.trans hTotal).trans_eq he.symm

/-- Simultaneous independent-shift selection with genuine collision
loss and a finite family of nonnegative bounded-sum tests. The total
failure probability is an exact elementary finite count bound. -/
theorem translate_select {G J I:Type*}[AddCommGroup G][DecidableEq G][Fintype J][DecidableEq J][Nonempty J][DecidableEq I]
    (P:Finset G)(hP:P.Nonempty)(m:ℕ)(hm:0 < m)(f:J→G)(hf:Function.Injective f)
    (T:Finset I)(X:I→J→ℝ)(L μ:I→ℝ)(H:ℝ)
    (hL:∀i∈T,0<L i)(hX:∀i∈T,∀j,0≤X i j∧X i j≤L i)
    (hμ:∀i∈T,∑j,X i j≤(Fintype.card J:ℝ)*μ i)
    (hMean:∀i∈T,(m:ℝ)*μ i/L i≤2)
    (hFail:2*((m*P.card:ℕ):ℝ)/(Fintype.card J:ℝ)+(T.card:ℝ)*Real.exp (2*(Real.exp 1-1)-H)<1):
    ∃ω:Fin m→J,((m*P.card:ℕ):ℝ)/2≤(translateUnion P m f ω).card∧∀i∈T,∑l,X i (ω l)<L i*H:=by
  let q:ℝ:=Fintype.card J
  let V:ℝ:=(m*P.card:ℕ)
  let C:=Finset.univ.filter (fun ω:Fin m→J=>V/2≤(translateCollisions P m f ω:ℝ))
  let E:=fun i:I=>Finset.univ.filter (fun ω:Fin m→J=>L i*H≤∑l,X i (ω l))
  let U:=C∪ T.biUnion E
  have hq:0<q:=by dsimp [q];exact_mod_cast (Fintype.card_pos (α:=J))
  have hE:∀i∈T,((E i).card:ℝ)≤q^m*Real.exp (2*(Real.exp 1-1)-H):=by
    intro i hi
    have hTail:=finite_chernoff_small_mean m (X i) (hL i hi) (hX i hi) (hμ i hi) (Y:=L i*H)
    have he:(Real.exp 1-1)*(m:ℝ)*μ i/L i-L i*H/L i≤2*(Real.exp 1-1)-H:=by
      have hA:0≤Real.exp 1-1:=sub_nonneg.mpr (Real.one_le_exp (by norm_num))
      have h1:=mul_le_mul_of_nonneg_left (hMean i hi) hA
      rw [show (Real.exp 1-1)*((m:ℝ)*μ i/L i)=(Real.exp 1-1)*(m:ℝ)*μ i/L i by ring] at h1
      rw [show L i*H/L i=H by field_simp [(hL i hi).ne']]
      linarith
    exact hTail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity))
  have hC: (C.card:ℝ)≤q^m*(2*V/q):=collision_bad_card hP hm f hf
  have hUnion:(U.card:ℝ)≤q^m*(2*V/q+(T.card:ℝ)*Real.exp (2*(Real.exp 1-1)-H)):=by
    calc
      _≤(C.card:ℝ)+∑i∈T,((E i).card:ℝ):=by exact_mod_cast (Finset.card_union_le C (T.biUnion E)).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
      _≤q^m*(2*V/q)+∑i∈T,q^m*Real.exp (2*(Real.exp 1-1)-H):=add_le_add hC (Finset.sum_le_sum hE)
      _=_:=by simp [nsmul_eq_mul];ring
  have hUcard:U.card<Fintype.card (Fin m→J):=by
    have h1:0<q^m:=pow_pos hq _
    change 2*V/q+(T.card:ℝ)*Real.exp (2*(Real.exp 1-1)-H)<1 at hFail
    have H':(U.card:ℝ)<q^m:=hUnion.trans_lt (by simpa only [mul_one] using mul_lt_mul_of_pos_left hFail h1)
    exact_mod_cast (show (U.card:ℝ)<(Fintype.card (Fin m→J):ℝ) by simpa [q,Fintype.card_fun,Fintype.card_fin] using H')
  have hNon:(Finset.univ\U).Nonempty:=Finset.card_pos.mp (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ];omega)
  obtain ⟨ω,hω⟩:=hNon
  have hωU:ω∉U:=(Finset.mem_sdiff.mp hω).2
  have hNotC:ω∉C:=fun hc=>hωU (Finset.mem_union_left _ hc)
  have hCol:(translateCollisions P m f ω:ℝ)<V/2:=lt_of_not_ge (fun h=>hNotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have hLower:V≤(translateUnion P m f ω).card+(translateCollisions P m f ω:ℝ):=by dsimp [V];exact_mod_cast translateUnion_card_lower P m f ω
  refine ⟨ω,by linarith,?_⟩
  intro i hi
  apply lt_of_not_ge
  intro h
  exact hωU (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩))
end
end R339.CSWZ

end

/-! ## R339.CSWZTranslateAsymptotic -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

lemma dyScale_neg_power_atTop {ε:ℝ}(hε:0<ε):Tendsto (fun J:ℕ=>(dyScale J)^(-ε)) atTop atTop:=by
  have hbase:1<(2:ℝ)^ε:=Real.one_lt_rpow (by norm_num) hε
  have he:(fun J:ℕ=>(dyScale J)^(-ε))=fun J:ℕ=>((2:ℝ)^ε)^J:=by
    funext J
    unfold dyScale
    rw [inv_pow,Real.rpow_neg (inv_nonneg.mpr (by positivity)),Real.inv_rpow (by positivity),inv_inv,←Real.rpow_natCast,←Real.rpow_mul (by norm_num:0≤(2:ℝ)),mul_comm,Real.rpow_mul (by norm_num:0≤(2:ℝ)),Real.rpow_natCast]
  rw [he]
  exact tendsto_pow_atTop_atTop_of_one_lt hbase
lemma dyScale_pos_power_zero {ε:ℝ}(hε:0<ε):Tendsto (fun J:ℕ=>(dyScale J)^ε) atTop (𝓝 0):=by
  simpa [baseScale] using baseScale_positive_power_tendsto (B:=1) (by norm_num) hε

lemma translate_failure_eventually (d:ℕ){t ε:ℝ}(he:0<ε)(hgap:0<(d:ℝ)-t-ε):
    ∀ᶠ J:ℕ in atTop,
      4*(dyScale J)^((d:ℝ)-t-ε)+(5:ℝ)^d*(dyScale J)^(-((d:ℝ)+1))*Real.exp (2*(Real.exp 1-1)-(dyScale J)^(-ε))<1:=by
  have h1:Tendsto (fun J:ℕ=>4*(dyScale J)^((d:ℝ)-t-ε)) atTop (𝓝 0):=by simpa using (dyScale_pos_power_zero hgap).const_mul 4
  have h2:= (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (((d:ℝ)+1)/ε) 1 (by norm_num)).comp (dyScale_neg_power_atTop he)
  have h2':Tendsto (fun J:ℕ=>(5:ℝ)^d*Real.exp (2*(Real.exp 1-1))*(((dyScale J)^(-ε))^(((d:ℝ)+1)/ε)*Real.exp (-(1:ℝ)*(dyScale J)^(-ε)))) atTop (𝓝 0):=by simpa [Function.comp_def] using h2.const_mul ((5:ℝ)^d*Real.exp (2*(Real.exp 1-1)))
  have hEq:(fun J:ℕ=>(5:ℝ)^d*(dyScale J)^(-((d:ℝ)+1))*Real.exp (2*(Real.exp 1-1)-(dyScale J)^(-ε)))=
      (fun J:ℕ=>(5:ℝ)^d*Real.exp (2*(Real.exp 1-1))*(((dyScale J)^(-ε))^(((d:ℝ)+1)/ε)*Real.exp (-(1:ℝ)*(dyScale J)^(-ε)))):=by
    funext J
    have H:(-ε)*(((d:ℝ)+1)/ε)=-((d:ℝ)+1):=by field_simp [he.ne'] <;> ring
    rw [←Real.rpow_mul (dyScale_pos J).le,H,Real.exp_sub,div_eq_mul_inv,←Real.exp_neg,neg_mul,one_mul]
    ring
  rw [←hEq] at h2'
  have H:=h1.add h2'
  rw [add_zero] at H
  exact H.eventually (gt_mem_nhds (by norm_num:0<(1:ℝ)))

lemma dyScale_inv_nat (J:ℕ):(dyScale J)⁻¹=(2:ℝ)^J:=by unfold dyScale;rw [inv_pow,inv_inv]
lemma dyScale_nat_rpow (J d:ℕ):((2:ℝ)^J)^d=(dyScale J)^(-(d:ℝ)):=by rw [Real.rpow_neg (dyScale_pos J).le,Real.rpow_natCast,←inv_pow,dyScale_inv_nat]
lemma translate_test_card_bound (d J:ℕ):
    ((Finset.univ.product (latticeBox d ((2:ℤ)*(2:ℤ)^J)):Finset (Fin (J+1)×Lattice d)).card:ℝ)≤
      (5:ℝ)^d*(dyScale J)^(-((d:ℝ)+1)):=by
  have hProd:((Finset.univ.product (latticeBox d ((2:ℤ)*(2:ℤ)^J)):Finset (Fin (J+1)×Lattice d)).card)=(Finset.univ:Finset (Fin (J+1))).card*(latticeBox d ((2:ℤ)*(2:ℤ)^J)).card:=Finset.card_product _ _
  rw [hProd,Finset.card_univ,Fintype.card_fin,latticeBox_card (by positivity)]
  have hJ:J+1≤(2:ℕ)^J:=Nat.succ_le_of_lt (Nat.lt_pow_self (by norm_num:1<2))
  have hQ:1≤(2:ℕ)^J:=Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hL:(2*((2:ℤ)*(2:ℤ)^J)+1).toNat≤5*(2:ℕ)^J:=by
    have he: (2*((2:ℤ)*(2:ℤ)^J)+1).toNat=4*(2:ℕ)^J+1:=by
      rw [show (2*((2:ℤ)*(2:ℤ)^J)+1)=((4*(2:ℕ)^J+1:ℕ):ℤ) by push_cast;ring]
      exact Int.toNat_natCast _
    rw [he]
    omega
  have H:(J+1)*((2*((2:ℤ)*(2:ℤ)^J)+1).toNat)^d≤(2^J)*((5*2^J)^d):=Nat.mul_le_mul hJ (Nat.pow_le_pow_left hL _)
  refine (show _≤((2:ℝ)^J)*((5*(2:ℝ)^J)^d) by exact_mod_cast H).trans_eq ?_
  rw [mul_pow,show -((d:ℝ)+1)=(-(d:ℝ))+(-1) by ring,Real.rpow_add (dyScale_pos J),←dyScale_nat_rpow J d,Real.rpow_neg_one,dyScale_inv_nat]
  ring
end
end R339.CSWZ

end

/-! ## R339.CSWZCentralTranslation -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000

def centralAt {d:ℕ}(L i:ℕ)(x:Param d):Prop:=
  ∀a:Fin d,(1:ℝ)/4≤Int.fract (x a/baseScale L i)∧Int.fract (x a/baseScale L i)<3/4

lemma quarter_move (x:ℝ):∃k:Fin 4,(1:ℝ)/4≤Int.fract (x+(k.val:ℝ)/4)∧Int.fract (x+(k.val:ℝ)/4)<3/4:=by
  let f:=Int.fract x
  have hf0:0≤f:=Int.fract_nonneg x
  have hf1:f<1:=Int.fract_lt_one x
  have he:∀t:ℝ,Int.fract (x+t)=Int.fract (f+t):=by
    intro t
    have H:f+(⌊x⌋:ℝ)=x:=Int.fract_add_floor x
    rw [←H,add_assoc,add_comm (⌊x⌋:ℝ),←add_assoc,Int.fract_add_intCast]
  by_cases h1:f<1/4
  · refine ⟨1,?_⟩
    norm_num only [Fin.val_one,Nat.cast_one]
    rw [he,Int.fract_eq_self.mpr (by constructor <;> linarith)]
    constructor <;> linarith
  · by_cases h2:f<3/4
    · refine ⟨0,?_⟩
      simp only [Fin.val_zero,Nat.cast_zero,zero_div,add_zero]
      exact ⟨le_of_not_gt h1,h2⟩
    · refine ⟨2,?_⟩
      change (1:ℝ)/4≤Int.fract (x+2/4)∧Int.fract (x+2/4)<3/4
      rw [he,show f+(2:ℝ)/4=(f-1/2)+1 by ring,Int.fract_add_one,
        Int.fract_eq_self.mpr (by constructor <;> linarith)]
      constructor <;> linarith

def quarterShift {d:ℕ}(L i:ℕ)(v:Fin d→Fin 4):Param d:=
  fun a=>(v a).val*baseScale L i/4

lemma quarterShift_range {d:ℕ}(L i:ℕ)(v:Fin d→Fin 4)(a:Fin d):
    0≤quarterShift L i v a∧quarterShift L i v a≤(3/4:ℝ)*baseScale L i:=by
  have hv:((v a).val:ℝ)≤3:=by exact_mod_cast (show (v a).val≤3 by omega)
  unfold quarterShift
  exact ⟨by have :=baseScale_pos L i;positivity,by nlinarith [mul_le_mul_of_nonneg_right hv (baseScale_pos L i).le]⟩

lemma quarterShift_central {d:ℕ}(L i:ℕ)(x:Param d):
    ∃v:Fin d→Fin 4,centralAt L i (x+quarterShift L i v):=by
  choose v hv using fun a:Fin d=>quarter_move (x a/baseScale L i)
  refine ⟨v,?_⟩
  intro a
  have h:baseScale L i≠0:=(baseScale_pos L i).ne'
  have he:(x+quarterShift L i v) a/baseScale L i=x a/baseScale L i+((v a).val:ℝ)/4:=by
    change (x a+((v a).val:ℝ)*baseScale L i/4)/baseScale L i=_
    field_simp [h] <;> (try ring) <;> (try simp)
  rw [he]
  exact hv a

lemma quarterShift_lattice {d L i j:ℕ}(hL:2≤L)(hij:i<j)(v:Fin d→Fin 4):
    ∃u:Lattice d,quarterShift L i v=gridCenter (baseScale L j) u:=by
  have Hdiff:2≤L*j-L*i:=by
    have H: L*(i+1)≤L*j:=Nat.mul_le_mul_left L (Nat.succ_le_of_lt hij)
    rw [Nat.mul_succ] at H
    omega
  let K:=2^(L*j-L*i-2)
  refine ⟨fun a=>(v a).val*K,?_⟩
  funext a
  have hRatio:=dyScale_ratio (show L*i≤L*j from Nat.mul_le_mul_left L hij.le)
  have hExp:L*j-L*i=(L*j-L*i-2)+2:=by omega
  have hPow:((2:ℝ)^(L*j-L*i))=4*(K:ℝ):=by
    unfold K
    push_cast
    conv_lhs=>rw [hExp,pow_add]
    ring
  unfold quarterShift gridCenter baseScale
  rw [hRatio,hPow]
  push_cast
  ring

lemma centralAt_shift_lattice {d L i:ℕ}(x t:Param d)
    (ht:∃u:Lattice d,t=gridCenter (baseScale L i) u)(h:centralAt L i x):
    centralAt L i (x+t):=by
  obtain ⟨u,rfl⟩:=ht
  intro a
  have he:(x+gridCenter (baseScale L i) u) a/baseScale L i=x a/baseScale L i+(u a:ℝ):=by
    change (x a+(u a:ℝ)*baseScale L i)/baseScale L i=_
    field_simp [(baseScale_pos L i).ne']
  rw [he,Int.fract_add_intCast]
  exact h a

lemma gridCenter_add {d:ℕ}(h:ℝ)(u v:Lattice d):
    gridCenter h u+gridCenter h v=gridCenter h (u+v):=by
  funext i
  unfold gridCenter
  simp only [Pi.add_apply,Int.cast_add]
  ring

/-- Centralize one scale by selecting from only 4^d quarter
translations, retaining at least that inverse fraction of
actual points. -/
theorem quarterShift_heavy {d:ℕ}(L i:ℕ)(P:Finset (Param d))(hP:P.Nonempty)(t:Param d):
    ∃v:Fin d→Fin 4,∃Q⊆P,Q.Nonempty∧P.card≤(4:ℕ)^d*Q.card∧
      ∀x∈Q,centralAt L i (x+t+quarterShift L i v):=by
  choose a ha using fun x:Param d=>quarterShift_central L i (x+t)
  let F:=fun v:Fin d→Fin 4=>P.filter fun x=>a x=v
  obtain ⟨v,hv,hMax⟩:=Finset.exists_max_image Finset.univ (fun v=>(F v).card) Finset.univ_nonempty
  have hC:P.card≤(4:ℕ)^d*(F v).card:=by
    rw [Finset.card_eq_sum_card_fiberwise (t:=Finset.univ) (fun x hx=>Finset.mem_univ (a x))]
    calc
      _≤∑u:Fin d→Fin 4,(F v).card:=Finset.sum_le_sum fun u hu=>hMax u hu
      _=_:=by simp [Fintype.card_fun]
  have hF:(F v).Nonempty:=by
    apply Finset.card_pos.mp
    by_contra! H
    rw [Nat.eq_zero_of_le_zero H,mul_zero] at hC
    exact (Nat.not_le_of_lt hP.card_pos) hC
  refine ⟨v,F v,Finset.filter_subset _ _,hF,hC,?_⟩
  intro x hx
  rw [←(Finset.mem_filter.mp hx).2]
  exact ha x

/-- Backwards centralization, preserving every previously
established finer native grid property by an exact lattice
translation. Translation stays at most one current cell width. -/
theorem centralize_fine_levels {d L n:ℕ}(hL:2≤L)(P:Finset (Param d))(hP:P.Nonempty):
    ∀m≤n,∃Q⊆P,∃t:Param d,Q.Nonempty∧P.card≤((4:ℕ)^d)^m*Q.card∧
      (∃u:Lattice d,t=gridCenter (baseScale L n) u)∧
      (∀a,0≤t a∧t a≤baseScale L (n-m))∧
      ∀x∈Q,∀i:ℕ, n-m ≤ i → i < n → centralAt L i (x+t):=by
  intro m hm
  induction m with
  |zero=>
    refine ⟨P,Finset.Subset.refl _,0,hP,by simp,⟨0,?_⟩,?_,?_⟩
    · funext i;simp [gridCenter]
    · intro a;exact ⟨le_rfl,(baseScale_pos L _).le⟩
    · intro x hx i hi hi';omega
  |succ m ih=>
    obtain ⟨U,hU,t,hUn,hLoss,ht,htB,hCent⟩:=ih (by omega:m≤n)
    let j:=n-(m+1)
    have hj:j<n:=by unfold j;omega
    have hj1:j+1=n-m:=by unfold j;omega
    obtain ⟨v,Q,hQ,hQn,hQLoss,hQCent⟩:=quarterShift_heavy L j U hUn t
    let t':=t+quarterShift L j v
    have hδ:=quarterShift_lattice hL hj v
    obtain ⟨u,hu⟩:=ht
    obtain ⟨w,hw⟩:=hδ
    have ht':∃w:Lattice d,t'=gridCenter (baseScale L n) w:=⟨u+w,by rw [show t'=t+quarterShift L j v from rfl,hu,hw,gridCenter_add]⟩
    have hRound:baseScale L (j+1)≤(1/4:ℝ)*baseScale L j:=by
      have he:baseScale L (j+1)=baseScale L j*dyScale L:=by unfold baseScale;rw [Nat.mul_succ,dyScale_mul]
      rw [he]
      have H:dyScale L≤(1/4:ℝ):=(dyScale_le 2 L hL).trans (by norm_num [dyScale])
      nlinarith [mul_le_mul_of_nonneg_left H (baseScale_pos L j).le]
    have ht'B:∀a,0≤t' a∧t' a≤baseScale L j:=by
      intro a
      have H:=htB a
      rw [←hj1] at H
      have hV:=quarterShift_range L j v a
      exact ⟨add_nonneg H.1 hV.1,by change t a+quarterShift L j v a≤_;linarith [H.2,hV.2,hRound]⟩
    refine ⟨Q,hQ.trans hU,t',hQn,?_,ht',ht'B,?_⟩
    · rw [pow_succ]
      exact hLoss.trans (by nlinarith [Nat.mul_le_mul_left (((4:ℕ)^d)^m) hQLoss])
    · intro x hx i hi hi'
      by_cases he:i=j
      · subst i
        simpa [t',add_assoc] using hQCent x hx
      · have hji : j < i := by omega
        have H:=centralAt_shift_lattice (x+t) (quarterShift L j v) (quarterShift_lattice hL hji v)
          (hCent x (hQ hx) i (by omega) (by assumption))
        simpa [t',add_assoc] using H

theorem centralize_unit_interior {d L n:ℕ}(hL:4≤L)(hn:0<n)
    (P:Finset (Param d))(hP:P.Nonempty)(hHalf:∀x∈P,∀a,(1:ℝ)/3≤x a∧x a≤2/3):
    ∃Q⊆P,∃t:Param d,Q.Nonempty∧P.card≤((4:ℕ)^d)^n*Q.card∧
      (∃u:Lattice d,t=gridCenter (baseScale L n) u)∧
      (∀x∈Q,∀a,0≤(x+t) a∧(x+t) a<1)∧
      ∀x∈Q,∀i<n,centralAt L i (x+t):=by
  obtain ⟨Q,hQ,t,hQn,hLoss,ht,htB,hCent⟩:=centralize_fine_levels (by omega:2≤L) P hP (n-1) (Nat.sub_le _ _)
  have hj:n-(n-1)=1:=by omega
  have hδ:baseScale L 1≤1/16:=by simpa [baseScale] using (dyScale_le 4 L hL).trans (by norm_num [dyScale] : dyScale 4≤1/16)
  have hT:∀x∈Q,∀a,1/4≤(x+t) a∧(x+t) a<3/4:=by
    intro x hx a
    have H:=hHalf x (hQ hx) a
    have H':=htB a
    rw [hj] at H'
    change 1/4≤x a+t a∧x a+t a<3/4
    constructor <;> linarith
  refine ⟨Q,hQ,t,hQn,hLoss.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (Nat.sub_le n 1))),ht,
    fun x hx a=>⟨by linarith [(hT x hx a).1],by linarith [(hT x hx a).2]⟩,?_⟩
  intro x hx i hi
  by_cases h0:i=0
  · subst i
    intro a
    have hS:baseScale L 0=1:=by simp [baseScale,dyScale]
    rw [hS,div_one,Int.fract_eq_self.mpr ⟨by linarith [(hT x hx a).1],by linarith [(hT x hx a).2]⟩]
    exact hT x hx a
  · exact hCent x hx i (by omega) hi

end
end R339.CSWZ

end

/-! ## R339.CSWZBSGUnitLocalization -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

lemma unit_grid_card {d j:ℕ}{A:Finset (Param d)}(hg:GridPoints (dyScale j) A)
    (hA:∀x∈A,∀i,0≤x i∧x i<1):
    (A.card:ℝ)≤dyScale j^(-(d:ℝ)):=by
  let S:Finset (TreeWords (CubeAlphabet j d) 1):=Finset.univ
  have H:A⊆S.image (cubePoint 1):=by
    intro x hx
    obtain ⟨w,hw⟩:=cubePoint_surj (B:=j) 1 x (by simpa [baseScale] using hg x hx) (hA x hx)
    exact Finset.mem_image.mpr ⟨w,Finset.mem_univ _,hw⟩
  have hC:A.card≤(2^j)^d:=by
    refine (Finset.card_le_card H).trans ?_
    rw [Finset.card_image_of_injective _ (cubePoint_inj _)]
    simp [S, TreeWords, CubeAlphabet,Fintype.card_fun]
  rw [←dyScale_nat_rpow]
  exact_mod_cast hC

lemma gridCenter_sub {d:ℕ}(h:ℝ)(u v:Lattice d):
    gridCenter h u-gridCenter h v=gridCenter h (u-v):=by
  funext i
  simp [gridCenter,sub_mul]

lemma gridCenter_neg {d:ℕ}(h:ℝ)(u:Lattice d):
    -gridCenter h u=gridCenter h (-u):=by
  funext i
  simp [gridCenter]

lemma grid_difference {d:ℕ}{δ:ℝ}{P Q:Finset (Param d)}(hP:GridPoints δ P)(hQ:GridPoints δ Q):
    GridPoints δ (P-Q):=by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_sub.mp hx
  obtain ⟨u,rfl⟩:=hP a ha
  obtain ⟨v,rfl⟩:=hQ b hb
  exact ⟨u-v,gridCenter_sub _ _ _⟩

lemma gridCenter_one_dyadic {d:ℕ}(j:ℕ)(u:Lattice d):
    gridCenter 1 u=gridCenter (dyScale j) (fun i=>u i*(2:ℤ)^j):=by
  funext i
  simp only [gridCenter,mul_one,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [mul_assoc,←dyScale_inv_nat,inv_mul_cancel₀ (dyScale_pos j).ne',mul_one]

lemma grid_translate {d:ℕ}{δ:ℝ}{P:Finset (Param d)}(hP:GridPoints δ P){t:Param d}
    (ht:∃v:Lattice d,t=gridCenter δ v):GridPoints δ (t+ᵥP):=by
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Finset.mem_vadd_finset.mp hx
  obtain ⟨v,rfl⟩:=ht
  obtain ⟨u,rfl⟩:=hP y hy
  exact ⟨v+u,gridCenter_add _ _ _⟩

lemma translated_sum_card {G:Type*}[AddCommGroup G][DecidableEq G](S T:Finset G)(a b:G):
    ((a+ᵥS)+(b+ᵥT)).card=(S+T).card:=by
  have h:(a+ᵥS)+(b+ᵥT)=(a+b)+ᵥ(S+T):=by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp hx
      obtain ⟨s,hs,rfl⟩:=Finset.mem_vadd_finset.mp hu
      obtain ⟨t,ht,rfl⟩:=Finset.mem_vadd_finset.mp hv
      exact Finset.mem_vadd_finset.mpr ⟨s+t,Finset.mem_add.mpr ⟨s,hs,t,ht,rfl⟩,by simp only [vadd_eq_add];abel⟩
    · intro hx
      obtain ⟨u,hu,rfl⟩:=Finset.mem_vadd_finset.mp hx
      obtain ⟨s,hs,t,ht,rfl⟩:=Finset.mem_add.mp hu
      exact Finset.mem_add.mpr ⟨a+ᵥs,Finset.mem_vadd_finset.mpr ⟨s,hs,rfl⟩,b+ᵥt,Finset.mem_vadd_finset.mpr ⟨t,ht,rfl⟩,by simp only [vadd_eq_add];abel⟩
  rw [h]
  simp

lemma translated_sum_card_left {G:Type*}[AddCommGroup G][DecidableEq G](S T:Finset G)(b:G):
    (S+(b+ᵥT)).card=(S+T).card:=by
  simpa using translated_sum_card S T 0 b

lemma translated_sum_card_mono {G:Type*}[AddCommGroup G][DecidableEq G]{S T U V:Finset G}
    {a b:G}(hS:S⊆a+ᵥU)(hT:T⊆b+ᵥV):(S+T).card≤(U+V).card:=by
  have H:S+T⊆(a+ᵥU)+(b+ᵥV):=add_subset_add hS hT
  exact (Finset.card_le_card H).trans_eq (translated_sum_card U V a b)

/-- A localized BSG set anchored at a genuine point of B is
itself on the same fine lattice. Its diameter is bounded
coordinatewise independently of the scale and translation. -/
theorem localized_H_grid_diameter {d:ℕ}{δ:ℝ}{A B H:Finset (Param d)}
    (hAg:GridPoints δ A)(hBg:GridPoints δ B)(hA:∀x∈A,∀i,0≤x i∧x i<1)
    (hBH:(B∩H).Nonempty)(hLoc:∃u:Param d,H⊆u+ᵥ((A-A)-(A-A))):
    GridPoints δ H∧∃z∈B∩H,∀x∈H,∀i,|x i-z i|≤4:=by
  obtain ⟨z,hz⟩:=hBH
  have hzB: z∈B:=(Finset.mem_inter.mp hz).1
  have hzH: z∈H:=(Finset.mem_inter.mp hz).2
  obtain ⟨u,hu⟩:=hLoc
  let D:=(A-A)-(A-A)
  have hDg:GridPoints δ D:=grid_difference (grid_difference hAg hAg) (grid_difference hAg hAg)
  have hDb:∀x∈D,∀i,|x i|≤2:=by
    intro x hx i
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_sub.mp hx
    obtain ⟨a1,ha1,a2,ha2,rfl⟩:=Finset.mem_sub.mp ha
    obtain ⟨b1,hb1,b2,hb2,rfl⟩:=Finset.mem_sub.mp hb
    change |a1 i-a2 i-(b1 i-b2 i)|≤2
    apply abs_le.mpr
    constructor <;> linarith [(hA a1 ha1 i).1,(hA a1 ha1 i).2,(hA a2 ha2 i).1,(hA a2 ha2 i).2,
      (hA b1 hb1 i).1,(hA b1 hb1 i).2,(hA b2 hb2 i).1,(hA b2 hb2 i).2]
  have hzD: z-u∈D:=by
    obtain ⟨w,hw,he⟩:=Finset.mem_vadd_finset.mp (hu hzH)
    have he':u+w=z:=he
    have H:z-u=w:=by rw [←he'];abel
    rwa [H]
  have hxD:∀x∈H,x-u∈D:=by
    intro x hx
    obtain ⟨w,hw,he⟩:=Finset.mem_vadd_finset.mp (hu hx)
    have he':u+w=x:=he
    have H:x-u=w:=by rw [←he'];abel
    rwa [H]
  have hzG:=hBg z hzB
  refine ⟨?_,z,hz,?_⟩
  · intro x hx
    obtain ⟨v,hv⟩:=hDg (x-u) (hxD x hx)
    obtain ⟨w,hw⟩:=hDg (z-u) hzD
    obtain ⟨a,ha⟩:=hzG
    refine ⟨a+(v-w),?_⟩
    rw [←gridCenter_add,←gridCenter_sub,←ha,←hv,←hw]
    abel
  · intro x hx i
    have H1:=hDb (x-u) (hxD x hx) i
    have H2:=hDb (z-u) hzD i
    change |x i-u i|≤2 at H1
    change |z i-u i|≤2 at H2
    rw [abs_le] at H1 H2 ⊢
    constructor <;> linarith

/-- Pigeonhole into unit cubes, with a witnessed dyadic
translation and only dimension-dependent cardinality loss. -/
theorem localized_H_unit {d j:ℕ}{H:Finset (Param d)}(hH:H.Nonempty)(hHg:GridPoints (dyScale j) H)
    (z:Param d)(hz:∀x∈H,∀i,|x i-z i|≤4):
    ∃Q⊆H,∃t:Param d,Q.Nonempty∧H.card≤(11:ℕ)^d*Q.card∧
      (∃v:Lattice d,t=gridCenter (dyScale j) v)∧
      GridPoints (dyScale j) (t+ᵥQ)∧(∀x∈t+ᵥQ,∀i,0≤x i∧x i<1):=by
  let k:=gridIndex 1 z
  let c:=fun x:Param d=>gridIndex 1 x-k
  have hc:∀x∈H,c x∈latticeBox d 5:=by
    intro x hx
    apply latticeBox_mem.mpr
    intro i
    have H':dist x z≤4:=(dist_pi_le_iff (by norm_num:0≤(4:ℝ))).mpr (fun a=>by rw [Real.dist_eq];exact hz x hx a)
    have hN:=gridIndex_near (show (0:ℝ)<1 by norm_num) x z 4 (by simpa using H') i
    change -5≤c x i∧c x i≤5
    exact abs_le.mp (by simpa [c,k] using hN)
  let U:=H.image c
  let P:=fun u:Lattice d=>H.filter fun x=>c x=u
  have hU:U.Nonempty:=hH.image _
  obtain ⟨u,hu,hMax⟩:=Finset.exists_max_image U (fun u=>(P u).card) hU
  have hUc:U.card≤11^d:=by
    have H':U⊆latticeBox d 5:=by intro x hx;obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx;exact hc y hy
    have H'':=(Finset.card_le_card H')
    rw [latticeBox_card (by norm_num:0≤(5:ℤ))] at H''
    exact H''
  have hQ:(P u).Nonempty:=by obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hu;exact ⟨x,Finset.mem_filter.mpr ⟨hx,he⟩⟩
  have hLoss:H.card≤11^d*(P u).card:=by
    calc
      _=∑v∈U,(P v).card:=Finset.card_eq_sum_card_fiberwise (t:=U) (fun x hx=>Finset.mem_image.mpr ⟨x,hx,rfl⟩)
      _≤∑v∈U,(P u).card:=Finset.sum_le_sum fun v hv=>hMax v hv
      _=U.card*(P u).card:=by simp
      _≤_:=Nat.mul_le_mul_right _ hUc
  let t:=-gridCenter 1 (u+k)
  have ht:∃v:Lattice d,t=gridCenter (dyScale j) v:=by
    unfold t
    rw [gridCenter_neg,gridCenter_one_dyadic j]
    exact ⟨_,rfl⟩
  refine ⟨P u,Finset.filter_subset _ _,t,hQ,hLoss,ht,grid_translate (gridPoint_subset hHg (Finset.filter_subset _ _)) ht,?_⟩
  intro x hx i
  obtain ⟨y,hy,rfl⟩:=Finset.mem_vadd_finset.mp hx
  have hY:= (Finset.mem_filter.mp hy).2
  have hIdx:gridIndex 1 y=u+k:=by
    change gridIndex 1 y-k=u at hY
    exact (sub_eq_iff_eq_add.mp hY)
  have hYcell: y∈gridCell 1 (u+k):=(gridCell_iff (by norm_num:0<(1:ℝ)) _ _).mpr hIdx
  have H:=hYcell i
  change ((u+k) i:ℝ)*1≤y i ∧y i<(((u+k) i:ℝ)+1)*1 at H
  change 0≤-(gridCenter 1 (u+k) i)+y i ∧-(gridCenter 1 (u+k) i)+y i<1
  unfold gridCenter
  constructor <;> linarith
end
end R339.CSWZ

end

/-! ## R339.CSWZLindebergTaylor -/

@[expose] public section
namespace R339.CSWZ
open Set Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma line_iterated_derivative (f:E→ℝ) (hf:ContDiff ℝ 3 f) (x y:E) (t:ℝ) {n:ℕ} (hn:n≤3):
    iteratedDeriv n (fun t:ℝ=>f (x+t•y)) t=
      iteratedFDeriv ℝ n f (x+t•y) (fun _=>y):=by
  let L:ℝ→L[ℝ]E:=(ContinuousLinearMap.id ℝ ℝ).smulRight y
  have hf':ContDiff ℝ 3 (fun z:E=>f (x+z)):=hf.comp (contDiff_const.add contDiff_id)
  have h:=L.iteratedFDeriv_comp_right hf' t (i:=n) (by exact_mod_cast hn)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ n ((fun z:E=>f (x+z)) ∘ L) t (fun _=>1)=_
  rw [h,ContinuousMultilinearMap.compContinuousLinearMap_apply,iteratedFDeriv_comp_add_left]
  simp [L]

lemma line_derivative_within (f:E→ℝ) (hf:ContDiff ℝ 3 f) (x y:E) (t:ℝ) {n:ℕ} (hn:n≤3)
    (ht:t∈Icc (0:ℝ) 1):
    iteratedDerivWithin n (fun t:ℝ=>f (x+t•y)) (Icc 0 1) t=
      iteratedFDeriv ℝ n f (x+t•y) (fun _=>y):=by
  let g:=fun t:ℝ=>f (x+t•y)
  have hg:ContDiff ℝ n g:=(hf.of_le (by exact_mod_cast hn)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  change iteratedDerivWithin n g _ t=_
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_Icc zero_lt_one) hg.contDiffAt ht,←iteratedDeriv_eq_iteratedFDeriv]
  exact line_iterated_derivative f hf x y t hn

/-- Multivariate, second-order Taylor expansion derived directly
from the real one-dimensional Taylor remainder on each line. -/
theorem lindeberg_taylor (f:E→ℝ) (hf:ContDiff ℝ 3 f) {M:ℝ}
    (hM:∀x,‖iteratedFDeriv ℝ 3 f x‖≤M) (x y:E):
    |f (x+y)-f x-(fderiv ℝ f x) y-
       (iteratedFDeriv ℝ 2 f x (fun _=>y))/2|≤M*‖y‖^3/2:=by
  let g:=fun t:ℝ=>f (x+t•y)
  have hg:ContDiff ℝ 3 g:=hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hC:∀t∈Icc (0:ℝ) 1,‖iteratedDerivWithin 3 g (Icc 0 1) t‖≤M*‖y‖^3:=by
    intro t ht
    rw [line_derivative_within f hf x y t (by norm_num) ht]
    calc
      _≤‖iteratedFDeriv ℝ 3 f (x+t•y)‖*∏_i:Fin 3,‖y‖:=(iteratedFDeriv ℝ 3 f (x+t•y)).le_opNorm _
      _≤_:=by simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin];exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  have H:=taylor_mean_remainder_bound (f:=g) (n:=2) (a:=0) (b:=1) (x:=1)
    hg.contDiffOn (by simp) hC
  rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval] at H
  rw [line_derivative_within f hf x y 0 (by norm_num) (by simp),line_derivative_within f hf x y 0 (by norm_num) (by simp)] at H
  norm_num [g,Real.norm_eq_abs,Nat.factorial,iteratedFDeriv_one_apply,smul_eq_mul] at H
  simp only [Nat.zero_add,Nat.reduceAdd,iteratedFDeriv_one_apply] at H
  convert H using 1
  congr 1
  ring

end
end R339.CSWZ

end

/-! ## R339.CSWZLindebergStep -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

def sameMoments₂ (μ ν:Measure E):Prop:=
  (∀L:E→L[ℝ]ℝ,(∫y,L y ∂μ)=∫y,L y ∂ν) ∧
  (∀Q:ContinuousMultilinearMap ℝ (fun _:Fin 2=>E) ℝ,
    (∫y,Q (fun _=>y) ∂μ)=∫y,Q (fun _=>y) ∂ν)

lemma moment_lower_integrable (μ:Measure E) [IsFiniteMeasure μ]
    (hμ:Integrable (fun y:E=>‖y‖^3) μ) (n:ℕ) (hn:n≤3):
    Integrable (fun y:E=>‖y‖^n) μ:=by
  refine ((integrable_const 1).add hμ).mono' (by fun_prop) ?_
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  change ‖y‖^n≤1+‖y‖^3
  by_cases h:‖y‖≤1
  · linarith [pow_le_one₀ (norm_nonneg y) h (n:=n),show 0≤‖y‖^3 by positivity]
  · linarith [pow_le_pow_right₀ (le_of_not_ge h) hn]

lemma moment_linear_integrable (μ:Measure E) [IsFiniteMeasure μ]
    (hμ:Integrable (fun y:E=>‖y‖^3) μ) (L:E→L[ℝ]ℝ):
    Integrable (fun y=>L y) μ:=by
  have hI:=moment_lower_integrable μ hμ 1 (by omega)
  refine (hI.const_mul ‖L‖).mono' (by fun_prop) ?_
  filter_upwards with y
  simpa using L.le_opNorm y

lemma moment_quadratic_integrable (μ:Measure E) [IsFiniteMeasure μ]
    (hμ:Integrable (fun y:E=>‖y‖^3) μ) (Q:ContinuousMultilinearMap ℝ (fun _:Fin 2=>E) ℝ):
    Integrable (fun y=>Q (fun _=>y)) μ:=by
  have hI:=moment_lower_integrable μ hμ 2 (by omega)
  refine (hI.const_mul ‖Q‖).mono' ?_ ?_
  · exact (Q.cont.comp (continuous_pi fun _=>continuous_id)).aestronglyMeasurable
  · filter_upwards with y
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using Q.le_opNorm (fun _=>y)

/-- Exact Lindeberg replacement of one genuine probability law by
another with matching first and second moments. All lower moment
integrability follows from the actual finite third moment. -/
theorem lindeberg_step (μ ν:Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ:Integrable (fun y:E=>‖y‖^3) μ) (hν:Integrable (fun y:E=>‖y‖^3) ν)
    (hMom:sameMoments₂ μ ν) (f:E→ℝ) (hf:ContDiff ℝ 3 f) {M B:ℝ}
    (hM:∀x,‖iteratedFDeriv ℝ 3 f x‖≤M) (hB:∀x,|f x|≤B) (x:E):
    |(∫y,f (x+y) ∂μ)-∫y,f (x+y) ∂ν|≤M/2*((∫y,‖y‖^3 ∂μ)+∫y,‖y‖^3 ∂ν):=by
  have M0:0≤M:=(norm_nonneg _).trans (hM 0)
  let Q:=iteratedFDeriv ℝ 2 f x
  let L:=fderiv ℝ f x
  let R:=fun y:E=>f (x+y)-f x-L y-Q (fun _=>y)/2
  have hR:∀y,|R y|≤M/2*‖y‖^3:=by
    intro y
    have H:=lindeberg_taylor f hf hM x y
    change |R y|≤_
    unfold R L Q
    convert H using 1 <;> ring
  have hF:∀(ρ:Measure E),[IsFiniteMeasure ρ]→Integrable (fun y=>f (x+y)) ρ:=by
    intro ρ _
    refine (integrable_const B).mono' ((hf.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable) ?_
    filter_upwards with y using hB (x+y)
  have hI:∀(ρ:Measure E),[IsProbabilityMeasure ρ]→Integrable (fun y:E=>‖y‖^3) ρ→
      Integrable R ρ ∧
      (∫y,R y ∂ρ)=(∫y,f (x+y) ∂ρ)-f x-(∫y,L y ∂ρ)-(∫y,Q (fun _=>y) ∂ρ)/2:=by
    intro ρ _ hρ
    have h1:=hF ρ
    have h2:=moment_linear_integrable ρ hρ L
    have h3:=moment_quadratic_integrable ρ hρ Q
    have h3':Integrable (fun y=>Q (fun _=>y)/2) ρ:=h3.div_const _
    refine ⟨(((h1.sub (integrable_const _)).sub h2).sub h3'),?_⟩
    have he1:(∫y,f (x+y)-f x ∂ρ)=(∫y,f (x+y) ∂ρ)-∫_:E,f x ∂ρ:=
      integral_sub h1 (integrable_const (f x))
    have he2:(∫y,f (x+y)-f x-L y ∂ρ)=(∫y,f (x+y)-f x ∂ρ)-∫y,L y ∂ρ:=
      integral_sub (h1.sub (integrable_const (f x))) h2
    have he3:(∫y,R y ∂ρ)=(∫y,f (x+y)-f x-L y ∂ρ)-(∫y,Q (fun _=>y)/2 ∂ρ):=
      integral_sub ((h1.sub (integrable_const (f x))).sub h2) h3'
    rw [he3,he2,he1,integral_const,integral_div]
    simp
  have hIμ:=hI μ hμ
  have hIν:=hI ν hν
  have hErr:∀(ρ:Measure E),[IsProbabilityMeasure ρ]→Integrable (fun y:E=>‖y‖^3) ρ→
      |∫y,R y ∂ρ|≤M/2*(∫y,‖y‖^3 ∂ρ):=by
    intro ρ _ hρ
    calc
      _≤∫y,|R y| ∂ρ:=abs_integral_le_integral_abs
      _≤∫y,M/2*‖y‖^3 ∂ρ:=integral_mono (hI ρ hρ).1.abs (hρ.const_mul _) hR
      _=_:=integral_const_mul ..
  have he:(∫y,f (x+y) ∂μ)-(∫y,f (x+y) ∂ν)=(∫y,R y ∂μ)-(∫y,R y ∂ν):=by
    rw [hIμ.2,hIν.2,hMom.1 L,hMom.2 Q]
    ring
  rw [he]
  calc
    _≤|∫y,R y ∂μ|+|∫y,R y ∂ν|:=abs_sub _ _
    _≤M/2*(∫y,‖y‖^3 ∂μ)+M/2*(∫y,‖y‖^3 ∂ν):=add_le_add (hErr μ hμ) (hErr ν hν)
    _=_:=by ring

end
end R339.CSWZ

end

/-! ## R339.CSWZLindebergSum -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

def sumLaw : List (Measure E)→Measure E
  | [] => Measure.dirac 0
  | μ :: L => μ∗sumLaw L

lemma sumLaw_probability (L:List (Measure E)) (hL:∀μ∈L,IsProbabilityMeasure μ):
    IsProbabilityMeasure (sumLaw L):=by
  induction L with
  |nil=>simp only [sumLaw];infer_instance
  |cons μ L ih=>
    haveI:=hL μ (List.mem_cons_self ..)
    haveI:=ih (fun ρ hρ=>hL ρ (List.mem_cons_of_mem μ hρ))
    simp only [sumLaw]
    infer_instance

lemma integrate_bounded_conv (μ ν:Measure E)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (f:E→ℝ) (hf:Continuous f) {B:ℝ} (hB:∀x,|f x|≤B) (x:E):
    (∫y,f (x+y) ∂(μ∗ν))=∫u,∫v,f (x+u+v) ∂ν ∂μ:=by
  unfold Measure.conv
  rw [integral_map (f:=fun y:E=>f (x+y)) (by fun_prop) ((hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable)]
  have hi:Integrable (fun p:E×E=>f (x+(p.1+p.2))) (μ.prod ν):=by
    refine (integrable_const B).mono' ((hf.comp (continuous_const.add (continuous_fst.add continuous_snd))).aestronglyMeasurable) ?_
    filter_upwards with p using hB (x+(p.1+p.2))
  rw [integral_prod _ hi]
  simp only [add_assoc]

lemma compare_integrated_expectations (ρ μ ν:Measure E) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (f:E→ℝ) (hf:Continuous f) {B C:ℝ} (hB:∀x,|f x|≤B)
    (hC:∀x,|(∫y,f (x+y) ∂μ)-∫y,f (x+y) ∂ν|≤C) (x:E):
    |(∫y,f (x+y) ∂(ρ∗μ))-∫y,f (x+y) ∂(ρ∗ν)|≤C:=by
  rw [integrate_bounded_conv ρ μ f hf hB,integrate_bounded_conv ρ ν f hf hB]
  have hF:∀(σ:Measure E),[IsProbabilityMeasure σ]→
      Integrable (fun u=>∫v,f (x+u+v) ∂σ) ρ:=by
    intro σ _
    have hI:Integrable (fun p:E×E=>f (x+p.1+p.2)) (ρ.prod σ):=by
      refine (integrable_const B).mono' ((hf.comp ((continuous_const.add continuous_fst).add continuous_snd)).aestronglyMeasurable) ?_
      filter_upwards with p using hB (x+p.1+p.2)
    exact hI.integral_prod_left
  have hDiff:Integrable (fun u=>(∫v,f (x+u+v) ∂μ)-∫v,f (x+u+v) ∂ν) ρ:=(hF μ).sub (hF ν)
  rw [←integral_sub (hF μ) (hF ν)]
  calc
    _≤∫u,|(∫v,f (x+u+v) ∂μ)-∫v,f (x+u+v) ∂ν| ∂ρ:=abs_integral_le_integral_abs
    _≤∫_:E,C ∂ρ:=integral_mono hDiff.abs (integrable_const _) (fun u=>hC (x+u))
    _=_:=by simp

/-- Lindeberg telescoping for the actual laws of arbitrary finite
independent sums. The list records the genuine probability laws
before and after each replacement, never abstract errors. -/
theorem lindeberg_independent_sums (L:List (Measure E×Measure E))
    (hProb:∀p∈L,IsProbabilityMeasure p.1∧IsProbabilityMeasure p.2)
    (hMom:∀p∈L,sameMoments₂ p.1 p.2)
    (h3:∀p∈L,Integrable (fun y:E=>‖y‖^3) p.1∧Integrable (fun y:E=>‖y‖^3) p.2)
    (f:E→ℝ) (hf:ContDiff ℝ 3 f) {M B:ℝ}
    (hM:∀x,‖iteratedFDeriv ℝ 3 f x‖≤M) (hB:∀x,|f x|≤B):
    ∀x:E,|(∫y,f (x+y) ∂sumLaw (L.map Prod.fst))-∫y,f (x+y) ∂sumLaw (L.map Prod.snd)|≤
      (L.map fun p=>M/2*((∫y,‖y‖^3 ∂p.1)+∫y,‖y‖^3 ∂p.2)).sum:=by
  induction L with
  |nil=>intro x;simp
  |cons p L ih=>
    have hp:=hProb p (by simp)
    haveI:=hp.1
    haveI:=hp.2
    let μ:=sumLaw (L.map Prod.fst)
    let ν:=sumLaw (L.map Prod.snd)
    haveI: IsProbabilityMeasure μ:=sumLaw_probability _ (by intro m hm;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hm;exact (hProb z (by simp [hz])).1)
    haveI: IsProbabilityMeasure ν:=sumLaw_probability _ (by intro m hm;obtain ⟨z,hz,rfl⟩:=List.mem_map.mp hm;exact (hProb z (by simp [hz])).2)
    have hStep:=lindeberg_step p.1 p.2 (h3 p (by simp)).1 (h3 p (by simp)).2 (hMom p (by simp)) f hf hM hB
    have hTail:=ih (fun q hq=>hProb q (by simp [hq])) (fun q hq=>hMom q (by simp [hq])) (fun q hq=>h3 q (by simp [hq]))
    intro x
    simp only [List.map_cons,List.sum_cons,sumLaw]
    change |(∫y,f (x+y) ∂(p.1∗μ))-∫y,f (x+y) ∂(p.2∗ν)|≤_
    have hE1:=compare_integrated_expectations μ p.1 p.2 f hf.continuous hB hStep x
    rw [Measure.conv_comm μ p.1,Measure.conv_comm μ p.2] at hE1
    have hE2:=compare_integrated_expectations p.2 μ ν f hf.continuous hB hTail x
    calc
      _≤|(∫y,f (x+y) ∂(p.1∗μ))-∫y,f (x+y) ∂(p.2∗μ)|+|(∫y,f (x+y) ∂(p.2∗μ))-∫y,f (x+y) ∂(p.2∗ν)|:=by
        rw [show (∫y,f (x+y) ∂(p.1∗μ))-(∫y,f (x+y) ∂(p.2∗ν))=
          ((∫y,f (x+y) ∂(p.1∗μ))-(∫y,f (x+y) ∂(p.2∗μ)))+
          ((∫y,f (x+y) ∂(p.2∗μ))-(∫y,f (x+y) ∂(p.2∗ν))) by ring]
        exact abs_add_le _ _
      _≤_:=add_le_add hE1 hE2

end
end R339.CSWZ

end

/-! ## R339.CSWZFiniteCovariance -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000

def finiteMean {I E:Type*}[AddCommGroup E][Module ℝ E](S:Finset I)(w:I→ℝ)(X:I→E):E:=
  ∑x∈S,w x • X x
def finiteVar {I:Type*}(S:Finset I)(w:I→ℝ)(X:I→ℝ):ℝ:=
  ∑x∈S,w x*(X x-finiteMean S w X)^2

lemma weighted_center_zero {I:Type*}(S:Finset I)(w X:I→ℝ)(hProb:∑x∈S,w x=1):
    ∑x∈S,w x*(X x-finiteMean S w X)=0:=by
  simp_rw [mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
  unfold finiteMean
  rw [hProb,one_mul]
  simp [smul_eq_mul]

lemma independent_sum_mean {I J:Type*}(S:Finset I)(T:Finset J)(w:I→ℝ)(v:J→ℝ)(X:I→ℝ)(Y:J→ℝ)
    (hS:∑x∈S,w x=1)(hT:∑y∈T,v y=1):
    finiteMean (S×ˢT) (fun p=>w p.1*v p.2) (fun p=>X p.1+Y p.2)=finiteMean S w X+finiteMean T v Y:=by
  unfold finiteMean
  simp only [smul_eq_mul,Finset.sum_product]
  have he:∀x:I,∀y:J,w x*v y*(X x+Y y)=w x*X x*v y+w x*(v y*Y y):=by intros;ring
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  rw [hS,hT]
  simp

/-- Actual independent finite-product variance addition; no
independence premise is asserted without product weights. -/
theorem independent_sum_variance {I J:Type*}(S:Finset I)(T:Finset J)(w:I→ℝ)(v:J→ℝ)(X:I→ℝ)(Y:J→ℝ)
    (hS:∑x∈S,w x=1)(hT:∑y∈T,v y=1):
    finiteVar (S×ˢT) (fun p=>w p.1*v p.2) (fun p=>X p.1+Y p.2)=finiteVar S w X+finiteVar T v Y:=by
  unfold finiteVar
  rw [independent_sum_mean S T w v X Y hS hT,Finset.sum_product]
  have he:∀x:I,∀y:J,w x*v y*(X x+Y y-(finiteMean S w X+finiteMean T v Y))^2=
      (w x*(X x-finiteMean S w X)^2)*v y+w x*(v y*(Y y-finiteMean T v Y)^2)+
      2*(w x*(X x-finiteMean S w X))*(v y*(Y y-finiteMean T v Y)):=by intros;ring
  simp_rw [he,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul]
  rw [hS,hT,weighted_center_zero T v Y hT]
  ring

def finiteCovMatrix {I:Type*}{d:ℕ}(S:Finset I)(w:I→ℝ)(X:I→EuclideanSpace ℝ (Fin d)):Matrix (Fin d) (Fin d) ℝ:=
  fun i j=>∑x∈S,w x*(X x-finiteMean S w X) i*(X x-finiteMean S w X) j
lemma finiteCovMatrix_symm {I:Type*}{d:ℕ}(S:Finset I)(w:I→ℝ)(X:I→EuclideanSpace ℝ (Fin d)):
    (finiteCovMatrix S w X).transpose=finiteCovMatrix S w X:=by
  ext i j
  unfold finiteCovMatrix
  simp only [Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun x _=>by ring

lemma finiteCovMatrix_quadratic {I:Type*}{d:ℕ}(S:Finset I)(w:I→ℝ)(X:I→EuclideanSpace ℝ (Fin d))(v:Fin d→ℝ):
    dotProduct v ((finiteCovMatrix S w X).mulVec v)=
      ∑x∈S,w x*(∑i:Fin d,v i*(X x-finiteMean S w X) i)^2:=by
  unfold finiteCovMatrix Matrix.mulVec dotProduct
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s:=Finset.univ) (t:=S)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [pow_two]
  simp_rw [Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

lemma finiteCovMatrix_quadratic_nonnegative {I:Type*}{d:ℕ}(S:Finset I)(w:I→ℝ)(hw:∀x∈S,0≤w x)(X:I→EuclideanSpace ℝ (Fin d))(v:Fin d→ℝ):
    0≤dotProduct v ((finiteCovMatrix S w X).mulVec v):=by
  rw [finiteCovMatrix_quadratic]
  exact Finset.sum_nonneg fun x hx=>mul_nonneg (hw x hx) (sq_nonneg _)

def finitePlaneVariance {I E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    (S:Finset I)(w:I→ℝ)(X:I→E)(W:Submodule ℝ E)[W.HasOrthogonalProjection]:ℝ:=
  ∑x∈S,w x*‖(X x-finiteMean S w X)-(W.orthogonalProjectionOnto (X x-finiteMean S w X):E)‖^2

/-- Actual finite Chebyshev concentration on a true affine
subspace from variance transverse to its orthogonal projection.
There is no concentration premise in the conclusion. -/
theorem finite_plane_concentration {I E:Type*}[NormedAddCommGroup E][InnerProductSpace ℝ E]
    (S:Finset I)(w:I→ℝ)(X:I→E)(W:Submodule ℝ E)[W.HasOrthogonalProjection]
    (hw:∀x∈S,0≤w x)(hProb:∑x∈S,w x=1)
    {r V:ℝ}(hr:0<r)(hV:finitePlaneVariance S w X W≤V):
    let T:=S.filter fun x=>∃y∈W,‖X x-(finiteMean S w X+y)‖<r
    1-V/r^2≤∑x∈T,w x:=by
  dsimp
  let T:=S.filter fun x=>∃y∈W,‖X x-(finiteMean S w X+y)‖<r
  have hT:T⊆S:=Finset.filter_subset _ _
  have hBad:∀x∈S\T,r≤‖(X x-finiteMean S w X)-(W.orthogonalProjectionOnto (X x-finiteMean S w X):E)‖:=by
    intro x hx
    have hxS: x∈S:=(Finset.mem_sdiff.mp hx).1
    have hxT:x∉T:=(Finset.mem_sdiff.mp hx).2
    by_contra! H
    let y:=W.orthogonalProjectionOnto (X x-finiteMean S w X)
    exact hxT (Finset.mem_filter.mpr ⟨hxS,⟨y.val,y.property,by
      have he:X x-(finiteMean S w X+y.val)=(X x-finiteMean S w X)-y.val:=by abel
      rw [he]
      exact H⟩⟩)
  have hUp:r^2*(∑x∈S\T,w x)≤V:=by
    refine le_trans ?_ hV
    unfold finitePlaneVariance
    rw [Finset.mul_sum]
    calc
      _≤∑x∈S\T,w x*‖(X x-finiteMean S w X)-(W.orthogonalProjectionOnto (X x-finiteMean S w X):E)‖^2:=by
        apply Finset.sum_le_sum
        intro x hx
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le (hBad x hx) _) (hw x (Finset.mem_sdiff.mp hx).1)
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun x hx _=>mul_nonneg (hw x hx) (sq_nonneg _)
  have hME:(∑x∈S\T,w x)+(∑x∈T,w x)=1:=by rw [Finset.sum_sdiff hT,hProb]
  have hUp':(∑x∈S\T,w x)≤V/r^2:=(le_div_iff₀ (sq_pos_of_pos hr)).mpr (by simpa [mul_comm] using hUp)
  change 1-V/r^2≤∑x∈T,w x
  linarith

end
end R339.CSWZ

end

/-! ## R339.CSWZFiniteLaws -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 3000000

variable {I E:Type*} [MeasurableSpace E]

def finiteLaw (S:Finset I)(w:I→ℝ)(X:I→E):Measure E:=
  ∑i∈S,ENNReal.ofReal (w i) • Measure.dirac (X i)

lemma finiteLaw_probability (S:Finset I)(w:I→ℝ)(X:I→E)
    (hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1):IsProbabilityMeasure (finiteLaw S w X):=by
  constructor
  unfold finiteLaw
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg hw,hS,ENNReal.ofReal_one]
  
variable [NormedAddCommGroup E] [MeasurableSingletonClass E]
lemma finiteLaw_integrable (S:Finset I)(w:I→ℝ)(X:I→E)(f:E→ℝ):
    Integrable f (finiteLaw S w X):=by
  unfold finiteLaw
  exact integrable_finsetSum_measure.mpr fun i hi=>
    (integrable_dirac (f:=f) (a:=X i) (by simp)).smul_measure ENNReal.ofReal_ne_top

lemma integral_finiteLaw (S:Finset I)(w:I→ℝ)(X:I→E)
    (hw:∀i∈S,0≤w i)(f:E→ℝ):
    (∫x,f x ∂finiteLaw S w X)=∑i∈S,w i*f (X i):=by
  unfold finiteLaw
  rw [integral_finsetSum_measure (fun i hi=>(integrable_dirac (f:=f) (a:=X i) (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hw i hi),smul_eq_mul]

variable [NormedSpace ℝ E]
lemma finiteLaw_centered_mean (S:Finset I)(w:I→ℝ)(X:I→E)
    (hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1)(L:E→L[ℝ]ℝ):
    (∫x,L x ∂finiteLaw S w (fun i=>X i-finiteMean S w X))=0:=by
  rw [integral_finiteLaw S w _ hw]
  simp_rw [map_sub,mul_sub]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,hS,one_mul]
  unfold finiteMean
  rw [map_sum]
  simp_rw [map_smul,smul_eq_mul]
  ring

lemma finiteLaw_centered_second (S:Finset I)(w:I→ℝ)(X:I→E)
    (hw:∀i∈S,0≤w i)(L:E→L[ℝ]ℝ):
    (∫x,(L x)^2 ∂finiteLaw S w (fun i=>X i-finiteMean S w X))=
      ∑i∈S,w i*(L (X i-finiteMean S w X))^2:=
  integral_finiteLaw S w _ hw _

end
end R339.CSWZ

end

/-! ## R339.CSWZGaussianMatch -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 3000000

variable {I E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

def rankOneMap (x:E):ℝ→L[ℝ]E:=(ContinuousLinearMap.id ℝ ℝ).smulRight x
def rankOneGaussian (x:E)(v:ℝ≥0):Measure E:=(gaussianReal 0 v).map (rankOneMap x)

instance rankOneGaussian_gaussian (x:E)(v:ℝ≥0):IsGaussian (rankOneGaussian x v):=by
  unfold rankOneGaussian
  infer_instance

lemma rankOneGaussian_projection (x:E)(v:ℝ≥0)(L:E→L[ℝ]ℝ):
    (rankOneGaussian x v).map L=gaussianReal 0 (((L x)^2).toNNReal*v):=by
  unfold rankOneGaussian
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  change (gaussianReal 0 v).map (L.comp (rankOneMap x))=_
  rw [gaussianReal_map_continuousLinearMap]
  simp [rankOneMap]

def gaussianSum (l:List I)(v:I→ℝ≥0)(X:I→E):Measure E:=
  sumLaw (l.map (fun i=>rankOneGaussian (X i) (v i)))

instance gaussianSum_gaussian (l:List I)(v:I→ℝ≥0)(X:I→E):
    IsGaussian (gaussianSum l v X):=by
  induction l with
  |nil=>simp only [gaussianSum,List.map_nil,sumLaw];infer_instance
  |cons i l ih=>
    change IsGaussian (rankOneGaussian (X i) (v i)∗gaussianSum l v X)
    infer_instance

lemma gaussianSum_projection (l:List I)(v:I→ℝ≥0)(X:I→E)(L:E→L[ℝ]ℝ):
    (gaussianSum l v X).map L=gaussianReal 0 ((l.map fun i=>((L (X i))^2).toNNReal*v i).sum):=by
  induction l with
  |nil=>simp [gaussianSum,sumLaw,Measure.map_dirac' (by fun_prop:Measurable L),gaussianReal_zero_var]
  |cons i l ih=>
    simp only [List.map_cons,List.sum_cons]
    change (rankOneGaussian (X i) (v i)∗gaussianSum l v X).map L=_
    rw [Measure.map_conv_continuousLinearMap L,rankOneGaussian_projection,ih,gaussianReal_conv_gaussianReal,zero_add]

def gaussianFinite (S:Finset I)(w:I→ℝ)(X:I→E):Measure E:=
  gaussianSum S.toList (fun i=>(w i).toNNReal) X
instance gaussianFinite_gaussian (S:Finset I)(w:I→ℝ)(X:I→E):IsGaussian (gaussianFinite S w X):=by
  unfold gaussianFinite;infer_instance

lemma gaussianFinite_projection (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)(L:E→L[ℝ]ℝ):
    (gaussianFinite S w X).map L=gaussianReal 0 (∑i∈S,w i*(L (X i))^2).toNNReal:=by
  unfold gaussianFinite
  rw [gaussianSum_projection,Finset.sum_map_toList]
  congr 1
  apply NNReal.eq
  rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i hi=>mul_nonneg (hw i hi) (sq_nonneg _))]
  simp only [NNReal.coe_sum,NNReal.coe_mul,Real.coe_toNNReal _ (sq_nonneg _)]
  exact Finset.sum_congr rfl fun i hi=>by rw [Real.coe_toNNReal _ (hw i hi),mul_comm]

lemma gaussianFinite_mean (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)(L:E→L[ℝ]ℝ):
    (∫x,L x ∂gaussianFinite S w X)=0:=by
  calc
    _=∫x:ℝ,x ∂(gaussianFinite S w X).map L:=(integral_map (by fun_prop) (by fun_prop)).symm
    _=_:=by rw [gaussianFinite_projection S w X hw L,integral_id_gaussianReal]

lemma gaussian_real_center_second (v:ℝ≥0): (∫x:ℝ,x^2 ∂gaussianReal 0 v)=(v:ℝ):=by
  have H:=variance_fun_id_gaussianReal (μ:=0) (v:=v)
  rw [variance_eq_integral measurable_id'.aemeasurable,integral_id_gaussianReal] at H
  simpa using H

lemma gaussianFinite_second (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)(L:E→L[ℝ]ℝ):
    (∫x,(L x)^2 ∂gaussianFinite S w X)=∑i∈S,w i*(L (X i))^2:=by
  calc
    _=∫x:ℝ,x^2 ∂(gaussianFinite S w X).map L:=(integral_map (f:=fun x:ℝ=>x^2) (by fun_prop) (by fun_prop)).symm
    _=_:=by rw [gaussianFinite_projection S w X hw L,gaussian_real_center_second,Real.coe_toNNReal _ (Finset.sum_nonneg fun i hi=>mul_nonneg (hw i hi) (sq_nonneg _))]

/-- The actual centered finite law and the covariance-matched
Gaussian sum have exactly matching every real linear first and
second moment. The Gaussian has a genuine convolution law, not a
formal placeholder for a central limit theorem. -/
theorem finite_gaussian_dual_matching [MeasurableSingletonClass E]
    (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1):
    let Y:=fun i=>X i-finiteMean S w X
    let μ:=finiteLaw S w Y
    let ν:=gaussianFinite S w Y
    (∀L:E→L[ℝ]ℝ,(∫x,L x ∂μ)=∫x,L x ∂ν)∧
    (∀L:E→L[ℝ]ℝ,(∫x,(L x)^2 ∂μ)=∫x,(L x)^2 ∂ν):=by
  dsimp only
  constructor
  · intro L
    rw [finiteLaw_centered_mean S w X hw hS,gaussianFinite_mean _ _ _ hw]
  · intro L
    rw [finiteLaw_centered_second S w X hw,gaussianFinite_second _ _ _ hw]

end
end R339.CSWZ

end

/-! ## R339.CSWZGaussianMoments -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def basisCoord {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(i:Fin d):E→L[ℝ]ℝ:=innerSL ℝ (b i)
lemma basisCoord_repr {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(i:Fin d)(x:E):
    basisCoord b i x=b.repr x i:=by
  rw [b.repr_apply_apply]
  rfl

lemma basis_norm_le_sum {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x:E):‖x‖≤∑i,|basisCoord b i x|:=by
  calc
    ‖x‖=‖∑i,b.repr x i • b i‖:=congrArg norm (b.sum_repr x).symm
    _≤∑i,‖b.repr x i • b i‖:=norm_sum_le _ _
    _=_:=by simp only [norm_smul,Real.norm_eq_abs,b.orthonormal.1,mul_one,basisCoord_repr]

lemma finite_sum_cube_bound {d:ℕ}(a:Fin d→ℝ)(ha:∀i,0≤a i):
    (∑i,a i)^3≤(d:ℝ)^3*(∑i,a i^3):=by
  by_cases hd:d=0
  · subst d;simp
  have hN:(Finset.univ:Finset (Fin d)).Nonempty:=by
    exact ⟨⟨0,Nat.pos_of_ne_zero hd⟩,Finset.mem_univ _⟩
  obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image Finset.univ a hN
  have hsum:∑i,a i≤(d:ℝ)*a i:=by
    calc
      _≤∑_j:Fin d,a i:=Finset.sum_le_sum hmax
      _=_:=by simp
  calc
    _≤((d:ℝ)*a i)^3:=pow_le_pow_left₀ (Finset.sum_nonneg fun _ _=>ha _) hsum _
    _=(d:ℝ)^3*(a i)^3:=by ring
    _≤_:=mul_le_mul_of_nonneg_left (Finset.single_le_sum (f:=fun i=>a i^3) (fun i _=>pow_nonneg (ha i) _) hi) (by positivity)

lemma basis_norm_cube_le {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(x:E):
    ‖x‖^3≤(d:ℝ)^3*(∑i,|basisCoord b i x|^3):=
  (pow_le_pow_left₀ (norm_nonneg _) (basis_norm_le_sum b x) _).trans (finite_sum_cube_bound _ (fun _=>abs_nonneg _))

lemma gaussian_norm_cube_integrable {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(μ:Measure E)[IsGaussian μ]:
    Integrable (fun x:E=>‖x‖^3) μ:=by
  have hI:∀i:Fin d,Integrable (fun x=>|basisCoord b i x|^3) μ:=by
    intro i
    have HM:=IsGaussian.memLp_dual μ (basisCoord b i) 3 (by norm_num)
    simpa [Real.norm_eq_abs] using HM.integrable_norm_pow' (p:=3)
  refine ((integrable_finsetSum Finset.univ (fun i _=>hI i)).const_mul ((d:ℝ)^3)).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact basis_norm_cube_le b x

def gaussianCubeConstant:ℝ:=∫x:ℝ,|x|^3 ∂gaussianReal 0 1
lemma gaussianCubeConstant_nonneg:0≤gaussianCubeConstant:=integral_nonneg fun _=>by positivity

lemma gaussian_real_cube (v:ℝ≥0):
    (∫x:ℝ,|x|^3 ∂gaussianReal 0 v)=gaussianCubeConstant*(Real.sqrt v)^3:=by
  have he:(gaussianReal 0 1).map (fun x:ℝ=>Real.sqrt v*x)=gaussianReal 0 v:=by
    rw [gaussianReal_map_const_mul]
    have H:(Real.sqrt (v:ℝ))^2=v:=Real.sq_sqrt (by positivity)
    congr 1 <;> simp [H]
  rw [←he,integral_map (by fun_prop) (f:=fun x:ℝ=>|x|^3) (by fun_prop)]
  simp only [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,integral_const_mul]
  unfold gaussianCubeConstant
  ring

/-- Third absolute moment of a centered multivariate Gaussian
from actual coordinate marginal laws. The dimension-dependent
constant is deliberately not optimized for the inverse theorem. -/
theorem gaussian_vector_cube_bound {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(μ:Measure E)[IsGaussian μ]
    (v:Fin d→ℝ≥0)(hV:∀i,(μ.map (basisCoord b i))=gaussianReal 0 (v i))
    (R:ℝ)(hR:0≤R)(hVR:∀i,(v i:ℝ)≤R^2):
    (∫x:E,‖x‖^3 ∂μ)≤(d:ℝ)^4*gaussianCubeConstant*R^3:=by
  have hI:∀i:Fin d,Integrable (fun x=>|basisCoord b i x|^3) μ:=by
    intro i
    have HM:=IsGaussian.memLp_dual μ (basisCoord b i) 3 (by norm_num)
    simpa [Real.norm_eq_abs] using HM.integrable_norm_pow' (p:=3)
  have hCoord:∀i:Fin d,(∫x,|basisCoord b i x|^3 ∂μ)≤gaussianCubeConstant*R^3:=by
    intro i
    rw [←integral_map (f:=fun x:ℝ=>|x|^3) (by fun_prop : AEMeasurable (basisCoord b i) μ) (by fun_prop),hV,gaussian_real_cube]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (by simpa [Real.sqrt_sq hR] using Real.sqrt_le_sqrt (hVR i)) _) gaussianCubeConstant_nonneg
  calc
    _≤∫x:E,(d:ℝ)^3*∑i,|basisCoord b i x|^3 ∂μ:=integral_mono (gaussian_norm_cube_integrable b μ) ((integrable_finsetSum Finset.univ (fun i _=>hI i)).const_mul _) (basis_norm_cube_le b)
    _=(d:ℝ)^3*∑i,∫x,|basisCoord b i x|^3 ∂μ:=by rw [integral_const_mul,integral_finsetSum _ (fun i _=>hI i)]
    _≤(d:ℝ)^3*∑_i:Fin d,gaussianCubeConstant*R^3:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=>hCoord i) (by positivity)
    _=_:=by simp;ring

end
end R339.CSWZ

end

/-! ## R339.CSWZGaussianQuadratic -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

lemma moment_linear_square_integrable (μ:Measure E)[IsProbabilityMeasure μ]
    (hμ:Integrable (fun x:E=>‖x‖^3) μ)(L:E→L[ℝ]ℝ):
    Integrable (fun x=>(L x)^2) μ:=by
  refine ((moment_lower_integrable μ hμ 2 (by omega)).const_mul (‖L‖^2)).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),←mul_pow]
  simpa [Real.norm_eq_abs,sq_abs] using (pow_le_pow_left₀ (norm_nonneg (L x)) (L.le_opNorm x) 2)

lemma moment_cross_integrable (μ:Measure E)[IsProbabilityMeasure μ]
    (hμ:Integrable (fun x:E=>‖x‖^3) μ)(L K:E→L[ℝ]ℝ):
    Integrable (fun x=>L x*K x) μ:=by
  have H:=(((moment_linear_square_integrable μ hμ (L+K)).sub (moment_linear_square_integrable μ hμ L)).sub
    (moment_linear_square_integrable μ hμ K)).div_const 2
  apply H.congr
  filter_upwards with x
  simp only [Pi.sub_apply,FunLike.coe_add,Pi.add_apply]
  ring

lemma cross_moment_matching (μ ν:Measure E)[IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (hμ:Integrable (fun x:E=>‖x‖^3) μ)(hν:Integrable (fun x:E=>‖x‖^3) ν)
    (hM:∀L:E→L[ℝ]ℝ,(∫x,(L x)^2 ∂μ)=∫x,(L x)^2 ∂ν)(L K:E→L[ℝ]ℝ):
    (∫x,L x*K x ∂μ)=∫x,L x*K x ∂ν:=by
  have H:∀ρ:Measure E,[IsProbabilityMeasure ρ]→Integrable (fun x:E=>‖x‖^3) ρ→
      (∫x,L x*K x ∂ρ)=((∫x,((L+K) x)^2 ∂ρ)-(∫x,(L x)^2 ∂ρ)-(∫x,(K x)^2 ∂ρ))/2:=by
    intro ρ _ hρ
    have he:∀x:E,L x*K x=(((L+K) x)^2-(L x)^2-(K x)^2)/2:=by intro x;simp only [add_apply];ring
    simp_rw [he]
    have h1:=moment_linear_square_integrable ρ hρ (L+K)
    have h2:=moment_linear_square_integrable ρ hρ L
    have h3:=moment_linear_square_integrable ρ hρ K
    have he1:(∫x,(L+K) x^2-L x^2 ∂ρ)=(∫x,(L+K) x^2 ∂ρ)-(∫x,L x^2 ∂ρ):=integral_sub h1 h2
    have he2:(∫x,(L+K) x^2-L x^2-K x^2 ∂ρ)=(∫x,(L+K) x^2-L x^2 ∂ρ)-(∫x,K x^2 ∂ρ):=integral_sub (h1.sub h2) h3
    rw [integral_div,he2,he1]
  rw [H μ hμ,H ν hν,hM (L+K),hM L,hM K]

lemma quadratic_basis_expansion {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (Q:ContinuousMultilinearMap ℝ (fun _:Fin 2=>E) ℝ)(x:E):
    Q (fun _=>x)=∑r:Fin 2→Fin d,basisCoord b (r 0) x*basisCoord b (r 1) x*Q (fun i=>b (r i)):=by
  have he:(fun _:Fin 2=>x)=(fun _:Fin 2=>∑i,b.repr x i • b i):=by simp [b.sum_repr]
  rw [he,Q.map_sum (g:=fun (_:Fin 2) i=>b.repr x i • b i)]
  apply Finset.sum_congr rfl
  intro r _
  rw [Q.map_smul_univ,Fin.prod_univ_two,smul_eq_mul,basisCoord_repr,basisCoord_repr]

/-- Matching all genuine real linear first and second moments
is enough for the full multilinear Taylor replacement; this is
proved via polarization and an actual orthonormal basis. -/
theorem dual_to_multilinear_moments {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(μ ν:Measure E)
    [IsProbabilityMeasure μ][IsProbabilityMeasure ν]
    (hμ:Integrable (fun x:E=>‖x‖^3) μ)(hν:Integrable (fun x:E=>‖x‖^3) ν)
    (h1:∀L:E→L[ℝ]ℝ,(∫x,L x ∂μ)=∫x,L x ∂ν)
    (h2:∀L:E→L[ℝ]ℝ,(∫x,(L x)^2 ∂μ)=∫x,(L x)^2 ∂ν):
    sameMoments₂ μ ν:=by
  refine ⟨h1,?_⟩
  intro Q
  simp_rw [quadratic_basis_expansion b Q]
  rw [integral_finsetSum _ (fun r _=>(moment_cross_integrable μ hμ (basisCoord b (r 0)) (basisCoord b (r 1))).mul_const _),
      integral_finsetSum _ (fun r _=>(moment_cross_integrable ν hν (basisCoord b (r 0)) (basisCoord b (r 1))).mul_const _)]
  apply Finset.sum_congr rfl
  intro r _
  rw [integral_mul_const,integral_mul_const,cross_moment_matching μ ν hμ hν h2]

/-- The actual finite centered law and the actual Gaussian law
constructed from its atoms have exactly matching all first and
second Taylor moments, with third moments genuinely integrable. -/
theorem finite_gaussian_match {I:Type*}{d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (S:Finset I)(w:I→ℝ)(X:I→E)(hw:∀i∈S,0≤w i)(hS:∑i∈S,w i=1):
    let Y:=fun i=>X i-finiteMean S w X
    let μ:=finiteLaw S w Y
    let ν:=gaussianFinite S w Y
    sameMoments₂ μ ν:=by
  dsimp only
  let Y:=fun i=>X i-finiteMean S w X
  let μ:=finiteLaw S w Y
  let ν:=gaussianFinite S w Y
  haveI:IsProbabilityMeasure μ:=finiteLaw_probability S w Y hw hS
  haveI:IsGaussian ν:=gaussianFinite_gaussian S w Y
  haveI:IsProbabilityMeasure ν:=inferInstance
  have hμ:=finiteLaw_integrable S w Y (fun x:E=>‖x‖^3)
  have hν:=gaussian_norm_cube_integrable b ν
  obtain ⟨h1,h2⟩:=finite_gaussian_dual_matching S w X hw hS
  exact dual_to_multilinear_moments b μ ν hμ hν h1 h2

end
end R339.CSWZ

end
