module

public import R339.CSWZProjectionFromFurst
public import R339.CSWZLiteralProjection
public import Mathlib
public import R339.ActualRetained
public import R339.CSWZCubeHierarchy

/-! ## R339.CSWZReflectionGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- Reversal of the target-coordinate block around 1/2; the source
block is left unchanged. This avoids reflecting half-open slope
cubes when passing from the minus graph-offset convention to π. -/
def reflectOutput {k m:ℕ}(x:Param (k+m)):Param (k+m):=
  Fin.addCases (fun i=>1-x (Fin.castAdd m i)) (fun j=>x (Fin.natAdd k j))
lemma reflectOutput_apply_left {k m:ℕ}(x:Param (k+m))(i:Fin k):reflectOutput x (Fin.castAdd m i)=1-x (Fin.castAdd m i):=by simp [reflectOutput]
lemma reflectOutput_apply_right {k m:ℕ}(x:Param (k+m))(i:Fin m):reflectOutput x (Fin.natAdd k i)=x (Fin.natAdd k i):=by simp [reflectOutput]
lemma reflectOutput_invol {k m:ℕ}:Function.Involutive (reflectOutput (k:=k) (m:=m)):=by
  intro x
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i <;> simp [reflectOutput_apply_left,reflectOutput_apply_right]
lemma reflectOutput_dist {k m:ℕ}(x y:Param (k+m)):dist (reflectOutput (k:=k) x) (reflectOutput y)=dist x y:=by
  have H:∀x y:Param (k+m),dist (reflectOutput (k:=k) x) (reflectOutput y)≤dist x y:=by
    intro x y
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · rw [reflectOutput_apply_left,reflectOutput_apply_left,Real.dist_eq,show 1-x (Fin.castAdd m j)-(1-y (Fin.castAdd m j))=y (Fin.castAdd m j)-x (Fin.castAdd m j) by ring,abs_sub_comm]
      exact dist_le_pi_dist x y _
    · rw [reflectOutput_apply_right,reflectOutput_apply_right]
      exact dist_le_pi_dist x y _
  refine le_antisymm (H x y) ?_
  have h:=H (reflectOutput x) (reflectOutput y)
  rw [reflectOutput_invol x,reflectOutput_invol y] at h
  exact h
lemma reflectOutput_unit {k m:ℕ}{x:Param (k+m)}(hx:x∈unitCube (k+m)):reflectOutput (k:=k) x∈unitCube (k+m):=by
  intro i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · rw [reflectOutput_apply_left]
    constructor <;> linarith [(hx (Fin.castAdd m j)).1,(hx (Fin.castAdd m j)).2]
  · rw [reflectOutput_apply_right]
    exact hx _
lemma dyadic_integer_mul (B N:ℕ):((2:ℝ)^(B*N))*baseScale B N=1:=by
  unfold baseScale dyScale
  rw [inv_pow,mul_inv_cancel₀ (by positivity)]
lemma reflectOutput_grid {B N k m:ℕ}{P:Finset (Param (k+m))}(hP:GridPoints (baseScale B N) P):
    GridPoints (baseScale B N) (P.image (reflectOutput (k:=k) (m:=m))):=by
  intro p hp
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨u,rfl⟩:=hP x hx
  let q:ℤ:=(2:ℤ)^(B*N)
  refine ⟨Fin.addCases (fun i=>q-u (Fin.castAdd m i)) (fun j=>u (Fin.natAdd k j)),?_⟩
  funext i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · rw [reflectOutput_apply_left,gridCenter,gridCenter,Fin.addCases_left]
    push_cast
    have H:=dyadic_integer_mul B N
    dsimp [q]
    push_cast
    linarith
  · rw [reflectOutput_apply_right,gridCenter,gridCenter,Fin.addCases_right]

def graphOffset {k m:ℕ}(θ:Param (k*m))(x:Param (k+m)):Param k:=
    fun i=>x (Fin.castAdd m i)-∑j:Fin m,paramEntry θ i j*x (Fin.natAdd k j)
def reflectAll {k:ℕ}(y:Param k):Param k:=fun i=>1-y i
lemma reflectAll_invol {k:ℕ}:Function.Involutive (reflectAll (k:=k)):=by intro x;funext i;simp [reflectAll]
lemma reflectAll_dist {k:ℕ}(x y:Param k):dist (reflectAll x) (reflectAll y)=dist x y:=by
  have H:∀x y:Param k,dist (reflectAll x) (reflectAll y)≤dist x y:=by
    intro x y
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    rw [reflectAll,reflectAll,Real.dist_eq,show 1-x i-(1-y i)=y i-x i by ring,abs_sub_comm]
    exact dist_le_pi_dist x y i
  refine le_antisymm (H _ _) ?_
  have h:=H (reflectAll x) (reflectAll y)
  rw [reflectAll_invol x, reflectAll_invol y] at h
  exact h
lemma graphOffset_reflect {k m:ℕ}(θ:Param (k*m))(x:Param (k+m)):
    graphOffset θ (reflectOutput (k:=k) x)=reflectAll (coordinateProjection θ x):=by
  funext i
  simp only [graphOffset,reflectOutput_apply_left,reflectOutput_apply_right,reflectAll,coordinateProjection]
  ring

lemma coverCount_isometry {d:ℕ}{r:ℝ}(hr:0<r)(f:Param d→Param d)(hf:∀x y,dist (f x) (f y)=dist x y)
    (P:Finset (Param d)):
    projectionCoverCount r (P.image f)≤projectionCoverCount r P*5^d:=by
  let F:=P.image (gridIndex r)
  let G:=F.image (fun u=>gridIndex r (f (gridCenter r u)))
  have hSub:((P.image f).image (gridIndex r))⊆gridExpand 2 G:=by
    intro q hq
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    let u:=gridIndex r x
    have hu:u∈F:=Finset.mem_image.mpr ⟨x,hx,rfl⟩
    have hC:x∈gridCell r u:=(gridCell_iff hr _ _).mpr rfl
    have hd:dist (f x) (f (gridCenter r u))≤(1:ℕ)*r:=by rw [hf];simpa using grid_dist_center hr hC
    refine Finset.mem_biUnion.mpr ⟨_,Finset.mem_image.mpr ⟨u,hu,rfl⟩,gridNeighbors_mem ?_⟩
    exact fun i=>by simpa using gridIndex_near hr _ _ 1 hd i
  calc
    _≤(gridExpand 2 G).card:=Finset.card_le_card hSub
    _≤G.card*5^d:= (gridExpand_card (by norm_num:0≤(2:ℤ)) G).trans_eq (by rfl)
    _≤_:=Nat.mul_le_mul_right _ Finset.card_image_le

lemma isometric_gridCount_frostman {d J:ℕ}{δ t C:ℝ}(hδ:0<δ)(P:Finset (Param d))(hPg:GridPoints δ P)
    (f:Param d→Param d)(hf:∀x y,dist (f x) (f y)=dist x y)(hI:Function.Involutive f)
    (hPfg:GridPoints δ (P.image f))(hF:LiteralGridFrostman δ t C J P):
    LiteralGridFrostman δ t (C*(5:ℝ)^d) J (P.image f):=by
  intro i hi u
  let r:=dyScale i
  let w:=gridIndex r (f (gridCenter r u))
  let V:=gridNeighbors 2 w
  let Q:=P.filter fun x=>f x∈gridCell r u
  have hr:0<r:=dyScale_pos i
  have hEq:(P.image f).filter (fun x=>x∈gridCell r u)=Q.image f:=by ext x;simp [Q,Finset.mem_filter, and_assoc]; aesop
  have hQSub:Q⊆V.biUnion (fun v=>P.filter fun x=>x∈gridCell r v):=by
    intro x hx
    obtain ⟨hxP,hxC⟩:=Finset.mem_filter.mp hx
    have hDist:dist x (f (gridCenter r u))≤r:=by
      have H:=grid_dist_center hr hxC
      rw [←hf x (f (gridCenter r u)),hI]
      exact H
    have hNear:gridIndex r x∈V:=gridNeighbors_mem (fun j=>by simpa using gridIndex_near hr _ _ 1 (by simpa using hDist) j)
    exact Finset.mem_biUnion.mpr ⟨_,hNear,Finset.mem_filter.mpr ⟨hxP,(gridCell_iff hr _ _).mpr rfl⟩⟩
  have hCardQ:Q.card≤∑v∈V,(P.filter fun x=>x∈gridCell r v).card:= (Finset.card_le_card hQSub).trans Finset.card_biUnion_le
  rw [gridPoint_card hδ (gridPoint_subset hPfg (Finset.filter_subset _ _)),gridPoint_card hδ hPfg,
    hEq,Finset.card_image_of_injective _ hI.injective,Finset.card_image_of_injective _ hI.injective]
  have hOne:∀v∈V,((P.filter fun x=>x∈gridCell r v).card:ℝ)≤C*r^t*(P.card:ℝ):=by
    intro v hv
    have H:=hF i hi v
    rwa [gridPoint_card hδ (gridPoint_subset hPg (Finset.filter_subset _ _)),gridPoint_card hδ hPg] at H
  calc
    _≤∑v∈V,((P.filter fun x=>x∈gridCell r v).card:ℝ):=by exact_mod_cast hCardQ
    _≤∑v∈V,C*r^t*(P.card:ℝ):=Finset.sum_le_sum hOne
    _=(V.card:ℝ)*(C*r^t*(P.card:ℝ)):=by simp [nsmul_eq_mul]
    _=_:=by
      have he:V.card=5^d:=gridNeighbors_card (by norm_num:0≤(2:ℤ)) w
      rw [he];push_cast;ring
end
end R339.CSWZ

end

/-! ## R339.CSWZLiteralAffine -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- The original affine Grassmannian slope/intercept chart, in the
coordinate order (target,source). The source m coordinates are free;
this is the same graph chart as CSWZ with matrix transposition and
coordinate permutation. -/
def affineGraphPoint {k m:ℕ}(θ:Param (k*m))(b:Param k)(y:Param m):Param (k+m):=
  Fin.addCases (fun i=>b i+∑j:Fin m,paramEntry θ i j*y j) y
def affineGraph {k m:ℕ}(θ:Param (k*m))(b:Param k):Set (Param (k+m)):=Set.range (affineGraphPoint θ b)
lemma graphOffset_affineGraphPoint {k m:ℕ}(θ:Param (k*m))(b:Param k)(y:Param m):
    graphOffset θ (affineGraphPoint θ b y)=b:=by
  funext i
  simp [graphOffset,affineGraphPoint]
lemma affineGraph_eq_fiber {k m:ℕ}(θ:Param (k*m))(b:Param k):
    affineGraph θ b={x|graphOffset θ x=b}:=by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact graphOffset_affineGraphPoint θ b y
  · intro hx
    have H:=congrFun hx
    refine ⟨fun j=>x (Fin.natAdd k j),?_⟩
    funext i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · simp only [affineGraphPoint,Fin.addCases_left]
      have Hj:=H j
      unfold graphOffset at Hj
      linarith
    · simp [affineGraphPoint]
lemma affineGraphPoint_injective {k m:ℕ}(θ:Param (k*m))(b:Param k):Function.Injective (affineGraphPoint θ b):=by
  intro y z h
  funext j
  simpa [affineGraphPoint] using congrFun h (Fin.natAdd k j)
lemma affineGraph_chart_injective {k m:ℕ}:
    Function.Injective (fun p:Param (k*m)×Param k=>affineGraph p.1 p.2):=by
  rintro ⟨θ,b⟩ ⟨φ,c⟩ h
  change affineGraph θ b=affineGraph φ c at h
  have hPoint:∀y:Param m,graphOffset φ (affineGraphPoint θ b y)=c:=by
    intro y
    have H:affineGraphPoint θ b y∈affineGraph φ c:=h ▸ mem_range_self y
    rwa [affineGraph_eq_fiber] at H
  have hb:b=c:=by
    have H:=hPoint 0
    funext i
    simpa [graphOffset,affineGraphPoint] using congrFun H i
  have hθ:θ=φ:=by
    funext l
    let ij:=finProdFinEquiv.symm l
    let i:Fin k:=ij.1
    let j:Fin m:=ij.2
    let y:Param m:=fun j'=>if j'=j then 1 else 0
    have H:=congrFun (hPoint y) i
    simp only [graphOffset,affineGraphPoint,Fin.addCases_left,Fin.addCases_right] at H
    have hSum:∀ψ:Param (k*m),(∑j':Fin m,paramEntry ψ i j'*y j')=paramEntry ψ i j:=by
      intro ψ
      simp [y,Finset.sum_ite_eq']
    rw [hSum,hSum,hb] at H
    have he:paramEntry θ i j=paramEntry φ i j:=by linarith
    have hi:finProdFinEquiv (i,j)=l:=by change finProdFinEquiv (finProdFinEquiv.symm l)=l;exact Equiv.apply_symm_apply _ _
    simpa only [paramEntry,hi] using he
  exact Prod.ext hθ hb

-- The dyadic cells of the actual graph configuration in the product
-- slope/intercept chart. g uniquely encodes the slope cell.
def affineCellCount {B N k m:ℕ}(F:Finset (Fin (k*m)→ℕ))(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Fin (k*m)→ℕ)):Finset ((Fin (k*m)→ℕ)×Lattice k):=
  F.biUnion fun g=>(((P.filter fun p=>g∈S p).image (graphOffset (directionCenter B N g))).image (gridIndex (baseScale B N))).image (fun v=>(g,v))
theorem affineCellCount_exact {B N k m:ℕ}(F:Finset (Fin (k*m)→ℕ))(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Fin (k*m)→ℕ)):
    (affineCellCount (B:=B) (N:=N) F P S).card=
      ∑g∈F,projectionCoverCount (baseScale B N) ((P.filter fun p=>g∈S p).image (graphOffset (directionCenter B N g))):=by
  unfold affineCellCount
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro g _
    exact Finset.card_image_of_injective _ (Prod.mk_right_injective g)
  · intro g hg h hh hne
    unfold Function.onFun

    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨b,hb,he⟩:=Finset.mem_image.mp hq
    exact hne (congrArg Prod.fst he).symm

/-- The exact affine plane cardinality statement of CSWZ II Theorem
1.6 in a reordered slope chart, restricted to nonnegative slope
cubes and exactly M incidences per point. This is the next actual
external obligation, not a proved result here. -/
def LiteralAffineFurstenbergInput (B k m:ℕ):Prop:=
    ∀s t η:ℝ,0< s→s≤1→0<t→t≤k→0<η→∃ε:ℝ,∃J:ℕ,0<ε∧
    ∀N≥J,∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
    ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,p∈unitCube (k+m))→GridPoints (baseScale B N) P→
    LiteralGridFrostman (baseScale B N) t ((baseScale B N)^(-ε)) (B*N) P→
    ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Fin (k*m)→ℕ),
    (∀p∈P,S p⊆F∧(S p).card=M∧LiteralSpread B N (S p) s ((baseScale B N)^(-ε)))→
    (baseScale B N)^(η-t)*(M:ℝ)≤(affineCellCount (B:=B) (N:=N) F P S).card
end
end R339.CSWZ

end

/-! ## R339.ActualDirectionCells -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

lemma actual_digit_support_unit {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(hn0:0<n 0):
    digitSupport (D:=D) b n⊆unitCube D:=by
  rintro x ⟨ω,rfl⟩ i
  exact ⟨(digitPoint_unit hb n hn hn0 ω i).1.le,(digitPoint_unit hb n hn hn0 ω i).2.le⟩
lemma actual_digitLaw_unit_full {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(hn0:0<n 0):
    digitLaw (D:=D) b n (unitCube D)ᶜ=0:=by
  haveI:=digitLaw_probability (D:=D) hb n hn
  have hNull:digitLaw (D:=D) b n (digitSupport b n)ᶜ=0:=by
    rw [measure_compl (digitSupport_compact hb n hn).measurableSet (by simp),measure_univ,digitSupport_full hb n hn,tsub_self]
  exact measure_mono_null (compl_subset_compl.mpr (actual_digit_support_unit hb n hn hn0)) hNull

lemma baseCell_subset_unit {D b N:ℕ}(hb:4≤b){u:Fin D→ℕ}
    (hWitness:∃x∈baseCell b N u,∀i,x i<1):
    baseCell b N u⊆unitCube D:=by
  obtain ⟨x,hx,hxu⟩:=hWitness
  intro y hy i
  refine ⟨(mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (baseInv_pos hb).le _)).trans (hy i).1,?_⟩
  have h0:(u i:ℝ)*(baseInv b)^N<1:=(hx i).1.trans_lt (hxu i)
  have hbR:0<(b:ℝ):=by exact_mod_cast (show 0<b by omega)
  have hQ:(baseInv b)^N=((b:ℝ)^N)⁻¹:=by unfold baseInv;rw [inv_pow]
  have hNat:u i<b^N:=by
    rw [hQ,←div_eq_mul_inv,div_lt_one (pow_pos hbR _)] at h0
    exact_mod_cast h0
  have hCast:(u i:ℝ)+1≤(b:ℝ)^N:=by exact_mod_cast hNat
  have H:=mul_le_mul_of_nonneg_right hCast (pow_nonneg (baseInv_pos hb).le N)
  rw [hQ,mul_inv_cancel₀ (pow_pos hbR N).ne'] at H
  exact (hy i).2.le.trans (by rwa [hQ])

lemma baseFamily_unit {D b:ℕ}(hb:4≤b)(n:ℕ→ℕ)(hn:StrictMono n)(hn0:0<n 0)(N:ℕ):
    cellUnion b N (baseFamily (D:=D) b n hn N)⊆unitCube D:=by
  intro x hx
  obtain ⟨u,hu⟩:=mem_iUnion.mp hx
  obtain ⟨huF,hux⟩:=mem_iUnion.mp hu
  obtain ⟨w,hw,he⟩:=Finset.mem_image.mp huF
  have H:=digitPoint_mem_baseCell hb n hn N (pathExtend w)
  rw [he] at H
  exact baseCell_subset_unit hb ⟨digitPoint b n (pathExtend w),H,fun i=>(digitPoint_unit hb n hn hn0 _ _).2⟩ hux

lemma actual_positiveCell_nonempty {D b:ℕ}(hb:5≤b)(n:ℕ→ℕ)(hn:StrictMono n)(N:ℕ)(U:Set (Param D))
    (hU:0<digitLaw b n U):
    (positiveCells b n hn N U).Nonempty:=by
  have H:=actual_positive_cells_mass hb n hn N U
  by_contra h
  have he:positiveCells b n hn N U=∅:=Finset.not_nonempty_iff_eq_empty.mp h
  rw [he] at H
  simp [cellUnion] at H
  exact not_le_of_gt hU H.le
end
end R339.Actual

end

/-! ## R339.ActualOneScaleExclusion -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

def FiniteProjectionAt (B k m N:ℕ)(β ε c t η:ℝ):Prop:=
  ∀F:Finset (Fin (k*m)→ℕ),
    F.Nonempty→(cellUnion (2^B) N F⊆unitCube (k*m))→
    DiscreteSpread B N F β ((baseScale B N)^(-ε))→
    ∀P:Finset (Param (k+m)),P.Nonempty→
      (∀p∈P,p∈unitCube (k+m))→Separated P (baseScale B N)→
      DiscreteFrostman P (baseScale B N) t ((baseScale B N)^(-ε))→
      ∃g∈F,∀θ∈baseCell (2^B) N g,∀Q⊆P,
        (baseScale B N)^ε*(P.card:ℝ)≤Q.card→
        c*(baseScale B N)^(η-t)≤(projectionCoverCount (baseScale B N) (Q.image (coordinateProjection θ)):ℝ)

lemma actual_bin_event_large {k m:ℕ}(μ:Measure (Param (k*m)))[IsFiniteMeasure μ]
    (σ:Measure (Param (k+m)))[IsProbabilityMeasure σ](hσ:σ (unitCube (k+m))ᶜ=0)
    (j J:ℕ)(hJ:0<J)(u τ:ℝ)(hτ:0<τ)
    (hLoss:(sourceCells (k+m) j).card*dyScale J≤ τ/2)
    (hBad:ENNReal.ofReal τ<μ (badProjectionEvent σ (dyScale j) u τ)):
    ∃v<J,ENNReal.ofReal (τ/(J:ℝ))<μ (binEvent σ j v u (τ/(2*(J:ℝ)))):=by
  have hJR:0<(J:ℝ):=by exact_mod_cast hJ
  have hSub:=actual_bad_subset_bin_events σ hσ j J hJ u τ (τ/2) hτ.le hLoss
  have he:(τ-τ/2)/(J:ℝ)=τ/(2*(J:ℝ)):=by ring
  rw [he] at hSub
  by_contra! h
  have H:μ (badProjectionEvent σ (dyScale j) u τ)≤ENNReal.ofReal τ:=by
    calc
      _≤μ (⋃v∈Finset.range J,binEvent σ j v u (τ/(2*(J:ℝ)))):=measure_mono hSub
      _≤∑v∈Finset.range J,μ (binEvent σ j v u (τ/(2*(J:ℝ)))):=measure_biUnion_finset_le _ _
      _≤∑v∈Finset.range J,ENNReal.ofReal (τ/(J:ℝ)):=Finset.sum_le_sum fun v hv=>h v (Finset.mem_range.mp hv)
      _=ENNReal.ofReal τ:=by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←ENNReal.ofReal_natCast,
          ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        field_simp [hJR.ne']
  exact not_le_of_gt hBad H

/-- The entire pointwise finite-scale contradiction, retaining actual
nonzero measures, discrete centers, captured measurable masses,
positive-cell selection and the true spread law. The only projection
hypothesis is the invoked external finite-scale CSWZ theorem. -/
theorem actual_one_scale_exclusion {k m B:ℕ}(hD:0<k*m)(hB:3≤B)(gaps:ℕ→ℕ)
    (hg:∀j,1 ≤ gaps j)(hmono:Monotone gaps)
    (σ:Measure (Param (k+m)))[IsProbabilityMeasure σ](hσ:σ (unitCube (k+m))ᶜ=0)
    (u t:NNReal)(C:ℝ≥0∞)(hC:C≠⊤)
    (hFrost:∀x:Param (k+m),∀r:ℝ,0<r→σ (ball x r)≤ C*ENNReal.ofReal (r^(t:ℝ)))
    (N J:ℕ)(hN:0<N)(hJ:0<J)(ε c η:ℝ)
    (hProj:FiniteProjectionAt B k m N (spreadBeta (k*m) B (gaps (B*N))) ε c t η)
    (hLoss:(sourceCells (k+m) (B*N)).card*dyScale J≤ captureThreshold N/2)
    (hSpread:spreadConst (k*m) B (gaps (B*N))*(J:ℝ)/(captureThreshold N)≤(baseScale B N)^(-ε))
    (hFrac:(baseScale B N)^ε≤ captureThreshold N/(4*(J:ℝ)))
    (hSpatial:4*C.toReal*(2:ℝ)^(t:ℝ)*(J:ℝ)/(captureThreshold N)≤(baseScale B N)^(-ε))
    (hContr:((2*(m+2)+1:ℕ):ℝ)^k*(baseScale B N)^(-(u:ℝ))<c*(baseScale B N)^(η-(t:ℝ))):
    digitLaw (2^B) (fun a=>activeLevel B gaps (a+1)) (scaleBad σ B u N)≤ENNReal.ofReal (captureThreshold N):=by
  let n:=fun a=>activeLevel B gaps (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hg).comp (fun _ _ h=>Nat.succ_lt_succ h)
  have hn0:0<n 0:=Nat.lt_of_lt_of_le (by norm_num:0<1) (id_le_activeLevel hg 1)
  let μ:=digitLaw (D:=k*m) (2^B) n
  let M:=gaps (B*N)
  let δ:=baseScale B N
  let τ:=captureThreshold N
  let a₀:=τ/(2*(J:ℝ))
  have hJR:0<(J:ℝ):=by exact_mod_cast hJ
  have hτ:0<τ:=by unfold τ captureThreshold; positivity
  have ha₀:0<a₀:=div_pos hτ (by positivity)
  have hδ:0<δ:=baseScale_pos B N
  have hb:5≤2^B:=(show 5≤2^3 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) hB)
  haveI:IsProbabilityMeasure μ:=digitLaw_probability (by omega:4≤2^B) n hn
  change μ (scaleBad σ B u N)≤ENNReal.ofReal τ
  apply le_of_not_gt
  intro hBad
  obtain ⟨v,hv,hU⟩:=actual_bin_event_large μ σ hσ (B*N) J hJ u τ hτ hLoss hBad
  let U:=binEvent σ (B*N) v u a₀
  have hUpos:0<μ U:=(zero_le).trans_lt hU
  have hUreal:τ/(J:ℝ)<(μ U).toReal:=by
    have H:=ENNReal.toReal_strict_mono (measure_ne_top μ U) hU
    rwa [ENNReal.toReal_ofReal (div_nonneg hτ.le hJR.le)] at H
  have hUrealPos:0<(μ U).toReal:=(div_pos hτ hJR).trans hUreal
  let F:=positiveCells (2^B) n hn N U
  have hF:F.Nonempty:=actual_positiveCell_nonempty hb n hn N U hUpos
  have hFunit:cellUnion (2^B) N F⊆unitCube (k*m):=by
    apply Set.Subset.trans _ (baseFamily_unit (by omega:4≤2^B) n hn hn0 N)
    intro x hx
    obtain ⟨p,hp⟩:=mem_iUnion.mp hx
    obtain ⟨hpF,hxp⟩:=mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨p,mem_iUnion.mpr ⟨(Finset.mem_filter.mp hpF).1,hxp⟩⟩
  have hSpread':DiscreteSpread B N F (spreadBeta (k*m) B M) (δ^(-ε)):=by
    intro T hT ℓ hSing
    refine (actual_spread_subfamily hD hB gaps hg hmono N ℓ U hUpos T hT hSing).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have h1:spreadConst (k*m) B M/(μ U).toReal≤ spreadConst (k*m) B M/(τ/(J:ℝ)):=
      div_le_div_of_nonneg_left (by unfold spreadConst;positivity) (div_pos hτ hJR) hUreal.le
    refine h1.trans ?_
    convert hSpread using 1
    change spreadConst (k*m) B M/(τ/(J:ℝ))=spreadConst (k*m) B M*(J:ℝ)/τ
    field_simp [hτ.ne',hJR.ne']
  let P:=centersOf δ (sourceBin σ (B*N) v)
  let a:=dyScale (v+1)
  have ha:0<a:=dyScale_pos _
  have hPunit:∀p∈P,p∈unitCube (k+m):=source_bin_centers_unit σ hσ _ _
  have hPsep:Separated P δ:=centersOf_separated hδ _
  -- Extract a witness from the selected positive-mass event.
  obtain ⟨θ,hθU⟩:=nonempty_of_measure_ne_zero hUpos.ne'
  obtain ⟨W,hW,hCap⟩:=hθU
  have hCounts:=actual_bin_capture_counts σ hσ (B*N) v θ W
  have hQa:a₀≤2*a*(((selectedCapturedCells σ (B*N) v θ W).card:ℝ)):=
    hCap.trans hCounts.1
  have hQsub:selectedCapturedCells σ (B*N) v θ W⊆sourceBin σ (B*N) v:=Finset.filter_subset _ _
  have hAP:a₀/2≤ a*(P.card:ℝ):=by
    unfold P
    rw [centersOf_card hδ]
    have H:(selectedCapturedCells σ (B*N) v θ W).card≤(sourceBin σ (B*N) v).card:=Finset.card_le_card hQsub
    have H':((selectedCapturedCells σ (B*N) v θ W).card:ℝ)≤(sourceBin σ (B*N) v).card:=by exact_mod_cast H
    nlinarith [mul_le_mul_of_nonneg_left H' ha.le]
  have hP:P.Nonempty:=by
    apply Finset.card_pos.mp
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero,Nat.cast_zero,mul_zero] at hAP
    linarith
  have hPF:DiscreteFrostman P δ t (δ^(-ε)):=by
    intro x r hr
    have H:=real_source_bin_count_ball σ (B*N) v t C hC hFrost x hr
    change a*(((P.filter fun p=>p∈ball x r).card:ℝ))≤ C.toReal*(2*r)^(t:ℝ) at H
    have hr0:0<r:=hδ.trans_le hr
    have h1:(2*r)^(t:ℝ)= (2:ℝ)^(t:ℝ)*r^(t:ℝ):=Real.mul_rpow (by norm_num) hr0.le
    rw [h1] at H
    have hFac:2*C.toReal*(2:ℝ)^(t:ℝ)/a₀≤ δ^(-ε):=by
      convert hSpatial using 1
      unfold a₀
      field_simp [hτ.ne',hJR.ne'] <;> ring
      change C.toReal*4=C.toReal*τ*τ⁻¹*4
      rw [mul_assoc C.toReal τ τ⁻¹,mul_inv_cancel₀ hτ.ne',mul_one]
    have hCoeff:0≤2*C.toReal*(2:ℝ)^(t:ℝ)/a₀:=by positivity
    have hRpow:0≤r^(t:ℝ):=Real.rpow_nonneg hr0.le _
    have hPnon:0≤(P.card:ℝ):=Nat.cast_nonneg _
    have hComp: C.toReal*(2:ℝ)^(t:ℝ)≤(2*C.toReal*(2:ℝ)^(t:ℝ)/a₀)*(a*(P.card:ℝ)):=by
      have HH:=mul_le_mul_of_nonneg_left hAP hCoeff
      convert HH using 1
      field_simp [ha₀.ne'] <;> ring
    apply (mul_le_mul_iff_of_pos_left ha).mp
    calc
      _≤ C.toReal*((2:ℝ)^(t:ℝ)*r^(t:ℝ)):=H
      _≤((2*C.toReal*(2:ℝ)^(t:ℝ)/a₀)*(a*(P.card:ℝ)))*r^(t:ℝ):=by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right hComp hRpow
      _≤_:=by
        have HH:=mul_le_mul_of_nonneg_right hFac (mul_nonneg (mul_nonneg ha.le hPnon) hRpow)
        convert HH using 1 <;> ring
  obtain ⟨g,hgF,hGood⟩:=hProj F hF hFunit hSpread' P hP hPunit hPsep hPF
  have hgPos:0<μ (baseCell (2^B) N g∩U):=(Finset.mem_filter.mp hgF).2
  obtain ⟨φ,hφg,hφU⟩:=nonempty_of_measure_ne_zero hgPos.ne'
  have hφUnit:φ∈unitCube (k*m):=hFunit (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hgF,hφg⟩⟩)
  obtain ⟨V,hV,hCapV⟩:=hφU
  let Q:=centersOf δ (selectedCapturedCells σ (B*N) v φ V)
  have hQP:Q⊆P:=Finset.image_subset_image (Finset.filter_subset _ _)
  have hCv:=actual_bin_capture_counts σ hσ (B*N) v φ V
  have hVQ:a₀≤2*a*(Q.card:ℝ):=by
    unfold Q
    rw [centersOf_card hδ]
    exact hCapV.trans hCv.1
  have hPa:a*(P.card:ℝ)≤1:=by unfold P;rw [centersOf_card hδ];exact hCv.2
  have hFrac':δ^ε≤ a₀/2:=by convert hFrac using 1;unfold a₀;field_simp [hJR.ne'];ring
  have hQC:δ^ε*(P.card:ℝ)≤(Q.card:ℝ):=by
    apply (mul_le_mul_iff_of_pos_left ha).mp
    have H1:=mul_le_mul_of_nonneg_right hFrac' (mul_nonneg ha.le (Nat.cast_nonneg P.card))
    have H2:=mul_le_mul_of_nonneg_left hPa (div_nonneg ha₀.le (by norm_num:0≤(2:ℝ)))
    nlinarith
  have hLower:=hGood φ hφg Q hQP hQC
  have hUpper0:=actual_projected_selected_bound σ hσ (B*N) v φ hφUnit V
  have hUpper1:(projectionCoverCount δ (Q.image (coordinateProjection φ)):ℝ)≤
    (V.card:ℝ)*((2*(m+2)+1:ℕ):ℝ)^k:=by exact_mod_cast hUpper0
  have hUpper2:=mul_le_mul_of_nonneg_right hV (by positivity:0≤((2*(m+2)+1:ℕ):ℝ)^k)
  exact not_le_of_gt hContr (hLower.trans (hUpper1.trans (hUpper2.trans_eq (by unfold baseScale;ring))))

end
end R339.Actual

end

/-! ## R339.BorelCantelli -/

@[expose] public section

/-!
# R339 Section 5: Excluding Bad Projections via Borel–Cantelli & Mass Binning

Formalizes Section 5 of Peng–Tang–Zheng
(*Universal Projection Directions of Upper Box Dimension Zero*):
- Dyadic cover count bound: `∑_{j ≥ J} n_j * 2^{-j u} < 1` implies `n_j ≤ 2^{j u}`;
- Tail-mass pigeonhole: if `m ≤ ∑_{j ≥ J} p_j` and `∑_{j ≥ J} j^{-2} < m`,
  then some `j ≥ J` satisfies `p_j ≥ j^{-2}`;
- Mass-binning & Frostman cardinality bounds:
  `|P_θ| ≥ (c_d / 2) * j^{-3} * |P|` and `|P ∩ B(x,r)| ≤ (2 C_σ / c_d) * j^3 * r^t * |P|`;
- Contradiction between CSWZ lower bound `c_1 * δ^{(u+t)/2}` and upper bound `C_2 * δ^{-u}`;
- Borel–Cantelli nullity of `limsup G_j` when `μ(G_j) ≤ j^{-2}` for all large `j`.
-/

namespace R339

open Filter MeasureTheory

noncomputable section

/-- Dyadic cover cardinality bound (Section 5, Eq. (5.1)):
if `n_j ≥ 0` for all `j` and `∑' k, n (J + k) * 2^{-((J + k) : ℝ) * u} < 1`
(summable), then for every `j ≥ J`, `n j ≤ 2^{j * u}`. -/
lemma dyadic_cover_count_le {n : ℕ → ℝ} {u : ℝ} {J : ℕ}
    (hn : ∀ j, 0 ≤ n j)
    (hsumm : Summable (fun k : ℕ => n (J + k) * (2 : ℝ) ^ (-((J + k : ℕ) : ℝ) * u)))
    (hsum_lt : (∑' k : ℕ, n (J + k) * (2 : ℝ) ^ (-((J + k : ℕ) : ℝ) * u)) < 1)
    {j : ℕ} (hj : J ≤ j) :
    n j ≤ (2 : ℝ) ^ ((j : ℝ) * u) := by
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ n (J + k) * (2 : ℝ) ^ (-((J + k : ℕ) : ℝ) * u) := by
    intro k
    exact mul_nonneg (hn _) (Real.rpow_nonneg (by norm_num) _)
  have hle_sum : n j * (2 : ℝ) ^ (-(j : ℝ) * u) ≤
      ∑' k : ℕ, n (J + k) * (2 : ℝ) ^ (-((J + k : ℕ) : ℝ) * u) := by
    have hk : J + (j - J) = j := Nat.add_sub_of_le hj
    have h := hsumm.le_tsum (j - J) (fun k _ => hterm_nonneg k)
    simpa [hk] using h
  have hlt1 : n j * (2 : ℝ) ^ (-(j : ℝ) * u) ≤ 1 := le_of_lt (lt_of_le_of_lt hle_sum hsum_lt)
  have hpow_pos : 0 < (2 : ℝ) ^ ((j : ℝ) * u) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hlt1 (le_of_lt hpow_pos)
  rw [mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_mul, neg_add_cancel,
    Real.rpow_zero, mul_one, one_mul] at hmul
  exact hmul

/-- Tail-mass pigeonhole (Section 5): if `m ≤ ∑' k, p (J + k)` and
`∑' k, ((J + k : ℕ) : ℝ)^(-2) < m`, then there exists `j ≥ J` such that
`((j : ℝ) ^ 2)⁻¹ ≤ p j`. -/
lemma exists_scale_capturing_inv_sq_mass {p : ℕ → ℝ} {m : ℝ} {J : ℕ}
    (hp_summ : Summable (fun k : ℕ => p (J + k)))
    (hinv_summ : Summable (fun k : ℕ => (((J + k : ℕ) : ℝ) ^ 2)⁻¹))
    (hm_le : m ≤ ∑' k : ℕ, p (J + k))
    (htail_lt : (∑' k : ℕ, (((J + k : ℕ) : ℝ) ^ 2)⁻¹) < m) :
    ∃ j ≥ J, (((j : ℝ) ^ 2)⁻¹) ≤ p j := by
  by_contra hall
  push_neg at hall
  have hsum_le : (∑' k : ℕ, p (J + k)) ≤ ∑' k : ℕ, (((J + k : ℕ) : ℝ) ^ 2)⁻¹ := by
    apply hp_summ.tsum_le_tsum _ hinv_summ
    intro k
    exact le_of_lt (hall (J + k) (Nat.le_add_right J k))
  linarith

/-- Mass-binning lower bound on `|P_θ|` relative to `|P|` (Section 5, Eq. (5.2)):
if `|P| ≤ 1 / a` and `c_d * j^{-3} ≤ 2 * a * |P_θ|` (with `a > 0`), then
`(c_d / 2) * j^{-3} * |P| ≤ |P_θ|`. -/
lemma mass_bin_subset_fraction {cardP cardPθ a cd jinv3 : ℝ}
    (ha : 0 < a) (hcd : 0 ≤ cd) (hj : 0 ≤ jinv3)
    (hP_ub : cardP ≤ 1 / a)
    (hPθ_lb : cd * jinv3 ≤ 2 * a * cardPθ) :
    (cd / 2) * jinv3 * cardP ≤ cardPθ := by
  have h1 : cd * jinv3 / (2 * a) ≤ cardPθ := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h2 : (cd / 2) * jinv3 * cardP ≤ (cd / 2) * jinv3 * (1 / a) :=
    mul_le_mul_of_nonneg_left hP_ub (mul_nonneg (by linarith) hj)
  have h3 : (cd / 2) * jinv3 * (1 / a) = cd * jinv3 / (2 * a) := by
    field_simp [ne_of_gt ha]
  linarith

/-- Mass-binning Frostman spatial estimate (Section 5, Eq. (5.2)–(5.3)):
if `c_d / (2 * a * j^3) ≤ |P|` and `a * |P ∩ B| ≤ C_σ * r^t` (with `a, c_d, j^3 > 0`),
then `|P ∩ B| ≤ (2 * C_σ / c_d) * j^3 * r^t * |P|`. -/
lemma mass_bin_frostman_bound {cardP cardPB a cd Cσ rt j3 : ℝ}
    (ha : 0 < a) (hcd : 0 < cd) (hj3 : 0 < j3) (hCσrt : 0 ≤ Cσ * rt)
    (hP_lb : cd / (2 * a * j3) ≤ cardP)
    (hPB_ub : a * cardPB ≤ Cσ * rt) :
    cardPB ≤ (2 * Cσ / cd) * j3 * rt * cardP := by
  have hPB_div : cardPB ≤ Cσ * rt / a := by
    rw [le_div_iff₀ ha]
    linarith
  have hmul : (2 * Cσ / cd) * j3 * rt * (cd / (2 * a * j3)) ≤
      (2 * Cσ / cd) * j3 * rt * cardP := by
    have hcoeff : 0 ≤ (2 * Cσ / cd) * j3 * rt := by
      have hrewrite : (2 * Cσ / cd) * j3 * rt = (2 * j3 / cd) * (Cσ * rt) := by ring
      rw [hrewrite]
      exact mul_nonneg (div_nonneg (by linarith) (le_of_lt hcd)) hCσrt
    exact mul_le_mul_of_nonneg_left hP_lb hcoeff
  have hcancel : (2 * Cσ / cd) * j3 * rt * (cd / (2 * a * j3)) = Cσ * rt / a := by
    field_simp [ne_of_gt ha, ne_of_gt hcd, ne_of_gt hj3] <;> ring
  linarith

/-- Contradiction at large scale `j` between the CSWZ lower bound
`c_1 * 2^{j * (u + t) / 2}` and the bad-projection upper bound
`C_2 * 2^{j * u}` whenever `u < t` and `c_1 > 0`. -/
theorem cswz_projection_contradiction {u t c1 C2 : ℝ}
    (hut : u < t) (hc1 : 0 < c1) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j →
      C2 * (2 : ℝ) ^ ((j : ℝ) * u) < c1 * (2 : ℝ) ^ ((j : ℝ) * ((u + t) / 2)) := by
  have hgap : 0 < (t - u) / 2 := by linarith
  have hbase : 1 < (2 : ℝ) ^ ((t - u) / 2) := Real.one_lt_rpow (by norm_num) hgap
  have htend : Tendsto (fun j : ℕ => ((2 : ℝ) ^ ((t - u) / 2)) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hbase
  rw [tendsto_atTop_atTop] at htend
  obtain ⟨J, hJ⟩ := htend (C2 / c1 + 1)
  refine ⟨J, fun j hj => ?_⟩
  have h1 : C2 / c1 < ((2 : ℝ) ^ ((t - u) / 2)) ^ j := by linarith [hJ j hj]
  have hpow_eq : ((2 : ℝ) ^ ((t - u) / 2)) ^ j = (2 : ℝ) ^ ((j : ℝ) * ((t - u) / 2)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
  rw [hpow_eq] at h1
  have h2 : C2 < c1 * (2 : ℝ) ^ ((j : ℝ) * ((t - u) / 2)) := by
    have hmul' := (div_lt_iff₀ hc1).mp h1
    linarith
  have hpos_u : 0 < (2 : ℝ) ^ ((j : ℝ) * u) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_lt_mul_of_pos_right h2 hpos_u
  have hexp : (2 : ℝ) ^ ((j : ℝ) * ((t - u) / 2)) * (2 : ℝ) ^ ((j : ℝ) * u) =
      (2 : ℝ) ^ ((j : ℝ) * ((u + t) / 2)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  calc
    C2 * (2 : ℝ) ^ ((j : ℝ) * u)
        < c1 * (2 : ℝ) ^ ((j : ℝ) * ((t - u) / 2)) * (2 : ℝ) ^ ((j : ℝ) * u) := hmul
    _ = c1 * ((2 : ℝ) ^ ((j : ℝ) * ((t - u) / 2)) * (2 : ℝ) ^ ((j : ℝ) * u)) := mul_assoc _ _ _
    _ = c1 * (2 : ℝ) ^ ((j : ℝ) * ((u + t) / 2)) := by rw [hexp]

/-- First Borel–Cantelli criterion for `G_j`: for a finite measure `μ`, if
`μ (G_j) ≤ (j^2)⁻¹` for all sufficiently large `j`, then `μ (limsup G_j atTop) = 0`. -/
theorem bad_projections_limsup_null {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (G : ℕ → Set Ω)
    (hG : ∀ᶠ j : ℕ in atTop, μ (G j) ≤ ENNReal.ofReal (((j : ℝ) ^ 2)⁻¹)) :
    μ (Filter.limsup G atTop) = 0 := by
  apply measure_limsup_atTop_eq_zero
  rw [eventually_atTop] at hG
  obtain ⟨J, hJ⟩ := hG
  have hreal_summ : Summable (fun j : ℕ => (((j : ℝ) ^ 2)⁻¹)) :=
    Real.summable_nat_pow_inv.mpr (by norm_num)
  have hterm_le : ∀ j : ℕ, μ (G j) ≤
      (if j < J then μ (G j) else 0) + ENNReal.ofReal (((j : ℝ) ^ 2)⁻¹) := by
    intro j
    by_cases hj : j < J
    · simp only [hj, ↓reduceIte]; exact le_self_add
    · simp only [hj, ↓reduceIte, zero_add]
      exact hJ j (Nat.le_of_not_lt hj)
  have hsum_le : (∑' j : ℕ, μ (G j)) ≤
      (∑' j : ℕ, (if j < J then μ (G j) else 0)) +
      (∑' j : ℕ, ENNReal.ofReal (((j : ℝ) ^ 2)⁻¹)) := by
    rw [← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum hterm_le
  have hhead_ne_top : (∑' j : ℕ, (if j < J then μ (G j) else 0)) ≠ ⊤ := by
    rw [tsum_eq_sum (s := Finset.range J) (fun j hj => by
      simp [Finset.mem_range] at hj
      simp [Nat.not_lt.mpr hj])]
    exact ENNReal.sum_ne_top.mpr (fun j _ => by
      split_ifs
      · exact measure_ne_top μ (G j)
      · exact ENNReal.zero_ne_top)
  have htail_ne_top : (∑' j : ℕ, ENNReal.ofReal (((j : ℝ) ^ 2)⁻¹)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hreal_summ]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hhead_ne_top, htail_ne_top⟩) hsum_le

end

end R339

end

/-! ## R339.ActualThresholdSchedule -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

abbrev RationalPair (k:ℕ):= {p:ℚ×ℚ // 0<p.1 ∧ p.1<p.2 ∧ p.2<(k:ℚ)}
def rationalPairDefault {k:ℕ}(hk:0<k):RationalPair k:=
  ⟨(1/4,1/2),by norm_num; exact lt_of_lt_of_le (by norm_num: (1/2:ℚ)<1) (by exact_mod_cast hk)⟩
def pairEnum {k:ℕ}(hk:0<k)(i:ℕ):RationalPair k:=
  ((Encodable.decode i : Option (RationalPair k))).getD (rationalPairDefault hk)
lemma pairEnum_surjective {k:ℕ}(hk:0<k):Function.Surjective (pairEnum hk):=by
  intro p
  refine ⟨Encodable.encode p,?_⟩
  simp [pairEnum,Encodable.encodek]

lemma baseScale_rpow_two (B N:ℕ)(s:ℝ):
    (baseScale B N)^s=(2:ℝ)^(-((B*N:ℕ):ℝ)*s):=by
  unfold baseScale dyScale
  rw [inv_pow,←Real.rpow_natCast,←Real.rpow_neg (by norm_num:0≤(2:ℝ)),←Real.rpow_mul (by norm_num:0≤(2:ℝ))]
lemma spreadConst_ge_one {D B M:ℕ}(hD:0<D)(hB:0<B):1≤ spreadConst D B M:=by
  unfold spreadConst
  exact Real.one_le_rpow (by norm_num) (mul_nonneg (spreadBeta_pos hD hB).le (Nat.cast_nonneg _))

lemma actual_exponential_absorb {B:ℕ}(hB:0<B){ε A:ℝ}(hε:0<ε)(hA:0≤A):
    ∀ᶠN:ℕ in atTop,A*((N:ℝ)+1)^10≤(baseScale B N)^(-ε):=by
  have hb:0<(B:ℝ)*ε:=mul_pos (by exact_mod_cast hB) hε
  obtain ⟨J,hJ⟩:=exists_threshold_exponential_domination (ε:=(B:ℝ)*ε) (A:=A*2^10) hb
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop (1:ℕ)] with N hN hN1
  have hNr:1≤(N:ℝ):=by exact_mod_cast hN1
  have H:=hJ N hN
  rw [baseScale_rpow_two]
  push_cast
  have he: -((B:ℝ)*(N:ℝ))*(-ε)=(N:ℝ)*((B:ℝ)*ε):=by ring
  rw [he]
  refine (show A*((N:ℝ)+1)^10≤A*2^10*(N:ℝ)^10 from ?_).trans H
  rw [mul_assoc,←mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) hA

lemma actual_projected_growth {B:ℕ}(hB:0<B){u t η c C:ℝ}(hGap:u<t-η)(hc:0<c):
    ∀ᶠN:ℕ in atTop,C*(baseScale B N)^(-u)<c*(baseScale B N)^(η-t):=by
  have hBu:(B:ℝ)*u<(B:ℝ)*(t-η):=mul_lt_mul_of_pos_left hGap (by exact_mod_cast hB)
  -- Use the proven ordinary exponential separation with midpoint
  -- chosen so its upper exponent is B(t−η).
  obtain ⟨J,hJ⟩:=cswz_projection_contradiction (u:=(B:ℝ)*u)
    (t:=2*((B:ℝ)*(t-η))-(B:ℝ)*u) (by linarith) hc (C2:=C)
  filter_upwards [eventually_ge_atTop J] with N hN
  have H:=hJ N hN
  simp_rw [baseScale_rpow_two]
  push_cast
  have e1: -((B:ℝ)*(N:ℝ))*(-u)=(N:ℝ)*((B:ℝ)*u):=by ring
  have e2: -((B:ℝ)*(N:ℝ))*(η-t)=(N:ℝ)*(((B:ℝ)*u+(2*((B:ℝ)*(t-η))-(B:ℝ)*u))/2):=by ring
  rw [e1,e2]
  exact H

/-- Strict threshold tiling with stages increasing only after all
finitely many required asymptotic inequalities become valid. -/
def thresholdSeq (L:ℕ→ℕ):ℕ→ℕ
  | 0 => max 1 (L 0)
  | a+1=>max (thresholdSeq L a+1) (L (a+1))
lemma thresholdSeq_strict (L:ℕ→ℕ):StrictMono (thresholdSeq L):=by
  apply strictMono_nat_of_lt_succ
  intro a
  exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)
lemma thresholdSeq_le (L:ℕ→ℕ)(a:ℕ):L a≤thresholdSeq L a:=by
  cases a <;> exact le_max_right _ _
def stageCount (L:ℕ→ℕ)(N:ℕ):ℕ:=prefixCount (thresholdSeq L) (thresholdSeq_strict L) N
lemma stageCount_mono (L:ℕ→ℕ):Monotone (stageCount L):=by
  intro i j hij
  unfold stageCount
  apply Nat.find_min'
  exact hij.trans_lt (prefixCount_spec (thresholdSeq L) (thresholdSeq_strict L) j)
lemma stageCount_top (L:ℕ→ℕ):Tendsto (stageCount L) atTop atTop:=by
  rw [tendsto_atTop_atTop]
  intro i
  refine ⟨thresholdSeq L i,fun N hN=>?_⟩
  apply le_of_not_gt
  intro h
  have H:=prefixCount_spec (thresholdSeq L) (thresholdSeq_strict L) N
  exact not_le_of_gt H ((thresholdSeq_strict L).monotone h.le |>.trans hN)
def gapSchedule (B:ℕ)(L:ℕ→ℕ)(j:ℕ):ℕ:=max 1 (stageCount L (j/B))
lemma gapSchedule_pos (B:ℕ)(L:ℕ→ℕ)(j:ℕ):1≤gapSchedule B L j:=le_max_left _ _
lemma gapSchedule_mono (B:ℕ)(L:ℕ→ℕ):Monotone (gapSchedule B L):=fun i j h=>
  max_le_max le_rfl (stageCount_mono L (Nat.div_le_div_right h))
lemma gapSchedule_top {B:ℕ}(hB:0<B)(L:ℕ→ℕ):Tendsto (gapSchedule B L) atTop atTop:=by
  apply tendsto_atTop_mono (fun j=>le_max_right 1 (stageCount L (j/B)))
  apply (stageCount_top L).comp
  rw [tendsto_atTop_atTop]
  intro N
  refine ⟨N*B,fun j hj=>?_⟩
  exact (Nat.le_div_iff_mul_le hB).mpr hj
lemma stageCount_threshold {L:ℕ→ℕ}{N:ℕ}(h:0< stageCount L N):
    L (stageCount L N-1)≤N:=by
  refine (thresholdSeq_le L _).trans ?_
  exact prefixCount_inside (thresholdSeq L) (thresholdSeq_strict L) N _ (Nat.sub_lt h (by norm_num))
lemma gapSchedule_base {B:ℕ}(hB:0<B)(L:ℕ→ℕ)(N:ℕ):
    gapSchedule B L (B*N)=max 1 (stageCount L N):=by
  unfold gapSchedule; rw [Nat.mul_div_cancel_left _ hB]

end
end R339.Actual

end

/-! ## R339.ActualExclusionBudgets -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

def binNumber (d B N:ℕ):ℕ:=(d+2)*(B*N)
def binSlope (d B:ℕ):ℝ:=((d+2:ℕ):ℝ)*(B:ℝ)
lemma binNumber_cast (d B N:ℕ):(binNumber d B N:ℝ)=binSlope d B*(N:ℝ):=by unfold binNumber binSlope;push_cast;ring
lemma binNumber_pos {d B N:ℕ}(hB:0<B)(hN:0<N):0<binNumber d B N:=by unfold binNumber;positivity

lemma actual_loss_bound {d B:ℕ}(hB:0<B):
    ∀ᶠ N:ℕ in atTop,(sourceCells d (B*N)).card*dyScale (binNumber d B N)≤ captureThreshold N/2:=by
  have hT:Tendsto (fun N:ℕ=>((3:ℝ)^d)*((N:ℝ)^2*(((2:ℝ)⁻¹)^(2*B))^N)) atTop (nhds 0):=by
    have hQ:((2:ℝ)⁻¹)^(2*B)<1:=pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    simpa only [mul_zero] using (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity) hQ).const_mul ((3:ℝ)^d)
  filter_upwards [eventually_ge_atTop (1:ℕ),hT.eventually (Iio_mem_nhds (by norm_num:0<(1/2:ℝ)))] with N hN hLoss
  have hNr:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hCard:(sourceCells d (B*N)).card≤(3:ℝ)^d*((2:ℝ)^(B*N))^d:=by exact_mod_cast sourceCells_card d (B*N)
  have hEq:((2:ℝ)^(B*N))^d*dyScale (binNumber d B N)=(((2:ℝ)⁻¹)^(2*B))^N:=by
    unfold binNumber dyScale
    rw [Nat.add_mul,pow_add,←pow_mul]
    have he:d*(B*N)=B*N*d:=by ring
    rw [he,inv_pow,←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    rw [←Nat.mul_assoc,pow_mul]
  have hUp:(sourceCells d (B*N)).card*dyScale (binNumber d B N)≤(3:ℝ)^d*(((2:ℝ)⁻¹)^(2*B))^N:=by
    refine (mul_le_mul_of_nonneg_right hCard (dyScale_pos _).le).trans_eq ?_
    rw [mul_assoc,hEq]
  unfold captureThreshold
  refine hUp.trans ?_
  rw [show ((N:ℝ)^2)⁻¹/2=(1/2)/((N:ℝ)^2) by ring]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [hLoss]

lemma actual_stage_budgets {D d B M N:ℕ}(hD:0<D)(hB:0<B)(hN:0<N)
    (C:ℝ≥0∞)(t:NNReal)(ε:ℝ)
    (hM1:4*binSlope d B≤(M:ℝ))
    (hM2:4*C.toReal*(2:ℝ)^(t:ℝ)*binSlope d B≤(M:ℝ))
    (hBudget:(M:ℝ)*spreadConst D B M*((N:ℝ)+1)^10≤(baseScale B N)^(-ε)):
    let J:=binNumber d B N
    spreadConst D B M*(J:ℝ)/(captureThreshold N)≤(baseScale B N)^(-ε) ∧
    (baseScale B N)^ε≤ captureThreshold N/(4*(J:ℝ)) ∧
    4*C.toReal*(2:ℝ)^(t:ℝ)*(J:ℝ)/(captureThreshold N)≤(baseScale B N)^(-ε):=by
  dsimp only
  let J:=binNumber d B N
  let C₀:=spreadConst D B M
  let L:=binSlope d B
  let τ:=captureThreshold N
  let δ:=baseScale B N
  have hδ:0<δ:=baseScale_pos _ _
  have hτ:0<τ:=by unfold τ captureThreshold;positivity
  have hC₀:1≤C₀:=spreadConst_ge_one hD hB
  have hC₀n:0≤C₀:=by linarith
  have hNr:0<(N:ℝ):=by exact_mod_cast hN
  have hJr:0<(J:ℝ):=by exact_mod_cast binNumber_pos (d:=d) hB hN
  have hL:0<L:=by unfold L binSlope;positivity
  have hPow:(N:ℝ)^3≤((N:ℝ)+1)^10:=
    (pow_le_pow_left₀ hNr.le (by linarith) 3).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have he:(J:ℝ)/τ=L*(N:ℝ)^3:=by
    unfold J L τ captureThreshold
    rw [binNumber_cast,div_inv_eq_mul]
    ring
  have hM:0≤(M:ℝ):=Nat.cast_nonneg _
  have hFirst:C₀*(J:ℝ)/τ≤ δ^(-ε):=by
    rw [mul_div_assoc,he]
    refine (show C₀*(L*(N:ℝ)^3)≤(M:ℝ)*C₀*((N:ℝ)+1)^10 from ?_).trans hBudget
    have H:L≤(M:ℝ):=by linarith
    have H1:=mul_le_mul H hPow (by positivity) hM
    nlinarith [mul_le_mul_of_nonneg_left H1 hC₀n]
  have hFull:4*(J:ℝ)/τ≤ δ^(-ε):=by
    rw [mul_div_assoc,he]
    refine (show 4*(L*(N:ℝ)^3)≤(M:ℝ)*C₀*((N:ℝ)+1)^10 from ?_).trans hBudget
    have H:=mul_le_mul hM1 hPow (by positivity) hM
    have H2:(M:ℝ)*((N:ℝ)+1)^10≤(M:ℝ)*C₀*((N:ℝ)+1)^10:=by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM hC₀) (by positivity)
    linarith [H.trans H2]
  have hSecond:δ^ε≤τ/(4*(J:ℝ)):=by
    have hP:0<δ^ε:=Real.rpow_pos_of_pos hδ _
    have hR:0<4*(J:ℝ)/τ:=div_pos (by positivity) hτ
    rw [Real.rpow_neg hδ.le] at hFull
    have H:((δ^ε)⁻¹)⁻¹≤(4*(J:ℝ)/τ)⁻¹:=(inv_le_inv₀ (inv_pos.mpr hP) hR).mpr hFull
    rw [inv_inv,inv_div] at H
    exact H
  have hThird:4*C.toReal*(2:ℝ)^(t:ℝ)*(J:ℝ)/τ≤ δ^(-ε):=by
    rw [mul_div_assoc,he]
    refine (show 4*C.toReal*(2:ℝ)^(t:ℝ)*(L*(N:ℝ)^3)≤(M:ℝ)*C₀*((N:ℝ)+1)^10 from ?_).trans hBudget
    have H:=mul_le_mul hM2 hPow (by positivity) hM
    have H2:(M:ℝ)*((N:ℝ)+1)^10≤(M:ℝ)*C₀*((N:ℝ)+1)^10:=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM hC₀) (by positivity)
    nlinarith [H.trans H2]
  exact ⟨hFirst,hSecond,hThird⟩
end
end R339.Actual

end

/-! ## R339.ActualUniversalLaw -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

def pairU {k:ℕ}(p:RationalPair k):NNReal:=Real.toNNReal (p.val.1:ℝ)
def pairT {k:ℕ}(p:RationalPair k):NNReal:=Real.toNNReal (p.val.2:ℝ)
lemma pairU_coe {k:ℕ}(p:RationalPair k):((pairU p:NNReal):ℝ)=(p.val.1:ℝ):=Real.coe_toNNReal _ (by exact_mod_cast p.property.1.le)
lemma pairT_coe {k:ℕ}(p:RationalPair k):((pairT p:NNReal):ℝ)=(p.val.2:ℝ):=Real.coe_toNNReal _ (by exact_mod_cast (p.property.1.trans p.property.2.1).le)
lemma pairU_pos {k:ℕ}(p:RationalPair k):0<(pairU p:ℝ):=by rw [pairU_coe];exact_mod_cast p.property.1
lemma pairUT_lt {k:ℕ}(p:RationalPair k):(pairU p:ℝ)<(pairT p:ℝ):=by rw [pairU_coe,pairT_coe];exact_mod_cast p.property.2.1
lemma pairTk_lt {k:ℕ}(p:RationalPair k):(pairT p:ℝ)<(k:ℝ):=by rw [pairT_coe];exact_mod_cast p.property.2.2

def LawPairProperty (k m B:ℕ)(gaps:ℕ→ℕ):Prop:=
  ∀p:RationalPair k,∀σ:Measure (Param (k+m)),IsProbabilityMeasure σ→
    σ (unitCube (k+m))ᶜ=0→Frostman σ (pairT p)→
    ∀ᵐ θ∂(digitLaw (2^B) (fun a=>activeLevel B gaps (a+1))),
      (pairU p:ℝ≥0∞)≤ lowerMeasureDim (σ.map (coordinateProjection θ))

/-- Complete actual construction and all unit-cube Frostman sources.
The sole deep external dependency is the explicitly named finite-scale
CSWZ proposition, never asserted by axiom. All geometric, probabilistic,
measurable, countable and asymptotic bridges of the PTZ construction
have genuine proofs in the preceding modules. -/
theorem actual_universal_digit_law_of_CSWWZ {k m B:ℕ}(hk:0 < k)(hm:0 < m)(hB:3 ≤ B)
    (hExternal:CSWZDiscreteInput B k m):
    ∃gaps:ℕ→ℕ,(∀j,1 ≤ gaps j)∧Monotone gaps∧Tendsto gaps atTop atTop∧LawPairProperty k m B gaps:=by
  let D:=k*m
  have hD:0<D:=Nat.mul_pos hk hm
  let u:ℕ→NNReal:=fun i=>pairU (pairEnum hk i)
  let t:ℕ→NNReal:=fun i=>pairT (pairEnum hk i)
  let η:ℕ→ℝ:=fun i=>((t i:ℝ)-(u i:ℝ))/2
  have hη:∀i,0<η i:=fun i=>div_pos (sub_pos.mpr (pairUT_lt _)) (by norm_num)
  have hInput:∀M i:ℕ,∃ε c:ℝ,∃J:ℕ,0<ε∧0<c∧
      ∀N≥J,FiniteProjectionAt B k m N (spreadBeta D B M) ε c (t i) (η i):=by
    intro M i
    exact hExternal (spreadBeta D B M) (t i) (η i) (spreadBeta_pos hD (by omega))
      ((pairU_pos (pairEnum hk i)).trans (pairUT_lt _)) (pairTk_lt _) (hη i)
  choose ε c Jmin hε hc hProj using hInput
  let K:ℝ:=((2*(m+2)+1:ℕ):ℝ)^k
  have hΘ:∀a:ℕ,∃L:ℕ,∀N≥L,∀i∈Finset.range (a+1),
    Jmin (a+1) i≤N ∧ ((a+1:ℕ):ℝ)*spreadConst D B (a+1)*((N:ℝ)+1)^10≤(baseScale B N)^(-ε (a+1) i)∧
      K*(baseScale B N)^(-(u i:ℝ))<c (a+1) i*(baseScale B N)^(η i-(t i:ℝ)):=by
    intro a
    apply eventually_atTop.mp
    apply (eventually_all_finset (Finset.range (a+1))).mpr
    intro i hi
    have h1:=eventually_ge_atTop (Jmin (a+1) i)
    have h2:=actual_exponential_absorb (by omega:0<B) (hε (a+1) i)
      (A:=((a+1:ℕ):ℝ)*spreadConst D B (a+1)) (by unfold spreadConst;positivity)
    have h3:=actual_projected_growth (by omega:0<B) (u:=(u i:ℝ)) (t:=(t i:ℝ)) (η:=η i)
      (C:=K) (by unfold η;linarith [pairUT_lt (pairEnum hk i)]) (hc (a+1) i)
    exact h1.and (h2.and h3)
  choose L hL using hΘ
  let gaps:=gapSchedule B L
  have hg:∀j,1 ≤ gaps j:=gapSchedule_pos B L
  have hmono:Monotone gaps:=gapSchedule_mono B L
  have hTop:Tendsto gaps atTop atTop:=gapSchedule_top (by omega:0<B) L
  refine ⟨gaps,hg,hmono,hTop,?_⟩
  intro p σ hInst hσ hFrost
  letI:IsProbabilityMeasure σ:=hInst
  obtain ⟨C,hC,hFrost⟩:=hFrost
  obtain ⟨i,hi⟩:=pairEnum_surjective hk p
  have hUi:u i=pairU p:=by unfold u;rw [hi]
  have hTi:t i=pairT p:=by unfold t;rw [hi]
  choose M₀ hM₀ using exists_nat_ge (max (4*binSlope (k+m) B) (4*C.toReal*(2:ℝ)^(pairT p:ℝ)*binSlope (k+m) B))
  have hStages:∀ᶠ N:ℕ in atTop,max (i+1) M₀≤ stageCount L N:=(stageCount_top L).eventually_ge_atTop _
  apply actual_badLimsup_receiver (by omega:0<B)
  filter_upwards [hStages,eventually_ge_atTop (1:ℕ),actual_loss_bound (d:=k+m) (by omega:0<B)] with N hStage hN hLoss
  let M:=stageCount L N
  have hM:0<M:=by unfold M;omega
  have hMGap:gaps (B*N)=M:=by
    unfold gaps
    rw [gapSchedule_base (by omega:0<B)]
    exact max_eq_right (by omega:1≤M)
  have hMN:L (M-1)≤N:=stageCount_threshold hM
  have hI:i∈Finset.range ((M-1)+1):=by apply Finset.mem_range.mpr;omega
  have H:=hL (M-1) N hMN i hI
  rw [Nat.sub_add_cancel (by omega:1≤M),hUi,hTi] at H
  have hMreal:(M₀:ℝ)≤(M:ℝ):=by exact_mod_cast (show M₀≤M by omega)
  have hM1:4*binSlope (k+m) B≤(M:ℝ):=(le_max_left _ _).trans (hM₀.trans hMreal)
  have hM2:4*C.toReal*(2:ℝ)^(pairT p:ℝ)*binSlope (k+m) B≤(M:ℝ):=(le_max_right _ _).trans (hM₀.trans hMreal)
  have hBudgets:=actual_stage_budgets hD (by omega:0<B) (by omega:0<N) C (pairT p) (ε M i) hM1 hM2 H.2.1
  dsimp only at hBudgets
  have hFinite:=hProj M i N H.1
  rw [hTi] at hFinite
  have hFinite' : FiniteProjectionAt B k m N (spreadBeta D B (gaps (B*N))) (ε M i) (c M i) (pairT p) (η i):=by
    rw [hMGap]
    exact hFinite
  have h1:spreadConst D B (gaps (B*N))*(binNumber (k+m) B N:ℝ)/(captureThreshold N)≤ (baseScale B N)^(-ε M i):=by
    rw [hMGap]
    exact hBudgets.1
  exact actual_one_scale_exclusion hD hB gaps hg hmono σ hσ (pairU p) (pairT p) C hC hFrost
    N (binNumber (k+m) B N) (by omega:0<N) (binNumber_pos (by omega:0<B) (by omega:0<N))
    (ε M i) (c M i) (η i) hFinite' hLoss h1 hBudgets.2.1 hBudgets.2.2 H.2.2
end
end R339.Actual

end

/-! ## R339.ActualAffineNormalization -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def affineScale {D:ℕ}(a:ℝ)(b:Param D)(x:Param D):Param D:=a•x+b
def affineInv {D:ℕ}(a:ℝ)(b:Param D)(x:Param D):Param D:=a⁻¹•(x-b)
lemma affineScale_dist {D:ℕ}(a:ℝ)(b x y:Param D):
    dist (affineScale a b x) (affineScale a b y)=|a| *dist x y:=by
  rw [affineScale,affineScale,dist_add_right,dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs]
lemma affineScale_lipschitz {D:ℕ}(a:ℝ)(b:Param D):
    LipschitzWith ⟨|a|,abs_nonneg a⟩ (affineScale a b):=by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (affineScale_dist a b x y).le
lemma affineInv_eq_affineScale {D:ℕ}(a:ℝ)(b:Param D):
    affineInv a b=affineScale a⁻¹ (-(a⁻¹•b)):=by
  funext x
  simp [affineInv,affineScale,smul_sub,sub_eq_add_neg]
lemma affineInv_lipschitz {D:ℕ}(a:ℝ)(b:Param D):
    LipschitzWith ⟨|a⁻¹|,abs_nonneg _⟩ (affineInv a b):=by
  rw [affineInv_eq_affineScale]
  exact affineScale_lipschitz _ _
lemma affineInv_leftInverse {D:ℕ}{a:ℝ}(ha:a≠0)(b:Param D):
    Function.LeftInverse (affineInv a b) (affineScale a b):=by
  intro x
  simp [affineScale,affineInv,smul_smul,ha]
lemma affineInv_rightInverse {D:ℕ}{a:ℝ}(ha:a≠0)(b:Param D):
    Function.RightInverse (affineInv a b) (affineScale a b):=by
  intro x
  simp [affineScale,affineInv,smul_sub,smul_smul,ha]
lemma affineScale_preimage_ball {D:ℕ}{a:ℝ}(ha:0<a)(b y:Param D)(r:ℝ):
    affineScale a b ⁻¹' ball y r=ball (affineInv a b y) (r/a):=by
  ext x
  change dist (affineScale a b x) y<r↔dist x (affineInv a b y)<r/a
  have H:dist (affineScale a b x) y=a*dist x (affineInv a b y):=by
    conv_lhs=>rw [←affineInv_rightInverse ha.ne' b y,affineScale_dist,abs_of_pos ha]
  rw [H]
  rw [lt_div_iff₀ ha,mul_comm]

lemma lowerMeasureDim_smul {D:ℕ}(σ:Measure (Param D)){c:ℝ≥0∞}(hc:0<c):
    lowerMeasureDim (c•σ)=lowerMeasureDim σ:=by
  unfold lowerMeasureDim
  have he:∀F:Set (Param D),0<(c•σ) F↔0<σ F:=by
    intro F
    rw [Measure.smul_apply,smul_eq_mul,ENNReal.mul_pos_iff]
    simp [hc]
  simp only [he]

lemma lowerMeasureDim_affine {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](hσ:0<σ univ)
    {a:ℝ}(ha:a≠0)(b:Param D):
    lowerMeasureDim (σ.map (affineScale a b))=lowerMeasureDim σ:=by
  have hg:Measurable (affineScale a b):=(affineScale_lipschitz a b).continuous.measurable
  have hi:Measurable (affineInv a b):=(affineInv_lipschitz a b).continuous.measurable
  have h1:lowerMeasureDim (σ.map (affineScale a b))≤lowerMeasureDim σ:=
    (lowerMeasureDim_nonzero_map_le σ hσ (affineScale a b) (affineScale_lipschitz a b)).trans (min_le_right _ _)
  have hμ:0<σ.map (affineScale a b) univ:=by rwa [Measure.map_apply hg MeasurableSet.univ,preimage_univ]
  have h2:= (lowerMeasureDim_nonzero_map_le (σ.map (affineScale a b)) hμ (affineInv a b) (affineInv_lipschitz a b)).trans (min_le_right _ _)
  rw [Measure.map_map hi hg,show affineInv a b∘affineScale a b=id from funext (affineInv_leftInverse ha b),Measure.map_id] at h2
  exact le_antisymm h1 h2

def normalScale (M:ℕ):ℝ:=(2*((M:ℝ)+1))⁻¹
def normalShift (D:ℕ):Param D:=fun _=>1/2
lemma normalScale_pos (M:ℕ):0<normalScale M:=by unfold normalScale;positivity
lemma normal_on_ball {D:ℕ}(M:ℕ):
    MapsTo (affineScale (normalScale M) (normalShift D)) (ball 0 (M:ℝ)) (unitCube D):=by
  intro x hx i
  have H:|x i|≤(M:ℝ):=by
    have H:=dist_le_pi_dist x (0:Param D) i
    simp [Real.dist_eq] at H
    have hx':‖x‖<(M:ℝ):=by simpa [mem_ball,dist_zero_right] using hx
    exact H.trans hx'.le
  have hA:normalScale M*(M:ℝ)≤1/2:=by
    unfold normalScale
    rw [mul_comm,←div_eq_mul_inv]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  change 0≤ normalScale M*x i+1/2∧normalScale M*x i+1/2≤1
  have h0:=abs_le.mp H
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left h0.1 (normalScale_pos M).le]
  · nlinarith [mul_le_mul_of_nonneg_left h0.2 (normalScale_pos M).le]

def normalizedMeasure {D:ℕ}(σ:Measure (Param D))(M:ℕ):Measure (Param D):=
    (σ univ)⁻¹ • (σ.map (affineScale (normalScale M) (normalShift D)))
lemma normalizedMeasure_probability {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ]
    (hσ:0<σ univ)(M:ℕ):IsProbabilityMeasure (normalizedMeasure σ M):=by
  refine ⟨?_⟩
  rw [normalizedMeasure,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (affineScale_lipschitz _ _).continuous.measurable MeasurableSet.univ,preimage_univ,
    ENNReal.inv_mul_cancel hσ.ne' (measure_ne_top σ _)]
lemma normalizedMeasure_unit {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ]
    (M:ℕ)(hσ:σ (ball 0 (M:ℝ))ᶜ=0):
    normalizedMeasure σ M (unitCube D)ᶜ=0:=by
  rw [normalizedMeasure,Measure.smul_apply,smul_eq_mul,
    Measure.map_apply (affineScale_lipschitz _ _).continuous.measurable (unitCube_measurable D).compl]
  have hSub:affineScale (normalScale M) (normalShift D) ⁻¹' (unitCube D)ᶜ⊆(ball 0 (M:ℝ))ᶜ:=
    fun x hx H=>hx (normal_on_ball M H)
  rw [measure_mono_null hSub hσ,mul_zero]

lemma normalizedMeasure_frostman {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ]
    (hσ:0<σ univ)(M:ℕ)(t:NNReal)(hF:Frostman σ t):Frostman (normalizedMeasure σ M) t:=by
  obtain ⟨C,hC,hF⟩:=hF
  let a:=normalScale M
  have ha:0<a:=normalScale_pos M
  let A:= (σ univ)⁻¹*C*ENNReal.ofReal (a⁻¹^(t:ℝ))
  have hA:A≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hσ.ne') hC) ENNReal.ofReal_ne_top
  refine ⟨A,hA,?_⟩
  intro x r hr
  unfold normalizedMeasure A
  rw [Measure.smul_apply,smul_eq_mul,Measure.map_apply (affineScale_lipschitz _ _).continuous.measurable measurableSet_ball,
    affineScale_preimage_ball ha]
  have H:=mul_le_mul_right (hF (affineInv a (normalShift D) x) (r/a) (div_pos hr ha)) ((σ univ)⁻¹)
  refine H.trans_eq ?_
  rw [div_eq_mul_inv,Real.mul_rpow hr.le (inv_nonneg.mpr ha.le),ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  ring

lemma coordinateProjection_affineScale {k m:ℕ}(θ:Param (k*m))(a:ℝ)(b:Param (k+m)):
    coordinateProjection θ∘affineScale a b=affineScale a (coordinateProjection θ b)∘coordinateProjection θ:=by
  funext x
  simp only [Function.comp_apply,affineScale,coordinateProjection_add,coordinateProjection_smul]
lemma normalizedMeasure_projected_dim {k m:ℕ}(σ:Measure (Param (k+m)))[IsFiniteMeasure σ]
    (hσ:0<σ univ)(M:ℕ)(θ:Param (k*m)):
    lowerMeasureDim ((normalizedMeasure σ M).map (coordinateProjection θ))=
      lowerMeasureDim (σ.map (coordinateProjection θ)):=by
  let a:=normalScale M
  let b:=normalShift (k+m)
  have ha:0<a:=normalScale_pos M
  have hPr:Measurable (coordinateProjection θ):=(coordinateProjection_lipschitz θ).choose_spec.continuous.measurable
  have hN:Measurable (affineScale a b):=(affineScale_lipschitz a b).continuous.measurable
  have hA:Measurable (affineScale a (coordinateProjection θ b)):=(affineScale_lipschitz a _).continuous.measurable
  have hμ:0<σ.map (coordinateProjection θ) univ:=by rwa [Measure.map_apply hPr MeasurableSet.univ,preimage_univ]
  rw [normalizedMeasure,Measure.map_smul _ hPr.aemeasurable,Measure.map_map hPr hN,coordinateProjection_affineScale,
    ←Measure.map_map hA hPr,lowerMeasureDim_smul _ (ENNReal.inv_pos.mpr (measure_ne_top σ _))]
  exact lowerMeasureDim_affine _ hμ ha.ne' _
end
end R339.Actual

end

/-! ## R339.ActualLawTransfer -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

theorem actual_pair_bounded_frostman {k m B:ℕ}{gaps:ℕ→ℕ}
    (hLaw:LawPairProperty k m B gaps)(p:RationalPair k)
    (σ:Measure (Param (k+m)))[IsFiniteMeasure σ](hBound:BoundedMeasure σ)
    (hσ:0<σ univ)(hF:Frostman σ (pairT p)):
    ∀ᵐ θ∂(digitLaw (2^B) (fun a=>activeLevel B gaps (a+1))),
      (pairU p:ℝ≥0∞)≤ lowerMeasureDim (σ.map (coordinateProjection θ)):=by
  obtain ⟨M,hM⟩:=hBound
  have hN:=hLaw p (normalizedMeasure σ M) (normalizedMeasure_probability σ hσ M)
    (normalizedMeasure_unit σ M hM) (normalizedMeasure_frostman σ hσ M _ hF)
  filter_upwards [hN] with θ H
  rwa [normalizedMeasure_projected_dim σ hσ M θ] at H

theorem actual_all_bounded_frostman {k m B:ℕ}{gaps:ℕ→ℕ}
    (hLaw:LawPairProperty k m B gaps)(t:ℚ)(ht:0≤t)(htk:(Real.toNNReal t:ℝ≥0∞)<k)
    (σ:Measure (Param (k+m)))(hFinite:IsFiniteMeasure σ)(hBound:BoundedMeasure σ)
    (hσ:0<σ univ)(hF:Frostman σ (Real.toNNReal t)):
    ∀ᵐ θ∂(digitLaw (2^B) (fun a=>activeLevel B gaps (a+1))),
      (Real.toNNReal t:ℝ≥0∞)≤ lowerMeasureDim (σ.map (coordinateProjection θ)):=by
  letI:IsFiniteMeasure σ:=hFinite
  let μ:=digitLaw (D:=k*m) (2^B) (fun a=>activeLevel B gaps (a+1))
  have htk':t<(k:ℚ):=by
    have H:((Real.toNNReal (t:ℝ):NNReal):ℝ)<(k:ℝ):=by exact_mod_cast htk
    rw [Real.coe_toNNReal _ (by exact_mod_cast ht)] at H
    exact_mod_cast H
  have hOne:∀q:ℚ,∀ᵐ θ∂μ,0<q→q<t→(Real.toNNReal q:ℝ≥0∞)≤ lowerMeasureDim (σ.map (coordinateProjection θ)):=by
    intro q
    by_cases hq:0<q
    · by_cases hqt:q<t
      · let p:RationalPair k:=⟨(q,t),hq,hqt,htk'⟩
        exact (actual_pair_bounded_frostman hLaw p σ hBound hσ hF).mono fun _ H _ _=>H
      · exact Eventually.of_forall fun _ _ H=>(hqt H).elim
    · exact Eventually.of_forall fun _ H _=>(hq H).elim
  have hAll:=ae_all_iff.mpr hOne
  filter_upwards [hAll] with θ H
  apply le_of_not_gt
  intro h
  obtain ⟨q,hq,hlo,hhi⟩:=ENNReal.lt_iff_exists_rat_btwn.mp h
  have hqReal:0<(Real.toNNReal (q:ℝ):ℝ):=by exact_mod_cast ((zero_le).trans_lt hlo)
  have hq0:0<q:=by
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq)] at hqReal
    exact_mod_cast hqReal
  have hqt: q<t:=by
    have H1:(Real.toNNReal (q:ℝ):ℝ)<Real.toNNReal (t:ℝ):=by exact_mod_cast hhi
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq),Real.coe_toNNReal _ (by exact_mod_cast ht)] at H1
    exact_mod_cast H1
  exact not_le_of_gt hlo (H q hq0 hqt)

theorem actual_full_projected_measure {k m B:ℕ}{gaps:ℕ→ℕ}(hLaw:LawPairProperty k m B gaps)
    (σ:Measure (Param (k+m)))[IsFiniteMeasure σ](hσ:0<σ univ):
    ∀ᵐ θ∂(digitLaw (2^B) (fun a=>activeLevel B gaps (a+1))),
      lowerMeasureDim (σ.map (coordinateProjection θ))=min (k:ℝ≥0∞) (lowerMeasureDim σ):=
  actual_full_measure_transfer _ coordinateProjection coordinateProjection_lipschitz
    (actual_all_bounded_frostman hLaw) σ hσ

/-- Precisely the additional analytic-set Frostman lemma invoked from
Mattila in section 6 of the manuscript. Actual analytic sets, compact
subset and genuine probability measure, not an axiom. -/
def AnalyticFrostmanInput (D:ℕ):Prop:=
  ∀E:Set (Param D),AnalyticSet E→∀t:NNReal,0<t→(t:ℝ≥0∞)<dimH E→
    ∃K⊆E,IsCompact K∧∃σ:Measure (Param D),IsProbabilityMeasure σ∧
      σ Kᶜ=0∧Frostman σ t

lemma compact_support_bounded {D:ℕ}(σ:Measure (Param D)){K:Set (Param D)}
    (hK:IsCompact K)(hσ:σ Kᶜ=0):BoundedMeasure σ:=by
  obtain ⟨r,hr⟩:=hK.isBounded.subset_ball (0:Param D)
  obtain ⟨M,hM⟩:=exists_nat_gt r
  exact ⟨M,measure_mono_null (compl_subset_compl.mpr (hr.trans (ball_subset_ball hM.le))) hσ⟩

theorem actual_full_projected_set_of_analyticFrostman {k m B:ℕ}{gaps:ℕ→ℕ}
    (hExternal:AnalyticFrostmanInput (k+m))(hk:0<k)
    (hLaw:LawPairProperty k m B gaps)(E:Set (Param (k+m)))(hE:AnalyticSet E):
    ∀ᵐ θ∂(digitLaw (2^B) (fun a=>activeLevel B gaps (a+1))),
      dimH (coordinateProjection θ '' E)=min (k:ℝ≥0∞) (dimH E):=by
  let μ:=digitLaw (D:=k*m) (2^B) (fun a=>activeLevel B gaps (a+1))
  have hOne:∀p:RationalPair k,∀ᵐ θ∂μ,
      (pairT p:ℝ≥0∞)<dimH E→(pairU p:ℝ≥0∞)≤ dimH (coordinateProjection θ '' E):=by
    intro p
    by_cases ht:(pairT p:ℝ≥0∞)<dimH E
    · have htpos:0<pairT p:=by exact_mod_cast ((pairU_pos p).trans (pairUT_lt p))
      obtain ⟨K,hKE,hK,σ,hInst,hMass,hF⟩:=hExternal E hE (pairT p) htpos ht
      letI:IsProbabilityMeasure σ:=hInst
      have hσ:0<σ univ:=by simp
      have hPres:=actual_pair_bounded_frostman hLaw p σ (compact_support_bounded σ hK hMass) hσ hF
      filter_upwards [hPres] with θ H _
      let f:=coordinateProjection θ
      have hf:Continuous f:=(coordinateProjection_lipschitz θ).choose_spec.continuous
      have hComp:IsCompact (f '' K):=hK.image hf
      have hKfull:σ K=1:=by simpa using measure_inter_conull (μ:=σ) (s:=Set.univ) hMass
      have hImg:0<σ.map f (f '' K):=by
        rw [Measure.map_apply hf.measurable hComp.measurableSet]
        exact (show 0<σ K by rw [hKfull];norm_num).trans_le (measure_mono (subset_preimage_image _ _))
      exact H.trans ((lowerMeasureDim_le _ hComp.measurableSet hImg).trans (dimH_mono (Set.image_mono hKE)))
    · exact Eventually.of_forall fun θ H=>(ht H).elim
  have hAll:=ae_all_iff.mpr hOne
  filter_upwards [hAll] with θ H
  have hUpper1:dimH (coordinateProjection θ '' E)≤(k:ℝ≥0∞):=
    (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_pi_fin k)
  have hUpper2:dimH (coordinateProjection θ '' E)≤ dimH E:=
    (coordinateProjection_lipschitz θ).choose_spec.dimH_image_le E
  refine le_antisymm (le_min hUpper1 hUpper2) (le_of_not_gt fun h=>?_ )
  obtain ⟨q,hq,hlo,hhi⟩:=ENNReal.lt_iff_exists_rat_btwn.mp h
  obtain ⟨t,ht,htlo,hthi⟩:=ENNReal.lt_iff_exists_rat_btwn.mp hhi
  have hqReal:0<(Real.toNNReal (q:ℝ):ℝ):=by exact_mod_cast ((zero_le).trans_lt hlo)
  have hq0:0<q:=by rw [Real.coe_toNNReal _ (by exact_mod_cast hq)] at hqReal;exact_mod_cast hqReal
  have hqt:q<t:=by
    have H1:(Real.toNNReal (q:ℝ):ℝ)<(Real.toNNReal (t:ℝ):ℝ):=by exact_mod_cast htlo
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq),Real.coe_toNNReal _ (by exact_mod_cast ht)] at H1
    exact_mod_cast H1
  have htk:t<(k:ℚ):=by
    have H1:(Real.toNNReal (t:ℝ):ℝ)<(k:ℝ):=by exact_mod_cast (hthi.trans_le (min_le_left _ _))
    rw [Real.coe_toNNReal _ (by exact_mod_cast ht)] at H1
    exact_mod_cast H1
  let p:RationalPair k:=⟨(q,t),hq0,hqt,htk⟩
  exact not_le_of_gt hlo (H p (hthi.trans_le (min_le_right _ _)))
end
end R339.Actual

end

/-! ## R339.Grassmann -/

@[expose] public section

/-!
# R339 Section 6: Grassmannian Matrix Chart & Measure Restriction

Formalizes the linear-algebraic and measure-theoretic core of Section 6
of Peng–Tang–Zheng (*Universal Projection Directions of Upper Box Dimension Zero*):
- Block matrix chart `A_θ = [I_k  θ]` for `θ ∈ Mat_{k × m}(ℝ)`;
- Positive definiteness and invertibility of `I_k + θ θᵀ`;
- Orthogonal projection `Π_θ = A_θᵀ (I_k + θ θᵀ)⁻¹ A_θ` satisfying:
  - `A_θ Π_θ = A_θ` (target intertwiner),
  - `Π_θ Π_θ = Π_θ` (idempotence),
  - `Π_θᵀ = Π_θ` (symmetry),
  - `θ ↦ Π_θ` is injective (graph chart into the Grassmannian `G(d, k)`);
- Measure-restriction Frostman estimate on `E_{J,m} = B(0, m) \ ⋃_{j ≥ J} A_j`:
  `σ(E_{J,m} ∩ B(y, r)) ≤ (4 r)^t` for `2 r ≤ 2^{-J}`.
-/

namespace R339

open Matrix

noncomputable section

/-- Block matrix `A_θ = [I_k  θ] : Mat_{k × (k + m)}(ℝ)` indexed by `Fin k ⊕ Fin m`. -/
def chartMatrix {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    Matrix (Fin k) (Fin k ⊕ Fin m) ℝ :=
  Matrix.fromCols (1 : Matrix (Fin k) (Fin k) ℝ) θ

/-- Gram matrix `G_θ = I_k + θ θᵀ`. -/
def gramMatrix {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  (1 : Matrix (Fin k) (Fin k) ℝ) + θ * θᵀ

/-- Identity `A_θ A_θᵀ = I_k + θ θᵀ`. -/
lemma chartMatrix_mul_transpose {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    chartMatrix θ * (chartMatrix θ)ᵀ = gramMatrix θ := by
  ext i j
  simp only [chartMatrix, gramMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr, Matrix.one_apply]
  congr 1
  simp [Finset.sum_ite_eq']

/-- Quadratic form of `I_k + θ θᵀ` is strictly positive on nonzero vectors:
`vᵀ (I_k + θ θᵀ) v = ∑ i, v_i^2 + ∑ j, (θᵀ v)_j^2 ≥ ∑ i, v_i^2`. -/
lemma dotProduct_gramMatrix_mulVec {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) (v : Fin k → ℝ) :
    dotProduct v ((gramMatrix θ).mulVec v) =
      (∑ i : Fin k, (v i) ^ 2) + ∑ j : Fin m, ((θᵀ).mulVec v j) ^ 2 := by
  simp only [gramMatrix, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
  congr 1
  · simp only [dotProduct, sq]
  · rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, sq]

/-- `I_k + θ θᵀ` has trivial kernel, hence is invertible (`IsUnit`). -/
lemma isUnit_gramMatrix {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    IsUnit (gramMatrix θ) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  by_contra h
  have hdet : (gramMatrix θ).det = 0 := by
    rwa [isUnit_iff_ne_zero, not_not] at h
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hdot : dotProduct v ((gramMatrix θ).mulVec v) = 0 := by
    rw [hv_ker, dotProduct_zero]
  rw [dotProduct_gramMatrix_mulVec] at hdot
  have hsum1_nonneg : 0 ≤ ∑ i : Fin k, (v i) ^ 2 :=
    Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  have hsum2_nonneg : 0 ≤ ∑ j : Fin m, ((θᵀ).mulVec v j) ^ 2 :=
    Finset.sum_nonneg (fun j _ => sq_nonneg _)
  have hsum1_zero : ∑ i : Fin k, (v i) ^ 2 = 0 := by linarith
  have hall_zero : ∀ i : Fin k, v i = 0 := by
    intro i
    have hi : (v i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (v a))).mp hsum1_zero i
        (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hi
  exact hv_ne (funext hall_zero)

/-- `gramMatrix θ` is symmetric. -/
lemma gramMatrix_transpose {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    (gramMatrix θ)ᵀ = gramMatrix θ := by
  simp [gramMatrix, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul]

/-- Orthogonal projection onto the row space `V_θ = (ker A_θ)⊥`:
`Π_θ = A_θᵀ (I_k + θ θᵀ)⁻¹ A_θ`. -/
def orthoProj {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
  (chartMatrix θ)ᵀ * (gramMatrix θ)⁻¹ * chartMatrix θ

/-- Fundamental intertwiner identity (Section 6, Eq. (6.3)):
`A_θ Π_θ = A_θ`. -/
theorem chartMatrix_mul_orthoProj {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    chartMatrix θ * orthoProj θ = chartMatrix θ := by
  unfold orthoProj
  have hinv : gramMatrix θ * (gramMatrix θ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv (gramMatrix θ)
      ((Matrix.isUnit_iff_isUnit_det (gramMatrix θ)).mp (isUnit_gramMatrix θ))
  calc
    chartMatrix θ * ((chartMatrix θ)ᵀ * (gramMatrix θ)⁻¹ * chartMatrix θ)
        = (chartMatrix θ * (chartMatrix θ)ᵀ) * (gramMatrix θ)⁻¹ * chartMatrix θ := by
          simp only [Matrix.mul_assoc]
    _ = (gramMatrix θ * (gramMatrix θ)⁻¹) * chartMatrix θ := by
          rw [chartMatrix_mul_transpose, Matrix.mul_assoc]
    _ = (1 : Matrix (Fin k) (Fin k) ℝ) * chartMatrix θ := by rw [hinv]
    _ = chartMatrix θ := Matrix.one_mul _

/-- `Π_θ` is idempotent: `Π_θ * Π_θ = Π_θ`. -/
theorem orthoProj_idempotent {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    orthoProj θ * orthoProj θ = orthoProj θ := by
  calc
    orthoProj θ * orthoProj θ
        = (chartMatrix θ)ᵀ * (gramMatrix θ)⁻¹ * (chartMatrix θ * orthoProj θ) := by
          unfold orthoProj
          simp only [Matrix.mul_assoc]
    _ = (chartMatrix θ)ᵀ * (gramMatrix θ)⁻¹ * chartMatrix θ := by
          rw [chartMatrix_mul_orthoProj]
    _ = orthoProj θ := rfl

/-- `Π_θ` is symmetric: `Π_θᵀ = Π_θ`. -/
theorem orthoProj_symmetric {k m : ℕ} (θ : Matrix (Fin k) (Fin m) ℝ) :
    (orthoProj θ)ᵀ = orthoProj θ := by
  unfold orthoProj
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, gramMatrix_transpose, Matrix.mul_assoc]

/-- Injectivity of the Grassmannian chart `θ ↦ Π_θ` (Section 6):
if `Π_{θ₁} = Π_{θ₂}`, then `θ₁ = θ₂`. -/
theorem orthoProj_injective {k m : ℕ} :
    Function.Injective (orthoProj (k := k) (m := m)) := by
  intro θ₁ θ₂ hEq
  ext i j
  let w : Fin k ⊕ Fin m → ℝ := Sum.elim (fun a => -θ₂ a j) (fun b => if b = j then 1 else 0)
  have hA2w : (chartMatrix θ₂).mulVec w = 0 := by
    ext a
    simp only [chartMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply,
      Sum.elim_inl, Sum.elim_inr, w, Pi.zero_apply]
    simp [Finset.sum_ite_eq']
  have hP2w : (orthoProj θ₂).mulVec w = 0 := by
    unfold orthoProj
    rw [← Matrix.mulVec_mulVec, hA2w, Matrix.mulVec_zero]
  have hA1w : (chartMatrix θ₁).mulVec w = 0 := by
    have h := congrArg (fun M => (chartMatrix θ₁ * M).mulVec w) hEq
    rw [chartMatrix_mul_orthoProj] at h
    rw [h, ← Matrix.mulVec_mulVec, hP2w, Matrix.mulVec_zero]
  have hcoord := congrFun hA1w i
  simp only [chartMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.one_apply,
    Sum.elim_inl, Sum.elim_inr, w, Pi.zero_apply] at hcoord
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq'] at hcoord
  linarith

/-- Measure-restriction Frostman estimate (Section 6, Eq. (6.2)):
if `x ∉ A_j` for all `j ≥ J` (meaning `σ(B(x, 2^{-j})) ≤ 2^{-j t}`),
`B(y, r) ⊆ B(x, 2^{-j})`, and `2^{-j-1} < 2 * r ≤ 2^{-j}` (so `2^{-j} < 4 * r`),
then `σ(B(y, r)) ≤ (4 * r)^t` for `t ≥ 0`. -/
lemma restriction_frostman_bound {t r σBy σBx : ℝ} {j : ℕ}
    (ht : 0 ≤ t)
    (hmono : σBy ≤ σBx)
    (hnotAj : σBx ≤ (2 : ℝ) ^ (-(j : ℝ) * t))
    (hscale : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) < 2 * r) :
    σBy ≤ (4 * r) ^ t := by
  have h2j_lt : (2 : ℝ) ^ (-(j : ℝ)) < 4 * r := by
    have hsplit : (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(j : ℝ)) / 2 := by
      push_cast
      rw [neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one, div_eq_mul_inv]
    rw [hsplit] at hscale
    linarith
  have hpow_le : (2 : ℝ) ^ (-(j : ℝ) * t) ≤ (4 * r) ^ t := by
    have hrew : (2 : ℝ) ^ (-(j : ℝ) * t) = ((2 : ℝ) ^ (-(j : ℝ))) ^ t := by
      rw [← Real.rpow_mul (by norm_num)]
    rw [hrew]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) (le_of_lt h2j_lt) ht
  exact le_trans (le_trans hmono hnotAj) hpow_le

end

end R339

end

/-! ## R339.ActualGrassmannChart -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric Matrix
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def SmoothMatrix {d:ℕ}{ι κ:Type*}(A:Param d→Matrix ι κ ℝ):Prop:=
  ∀i j,ContDiff ℝ 1 (fun θ=>A θ i j)
lemma smoothMatrix_mul {d:ℕ}{ι κ ξ:Type*}[Fintype κ]
    {A:Param d→Matrix ι κ ℝ}{B:Param d→Matrix κ ξ ℝ}(hA:SmoothMatrix A)(hB:SmoothMatrix B):
    SmoothMatrix (fun θ=>A θ*B θ):=by
  intro i j
  simp only [Matrix.mul_apply]
  exact ContDiff.sum (fun l _=>(hA i l).mul (hB l j))
lemma smoothMatrix_transpose {d:ℕ}{ι κ:Type*}{A:Param d→Matrix ι κ ℝ}(hA:SmoothMatrix A):
    SmoothMatrix (fun θ=>(A θ)ᵀ):=fun i j=>hA j i
lemma smoothMatrix_det {d:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]{A:Param d→Matrix ι ι ℝ}(hA:SmoothMatrix A):
    ContDiff ℝ 1 (fun θ=>(A θ).det):=by
  simp_rw [Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  simp only [Units.smul_def]
  exact ContDiff.const_smul _ (contDiff_prod (fun i _=>hA (σ i) i))
lemma smoothMatrix_adjugate {d:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]{A:Param d→Matrix ι ι ℝ}(hA:SmoothMatrix A):
    SmoothMatrix (fun θ=>(A θ).adjugate):=by
  intro i j
  simp_rw [Matrix.adjugate_apply]
  apply smoothMatrix_det
  intro p q
  simp only [Matrix.updateRow_apply]
  by_cases h:p=j
  · simp [h]
    exact contDiff_const
  · simp [h]
    exact hA p q
lemma smoothMatrix_inv {d:ℕ}{ι:Type*}[Fintype ι][DecidableEq ι]{A:Param d→Matrix ι ι ℝ}
    (hA:SmoothMatrix A)(hdet:∀θ,(A θ).det≠0):SmoothMatrix (fun θ=>(A θ)⁻¹):=by
  intro i j
  simp_rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((smoothMatrix_det hA).inv hdet).mul (smoothMatrix_adjugate hA i j)

def parameterMatrix {k m:ℕ}(θ:Param (k*m)):Matrix (Fin k) (Fin m) ℝ:=fun i j=>paramEntry θ i j
lemma parameterMatrix_injective {k m:ℕ}:Function.Injective (parameterMatrix (k:=k) (m:=m)):=by
  intro θ φ h
  funext z
  let p:=finProdFinEquiv.symm z
  have H:=congrFun (congrFun h p.1) p.2
  change θ (finProdFinEquiv p)=φ (finProdFinEquiv p) at H
  rwa [Equiv.apply_symm_apply] at H
lemma parameterMatrix_smooth {k m:ℕ}:SmoothMatrix (parameterMatrix (k:=k) (m:=m)):=by
  intro i j
  unfold parameterMatrix paramEntry
  fun_prop
lemma chartMatrix_smooth {k m:ℕ}:SmoothMatrix (fun θ:Param (k*m)=>R339.chartMatrix (parameterMatrix θ)):=by
  intro i j
  cases j with
  | inl j => simp [R339.chartMatrix];fun_prop
  | inr j => exact parameterMatrix_smooth i j
lemma gramMatrix_smooth {k m:ℕ}:SmoothMatrix (fun θ:Param (k*m)=>R339.gramMatrix (parameterMatrix θ)):=by
  intro i j
  simp only [R339.gramMatrix,Matrix.add_apply]
  exact contDiff_const.add (smoothMatrix_mul parameterMatrix_smooth (smoothMatrix_transpose parameterMatrix_smooth) i j)
lemma orthoProj_smooth {k m:ℕ}:SmoothMatrix (fun θ:Param (k*m)=>R339.orthoProj (parameterMatrix θ)):=by
  unfold R339.orthoProj
  exact smoothMatrix_mul (smoothMatrix_mul (smoothMatrix_transpose chartMatrix_smooth)
    (smoothMatrix_inv gramMatrix_smooth (fun θ=>isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (R339.isUnit_gramMatrix _)))))
    chartMatrix_smooth

/-- Grassmannian chart in the standard orthogonal-projector matrix
realization, flattened into a real finite-dimensional coordinate
space. The matrix formulation is equivalent to the usual gap metric
(up to a finite-dimensional norm constant). -/
def grassmannChart {k m:ℕ}(θ:Param (k*m)):Param ((k+m)*(k+m)):=
  fun z=>R339.orthoProj (parameterMatrix θ)
    (finSumFinEquiv.symm (finProdFinEquiv.symm z).1) (finSumFinEquiv.symm (finProdFinEquiv.symm z).2)
def matrixOfFlat {k m:ℕ}(p:Param ((k+m)*(k+m))):Matrix (Fin k⊕Fin m) (Fin k⊕Fin m) ℝ:=
  fun i j=>p (finProdFinEquiv (finSumFinEquiv i,finSumFinEquiv j))
lemma matrixOfFlat_chart {k m:ℕ}(θ:Param (k*m)):
    matrixOfFlat (k:=k) (m:=m) (grassmannChart θ)=R339.orthoProj (parameterMatrix θ):=by
  ext i j
  simp [matrixOfFlat,grassmannChart]
lemma grassmannChart_injective {k m:ℕ}:Function.Injective (grassmannChart (k:=k) (m:=m)):=by
  intro θ φ h
  have H:=congrArg (matrixOfFlat (k:=k) (m:=m)) h
  rw [matrixOfFlat_chart,matrixOfFlat_chart] at H
  exact parameterMatrix_injective (R339.orthoProj_injective H)
lemma grassmannChart_contDiff {k m:ℕ}:ContDiff ℝ 1 (grassmannChart (k:=k) (m:=m)):=by
  apply contDiff_pi.mpr
  intro z
  exact orthoProj_smooth _ _
lemma unitCube_eq_Icc (D:ℕ):unitCube D=Set.Icc (0:Param D) 1:=by ext x;simp [unitCube,Pi.le_def,forall_and]
lemma grassmannChart_lipschitzOn {k m:ℕ}:∃K:ℝ≥0,LipschitzOnWith K (grassmannChart (k:=k) (m:=m)) (unitCube (k*m)):=by
  have hs:IsCompact (unitCube (k*m)):=by rw [unitCube_eq_Icc];exact isCompact_Icc
  have hC:Convex ℝ (unitCube (k*m)):=by rw [unitCube_eq_Icc];exact convex_Icc _ _
  have hf:=grassmannChart_contDiff (k:=k) (m:=m)
  have hcont:Continuous (fderiv ℝ (grassmannChart (k:=k) (m:=m))):=hf.continuous_fderiv (by norm_num)
  obtain ⟨K,hK⟩:=hs.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨Real.toNNReal K,Convex.lipschitzOnWith_of_nnnorm_fderiv_le (fun x hx=>hf.differentiable (by norm_num) x) ?_ hC⟩
  intro x hx
  exact_mod_cast ((hK x hx).trans (Real.le_coe_toNNReal K))
lemma orthoProj_rank {k m:ℕ}(θ:Matrix (Fin k) (Fin m) ℝ): (R339.orthoProj θ).rank=k:=by
  have hA:(R339.chartMatrix θ).rank=k:=by
    rw [←Matrix.rank_self_mul_transpose,R339.chartMatrix_mul_transpose,Matrix.rank_of_isUnit _ (R339.isUnit_gramMatrix _),Fintype.card_fin]
  apply le_antisymm
  · unfold R339.orthoProj
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_le_width _))
  · calc
      k=(R339.chartMatrix θ).rank:=hA.symm
      _=(R339.chartMatrix θ*R339.orthoProj θ).rank:=by rw [R339.chartMatrix_mul_orthoProj]
      _≤_:=Matrix.rank_mul_le_right _ _
def GrassmannMatrices (k m:ℕ):Set (Param ((k+m)*(k+m))):=
  {p| (matrixOfFlat (k:=k) (m:=m) p)ᵀ=matrixOfFlat p ∧
      matrixOfFlat (k:=k) (m:=m) p*matrixOfFlat p=matrixOfFlat p ∧
      (matrixOfFlat (k:=k) (m:=m) p).rank=k}
lemma grassmannChart_mem {k m:ℕ}(θ:Param (k*m)):grassmannChart θ∈GrassmannMatrices k m:=by
  simp only [GrassmannMatrices,mem_setOf_eq,matrixOfFlat_chart]
  exact ⟨R339.orthoProj_symmetric _,R339.orthoProj_idempotent _,orthoProj_rank _⟩
end
end R339.Actual

end

/-! ## R339.ActualOrthogonalAction -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric Matrix
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def spatialReindex {k m:ℕ}(x:Param (k+m)):Fin k⊕Fin m→ℝ:=fun i=>x (finSumFinEquiv i)
def spatialUnindex {k m:ℕ}(x:Fin k⊕Fin m→ℝ):Param (k+m):=fun i=>x (finSumFinEquiv.symm i)
lemma spatialReindex_left {k m:ℕ}(x:Param (k+m)):spatialUnindex (spatialReindex (k:=k) (m:=m) x)=x:=by
  ext i;simp [spatialReindex,spatialUnindex]
lemma spatialReindex_right {k m:ℕ}(x:Fin k⊕Fin m→ℝ):spatialReindex (spatialUnindex x)=x:=by
  ext i;simp [spatialReindex,spatialUnindex]
lemma coordinateProjection_eq_mulVec {k m:ℕ}(θ:Param (k*m))(x:Param (k+m)):
    coordinateProjection θ x=(R339.chartMatrix (parameterMatrix θ)).mulVec (spatialReindex x):=by
  ext i
  simp only [coordinateProjection,R339.chartMatrix,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl,Matrix.fromCols_apply_inr,parameterMatrix,Matrix.one_apply,spatialReindex]
  congr 1
  · simp [Finset.sum_ite_eq']

def inverseTargetChart {k m:ℕ}(θ:Param (k*m))(y:Param k):Param (k+m):=
  spatialUnindex (((R339.chartMatrix (parameterMatrix θ))ᵀ*(R339.gramMatrix (parameterMatrix θ))⁻¹).mulVec y)

lemma inverseTargetChart_left {k m:ℕ}(θ:Param (k*m))(y:Param k):
    coordinateProjection θ (inverseTargetChart θ y)=y:=by
  rw [coordinateProjection_eq_mulVec,inverseTargetChart,spatialReindex_right,Matrix.mulVec_mulVec,
    ←Matrix.mul_assoc,R339.chartMatrix_mul_transpose,Matrix.mul_nonsing_inv]
  · exact Matrix.one_mulVec _
  · exact (Matrix.isUnit_iff_isUnit_det _).mp (R339.isUnit_gramMatrix _)
lemma inverseTarget_lipschitz {k m:ℕ}(θ:Param (k*m)):∃K:ℝ≥0,LipschitzWith K (inverseTargetChart θ):=by
  let A:Matrix (Fin k⊕Fin m) (Fin k) ℝ:=(R339.chartMatrix (parameterMatrix θ))ᵀ*(R339.gramMatrix (parameterMatrix θ))⁻¹
  let L:Param k→ₗ[ℝ] Param (k+m):={
    toFun:=inverseTargetChart θ
    map_add':=by intro x y;ext i; simp [inverseTargetChart,spatialUnindex,Matrix.mulVec_add]
    map_smul':=by intro c x;ext i;simp [inverseTargetChart,spatialUnindex,Matrix.mulVec_smul]}
  exact ⟨‖L.toContinuousLinearMap‖₊,L.toContinuousLinearMap.lipschitz⟩

def orthogonalAction {k m:ℕ}(p:Param ((k+m)*(k+m)))(x:Param (k+m)):Param (k+m):=
    spatialUnindex ((matrixOfFlat (k:=k) (m:=m) p).mulVec (spatialReindex x))
lemma orthogonalAction_chart {k m:ℕ}(θ:Param (k*m)):
    orthogonalAction (k:=k) (m:=m) (grassmannChart θ)=inverseTargetChart θ∘coordinateProjection θ:=by
  funext x
  rw [orthogonalAction,matrixOfFlat_chart,Function.comp_apply,inverseTargetChart,
    coordinateProjection_eq_mulVec,Matrix.mulVec_mulVec,R339.orthoProj]

lemma orthogonalAction_lipschitz {k m:ℕ}(p:Param ((k+m)*(k+m))):∃K:ℝ≥0,LipschitzWith K (orthogonalAction (k:=k) (m:=m) p):=by
  let L:Param (k+m)→ₗ[ℝ] Param (k+m):={
    toFun:=orthogonalAction p
    map_add':=by
      intro x y
      have he:spatialReindex (k:=k) (m:=m) (x+y)=spatialReindex x+spatialReindex y:=rfl
      ext i
      simp [orthogonalAction,spatialUnindex,he,Matrix.mulVec_add]
    map_smul':=by
      intro c x
      have he:spatialReindex (k:=k) (m:=m) (c•x)=c•spatialReindex x:=rfl
      ext i
      simp [orthogonalAction,spatialUnindex,he,Matrix.mulVec_smul]}
  exact ⟨‖L.toContinuousLinearMap‖₊,L.toContinuousLinearMap.lipschitz⟩

/-- Matrix representation is the orthogonal projection onto its
range. Symmetry and idempotence give the exact Pythagorean
orthogonality identity in the ordinary Euclidean dot product. -/
theorem orthogonalAction_orthogonality {k m:ℕ}(p:Param ((k+m)*(k+m)))
    (hp:p∈GrassmannMatrices k m)(x y:Param (k+m)):
    dotProduct (spatialReindex (x-orthogonalAction p x))
      (spatialReindex (orthogonalAction p y))=0:=by
  let A:=matrixOfFlat (k:=k) (m:=m) p
  let X:=spatialReindex (k:=k) (m:=m) x
  let Y:=spatialReindex (k:=k) (m:=m) y
  have hs:Aᵀ=A:=hp.1
  have hi:A*A=A:=hp.2.1
  have hX:spatialReindex (x-orthogonalAction p x)=X-A.mulVec X:=by
    ext i
    simp [spatialReindex,orthogonalAction,spatialUnindex,X,A]
  have hY:spatialReindex (orthogonalAction p y)=A.mulVec Y:=by
    rw [orthogonalAction,spatialReindex_right]
  rw [hX,hY,sub_dotProduct,dotProduct_mulVec,dotProduct_mulVec,Matrix.vecMul_mulVec,hs,hi,sub_self]

lemma actual_orthogonal_set_dim_eq {k m:ℕ}(θ:Param (k*m))(E:Set (Param (k+m))):
    dimH (orthogonalAction (k:=k) (m:=m) (grassmannChart θ) '' E)=dimH (coordinateProjection θ '' E):=by
  rw [orthogonalAction_chart,Set.image_comp]
  have hA:∃K:ℝ≥0,LipschitzWith K (coordinateProjection θ):=coordinateProjection_lipschitz θ
  have hB:=inverseTarget_lipschitz θ
  apply le_antisymm (hB.choose_spec.dimH_image_le _)
  have H:=hA.choose_spec.dimH_image_le (inverseTargetChart θ '' (coordinateProjection θ '' E))
  rw [←Set.image_comp,show coordinateProjection θ∘inverseTargetChart θ=id from funext (inverseTargetChart_left θ),Set.image_id] at H
  exact H

lemma actual_orthogonal_measure_dim_eq {k m:ℕ}(θ:Param (k*m))(σ:Measure (Param (k+m)))[IsFiniteMeasure σ]
    (hσ:0<σ univ):
    lowerMeasureDim (σ.map (orthogonalAction (k:=k) (m:=m) (grassmannChart θ)))=
      lowerMeasureDim (σ.map (coordinateProjection θ)):=by
  let A:=coordinateProjection θ
  let B:=inverseTargetChart θ
  have hA:=coordinateProjection_lipschitz θ
  have hB:=inverseTarget_lipschitz θ
  have hAm:Measurable A:=hA.choose_spec.continuous.measurable
  have hBm:Measurable B:=hB.choose_spec.continuous.measurable
  rw [orthogonalAction_chart,←Measure.map_map hBm hAm]
  let τ:=σ.map A
  have hτ:0<τ univ:=by unfold τ; rwa [Measure.map_apply hAm MeasurableSet.univ,preimage_univ]
  have hτB:0<τ.map B univ:=by rwa [Measure.map_apply hBm MeasurableSet.univ,preimage_univ]
  apply le_antisymm ((lowerMeasureDim_nonzero_map_le τ hτ B hB.choose_spec).trans (min_le_right _ _))
  have H:lowerMeasureDim ((τ.map B).map A)≤ lowerMeasureDim (τ.map B):=
    (lowerMeasureDim_nonzero_map_le (τ.map B) hτB A hA.choose_spec).trans (min_le_right _ _)
  rw [Measure.map_map hAm hBm,show A∘B=id from funext (inverseTargetChart_left θ),Measure.map_id] at H
  exact H
end
end R339.Actual

end

/-! ## R339.ActualSupportTransport -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

theorem upperBoxZero_lipschitzOn_image {D K:ℕ}(S:Set (Param D))(hS:UpperBoxZero S)
    (f:Param D→Param K)(L:ℝ≥0)(hLip:LipschitzOnWith L f S):
    UpperBoxZero (f '' S):=by
  intro ε hε
  have hη:0<ε/2:=by linarith
  obtain ⟨r₁,hr₁,hCover⟩:=hS (ε/2) hη
  let C:ℝ:=2*((L:ℝ)+1)
  have hC:0<C:=by unfold C;positivity
  refine ⟨min (C*r₁) C⁻¹,lt_min (mul_pos hC hr₁) (inv_pos.mpr hC),?_⟩
  intro r hr hr0
  let δ:=r/C
  have hδ:0<δ:=div_pos hr hC
  have hδ1:δ<r₁:=(div_lt_iff₀ hC).mpr (by linarith [hr0.trans_le (min_le_left _ _)])
  obtain ⟨T,hT,hCard⟩:=hCover δ hδ hδ1
  let A:=T.filter fun c=>(S∩closedBall c δ).Nonempty
  have hNon:∀c∈A,(S∩closedBall c δ).Nonempty:=fun c hc=>(Finset.mem_filter.mp hc).2
  let chooseCenter:Param D→Param D:=fun c=>if h:(S∩closedBall c δ).Nonempty then h.choose else c
  have hChosen:∀c∈A,chooseCenter c∈S∩closedBall c δ:=fun c hc=>by
    unfold chooseCenter
    rw [dif_pos (hNon c hc)]
    exact (hNon c hc).choose_spec
  let V:=A.image (fun c=>f (chooseCenter c))
  refine ⟨V,?_ ,?_⟩
  · rintro y ⟨x,hx,rfl⟩
    obtain ⟨c,hc⟩:=mem_iUnion.mp (hT hx)
    obtain ⟨hcT,hcx⟩:=mem_iUnion.mp hc
    have hA:c∈A:=Finset.mem_filter.mpr ⟨hcT,⟨x,hx,hcx⟩⟩
    have hcenter:=hChosen c hA
    have hDist:dist x (chooseCenter c)≤2*δ:=by
      have H1:dist x c≤δ:=hcx
      have H2:dist c (chooseCenter c)≤δ:=by rw [dist_comm];exact hcenter.2
      linarith [dist_triangle x c (chooseCenter c)]
    have hLip' := hLip.dist_le_mul x hx (chooseCenter c) hcenter.1
    have hImage:dist (f x) (f (chooseCenter c))≤r:=by
      refine hLip'.trans ((mul_le_mul_of_nonneg_left hDist L.coe_nonneg).trans ?_)
      unfold δ C
      have HL: (L:ℝ)≤(L:ℝ)+1:=by linarith
      have H:=mul_le_mul_of_nonneg_right HL (mul_nonneg (by norm_num:0≤(2:ℝ)) hδ.le)
      have H1:((L:ℝ)+1)*(2*(r/(2*((L:ℝ)+1))))=r:=by field_simp [show (L:ℝ)+1≠0 by positivity] <;> ring
      linarith
    exact mem_iUnion.mpr ⟨f (chooseCenter c),mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨c,hA,rfl⟩,hImage⟩⟩
  · have hV:(V.card:ℝ)≤(T.card:ℝ):=by exact_mod_cast
      (Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _)))
    have hSq:r^2≤δ:=by
      have hh:r<C⁻¹:=hr0.trans_le (min_le_right _ _)
      have H: r*C≤1:=by
        rw [←one_div,lt_div_iff₀ hC] at hh
        exact hh.le
      apply (le_div_iff₀ hC).mpr
      nlinarith [mul_le_mul_of_nonneg_left H hr.le]
    have hPow:δ^(-(ε/2))≤r^(-ε):=by
      have H:=Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr) hSq (by linarith:-(ε/2)≤0)
      rw [←Real.rpow_natCast r 2,←Real.rpow_mul hr.le] at H
      push_cast at H
      rwa [show (2:ℝ)*(-(ε/2))= -ε by ring] at H
    exact hV.trans (hCard.trans hPow)

lemma lawSupport_map_image {D K:ℕ}(μ:Measure (Param D))[IsProbabilityMeasure μ]
    (S:Set (Param D))(hS:IsCompact S)(hFull:μ S=1)(hSupport:lawSupport μ=S)
    (f:Param D→Param K)(hf:Continuous f):
    lawSupport (μ.map f)=f '' S:=by
  ext y
  constructor
  · intro hy
    by_contra h
    obtain ⟨r,hr,hSub⟩:=Metric.isOpen_iff.mp (hS.image hf).isClosed.isOpen_compl y h
    have hNull:μ Sᶜ=0:=by rw [measure_compl hS.measurableSet (by simp),measure_univ,hFull,tsub_self]
    have hSub':f⁻¹'ball y r⊆Sᶜ:=fun x hx hxs=> (hSub hx) ⟨x,hxs,rfl⟩
    have h0:μ.map f (ball y r)=0:=by rw [Measure.map_apply hf.measurable measurableSet_ball];exact measure_mono_null hSub' hNull
    exact (hy r hr).ne' h0
  · rintro ⟨x,hx,rfl⟩ r hr
    have hPreOpen:IsOpen (f⁻¹'ball (f x) r):=isOpen_ball.preimage hf
    obtain ⟨t,ht,hSub⟩:=Metric.isOpen_iff.mp hPreOpen x (mem_ball_self hr)
    have hx':x∈lawSupport μ:=hSupport.symm ▸ hx
    rw [Measure.map_apply hf.measurable measurableSet_ball]
    exact (hx' t ht).trans_le (measure_mono hSub)

lemma map_nonatomic_of_injective {D K:ℕ}(μ:Measure (Param D))(f:Param D→Param K)
    (hf:Measurable f)(hi:Function.Injective f)(hμ:∀x,μ {x}=0):
    ∀y,μ.map f {y}=0:=by
  intro y
  rw [Measure.map_apply hf (measurableSet_singleton _)]
  by_cases h:y∈Set.range f
  · obtain ⟨x,rfl⟩:=h
    have H:f⁻¹'{f x}={x}:=by ext z;simp [hi.eq_iff]
    rw [H,hμ]
  · have H:f⁻¹'{y}=∅:=by
      ext x
      simp only [Set.mem_preimage,mem_singleton_iff,mem_empty_iff_false,iff_false]
      exact fun hx=>h ⟨x,hx⟩
    rw [H,measure_empty]
end
end R339.Actual

end

/-! ## R339.ActualFinalReceiver -/

@[expose] public section
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

/-- Grassmannian probability, using the standard rank-k symmetric
idempotent real matrix representation. All the probability mass is on
the compact upper-box-zero support. -/
def GrassmannLawSupport (k m:ℕ)(ν:Measure (Param ((k+m)*(k+m)))):Prop:=
  IsProbabilityMeasure ν ∧ (∀x,ν {x}=0) ∧ IsCompact (lawSupport ν) ∧
    UpperBoxZero (lawSupport ν) ∧ lawSupport ν⊆ GrassmannMatrices k m∧ν (lawSupport ν)=1

def UniversalMeasureProperty (k m:ℕ)(ν:Measure (Param ((k+m)*(k+m)))):Prop:=
  ∀σ:Measure (Param (k+m)),IsFiniteMeasure σ→0<σ univ→
    ∀ᵐ p∂ν,lowerMeasureDim (σ.map (orthogonalAction (k:=k) (m:=m) p))=
      min (k:ℝ≥0∞) (lowerMeasureDim σ)

def UniversalAnalyticSetProperty (k m:ℕ)(ν:Measure (Param ((k+m)*(k+m)))):Prop:=
  ∀E:Set (Param (k+m)),AnalyticSet E→
    ∀ᵐ p∂ν,dimH (orthogonalAction (k:=k) (m:=m) p '' E)=min (k:ℝ≥0∞) (dimH E)

/-- Actual source-specific projection law on the genuine Grassmannian
projector realization, with the *only* external deep dependency shown.
The theorem does not assume the target dimension formula. -/
theorem actual_grassmann_measure_law_of_CSWZ {k m B:ℕ}(hk:0<k)(hm:0 < m)(hB:3 ≤ B)
    (hExternal:CSWZDiscreteInput B k m):
    ∃ν:Measure (Param ((k+m)*(k+m))),GrassmannLawSupport k m ν ∧ UniversalMeasureProperty k m ν:=by
  obtain ⟨gaps,hg,hmono,hTop,hLaw⟩:=actual_universal_digit_law_of_CSWWZ hk hm hB hExternal
  let b:ℕ:=2^B
  let n:=fun a=>activeLevel B gaps (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hg).comp (fun _ _ h=>Nat.succ_lt_succ h)
  have hn0:0<n 0:=(by norm_num:0<1).trans_le (id_le_activeLevel hg 1)
  have hb:4≤ b:=by unfold b;exact (show 4≤2^3 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) hB)
  have hD:0<k*m:=Nat.mul_pos hk hm
  let μ:=digitLaw (D:=k*m) b n
  haveI:IsProbabilityMeasure μ:=digitLaw_probability hb n hn
  let S:=digitSupport (D:=k*m) b n
  let f:=grassmannChart (k:=k) (m:=m)
  let ν:=μ.map f
  have hf:Continuous f:=grassmannChart_contDiff.continuous
  have hEmbed:MeasurableEmbedding f:=hf.measurableEmbedding grassmannChart_injective
  have hS:IsCompact S:=digitSupport_compact hb n hn
  have hFull:μ S=1:=digitSupport_full hb n hn
  have hSupport:lawSupport μ=S:=actual_lawSupport_eq hb n hn
  have hSunit:S⊆unitCube (k*m):=actual_digit_support_unit hb n hn hn0
  have hSupport':lawSupport ν=f '' S:=lawSupport_map_image μ S hS hFull hSupport f hf
  have hComp:IsCompact (f '' S):=hS.image hf
  have hFull':ν (f '' S)=1:=by
    unfold ν
    rw [Measure.map_apply hf.measurable hComp.measurableSet,
      Set.preimage_image_eq _ grassmannChart_injective]
    exact hFull
  have hBox:UpperBoxZero (f '' S):=by
    obtain ⟨L,hL⟩:=grassmannChart_lipschitzOn (k:=k) (m:=m)
    exact upperBoxZero_lipschitzOn_image S (actual_upperBoxZero (by omega:2≤B) gaps hg hTop) f L (hL.mono hSunit)
  refine ⟨ν,⟨(Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance,
    map_nonatomic_of_injective μ f hf.measurable grassmannChart_injective (digitLaw_singleton_zero hD hb n hn),
    ?_,?_ ,?_ ,?_⟩,?_⟩
  · rwa [hSupport']
  · rwa [hSupport']
  · rw [hSupport']
    rintro p ⟨θ,hθ,rfl⟩
    exact grassmannChart_mem θ
  · rwa [hSupport']
  · intro σ hInst hσ
    letI:IsFiniteMeasure σ:=hInst
    apply hEmbed.ae_map_iff.mpr
    have H:=actual_full_projected_measure hLaw σ hσ
    filter_upwards [H] with θ hθ
    rwa [actual_orthogonal_measure_dim_eq θ σ hσ]

/-- R339 Theorem 1.1, exact all finite measures and all analytic sets
scope, with precisely the two invoked literature theorems displayed.
NOT an unconditional formalization until both external named
propositions have independent genuine Lean proofs. -/
theorem actual_grassmann_full_law_of_CSWZ_Frostman {k m B:ℕ}(hk:0<k)(hm:0 < m)(hB:3 ≤ B)
    (hCSWZ:CSWZDiscreteInput B k m)(hFrost:AnalyticFrostmanInput (k+m)):
    ∃ν:Measure (Param ((k+m)*(k+m))),GrassmannLawSupport k m ν∧
      UniversalMeasureProperty k m ν ∧ UniversalAnalyticSetProperty k m ν:=by
  obtain ⟨gaps,hg,hmono,hTop,hLaw⟩:=actual_universal_digit_law_of_CSWWZ hk hm hB hCSWZ
  let b:ℕ:=2^B
  let n:=fun a=>activeLevel B gaps (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hg).comp (fun _ _ h=>Nat.succ_lt_succ h)
  have hn0:0<n 0:=(by norm_num:0<1).trans_le (id_le_activeLevel hg 1)
  have hb:4≤ b:=by unfold b;exact (show 4≤2^3 by norm_num).trans (Nat.pow_le_pow_right (by norm_num) hB)
  have hD:0<k*m:=Nat.mul_pos hk hm
  let μ:=digitLaw (D:=k*m) b n
  haveI:IsProbabilityMeasure μ:=digitLaw_probability hb n hn
  let S:=digitSupport (D:=k*m) b n
  let f:=grassmannChart (k:=k) (m:=m)
  let ν:=μ.map f
  have hf:Continuous f:=grassmannChart_contDiff.continuous
  have hEmbed:MeasurableEmbedding f:=hf.measurableEmbedding grassmannChart_injective
  have hS:IsCompact S:=digitSupport_compact hb n hn
  have hFull:μ S=1:=digitSupport_full hb n hn
  have hSupport:lawSupport μ=S:=actual_lawSupport_eq hb n hn
  have hSunit:S⊆unitCube (k*m):=actual_digit_support_unit hb n hn hn0
  have hSupport':lawSupport ν=f '' S:=lawSupport_map_image μ S hS hFull hSupport f hf
  have hComp:IsCompact (f '' S):=hS.image hf
  have hFull':ν (f '' S)=1:=by
    unfold ν
    rw [Measure.map_apply hf.measurable hComp.measurableSet,
      Set.preimage_image_eq _ grassmannChart_injective]
    exact hFull
  have hBox:UpperBoxZero (f '' S):=by
    obtain ⟨L,hL⟩:=grassmannChart_lipschitzOn (k:=k) (m:=m)
    exact upperBoxZero_lipschitzOn_image S (actual_upperBoxZero (by omega:2≤B) gaps hg hTop) f L (hL.mono hSunit)
  refine ⟨ν,⟨(Measure.isProbabilityMeasure_map_iff hf.measurable.aemeasurable).mpr inferInstance,
    map_nonatomic_of_injective μ f hf.measurable grassmannChart_injective (digitLaw_singleton_zero hD hb n hn),
    ?_,?_ ,?_ ,?_⟩,?_ ,?_⟩
  · rwa [hSupport']
  · rwa [hSupport']
  · rw [hSupport']
    rintro p ⟨θ,hθ,rfl⟩
    exact grassmannChart_mem θ
  · rwa [hSupport']
  · intro σ hInst hσ
    letI:IsFiniteMeasure σ:=hInst
    apply hEmbed.ae_map_iff.mpr
    have H:=actual_full_projected_measure hLaw σ hσ
    filter_upwards [H] with θ hθ
    rwa [actual_orthogonal_measure_dim_eq θ σ hσ]
  · intro E hE
    apply hEmbed.ae_map_iff.mpr
    have H:=actual_full_projected_set_of_analyticFrostman hFrost hk hLaw E hE
    filter_upwards [H] with θ hθ
    rwa [actual_orthogonal_set_dim_eq θ E]

end
end R339.Actual

end

/-! ## R339.ActualAnalyticFrostman -/

@[expose] public section
namespace R339.Actual
open R339.Frostman MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma analytic_inter {D:ℕ}{E F:Set (Param D)}(hE:AnalyticSet E)(hF:AnalyticSet F):AnalyticSet (E∩F):=by
  let S:Bool→Set (Param D):=fun b=>if b then E else F
  have H:∀b:Bool,AnalyticSet (S b):=by intro b;cases b <;> simpa [S]
  convert AnalyticSet.iInter H using 1
  ext x
  simp [S, Bool.forall_bool, and_comm]
lemma dimH_affineScale_image {D:ℕ}{a:ℝ}(ha:a≠0)(b:Param D)(E:Set (Param D)):
    dimH (affineScale a b '' E)=dimH E:=by
  refine le_antisymm ((affineScale_lipschitz a b).dimH_image_le E) ?_
  have h:affineInv a b '' (affineScale a b '' E)=E:=by
    rw [Set.image_image,show (fun x=>affineInv a b (affineScale a b x))=id from funext (affineInv_leftInverse ha b),Set.image_id]
  have H:dimH (affineInv a b '' (affineScale a b '' E))≤dimH (affineScale a b '' E):=
    (affineInv_lipschitz a b).dimH_image_le _
  rwa [h] at H
lemma affineScale_frostman {D:ℕ}(σ:Measure (Param D)) (t:NNReal)(hF:Frostman σ t)
    {a:ℝ}(ha:0<a)(b:Param D):Frostman (σ.map (affineScale a b)) t:=by
  obtain ⟨C,hC,hF⟩:=hF
  refine ⟨C*ENNReal.ofReal (a⁻¹^(t:ℝ)),ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top,?_⟩
  intro x r hr
  rw [Measure.map_apply (affineScale_lipschitz a b).continuous.measurable measurableSet_ball,affineScale_preimage_ball ha]
  refine (hF (affineInv a b x) (r/a) (div_pos hr ha)).trans_eq ?_
  rw [div_eq_mul_inv,Real.mul_rpow hr.le (inv_nonneg.mpr ha.le),ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  ring

/-- The actual analytic-set Frostman lemma for every finite Euclidean
dimension, all analytic sets (not merely Borel/compact), and every
positive t strictly below their Hausdorff dimension. -/
theorem actual_analytic_frostman (D:ℕ):AnalyticFrostmanInput D:=by
  intro E hE t ht hDim
  let U:ℕ→Set (Param D):=fun M=>E∩ball 0 (M:ℝ)
  have hUnion:(⋃M:ℕ,U M)=E:=by
    apply subset_antisymm (iUnion_subset fun M=>inter_subset_left)
    intro x hx
    obtain ⟨M,hM⟩:=exists_nat_gt (dist x (0:Param D))
    exact mem_iUnion.mpr ⟨M,⟨hx,hM⟩⟩
  have hM:∃M:ℕ,(t:ℝ≥0∞)<dimH (U M):=by
    by_contra! h
    have he:dimH E=⨆M:ℕ,dimH (U M):=by rw [←dimH_iUnion,hUnion]
    exact not_le_of_gt hDim (he ▸ iSup_le h)
  obtain ⟨M,hM⟩:=hM
  let a:=normalScale M
  let b:=normalShift D
  let f:=affineScale a b
  let g:=affineInv a b
  have ha:0<a:=normalScale_pos M
  have hf:Continuous f:=(affineScale_lipschitz a b).continuous
  have hg:Continuous g:=(affineInv_lipschitz a b).continuous
  have hU:AnalyticSet (U M):=analytic_inter hE measurableSet_ball.analyticSet
  have hImageDim:(t:ℝ≥0∞)<dimH (f '' U M):=by rwa [dimH_affineScale_image ha.ne' b]
  have hCube:f '' U M⊆unitCube D:=by rintro _ ⟨x,hx,rfl⟩;exact normal_on_ball M hx.2
  obtain ⟨K,hKSub,hK,σ,hσ,hKFull,hF⟩:=unitCube_analytic_frostman (f '' U M) (hU.image_of_continuous hf) hCube t ht hImageDim
  letI:IsProbabilityMeasure σ:=hσ
  let ν:=σ.map g
  let L:=g '' K
  have hL:IsCompact L:=hK.image hg
  refine ⟨L,?_,hL,ν,(Measure.isProbabilityMeasure_map_iff hg.measurable.aemeasurable).mpr inferInstance,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨x,hx,rfl⟩:=hKSub hy
    change affineInv a b (affineScale a b x)∈E
    rw [affineInv_leftInverse ha.ne' b x]
    exact hx.1
  · rw [Measure.map_apply hg.measurable hL.measurableSet.compl]
    apply measure_mono_null (t:=Kᶜ) _ hKFull
    intro y hy
    change g y∉L at hy
    exact fun hyK=>hy ⟨y,hyK,rfl⟩
  · change Frostman (σ.map (affineInv a b)) t
    rw [affineInv_eq_affineScale]
    exact affineScale_frostman σ t hF (inv_pos.mpr ha) _

/-- The complete R339 receiver with *only* the explicitly named CSWZ
2026 discrete projection theorem left as a literature input. The
analytic Frostman theorem is a fully proved Lean declaration here. -/
theorem actual_grassmann_full_law_of_CSWZ {k m B:ℕ}(hk:0<k)(hm:0 < m)(hB:3≤ B)
    (hCSWZ:CSWZDiscreteInput B k m):
    ∃ν:Measure (Param ((k+m)*(k+m))),GrassmannLawSupport k m ν∧
      UniversalMeasureProperty k m ν∧UniversalAnalyticSetProperty k m ν:=
  actual_grassmann_full_law_of_CSWZ_Frostman hk hm hB hCSWZ (actual_analytic_frostman (k+m))
end
end R339.Actual

end

/-! ## R339.CSWZAffineNormalization -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

lemma reflect_filter {k m:ℕ}{G:Type*}[DecidableEq G](P:Finset (Param (k+m)))(S:Param (k+m)→Finset G)(g:G):
    (P.image (reflectOutput (k:=k) (m:=m))).filter (fun p=>g∈S (reflectOutput p))=
      (P.filter (fun p=>g∈S p)).image reflectOutput:=by
  ext x
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨p,hp,rfl⟩,h⟩
    exact ⟨p,⟨hp,by rwa [reflectOutput_invol p] at h⟩,rfl⟩
  · rintro ⟨p,⟨hp,hg⟩,rfl⟩
    exact ⟨⟨p,hp,rfl⟩,by rwa [reflectOutput_invol p]⟩

lemma reflected_graph_projection {k m:ℕ}(θ:Param (k*m))(P:Finset (Param (k+m))):
    (P.image (reflectOutput (k:=k))).image (graphOffset θ)= (P.image (coordinateProjection θ)).image reflectAll:=by
  rw [Finset.image_image,Finset.image_image]
  exact Finset.image_congr (fun x _=>graphOffset_reflect θ x)

/-- Actual transformation of the affine-plane theorem to the
positive slope projection convention. The source reflection and
all resulting grid-cover/Frostman constant changes are verified. -/
theorem literalAffine_imp_normalized {B k m:ℕ}(hB:0<B)
    (hExt:LiteralAffineFurstenbergInput B k m):NormalizedFurstenbergInput B k m:=by
  intro s t η hs hs1 ht htk hη
  obtain ⟨ε0,J0,he0,hExt⟩:=hExt s t (η/2) hs hs1 ht htk (by linarith)
  let ε:=min (ε0/4) (η/8)
  have he:0<ε:=lt_min (by linarith) (by linarith)
  have hE:3*ε≤ε0:=by linarith [min_le_left (ε0/4) (η/8)]
  have hEta:ε≤η/2:=by linarith [min_le_right (ε0/4) (η/8)]
  let C:ℝ:=max ((5:ℝ)^(k+m)) ((5:ℝ)^k)
  have hC:0<C:=lt_of_lt_of_le (by positivity:0<(5:ℝ)^(k+m)) (le_max_left _ _)
  have hCd:(5:ℝ)^(k+m)≤C:=le_max_left _ _
  have hCk:(5:ℝ)^k≤C:=le_max_right _ _
  have hT:=baseScale_positive_power_tendsto hB he
  have hTail:∀ᶠ N:ℕ in atTop,(baseScale B N)^ε<(2*C)⁻¹:=hT.eventually (gt_mem_nhds (inv_pos.mpr (by positivity)))
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨ε,max (max J0 J1) 1,he,?_⟩
  intro N hN F hF hCube P hP hPU hPg hPF M hM S hS
  let δ:=baseScale B N
  have hδ:0<δ:=baseScale_pos B N
  have hδ1:δ<1:=baseScale_lt_one (Nat.mul_pos hB (by omega))
  have hSmall:2*C*δ^ε<1:=by
    have H:=hJ1 N (by omega: J1≤N)
    change δ^ε<(2*C)⁻¹ at H
    rw [←one_div,lt_div_iff₀ (by positivity:0<2*C),mul_comm] at H
    exact H
  have hSmallD:2*(5:ℝ)^(k+m)*δ^ε≤1:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCd (by norm_num)) (Real.rpow_nonneg hδ.le _)).trans hSmall.le
  have hBudget:(5:ℝ)^(k+m)*δ^(-ε)≤δ^(-ε0):= (power_budget hδ hδ1.le he hE (by positivity) hSmallD).trans
    (mul_le_of_le_one_right (Real.rpow_nonneg hδ.le _) (by linarith [Real.rpow_le_one hδ.le hδ1.le he.le]))
  have hComp:δ^(-ε)≤δ^(-ε0):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
  let R:=reflectOutput (k:=k) (m:=m)
  let P':=P.image R
  let S':=fun p=>S (R p)
  have hi:Function.Involutive R:=reflectOutput_invol
  have hP'N:P'.Nonempty:=hP.image _
  have hP'U:∀p∈P',p∈unitCube (k+m):=by intro p hp;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp;exact reflectOutput_unit (hPU x hx)
  have hP'g:GridPoints δ P':=reflectOutput_grid hPg
  have hP'f:LiteralGridFrostman δ t (δ^(-ε0)) (B*N) P':=literalFrostman_mono (by rw [mul_comm];exact hBudget)
    (isometric_gridCount_frostman hδ P hPg R reflectOutput_dist hi hP'g hPF)
  have hS':∀p∈P',S' p⊆F∧(S' p).card=M∧LiteralSpread B N (S' p) s (δ^(-ε0)):=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    change S (R (R x))⊆F∧(S (R (R x))).card=M∧_
    unfold S'
    rw [hi x]
    obtain ⟨h1,h2,h3⟩:=hS x hx
    refine ⟨h1,h2,?_⟩
    intro T hT ℓ hSing
    exact (h3 T hT ℓ hSing).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hComp (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _))
  have hLower:=hExt N (by omega) F hF hCube P' hP'N hP'U hP'g hP'f M hM S' hS'
  rw [affineCellCount_exact,Nat.cast_sum] at hLower
  have hUpper: (∑g∈F,(projectionCoverCount δ ((P'.filter fun p=>g∈S' p).image (graphOffset (directionCenter B N g))):ℝ))≤
      (5:ℝ)^k*∑g∈F,(projectionCoverCount δ ((P.filter fun p=>g∈S p).image (coordinateProjection (directionCenter B N g))):ℝ):=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro g hg
    dsimp [P',S',R]
    rw [reflect_filter P S g,reflected_graph_projection]
    let Q:=(P.filter fun p=>g∈S p).image (coordinateProjection (directionCenter B N g))
    have H:(projectionCoverCount δ (Q.image reflectAll):ℝ)≤(projectionCoverCount δ Q:ℝ)*(5:ℝ)^k:=by
      exact_mod_cast coverCount_isometry hδ (reflectAll (k:=k)) reflectAll_dist Q
    exact H.trans_eq (mul_comm _ _)
  have hCdsmall:(5:ℝ)^k*δ^(η/2)≤1:=by
    have H:δ^(η/2)≤δ^ε:=Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le hEta
    nlinarith [mul_le_mul_of_nonneg_left H (show 0≤(5:ℝ)^k by positivity),
      mul_le_mul_of_nonneg_right hCk (Real.rpow_nonneg hδ.le ε)]
  have H:(5:ℝ)^k*(δ^(η-t)*(M:ℝ))≤δ^(η/2-t)*(M:ℝ):=by
    rw [show δ^(η-t)=δ^(η/2)*δ^(η/2-t) by rw [←Real.rpow_add hδ];congr 1;ring]
    rw [←mul_assoc,←mul_assoc]
    have hA:(5:ℝ)^k*δ^(η/2)*δ^(η/2-t)≤δ^(η/2-t):=mul_le_of_le_one_left (Real.rpow_nonneg hδ.le _) hCdsmall
    exact mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _)
  exact le_of_mul_le_mul_left (H.trans (hLower.trans hUpper)) (by positivity:(0:ℝ)<5^k)

/-- R339 actual manuscript receiver via the exact original
point-dependent affine-plane Furstenberg theorem, still displayed as
an explicit literature premise requiring a separate Lean proof. -/
theorem actual_grassmann_law_of_affine_furstenberg {B k m:ℕ}(hk:0<k)(hm:0 < m)(hB:3≤ B)
    (hExt:LiteralAffineFurstenbergInput B k m):
    ∃ν:Measure (Param ((k+m)*(k+m))),GrassmannLawSupport k m ν∧
      UniversalMeasureProperty k m ν∧UniversalAnalyticSetProperty k m ν:=
  actual_grassmann_full_law_of_CSWZ hk hm hB (cswz_discrete_of_general_furstenberg (by omega) (literalAffine_imp_normalized (by omega) hExt))
end
end R339.CSWZ

end
