module

public import R339.CSWZFurstRegularGeometry
public import R339.CSWZGaussianQuadratic
public import Mathlib
public import R339.CSWZCubeHierarchy

/-! ## R339.CSWZUniformZoom -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

/-- Exact commutation of dyadic snapping and a zoom inside an
occupied coarse cube; no approximate orientation conversion. -/
lemma snap_zoomMap {d j n:ℕ}(hn:n ≤ j)(p q:Param d)(hq:snap (dyScale n) p=q):
    snap (dyScale (j-n)) (zoomMap n q p)=zoomMap n q (snap (dyScale j) p):=by
  let Δ:=dyScale n
  let δ:=dyScale j
  let s:=dyScale (j-n)
  let p0:=snap δ p
  have hΔ:=dyScale_pos n
  have hδ:=dyScale_pos j
  have hs:=dyScale_pos (j-n)
  have hEq:δ=Δ*s:=by unfold δ Δ s;rw [←dyScale_mul,Nat.add_sub_of_le hn]
  have hq0:snap Δ p0=q:=by unfold Δ p0 δ;rw [snap_nested hn,hq]
  have hGrid:GridPoints δ ({p0}:Finset (Param d)):=by
    intro z hz
    have H:z=p0:=Finset.mem_singleton.mp hz
    exact ⟨gridIndex δ p,by rw [H];rfl⟩
  have hzGrid:=zoomPoints_grid hn ({p0}:Finset (Param d)) hGrid q (fun x hx=>by rw [Finset.mem_singleton.mp hx];exact hq0)
  obtain ⟨u,hu⟩:=hzGrid (zoomMap n q p0) (Finset.mem_image.mpr ⟨p0,Finset.mem_singleton_self _,rfl⟩)
  have hCell:zoomMap n q p∈gridCell s u:=by
    intro i
    have HP:=((gridCell_iff hδ p (gridIndex δ p)).mpr rfl) i
    have Hp0:p0 i=(gridIndex δ p i:ℝ)*δ:=by rfl
    have hU:Δ⁻¹*(p0 i-q i)=(u i:ℝ)*s:=congrFun hu i
    have hL:0 ≤ Δ⁻¹*(p i-p0 i):=by rw [Hp0];exact mul_nonneg (inv_nonneg.mpr hΔ.le) (sub_nonneg.mpr HP.1)
    have hR:Δ⁻¹*(p i-p0 i) < s:=by
      have H:p i-p0 i < δ:=by rw [Hp0];nlinarith only [HP.2]
      have H1:=mul_lt_mul_of_pos_left H (inv_pos.mpr hΔ)
      rw [hEq,←mul_assoc,inv_mul_cancel₀ hΔ.ne',one_mul] at H1
      exact H1
    change (u i:ℝ)*s ≤ Δ⁻¹*(p i-q i)∧Δ⁻¹*(p i-q i) < ((u i:ℝ)+1)*s
    constructor <;> linarith only [hU,hL,hR,show Δ⁻¹*(p i-q i)=Δ⁻¹*(p0 i-q i)+Δ⁻¹*(p i-p0 i) by ring]
  change gridCenter s (gridIndex s (zoomMap n q p))=zoomMap n q p0
  rw [(gridCell_iff hs _ _).mp hCell,hu]

lemma cubeDesc_parent {d B i j:ℕ}(hij:i ≤ j)(P:Finset (Param d))(q:Param d):
    cubeParent B j (descendants B i (j+1) P q)=descendants B i j P q:=by
  ext v
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hxP,hxQ⟩:=Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · have H:=Finset.mem_image_of_mem (snap (baseScale B j)) hxP
      rwa [show (cubeParent B (j+1) P).image (snap (baseScale B j))=cubeParent B j P from cubeParent_nested (Nat.le_succ j) P] at H
    · rwa [snap_base_nested hij]
  · intro hv
    obtain ⟨hvP,hvQ⟩:=Finset.mem_filter.mp hv
    have H:v∈cubeParent B j (cubeParent B (j+1) P):=by rwa [cubeParent_nested (Nat.le_succ j)]
    obtain ⟨x,hx,hxV⟩:=Finset.mem_image.mp H
    refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,hxV⟩
    rw [←snap_base_nested hij x,hxV]
    exact hvQ

/-- Normalized descendant levels, all genuine grid points. -/
def uniformZoomLevel {d:ℕ}(B i h:ℕ)(P:Finset (Param d))(q:Param d):Finset (Param d):=
  zoomPoints (B*i) q (descendants B i (i+h) P q)

lemma uniformZoom_parent {d B i h:ℕ}(P:Finset (Param d))(q:Param d):
    cubeParent B h (uniformZoomLevel B i (h+1) P q)=uniformZoomLevel B i h P q:=by
  unfold cubeParent uniformZoomLevel zoomPoints
  rw [Finset.image_image]
  have H:∀p∈descendants B i (i+(h+1)) P q,
      snap (baseScale B h) (zoomMap (B*i) q p)=zoomMap (B*i) q (snap (baseScale B (i+h)) p):=by
    intro p hp
    have hpQ: snap (dyScale (B*i)) p=q:=(Finset.mem_filter.mp hp).2
    have hle:B*i ≤ B*(i+h):=Nat.mul_le_mul_left B (by omega)
    have he:B*(i+h)-B*i=B*h:=by rw [Nat.mul_add,Nat.add_sub_cancel_left]
    have H':=snap_zoomMap hle p q hpQ
    rwa [he] at H'
  have Hcomp:(descendants B i (i+(h+1)) P q).image (snap (baseScale B h) ∘ zoomMap (B*i) q)=
      (descendants B i (i+(h+1)) P q).image (zoomMap (B*i) q ∘ snap (baseScale B (i+h))):=
    Finset.image_congr (fun p hp=>H p hp)
  rw [Hcomp,←Finset.image_image,show i+(h+1)=i+h+1 by omega]
  change (cubeParent B (i+h) (descendants B i (i+h+1) P q)).image _=_
  rw [cubeDesc_parent (by omega:i ≤ i+h)]

lemma uniformZoom_card {d B i h:ℕ}(P:Finset (Param d))(q:Param d):
    (uniformZoomLevel B i h P q).card=(descendants B i (i+h) P q).card:=zoomPoints_card _ _ _

lemma uniformZoom_child_eq {d B i h:ℕ}(P:Finset (Param d))(q v:Param d)
    (hv:v∈descendants B i (i+h) P q):
    cubeChildren B h (uniformZoomLevel B i (h+1) P q) (zoomMap (B*i) q v)=
      zoomPoints (B*i) q (cubeChildren B (i+h) (cubeParent B (i+h+1) P) v):=by
  have hle:B*i ≤ B*(i+h):=Nat.mul_le_mul_left B (by omega)
  have he:B*(i+h)-B*i=B*h:=by rw [Nat.mul_add,Nat.add_sub_cancel_left]
  have hq:snap (baseScale B i) v=q:=(Finset.mem_filter.mp hv).2
  ext z
  constructor
  · intro hz
    obtain ⟨hz0,hz1⟩:=Finset.mem_filter.mp hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz0
    have hpQ:snap (baseScale B i) p=q:=(Finset.mem_filter.mp hp).2
    have H:=snap_zoomMap hle p q hpQ
    rw [he] at H
    change snap (dyScale (B*h)) (zoomMap (B*i) q p)=zoomMap (B*i) q v at hz1
    rw [H] at hz1
    have hpV:=zoomMap_injective _ _ hz1
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨by simpa [Nat.add_assoc] using (Finset.mem_filter.mp hp).1,hpV⟩,rfl⟩
  · intro hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨hpP,hpV⟩:=Finset.mem_filter.mp hp
    have hpQ:snap (baseScale B i) p=q:=by rw [←snap_base_nested (by omega:i ≤ i+h) p,hpV];exact hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨by simpa [Nat.add_assoc] using hpP,hpQ⟩,rfl⟩,?_⟩
    have H:=snap_zoomMap hle p q hpQ
    rw [he] at H
    change snap (dyScale (B*h)) (zoomMap (B*i) q p)=zoomMap (B*i) q v
    rw [H]
    exact congrArg (zoomMap (B*i) q) hpV

/-- Actual normalized occupied descendants inherit uniformity and
the original branching ratio at every relative block scale. -/
theorem uniformZoom_actual {d B n i:ℕ}{P:Finset (Param d)}
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    (hi:i ≤ n){q:Param d}(hq:q∈cubeParent B i P):
    ∀h ≤ n-i,CubeUniform B h (uniformZoomLevel B i h P q)∧
      ((uniformZoomLevel B i h P q).card:ℝ)=(cubeParent B (i+h) P).card/(cubeParent B i P).card:=by
  have hLevels:=cubeUniform_levels hPg hU
  intro h hh
  have hih:i+h ≤ n:=by omega
  refine ⟨?_,by rw [uniformZoom_card];exact descendant_ratio hPg hU (by omega) hih hq⟩
  induction h with
  |zero=>
    unfold CubeUniform uniformZoomLevel
    simp only [Nat.add_zero,descendants_self P hq]
    exact (Finset.singleton_nonempty _).image _
  |succ h ih=>
    have h':h ≤ n-i:=by omega
    obtain ⟨b,hb,hBranch⟩:=hLevels.2 (i+h) (by omega)
    refine ⟨b,hb,?_,?_⟩
    · rw [uniformZoom_parent]
      exact ih h' (by omega)
    · intro z hz
      rw [uniformZoom_parent] at hz
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
      rw [uniformZoom_child_eq P q v hv,zoomPoints_card]
      exact hBranch v (Finset.mem_filter.mp hv).1

lemma uniformZoom_coarse {d B i h l:ℕ}(hl:l ≤ h)(P:Finset (Param d))(q:Param d):
    cubeParent B l (uniformZoomLevel B i h P q)=uniformZoomLevel B i l P q:=by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le hl
  induction a with
  |zero=>
    -- Direct grid identity on the zoomed level, from exact snapping.
    unfold cubeParent uniformZoomLevel zoomPoints
    rw [Nat.add_zero,Finset.image_image]
    apply Finset.image_congr
    intro p hp
    have hpQ:snap (baseScale B i) p=q:=(Finset.mem_filter.mp hp).2
    have hle:B*i ≤ B*(i+l):=Nat.mul_le_mul_left B (by omega)
    have he:B*(i+l)-B*i=B*l:=by rw [Nat.mul_add,Nat.add_sub_cancel_left]
    have H:=snap_zoomMap hle p q hpQ
    rw [he] at H
    have hId:=snap_id_grid (baseScale_pos B (i+l)) p (cubeParent_grid B (i+l) P p (Finset.mem_filter.mp hp).1)
    change snap (baseScale B l) (zoomMap (B*i) q p)=zoomMap (B*i) q (snap (baseScale B (i+l)) p) at H
    rw [hId] at H
    simpa only [Function.comp_apply] using H
  |succ a ih=>
    rw [Nat.add_succ,←cubeParent_nested (Nat.le_add_right l a),uniformZoom_parent]
    exact ih (by omega)

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstCommonDirections -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma directionGridSpread_uniform {k m j:ℕ}(D:Finset (Lattice (k*m)))(hD:D.Nonempty)(γ C:ℝ)
    (hSp:directionGridSpread j D γ C):
    WeightedIndexedLiteralSpread j (gridCell (dyScale j)) D (uniformFiniteWeight D) γ C:=by
  intro T hT l hSing
  have H:=hSp T hT l hSing
  have hD0:0<(D.card:ℝ):=by exact_mod_cast hD.card_pos
  change ∑_i∈T,(D.card:ℝ)⁻¹≤C*(2:ℝ)^(-γ*(l:ℝ))
  simp only [Finset.sum_const]
  rw [nsmul_eq_mul,←div_eq_mul_inv]
  exact (div_le_iff₀ hD0).mpr H

lemma affineGridFamily_count {k m j:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))
    (D:Finset (Lattice (k*m)))(hS:∀p∈P,S p⊆D):
    (affineGridFamily j P S).card=
      ∑g∈D,projectionCoverCount (dyScale j) ((P.filter fun p=>g∈S p).image (coordinateProjection (gridCenter (dyScale j) g))):=by
  let E:=fun g:Lattice (k*m)=>(((P.filter fun p=>g∈S p).image (coordinateProjection (gridCenter (dyScale j) g))).image (gridIndex (dyScale j))).image (fun v=>(g,v))
  have hE:affineGridFamily j P S=D.biUnion E:=by
    ext z
    constructor
    · intro hz
      obtain ⟨p,hp,g,hg,rfl⟩:=affineGridFamily_mem.mp hz
      exact Finset.mem_biUnion.mpr ⟨g,hS p hp hg,Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hg⟩)),rfl⟩⟩
    · intro hz
      obtain ⟨g,hg,hz⟩:=Finset.mem_biUnion.mp hz
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hv
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
      exact affineGridFamily_mem.mpr ⟨p,(Finset.mem_filter.mp hp).1,g,(Finset.mem_filter.mp hp).2,rfl⟩
  rw [hE,Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro g hg
    unfold E projectionCoverCount
    exact Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)
  · intro g hg h hh hne
    rw [Function.onFun,Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨v',hv',he⟩:=Finset.mem_image.mp hz'
    exact hne (congrArg Prod.fst he).symm

/-- When point-dependent shadings occupy a sufficiently large fraction
of one common spread-out direction family, the actual sticky
projection theorem gives the affine count, with no product-assumption.
The loss is constant (one half of M) rather than a dimension exponent. -/
theorem actual_regular_furst_common {k m:ℕ}(hk:0 < k)(hm:0 < m)(t γ u:ℝ)(ht:0 ≤ t)(hγ:0 < γ)(hγ1:γ ≤ 1)(hu:0 ≤ u)(hut:u < t)(huk:u < k):
    ∃b:ℝ,0<b∧∃J:ℕ,∀j≥J,∀P:Finset (Param (k+m)),
    RegularGridSupport j P t ((dyScale j)^(-b)) →
    ∀D:Finset (Lattice (k*m)),D.Nonempty→(∀g∈D,∀i,|gridCenter (dyScale j) g i|≤1)→
    directionGridSpread j D γ ((dyScale j)^(-b)) →
    ∀M:ℕ,0<M→(dyScale j)^b*(D.card:ℝ)≤M →
    ∀S:Param (k+m)→Finset (Lattice (k*m)),(∀p∈P,S p⊆D∧(S p).card=M)→
      (M:ℝ)*(dyScale j)^(-u)/2≤(affineGridFamily j P S).card:=by
  obtain ⟨e,he,J0,hJ0⟩:=actual_regular_projection_uniform hk hm t γ u ht hγ hγ1 hu hut huk
  let b:=e/4
  have hb:0<b:=by positivity
  have hTail:∀ᶠ j:ℕ in atTop,4*(dyScale j)^(e-b) < 1:=
    ((dyScale_pos_power_zero (show 0<e-b by unfold b;linarith)).const_mul 4).eventually (gt_mem_nhds (by norm_num))
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨b,hb,max J0 J1,?_⟩
  intro j hj P hReg D hD hDir hSpread M hM hFrac S hS
  let δ:=dyScale j
  let μ:=uniformFiniteWeight P
  let ν:=uniformFiniteWeight D
  let center:=gridCenter δ (D:=k*m)
  let cells:=gridCell δ (D:=k*m)
  have hδ:=dyScale_pos j
  have hC:0≤δ^(-b):=Real.rpow_nonneg hδ.le _
  have hBudget:δ^(-b)≤δ^(-e):=Real.rpow_le_rpow_of_exponent_ge hδ (dyScale_le_one j) (by unfold b;linarith)
  have hBudget2:max (δ^(-b)) ((δ^(-b))^2)≤δ^(-e):=by
    apply max_le hBudget
    rw [←Real.rpow_mul_natCast hδ.le]
    exact Real.rpow_le_rpow_of_exponent_ge hδ (dyScale_le_one j) (by unfold b;norm_num;linarith)
  have hReg':FiniteStickyRegular P μ δ t (δ^(-e)):=
    finite_regular_mono_constant hδ hBudget2 (regularGridSupport_uniform_mass hC hReg)
  have hSp:=directionGridSpread_uniform D hD γ (δ^(-b)) hSpread
  have hSp':WeightedIndexedLiteralSpread j cells D ν γ (δ^(-e)):=fun T hT l hl=>(hSp T hT l hl).trans (mul_le_mul_of_nonneg_right hBudget (Real.rpow_nonneg (by norm_num) _))
  have hD0:0<(D.card:ℝ):=by exact_mod_cast hD.card_pos
  have hMν:∑i∈D,ν i=1:=by unfold ν uniformFiniteWeight;simp [nsmul_eq_mul,hD0.ne']
  obtain ⟨G,hG,hBad,hGood⟩:=hJ0 j (by omega:J0≤j) P μ hReg.2.2.1 hReg' center cells D ν hD (fun _ _=> inv_nonneg.mpr hD0.le) hMν hDir
    (fun g hg=>⟨gridCenter δ g,(gridCell_iff hδ _ _).mpr (R339.Frostman.gridIndex_center hδ g)⟩)
    (fun g hg θ hθ=>grid_dist_center hδ hθ) hSp'
  let Q:=fun g=>P.filter fun p=>g∈S p
  let Good:=G.filter fun g=>δ^e≤finiteMass (Q g) μ
  have hGsub:Good⊆G:=Finset.filter_subset _ _
  have hP0:0<(P.card:ℝ):=by exact_mod_cast hReg.1.card_pos
  have hQμ:∀g,finiteMass (Q g) μ=((Q g).card:ℝ)/(P.card:ℝ):=by intro g;simp [finiteMass,μ,uniformFiniteWeight,div_eq_mul_inv]
  have hMass:∑g∈D,finiteMass (Q g) μ=M:=by
    simp_rw [hQμ]
    rw [←Finset.sum_div]
    have hEq:∑g∈D,(Q g).card=∑p∈P,(S p).card:=by
      calc
        _=∑g∈D,∑p∈P, if g∈S p then 1 else 0:=by apply Finset.sum_congr rfl;intro g hg;rw [←Finset.sum_filter];simp [Q]
        _=∑p∈P,∑g∈D, if g∈S p then 1 else 0:=Finset.sum_comm
        _=_:=by
          apply Finset.sum_congr rfl
          intro p hp
          rw [←Finset.sum_filter]
          have H:D.filter (fun g=>g∈S p)=S p:=by ext g;simp;exact fun hg=>(hS p hp).1 hg
          rw [H]
          simp
    rw [←Nat.cast_sum,hEq,Finset.sum_congr rfl (fun p hp=>(hS p hp).2)]
    simp [hP0.ne']
  have hEach:∀g,finiteMass (Q g) μ≤1:=fun g=>by
    rw [hQμ]
    exact (div_le_one hP0).mpr (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _))
  have hBad':((D\G).card:ℝ)≤δ^e*D.card:=by
    unfold finiteMass ν uniformFiniteWeight at hBad
    simp only [Finset.sum_const,nsmul_eq_mul,←div_eq_mul_inv] at hBad
    have hDE:(fun a b:Lattice (k*m)=>Classical.propDecidable (a=b))=(inferInstance:DecidableEq (Lattice (k*m))):=Subsingleton.elim _ _
    rw [hDE] at hBad
    exact (div_le_iff₀ hD0).mp hBad
  have hSmall:∑g∈G\Good,finiteMass (Q g) μ≤δ^e*D.card:=by
    calc
      _≤∑_g∈G\Good,δ^e:=Finset.sum_le_sum fun g hg=>le_of_lt (lt_of_not_ge fun H=>(Finset.mem_sdiff.mp hg).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hg).1,H⟩))
      _=δ^e*((G\Good).card:ℝ):=by simp;ring
      _≤ _:=mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset.trans hG))) (Real.rpow_nonneg hδ.le _)
  have hBMass:∑g∈D\G,finiteMass (Q g) μ≤δ^e*D.card:=by
    calc
      _≤∑_g∈D\G,1:=Finset.sum_le_sum fun g _=>hEach g
      _≤ _:=by simpa using hBad'
  have hPart:∑g∈D,finiteMass (Q g) μ=(∑g∈D\G,finiteMass (Q g) μ)+(∑g∈G\Good,finiteMass (Q g) μ)+∑g∈Good,finiteMass (Q g) μ:=by
    rw [←Finset.sum_sdiff hG,←Finset.sum_sdiff hGsub]
    ring
  have hGoodCard:(M:ℝ)/2≤Good.card:=by
    have hE:2*δ^e*D.card < (M:ℝ)/2:=by
      have HH:=mul_lt_mul_of_pos_right (hJ1 j (by omega:J1≤j)) (mul_pos (Real.rpow_pos_of_pos hδ b) hD0)
      rw [show 4*(dyScale j)^(e-b)*(δ^b*(D.card:ℝ))=4*δ^e*D.card by
        unfold δ;rw [show 4*(dyScale j)^(e-b)*((dyScale j)^b*(D.card:ℝ))=4*((dyScale j)^(e-b)*(dyScale j)^b)*D.card by ring,←Real.rpow_add hδ,sub_add_cancel]] at HH
      linarith only [HH,hFrac]
    have hU:∑g∈Good,finiteMass (Q g) μ≤Good.card:=by simpa using Finset.sum_le_sum (fun g (hg:g∈Good)=>hEach g)
    linarith only [hMass,hPart,hBMass,hSmall,hE,hU]
  rw [affineGridFamily_count P S D (fun p hp=>(hS p hp).1),Nat.cast_sum]
  calc
    _=(M/2:ℝ)*δ^(-u):=by ring
    _≤(Good.card:ℝ)*δ^(-u):=mul_le_mul_of_nonneg_right hGoodCard (Real.rpow_nonneg hδ.le _)
    _=∑_g∈Good,δ^(-u):=by simp
    _≤∑g∈Good,(projectionCoverCount δ ((Q g).image (coordinateProjection (center g))):ℝ):=
      Finset.sum_le_sum fun g hg=>hGood g (hGsub hg) (Q g) (Finset.filter_subset _ _) (Finset.mem_filter.mp hg).2
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (hGsub.trans hG) (fun _ _ _=>Nat.cast_nonneg _)

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstRegularRefine -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma zoomMap_dist {d:ℕ}(n:ℕ)(q x y:Param d):
    dist (zoomMap n q x) (zoomMap n q y)=(dyScale n)⁻¹*dist x y:=by
  unfold zoomMap
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (dyScale_pos n).le),←dist_eq_norm,dist_sub_right]

lemma zoom_cover_bound {d:ℕ}(n:ℕ)(q:Param d)(W:Finset (Param d)){r:ℝ}(hr:0<r):
    projectionCoverCount r (zoomPoints n q W)≤5^d*projectionCoverCount (dyScale n*r) W:=by
  let Δ:=dyScale n
  let T:=W.image (gridIndex (Δ*r))
  let f:=fun u:Lattice d=>gridIndex r (zoomMap n q (gridCenter (Δ*r) u))
  have hΔ:=dyScale_pos n
  have hR:0<Δ*r:=mul_pos hΔ hr
  have hSub:((zoomPoints n q W).image (gridIndex r))⊆gridExpand 2 (T.image f):=by
    intro z hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hp
    let u:=gridIndex (Δ*r) w
    have H:=grid_dist_center hR ((gridCell_iff hR w u).mpr rfl)
    have H1:dist (zoomMap n q w) (zoomMap n q (gridCenter (Δ*r) u))≤(1:ℕ)*r:=by
      rw [zoomMap_dist]
      have H2:=mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hΔ.le)
      norm_num
      exact H2.trans_eq (by rw [←mul_assoc,inv_mul_cancel₀ hΔ.ne',one_mul])
    exact Finset.mem_biUnion.mpr ⟨f u,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hw),gridNeighbors_mem (fun i=>by exact_mod_cast gridIndex_near hr _ _ 1 H1 i)⟩
  refine (Finset.card_le_card hSub).trans ((gridExpand_card (by norm_num:0≤(2:ℤ)) (T.image f)).trans ?_)
  exact (Nat.mul_le_mul_right _ Finset.card_image_le).trans_eq (by unfold T projectionCoverCount Δ;rw [show (2*(2:ℤ)+1).toNat=5 by rfl];ring)

lemma zoom_closedPart_cover {d j n:ℕ}(hn:n≤j)(q:Param d)(P W:Finset (Param d))(hW:W⊆P)(t C:ℝ)
    (hReg:RegularGridSupport j P t C):
    ∀ (x:Param d) (r R:ℝ), dyScale (j-n) ≤ r → r ≤ R → (projectionCoverCount r (closedPart (zoomPoints n q W) x R):ℝ) ≤ 5^d*C*(R/r)^t:=by
  intro x r R hr hR
  let Δ:=dyScale n
  let x0:=q+Δ • x
  have hΔ:=dyScale_pos n
  have hr0:0<r:=(dyScale_pos _).trans_le hr
  have hE:dyScale j=Δ*dyScale (j-n):=by unfold Δ; rw [←dyScale_mul,Nat.add_sub_of_le hn]
  let W0:=closedPart W x0 (Δ*R)
  have hSub:closedPart (zoomPoints n q W) x R⊆zoomPoints n q W0:=by
    intro z hz
    obtain ⟨hz,hzR⟩:=closedPart_mem.mp hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    have hE1:zoomMap n q x0=x:=by unfold zoomMap x0;rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hΔ.ne',one_smul]
    have H:=zoomMap_dist n q p x0
    rw [hE1] at H
    have H':dist p x0≤Δ*R:=by
      have H1:(Δ⁻¹)*dist p x0≤R:=H ▸ hzR
      have H2:=mul_le_mul_of_nonneg_left H1 (show 0≤Δ from hΔ.le)
      rwa [←mul_assoc,mul_inv_cancel₀ (show Δ≠0 from hΔ.ne'),one_mul] at H2
    exact Finset.mem_image.mpr ⟨p,closedPart_mem.mpr ⟨hp,H'⟩,rfl⟩
  have hW0:W0⊆closedPart P x0 (Δ*R):=fun p hp=>closedPart_mem.mpr ⟨hW (closedPart_mem.mp hp).1,(closedPart_mem.mp hp).2⟩
  have hReg0:=hReg.2.2.2.2 x0 (Δ*r) (Δ*R) (hE ▸ mul_le_mul_of_nonneg_left hr hΔ.le) (mul_le_mul_of_nonneg_left hR hΔ.le)
  have H: (projectionCoverCount (Δ*r) W0:ℝ)≤C*(R/r)^t:=
    (by exact_mod_cast coverCount_mono (Δ*r) hW0 : (projectionCoverCount (Δ*r) W0:ℝ)≤projectionCoverCount (Δ*r) (closedPart P x0 (Δ*R))).trans (by rwa [mul_div_mul_left _ _ hΔ.ne'] at hReg0)
  exact (by exact_mod_cast (coverCount_mono r hSub).trans (zoom_cover_bound n q W0 hr0) :
    (projectionCoverCount r (closedPart (zoomPoints n q W) x R):ℝ)≤(5:ℝ)^d*projectionCoverCount (Δ*r) W0).trans ((mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring))

/-- Select an actual family of uniformly sized coarse point fibers,
retaining a logarithmic fraction of the total number of input
points. This is the spatial balancing needed for regularity,
rather than an assumption that every occupied input cube is large. -/
theorem select_point_fiber_mass {d:ℕ}(P:Finset (Param d))(hP:P.Nonempty)(n N:ℕ)(hN:P.card≤2^N):
    ∃P'⊆P,∃H:ℕ,0<H∧P.card≤(N+1)*P'.card∧
      (∀q∈coarsePoints n P',H≤(pointFiber n P' q).card∧(pointFiber n P' q).card<2*H):=by
  let B:=coarsePoints n P
  let f:=fun q=>(pointFiber n P q).card
  obtain ⟨a,ha,hRet⟩:=dyadic_weighted_bin B f (fun q=>(f q:ℝ)) N
    (fun q hq=>⟨(pointFiber_nonempty hq).card_pos,(Finset.card_le_card (Finset.filter_subset _ _)).trans hN⟩)
  let Q:=B.filter fun q=>Nat.log 2 (f q)=a
  let P':=P.filter fun p=>snap (dyScale n) p∈Q
  have hQ:Q⊆B:=Finset.filter_subset _ _
  have hP':P'⊆P:=Finset.filter_subset _ _
  have hEq:coarsePoints n P'=Q:=by
    ext q
    constructor
    · intro hq
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hp).2
    · intro hq
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (hQ hq)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hq⟩)
  have hSame:∀q∈Q,pointFiber n P' q=pointFiber n P q:=by
    intro q hq
    ext p
    simp [pointFiber,P',hq]
    aesop
  have hSize:P'.card=∑q∈Q,f q:=by
    rw [←pointFiber_card_sum P',hEq]
    exact Finset.sum_congr rfl fun q hq=>congrArg Finset.card (hSame q hq)
  have hR:P.card≤(N+1)*P'.card:=by
    have H:(P.card:ℝ)≤((N:ℝ)+1)*P'.card:=by
      rw [←pointFiber_card_sum P,hSize,Nat.cast_sum,Nat.cast_sum]
      exact hRet
    exact_mod_cast H
  refine ⟨P',hP',2^a,by positivity,hR,?_⟩
  rw [hEq]
  intro q hq
  rw [hSame q hq]
  have H:2^a≤f q∧f q<2^(a+1):=(Nat.log_eq_iff (Or.inr ⟨by norm_num,(pointFiber_nonempty (hQ hq)).card_pos.ne'⟩)).mp (Finset.mem_filter.mp hq).2
  exact ⟨H.1,H.2.trans_le (by rw [pow_succ,Nat.mul_comm])⟩

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstRegularStep -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def regularStepLoss (d N:ℕ)(t:ℝ):ℝ:=
  2*((N:ℝ)+1)*(furstQloss N+furstLocalLoss N)+(5:ℝ)^d*((2:ℝ)^t+1)+16*(furstLoss N:ℝ)*(N+1)+1

lemma regularStepLoss_bounds (d N:ℕ)(t:ℝ):
    let K:=regularStepLoss d N t
    1≤K∧2*((N:ℝ)+1)*furstQloss N≤K∧2*((N:ℝ)+1)*furstLocalLoss N≤K∧
      (5:ℝ)^d*2^t≤K∧(5:ℝ)^d≤K∧(furstLoss N:ℝ)≤K∧((16*furstLoss N*(N+1):ℕ):ℝ)≤K:=by
  unfold regularStepLoss
  have hQ:0≤(furstQloss N:ℝ):=by positivity
  have hW:0≤(furstLocalLoss N:ℝ):=by positivity
  have hA:0≤(furstLoss N:ℝ):=by positivity
  have hN:0≤(N:ℝ):=Nat.cast_nonneg _
  have hT:0≤(2:ℝ)^t:=Real.rpow_nonneg (by norm_num) _
  have hD:0≤(5:ℝ)^d:=by positivity
  push_cast
  constructor
  · nlinarith only [hQ,hW,hA,hN,hT,hD,mul_nonneg hN hQ,mul_nonneg hN hW,mul_nonneg hN hA,mul_nonneg hD hT]
  constructor
  · nlinarith only [hQ,hW,hA,hN,hT,hD,mul_nonneg hN hW,mul_nonneg hD hT,mul_nonneg hN hA]
  constructor
  · nlinarith only [hQ,hW,hA,hN,hT,hD,mul_nonneg hN hQ,mul_nonneg hD hT,mul_nonneg hN hA]
  constructor
  · nlinarith only [hQ,hW,hA,hN,hT,hD,mul_nonneg hN hQ,mul_nonneg hN hW,mul_nonneg hN hA]
  constructor
  · nlinarith only [hQ,hW,hA,hN,hT,hD,mul_nonneg hN hQ,mul_nonneg hN hW,mul_nonneg hN hA,mul_nonneg hD hT]
  constructor
  · nlinarith only [hQ,hW,hA,hN,hT,hD,mul_nonneg hN hQ,mul_nonneg hN hW,mul_nonneg hN hA,mul_nonneg hD hT]
  · nlinarith only [hQ,hW,hA,hN,hT,hD,mul_nonneg hN hQ,mul_nonneg hN hW,mul_nonneg hD hT]

structure FurstRegularStep (k m j n a M N:ℕ)(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Lattice (k*m)))(t γ C:ℝ) where
  P0:Finset (Param (k+m))
  P0_sub:P0⊆P
  split:FurstSplitData k m j n a M N P0 S γ C
  coarse_regular:RegularGridSupport n split.Q t (regularStepLoss (k+m) N t*C^2)
  zoom_regular:∀q∈split.Q,RegularGridSupport (j-n) (zoomPoints n q (split.W q)) t (regularStepLoss (k+m) N t*C^2)
  coarse_dir:∀q∈split.Q,∀g∈split.T q,gridCenter (dyScale n) g∈unitCube (k*m)
  zoom_dir:∀q∈split.Q,∀p∈split.W q,∀g∈split.Z q p,gridCenter (dyScale (j-n)) g∈unitCube (k*m)

theorem actual_furst_regular_step {k m j n a:ℕ}(hn:n≤j)(ha:a≤n)(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Lattice (k*m)))(M N:ℕ)(hM:0<M)(hMN:M≤2^N)
    (hN:P.card*M≤2^N)(t γ C:ℝ)(ht:0≤t)(hC:1≤C)(hReg:RegularGridSupport j P t C)
    (hS:∀p∈P,(S p).card=M)(hDir:∀p∈P,∀g∈S p,gridCenter (dyScale j) g∈unitCube (k*m))
    (hSp:∀p∈P,directionGridSpread j (S p) γ C):
    Nonempty (FurstRegularStep k m j n a M N P S t γ C):=by
  let d:=k+m
  let K:=regularStepLoss d N t
  let Δ:=dyScale n
  let δ:=dyScale j
  let s:=dyScale (j-n)
  have hΔ:=dyScale_pos n
  have hδ:=dyScale_pos j
  have hs:=dyScale_pos (j-n)
  have hδΔ:=dyScale_le n j hn
  have hδE:δ=Δ*s:=by unfold δ Δ s;rw [←dyScale_mul,Nat.add_sub_of_le hn]
  have hRatio:Δ/δ=s⁻¹:=by rw [hδE,div_mul_eq_div_div,div_self (show Δ≠0 from hΔ.ne'),one_div]
  have hC0:0≤C:=by linarith
  have hCsq:C≤C^2:=by nlinarith only [hC,mul_nonneg hC0 (sub_nonneg.mpr hC)]
  obtain ⟨hK1,hKQ,hKW,hKC,hKZ,hKA,hKSp⟩:=regularStepLoss_bounds d N t
  have hKC':0≤K*C^2:=mul_nonneg (by linarith only [hK1]) (sq_nonneg C)
  have hNP:P.card≤2^N:=(Nat.le_mul_of_pos_right _ hM).trans hN
  obtain ⟨P0,hP0,H,hH,hRet,hFib⟩:=select_point_fiber_mass P hReg.1 n N hNP
  have hP0N:P0.Nonempty:=by
    apply Finset.card_pos.mp
    by_cases he:P0.card=0
    · rw [he,mul_zero] at hRet
      exact False.elim ((Nat.not_le_of_lt hReg.1.card_pos) hRet)
    · exact Nat.pos_of_ne_zero he
  have hP0Grid:=gridPoint_subset hReg.2.1 hP0
  obtain ⟨D⟩:=actual_furst_multiscale_split hn ha P0 (fun p hp=>hReg.2.2.1 p (hP0 hp)) S M N hM hMN
    (fun p hp=>hS p (hP0 hp))
    (fun p hp g hg v=>abs_le.mpr ⟨by linarith [(hDir p (hP0 hp) g hg v).1],(hDir p (hP0 hp) g hg v).2⟩)
    ((Nat.mul_le_mul_right _ (Finset.card_le_card hP0)).trans hN) γ C hC0 (fun p hp=>hSp p (hP0 hp))
  let B:=coarsePoints n P0
  have hB:B.Nonempty:=hP0N.image _
  have hBN:0<B.card:=hB.card_pos
  have hUpperB:(B.card:ℝ)≤C*Δ^(-t):=by
    have H':B.card=projectionCoverCount Δ P0:=by
      unfold B coarsePoints snap projectionCoverCount Δ
      calc
        _=((P0.image (gridIndex (dyScale n))).image (gridCenter (dyScale n))).card:=by rw [Finset.image_image];rfl
        _=_:=Finset.card_image_of_injective _ (gridCenter_injective hΔ)
    -- snap is gridCenter ∘ gridIndex, so cardinal is actual cover count.
    have H'':(projectionCoverCount Δ P0:ℝ)≤C*(1/Δ)^t:=by
      have H:=hReg.2.2.2.2 0 Δ 1 hδΔ (dyScale_le_one n)
      rw [unit_closedPart_eq hReg.2.2.1] at H
      exact (by exact_mod_cast coverCount_mono Δ hP0 : (projectionCoverCount Δ P0:ℝ)≤projectionCoverCount Δ P).trans H
    rw [H',Real.rpow_neg hΔ.le,←Real.inv_rpow hΔ.le]
    simpa only [one_div] using H''
  have hUpperH:(H:ℝ)≤C*s^(-t):=by
    obtain ⟨q,hq⟩:=hB
    have hHq: H≤(pointFiber n P0 q).card:=(hFib q hq).1
    have hSub:pointFiber n P0 q⊆closedPart P q Δ:=by
      intro p hp
      obtain ⟨hp',hh⟩:=Finset.mem_filter.mp hp
      refine closedPart_mem.mpr ⟨hP0 hp',?_⟩
      rw [←hh]
      exact snap_dist hΔ p
    have H': (projectionCoverCount δ (pointFiber n P0 q):ℝ)≤C*(Δ/δ)^t:=
      (by exact_mod_cast coverCount_mono δ hSub : (projectionCoverCount δ (pointFiber n P0 q):ℝ)≤projectionCoverCount δ (closedPart P q Δ)).trans (hReg.2.2.2.2 q δ Δ le_rfl hδΔ)
    have he:projectionCoverCount δ (pointFiber n P0 q)=(pointFiber n P0 q).card:=gridPoint_card hδ (gridPoint_subset hP0Grid (Finset.filter_subset _ _))
    rw [he,hRatio,Real.inv_rpow hs.le,←Real.rpow_neg hs.le] at H'
    exact (by exact_mod_cast hHq : (H:ℝ)≤(pointFiber n P0 q).card).trans H'
  have hLowerP:δ^(-t)≤C*((N:ℝ)+1)*P0.card:=
    hReg.2.2.2.1.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hRet : (P.card:ℝ)≤((N:ℝ)+1)*P0.card) hC0).trans_eq (by ring))
  have hP0Upper:(P0.card:ℝ)≤2*(H:ℝ)*B.card:=by
    have H':P0.card≤2*H*B.card:=by
      rw [←pointFiber_card_sum P0]
      calc
        _≤∑_q∈B,2*H:=Finset.sum_le_sum (fun q hq=>(hFib q hq).2.le)
        _=_:=by simp;ring
    exact_mod_cast H'
  have hDsplit:δ^(-t)=Δ^(-t)*s^(-t):=by rw [hδE,Real.mul_rpow hΔ.le hs.le]
  have hLowerB:Δ^(-t)≤(2*((N:ℝ)+1)*C^2)*B.card:=by
    apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos hs _)).mp
    rw [←hDsplit]
    exact hLowerP.trans ((mul_le_mul_of_nonneg_left hP0Upper (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUpperH (by norm_num:0≤(2:ℝ))) (Nat.cast_nonneg _)) (by positivity)).trans_eq (by ring)))
  have hLowerH:s^(-t)≤(2*((N:ℝ)+1)*C^2)*H:=by
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hΔ _)).mp
    rw [←hDsplit]
    exact hLowerP.trans ((mul_le_mul_of_nonneg_left hP0Upper (by positivity)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hUpperB (by positivity:0≤2*(H:ℝ))) (by positivity)).trans_eq (by ring)))
  have hQlower:Δ^(-t)≤K*C^2*D.Q.card:=by
    refine hLowerB.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast D.Q_ret : (B.card:ℝ)≤(furstQloss N:ℝ)*D.Q.card) (by positivity)).trans ?_)
    calc
      _= (2*((N:ℝ)+1)*furstQloss N)*C^2*D.Q.card:=by ring
      _≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKQ (sq_nonneg C)) (Nat.cast_nonneg _)
  have hWlower:∀q∈D.Q,s^(-t)≤K*C^2*(D.W q).card:=by
    intro q hq
    have H':H≤furstLocalLoss N*(D.W q).card:=((hFib q (D.Q_sub hq)).1).trans (D.W_ret q hq)
    refine hLowerH.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast H' : (H:ℝ)≤(furstLocalLoss N:ℝ)*(D.W q).card) (by positivity)).trans ?_)
    calc
      _=(2*((N:ℝ)+1)*furstLocalLoss N)*C^2*(D.W q).card:=by ring
      _≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKW (sq_nonneg C)) (Nat.cast_nonneg _)
  have hQsub:D.Q⊆P.image (snap Δ):=D.Q_sub.trans (Finset.image_subset_image hP0)
  have hQGrid:=gridPoint_subset (snap_grid Δ P) hQsub
  have hQPos:D.Q.Nonempty:=by
    apply Finset.card_pos.mp
    by_cases he:D.Q.card=0
    · rw [he,Nat.cast_zero,mul_zero] at hQlower
      exact False.elim ((not_le_of_gt (Real.rpow_pos_of_pos hΔ _)) hQlower)
    · exact Nat.pos_of_ne_zero he
  have hQReg:RegularGridSupport n D.Q t (K*C^2):=by
    refine ⟨hQPos,hQGrid,fun p hp=>by obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp (hQsub hp);exact snap_unit hΔ (hReg.2.2.1 z hz),hQlower,?_⟩
    intro x r R hr hR
    have hr0:=hΔ.trans_le hr
    have hR0:=hr0.trans_le hR
    have hBound:=closedPart_image_snap_cover P Δ hΔ x hr hR
    have hSub:closedPart D.Q x R⊆closedPart (P.image (snap Δ)) x R:=fun p hp=>closedPart_mem.mpr ⟨hQsub (closedPart_mem.mp hp).1,(closedPart_mem.mp hp).2⟩
    have H:= hReg.2.2.2.2 x r (R+Δ) (hδΔ.trans hr) (by linarith)
    have hRat:((R+Δ)/r)^t≤(2:ℝ)^t*(R/r)^t:=by
      rw [←Real.mul_rpow (by norm_num) (div_nonneg hR0.le hr0.le)]
      have H:R+Δ≤2*R:=by linarith only [hr,hR]
      exact Real.rpow_le_rpow (by positivity) ((div_le_div_of_nonneg_right H hr0.le).trans_eq (by ring)) ht
    calc
      _ ≤ (5:ℝ)^d*projectionCoverCount r (closedPart P x (R+Δ)):=by exact_mod_cast (coverCount_mono r hSub).trans hBound
      _ ≤ (5:ℝ)^d*(C*((R+Δ)/r)^t):=mul_le_mul_of_nonneg_left H (by positivity)
      _ ≤ (5:ℝ)^d*(C*(2^t*(R/r)^t)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRat hC0) (by positivity)
      _=(5:ℝ)^d*2^t*C*(R/r)^t:=by ring
      _≤ _:=mul_le_mul_of_nonneg_right (mul_le_mul hKC hCsq hC0 (by linarith only [hK1])) (Real.rpow_nonneg (div_nonneg hR0.le hr0.le) _)
  have hWsub:∀q∈D.Q,D.W q⊆P:=fun q hq p hp=>hP0 (Finset.mem_filter.mp (D.W_sub q hq hp)).1
  have hWq:∀q∈D.Q,∀p∈D.W q,snap Δ p=q:=fun q hq p hp=>(Finset.mem_filter.mp (D.W_sub q hq hp)).2
  refine ⟨⟨P0,hP0,D,hQReg,?_,?_,?_⟩⟩
  · intro q hq
    let W:=D.W q
    have hPos:W.Nonempty:=by
      apply Finset.card_pos.mp
      by_cases he:W.card=0
      · have H:=hWlower q hq
        change s^(-t)≤K*C^2*W.card at H
        rw [he,Nat.cast_zero,mul_zero] at H
        exact False.elim ((not_le_of_gt (Real.rpow_pos_of_pos hs _)) H)
      · exact Nat.pos_of_ne_zero he
    refine ⟨hPos.image _,zoomPoints_grid hn W (gridPoint_subset hReg.2.1 (hWsub q hq)) q (hWq q hq),?_,?_,?_⟩
    · intro p hp
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hp
      unfold zoomMap
      rw [←hWq q hq z hz]
      exact zoom_point_unit (j:=j) z
    · rw [zoomPoints_card]
      exact hWlower q hq
    · intro x r R hr hR
      have hr0:=hs.le.trans hr
      have hR0:=hr0.trans hR
      exact (zoom_closedPart_cover hn q P W (hWsub q hq) t C hReg x r R hr hR).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul hKZ hCsq hC0 (by linarith only [hK1])) (Real.rpow_nonneg (div_nonneg hR0 hr0) _))
  · intro q hq g hg
    obtain ⟨p,hp,v,hv,rfl⟩:=D.T_parent q hq g hg
    exact snap_unit hΔ (hDir p (hP0 (Finset.mem_filter.mp hp).1) v hv)
  · intro q hq p hp g hg
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (D.Z_parent q hq p hp hg)
    exact snap_unit hs (hDir p (hWsub q hq hp) v (D.fine_sub q hq p hp hv))

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstDensitySplit -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- A split relative to an actual uniform point reference, preserving
a controlled proportion on BOTH scales. This is stronger than
requiring regularity of the chosen actual subsets at a single
dimension and is the input for nonregular branching intervals. -/
structure FurstDensityStep (B k m j n M N:ℕ)(U P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Lattice (k*m)))(γ C:ℝ) where
  P0:Finset (Param (k+m))
  P0_sub:P0⊆P
  split:FurstSplitData k m (B*j) (B*n) 0 M N P0 S γ C
  Q_sub:split.Q⊆cubeParent B n U
  Q_nonempty:split.Q.Nonempty
  Q_density:((cubeParent B n U).card:ℝ)≤regularStepLoss (k+m) N 0*C*(split.Q.card:ℝ)
  zoom_sub:∀q∈split.Q,zoomPoints (B*n) q (split.W q)⊆uniformZoomLevel B n (j-n) U q
  zoom_nonempty:∀q∈split.Q,(split.W q).Nonempty
  zoom_density:∀q∈split.Q,((uniformZoomLevel B n (j-n) U q).card:ℝ)≤regularStepLoss (k+m) N 0*C*(split.W q).card
  coarse_dir:∀q∈split.Q,∀g∈split.T q,gridCenter (dyScale (B*n)) g∈unitCube (k*m)
  zoom_dir:∀q∈split.Q,∀p∈split.W q,∀g∈split.Z q p,gridCenter (dyScale (B*j-B*n)) g∈unitCube (k*m)

lemma uniform_fiber_density_split {B d j n:ℕ}(hn:n≤j){U P P0:Finset (Param d)}
    (hUGrid:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (hP:P⊆U)(hP0:P0⊆P)(hP0n:P0.Nonempty)(H N:ℕ)(C:ℝ)(hC:0≤C)
    (hDensity:(U.card:ℝ)≤C*P.card)(hRet:P.card≤(N+1)*P0.card)
    (hBalance:∀q∈coarsePoints (B*n) P0,H≤(pointFiber (B*n) P0 q).card∧(pointFiber (B*n) P0 q).card<2*H):
    ∃V:ℕ,0<V∧(∀q∈cubeParent B n U,(pointFiber (B*n) U q).card=V)∧
      ((cubeParent B n U).card:ℝ)≤C*((N:ℝ)+1)*(coarsePoints (B*n) P0).card∧
      (V:ℝ)≤2*C*((N:ℝ)+1)*H:=by
  let R:=coarsePoints (B*n) P0
  let Q:=cubeParent B n U
  have hRsub:R⊆Q:=Finset.image_subset_image (hP0.trans hP)
  obtain ⟨V,hV,hVfib,hVcard⟩:=descendants_uniform hUGrid hU hn le_rfl
  rw [cubeParent_id hUGrid] at hVcard
  have hVF:∀q∈Q,(pointFiber (B*n) U q).card=V:=by
    intro q hq
    have H:=hVfib q hq
    unfold descendants at H
    rw [cubeParent_id hUGrid] at H
    exact H
  have hUQ:U.card=Q.card*V:=hVcard
  have hV1:0<(V:ℝ):=by exact_mod_cast hV
  have hQpos:0<(Q.card:ℝ):=by exact_mod_cast parentCard_pos U (cubeUniform_nonempty hU) (n:=n)
  have hP0Upper1:P0.card≤R.card*V:=by
    rw [←pointFiber_card_sum P0]
    calc
      _≤∑q∈R,V:=Finset.sum_le_sum fun q hq=>(Finset.card_le_card (Finset.filter_subset_filter _ (hP0.trans hP))).trans_eq (hVF q (hRsub hq))
      _=_:=by simp
  have hP0Upper2:P0.card≤2*H*R.card:=by
    rw [←pointFiber_card_sum P0]
    calc
      _≤∑q∈R,2*H:=Finset.sum_le_sum fun q hq=>(hBalance q hq).2.le
      _=_:=by simp;ring
  have hP0density:(U.card:ℝ)≤C*((N:ℝ)+1)*P0.card:=
    hDensity.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hRet : (P.card:ℝ)≤((N:ℝ)+1)*P0.card) hC).trans_eq (by ring))
  have hQdensity:(Q.card:ℝ)≤C*((N:ℝ)+1)*R.card:=by
    apply (mul_le_mul_iff_left₀ hV1).mp
    have HE:(U.card:ℝ)=(Q.card:ℝ)*(V:ℝ):=by exact_mod_cast hUQ
    rw [←HE]
    exact hP0density.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hP0Upper1 : (P0.card:ℝ)≤R.card*(V:ℝ)) (by positivity)).trans_eq (by ring))
  have hVdensity:(V:ℝ)≤2*C*((N:ℝ)+1)*H:=by
    apply (mul_le_mul_iff_right₀ hQpos).mp
    have HE:(U.card:ℝ)=(Q.card:ℝ)*(V:ℝ):=by exact_mod_cast hUQ
    rw [←HE]
    have hRle:(R.card:ℝ)≤(Q.card:ℝ):=by exact_mod_cast Finset.card_le_card hRsub
    have hP2:(P0.card:ℝ)≤2*(H:ℝ)*(Q.card:ℝ):=
      (show (P0.card:ℝ)≤2*(H:ℝ)*(R.card:ℝ) by exact_mod_cast hP0Upper2).trans
        (mul_le_mul_of_nonneg_left hRle (by positivity))
    exact hP0density.trans ((mul_le_mul_of_nonneg_left hP2 (by positivity)).trans_eq (by ring))

  exact ⟨V,hV,hVF,hQdensity,hVdensity⟩

lemma uniformZoom_final_eq {B d j n:ℕ}(hn:n≤j){U:Finset (Param d)}(hUGrid:GridPoints (baseScale B j) U)(q:Param d):
    uniformZoomLevel B n (j-n) U q=zoomPoints (B*n) q (pointFiber (B*n) U q):=by
  unfold uniformZoomLevel descendants pointFiber
  rw [Nat.add_sub_of_le hn,cubeParent_id hUGrid]
  rfl

theorem actual_furst_density_step {B k m j n:ℕ}(hn:n≤j)
    (U P:Finset (Param (k+m)))(hUGrid:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (hUBox:∀p∈U,p∈unitCube (k+m))(hP:P⊆U)(hPn:P.Nonempty)
    (S:Param (k+m)→Finset (Lattice (k*m)))(M N:ℕ)(hM:0<M)(hMN:M≤2^N)(hN:P.card*M≤2^N)
    (γ C:ℝ)(hC:1≤C)(hDensity:(U.card:ℝ)≤C*P.card)
    (hS:∀p∈P,(S p).card=M)(hDir:∀p∈P,∀g∈S p,gridCenter (dyScale (B*j)) g∈unitCube (k*m))
    (hSp:∀p∈P,directionGridSpread (B*j) (S p) γ C):
    Nonempty (FurstDensityStep B k m j n M N U P S γ C):=by
  let d:=k+m
  let K:=regularStepLoss d N 0
  have hnB:B*n≤B*j:=Nat.mul_le_mul_left B hn
  have hC0:0≤C:=by linarith
  have hNP:P.card≤2^N:=(Nat.le_mul_of_pos_right _ hM).trans hN
  obtain ⟨P0,hP0,H,hH,hRet,hBalance⟩:=select_point_fiber_mass P hPn (B*n) N hNP
  have hP0n:P0.Nonempty:=by
    apply Finset.card_pos.mp
    by_contra! H0
    have H':P0.card=0:=Nat.eq_zero_of_le_zero H0
    rw [H',mul_zero] at hRet
    exact (not_le_of_gt hPn.card_pos) hRet
  obtain ⟨V,hV,hVF,hQdensity,hVdensity⟩:=uniform_fiber_density_split hn hUGrid hU hP hP0 hP0n H N C hC0 hDensity hRet hBalance
  obtain ⟨D⟩:=actual_furst_multiscale_split hnB (Nat.zero_le _) P0 (fun p hp=>hUBox p (hP (hP0 hp))) S M N hM hMN
    (fun p hp=>hS p (hP0 hp)) (fun p hp g hg v=>abs_le.mpr ⟨by linarith [(hDir p (hP0 hp) g hg v).1],(hDir p (hP0 hp) g hg v).2⟩)
    ((Nat.mul_le_mul_right _ (Finset.card_le_card hP0)).trans hN) γ C hC0 (fun p hp=>hSp p (hP0 hp))
  have hQsub:D.Q⊆cubeParent B n U:=D.Q_sub.trans (Finset.image_subset_image (hP0.trans hP))
  have hQn:D.Q.Nonempty:=by
    apply Finset.card_pos.mp
    by_contra! H0
    have H':=D.Q_ret
    rw [Nat.eq_zero_of_le_zero H0,mul_zero] at H'
    exact (not_le_of_gt ((hP0n.image (snap (dyScale (B*n)))).card_pos)) H'
  have hWn:∀q∈D.Q,(D.W q).Nonempty:=by
    intro q hq
    apply Finset.card_pos.mp
    by_contra! H0
    have H':=(D.W_ret q hq)
    rw [Nat.eq_zero_of_le_zero H0,mul_zero] at H'
    exact (not_le_of_gt (pointFiber_nonempty (D.Q_sub hq)).card_pos) H'
  have hWsub:∀q∈D.Q,D.W q⊆pointFiber (B*n) U q:=fun q hq=>(D.W_sub q hq).trans (Finset.filter_subset_filter _ (hP0.trans hP))
  have hQDen:((cubeParent B n U).card:ℝ)≤K*C*D.Q.card:=by
    refine hQdensity.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast D.Q_ret : ((coarsePoints (B*n) P0).card:ℝ)≤(furstQloss N:ℝ)*D.Q.card) (by positivity)).trans ?_)
    have hKQ:2*((N:ℝ)+1)*furstQloss N≤K:=(regularStepLoss_bounds d N 0).2.1
    have hQ0:0≤(furstQloss N:ℝ):=Nat.cast_nonneg _
    have hK1:((N:ℝ)+1)*furstQloss N≤K:=by nlinarith only [hKQ,mul_nonneg (show 0≤((N:ℝ)+1) by positivity) hQ0]
    calc
      _=((N:ℝ)+1)*furstQloss N*C*D.Q.card:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK1 hC0) (Nat.cast_nonneg _)
  have hZDen:∀q∈D.Q,((uniformZoomLevel B n (j-n) U q).card:ℝ)≤K*C*(D.W q).card:=by
    intro q hq
    rw [uniformZoom_final_eq hn hUGrid,zoomPoints_card,hVF q (hQsub hq)]
    have hW:H≤furstLocalLoss N*(D.W q).card:=((hBalance q (D.Q_sub hq)).1).trans (D.W_ret q hq)
    have hKW:2*((N:ℝ)+1)*furstLocalLoss N≤K:=(regularStepLoss_bounds d N 0).2.2.1
    exact hVdensity.trans ((mul_le_mul_of_nonneg_left (by exact_mod_cast hW : (H:ℝ)≤(furstLocalLoss N:ℝ)*(D.W q).card) (by positivity)).trans
      ((show 2*C*((N:ℝ)+1)*(furstLocalLoss N*(D.W q).card:ℝ)=(2*((N:ℝ)+1)*furstLocalLoss N)*C*(D.W q).card by ring).trans_le
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKW hC0) (Nat.cast_nonneg _))))
  refine ⟨⟨P0,hP0,D,hQsub,hQn,hQDen,?_,hWn,hZDen,?_,?_⟩⟩
  · intro q hq
    rw [uniformZoom_final_eq hn hUGrid]
    exact Finset.image_subset_image (hWsub q hq)
  · intro q hq g hg
    obtain ⟨p,hp,v,hv,rfl⟩:=D.T_parent q hq g hg
    exact snap_unit (dyScale_pos _) (hDir p (hP0 (Finset.mem_filter.mp hp).1) v hv)
  · intro q hq p hp g hg
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (D.Z_parent q hq p hp hg)
    exact snap_unit (dyScale_pos _) (hDir p (hP0 (Finset.mem_filter.mp (D.W_sub q hq hp)).1) v (D.fine_sub q hq p hp hv))

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstRecursiveScalar -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma directionParent_nested {d j n a:ℕ}(ha:a≤n)(g:Lattice d):
    directionParent n a (directionParent j n g)=directionParent j a g:=by
  exact gridCenter_injective (dyScale_pos a) (snap_nested ha (gridCenter (dyScale j) g))

lemma directionGridSpread_mono_constant {k m j:ℕ}{T:Finset (Lattice (k*m))}{γ C C':ℝ}
    (h:C≤C')(hSp:directionGridSpread j T γ C):directionGridSpread j T γ C':=by
  intro U hU l hSing
  exact (hSp U hU l hSing).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _))

lemma direction_uniform_parent_count {d n a:ℕ}(S:Finset (Lattice d))(L:ℕ)
    (h:∀g∈S.image (directionParent n a),(S.filter fun v=>directionParent n a v=g).card=L):
    S.card=L*(S.image (directionParent n a)).card:=by
  rw [Finset.card_eq_sum_card_fiberwise (fun v hv=>Finset.mem_image_of_mem (directionParent n a) hv)]
  calc
    _=∑_g∈S.image (directionParent n a),L:=Finset.sum_congr rfl h
    _=_:=by simp;ring

lemma direction_uniform_parent_spread {k m n a:ℕ}(ha:a≤n)(S:Finset (Lattice (k*m)))(L:ℕ)(hL:0<L)(γ C:ℝ)(hC:0≤C)
    (h:∀g∈S.image (directionParent n a),(S.filter fun v=>directionParent n a v=g).card=L)
    (hSp:directionGridSpread n S γ C):
    directionGridSpread a (S.image (directionParent n a)) γ C:=by
  let B:Finset Unit:={()}
  have hRet:(1:ℝ)*(∑_p∈B,S.card:ℝ)≤(L:ℝ)*(S.image (directionParent n a)).card:=by
    simp only [B,Finset.sum_singleton,one_mul]
    exact_mod_cast (direction_uniform_parent_count S L h).le
  have H:=direction_almost_cover_spread ha B (fun _=>S) (S.image (directionParent n a)) L hL γ C 1 (by norm_num) hC
    (fun _ _=>hSp) (fun g hg=>by simpa [B] using (h g hg).ge) hRet
  simpa using H

/-- Actual direction nesting and almost-cover inheritance for the
zoomed shadings of a multiscale split when the consecutive
intermediate scale and spatial zoom scale agree. -/
theorem split_common_direction_family {k m j n M N:ℕ}{P:Finset (Param (k+m))}
    {S:Param (k+m)→Finset (Lattice (k*m))}{γ C:ℝ}(hn:j-n≤n)(hC:0≤C)
    (D:FurstSplitData k m j n (j-n) M N P S γ C)(q:Param (k+m))(hq:q∈D.Q):
    let U:=(D.T q).image (directionParent n (j-n))
    (U.card:ℕ)*D.L=D.Mc∧directionGridSpread (j-n) U γ ((furstLoss N:ℝ)*C)∧
    ∀p∈D.W q,D.Z q p⊆U:=by
  let U:=(D.T q).image (directionParent n (j-n))
  refine ⟨?_,direction_uniform_parent_spread hn (D.T q) D.L D.L_pos γ ((furstLoss N:ℝ)*C) (mul_nonneg (by positivity) hC)
    (D.T_uniform q hq) (D.T_spread q hq),?_⟩
  · exact (Nat.mul_comm _ _).trans ((direction_uniform_parent_count (D.T q) D.L (D.T_uniform q hq)).symm.trans (D.T_card q hq))
  · intro p hp g hg
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (D.Z_parent q hq p hp hg)
    rw [←directionParent_nested hn v]
    exact Finset.mem_image_of_mem _ (D.fine_parent q hq p hp v hv)

/-- A subsequent zoom multiplicity H is bounded by the preceding
coarse uniform child count, so the common direction family sizes
telescope. All labels refer to actual direction cells. -/
theorem split_next_direction_bound {k m j n M N:ℕ}{P:Finset (Param (k+m))}
    {S:Param (k+m)→Finset (Lattice (k*m))}{γ C:ℝ}(hn:j-n≤n)(hC:0≤C)
    (D:FurstSplitData k m j n (j-n) M N P S γ C)(q:Param (k+m))(hq:q∈D.Q)
    (g:Lattice (k*m))(H Mnext Kdir:ℕ)(hH:0<H)
    (hF:H≤((D.T q).filter fun v=>directionParent n (j-n) v=g).card)
    (hSize:D.Mc≤Kdir*H*Mnext):
    ((D.T q).image (directionParent n (j-n))).card≤Kdir*Mnext:=by
  have hg:g∈(D.T q).image (directionParent n (j-n)):=by
    have H0:0<((D.T q).filter fun v=>directionParent n (j-n) v=g).card:=hH.trans_le hF
    obtain ⟨v,hv⟩:=Finset.card_pos.mp H0
    exact Finset.mem_image.mpr ⟨v,(Finset.mem_filter.mp hv).1,(Finset.mem_filter.mp hv).2⟩
  have hHL:H≤D.L:=hF.trans_eq (D.T_uniform q hq g hg)
  have hC':=((split_common_direction_family hn hC D q hq).1)
  apply Nat.le_of_mul_le_mul_right _ D.L_pos
  rw [hC']
  exact hSize.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hHL)).trans_eq (by ring))

/-- Scalar telescoping local gain. If the common family is not
large compared to the local shading, use the actual regular
projection estimate. Otherwise the genuine ratio of consecutive
direction cardinalities pays for the missing block. -/
theorem telescoping_projection_gain {δ b u κ M Mnext K D F:ℝ}
    (hδ:0<δ)(hδ1:δ≤1)(hb:0<b)(hu:0≤u)(hκ:0≤κ)(hκu:u≤b*κ)
    (hM:0<M)(hNext:0<Mnext)(hK:0<K)(hD:M≤D)(hDN:D≤K*Mnext)(hTriv:M≤F)
    (hGood:δ^b*D≤M→M*δ^(-u)/2≤F):
    δ^(-u)*(M/Mnext)^κ ≤ 2*K^κ*(F/M):=by
  have hRatio:M/Mnext≤K:=(div_le_iff₀ hNext).mpr (hD.trans hDN)
  have hRpos:0<M/Mnext:=div_pos hM hNext
  by_cases hSmall:δ^b*D≤M
  · have H:=hGood hSmall
    have H1:δ^(-u)/2≤F/M:=(le_div_iff₀ hM).mpr (by convert H using 1 <;> ring)
    have H2:=Real.rpow_le_rpow hRpos.le hRatio hκ
    calc
      _ ≤ δ^(-u)*K^κ:=mul_le_mul_of_nonneg_left H2 (Real.rpow_nonneg hδ.le _)
      _=2*K^κ*(δ^(-u)/2):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_left H1 (by positivity)
  · have H:M/Mnext≤K*δ^b:= (div_le_iff₀ hNext).mpr ((lt_of_not_ge hSmall).le.trans
      ((mul_le_mul_of_nonneg_left hDN (Real.rpow_nonneg hδ.le _)).trans_eq (by ring)))
    have H1:1≤F/M:=(le_div_iff₀ hM).mpr (by simpa using hTriv)
    have H2:δ^(b*κ)≤δ^u:=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hκu
    calc
      _ ≤ δ^(-u)*(K*δ^b)^κ:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hRpos.le H hκ) (Real.rpow_nonneg hδ.le _)
      _=K^κ*(δ^(-u)*δ^(b*κ)):=by rw [Real.mul_rpow hK.le (Real.rpow_nonneg hδ.le _),←Real.rpow_mul hδ.le];ring
      _ ≤ K^κ*(δ^(-u)*δ^u):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H2 (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg hK.le _)
      _=K^κ:=by rw [←Real.rpow_add hδ,neg_add_cancel,Real.rpow_zero,mul_one]
      _ ≤ _:=by nlinarith only [H1,Real.rpow_nonneg hK.le κ,mul_nonneg (sub_nonneg.mpr H1) (Real.rpow_nonneg hK.le κ)]

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstPathState -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def RegularCommonAt (k m l:ℕ)(t γ u b:ℝ):Prop:=
    ∀P:Finset (Param (k+m)),RegularGridSupport l P t ((dyScale l)^(-b)) →
    ∀D:Finset (Lattice (k*m)),D.Nonempty→(∀g∈D,∀i,|gridCenter (dyScale l) g i|≤1)→
    directionGridSpread l D γ ((dyScale l)^(-b)) →
    ∀M:ℕ,0<M→(dyScale l)^b*(D.card:ℝ)≤M →
    ∀S:Param (k+m)→Finset (Lattice (k*m)),(∀p∈P,S p⊆D∧(S p).card=M)→
      (M:ℝ)*(dyScale l)^(-u)/2≤(affineGridFamily l P S).card

lemma regularGridSupport_mono {d j:ℕ}{P:Finset (Param d)}{t C C':ℝ}(h:C≤C')(H:RegularGridSupport j P t C):
    RegularGridSupport j P t C':=by
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)),fun x r R hr hR=>
    (H.2.2.2.2 x r R hr hR).trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (div_nonneg (((dyScale_pos j).le.trans hr).trans hR) ((dyScale_pos j).le.trans hr)) _))⟩

def stickyDirectionLoss (N:ℕ):ℕ:=16*furstLoss N*(N+1)
def stickyDirectionCap (k m l:ℕ):ℕ:=2^((l+2)*(k*m))
def stickyPathLoss (k m N:ℕ)(κ:ℝ):ℝ:=2*(furstProductLoss k m N:ℝ)*(stickyDirectionLoss N:ℝ)^κ
lemma stickyPathLoss_pos (k m N:ℕ)(κ:ℝ):0< stickyPathLoss k m N κ:=by unfold stickyPathLoss stickyDirectionLoss furstProductLoss furstLoss;positivity

def StickyPathWitness (k m j l h M N:ℕ)(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))(u κ:ℝ):Prop:=
  ∃p∈P,∃g:Lattice (k*m),∃Hz Mz:ℕ,0<Hz∧0<Mz∧Mz≤ stickyDirectionCap k m l∧
    Hz≤((S p).filter fun v=>directionParent j l v=g).card∧
    M≤ stickyDirectionLoss N*Hz*Mz∧
    (dyScale l)^(-u*(h:ℝ))*((Mz:ℝ)/(stickyDirectionCap k m l:ℝ))^κ ≤
      stickyPathLoss k m N κ^h*((affineGridFamily j P S).card:ℝ)/(M:ℝ)

lemma sticky_reserve_next {K C Cmax:ℝ}(hK:1≤K)(hC:1≤C)(h:ℕ)
    (hR:(K*C)^(2^(h+1))≤Cmax):
    K*C^2≤Cmax∧(K*(K*C^2))^(2^h)≤Cmax:=by
  have hK0:0≤K:=by linarith
  have hC0:0≤C:=by linarith
  have hKC:1≤K*C:=one_le_mul_of_one_le_of_one_le hK hC
  have H':(K*C)^2≤(K*C)^(2^(h+1)):=pow_le_pow_right₀ hKC (by
    rw [pow_succ]
    have H:0<(2:ℕ)^h:=by positivity
    omega)
  refine ⟨?_,?_⟩
  · have H:=mul_le_mul_of_nonneg_right hK (by positivity:0≤K*C^2)
    rw [one_mul,show K*(K*C^2)=(K*C)^2 by ring] at H
    exact H.trans (H'.trans hR)
  · rw [show K*(K*C^2)=(K*C)^2 by ring,←pow_mul,show 2*2^h=2^(h+1) by rw [pow_succ,Nat.mul_comm]]
    exact hR

lemma actual_grid_configuration_bound {k m j J:ℕ}(hj:j≤J)(P:Finset (Param (k+m)))
    (hP:P.Nonempty)(hG:GridPoints (dyScale j) P)(hU:∀p∈P,p∈unitCube (k+m))
    (S:Param (k+m)→Finset (Lattice (k*m)))(M:ℕ)(hS:∀p∈P,(S p).card=M)
    (hDir:∀p∈P,∀g∈S p,gridCenter (dyScale j) g∈unitCube (k*m)):
    P.card*M≤2^((J+2)*(k+m+k*m))∧M≤2^((J+2)*(k+m+k*m)):=by
  have hPc:=unit_grid_card_closed P hG hU
  obtain ⟨p0,hp0⟩:=hP
  have hMc:=signed_grid_card (S p0) (j:=j) (fun g hg i=>abs_le.mpr ⟨by linarith [(hDir p0 hp0 g hg i).1],(hDir p0 hp0 g hg i).2⟩)
  rw [hS p0 hp0] at hMc
  have hN:P.card*M≤2^((J+2)*(k+m+k*m)):= (Nat.mul_le_mul hPc hMc).trans (by rw [←pow_add];apply Nat.pow_le_pow_right (by norm_num);nlinarith only [hj,Nat.zero_le k,Nat.zero_le m,Nat.zero_le (k*m),Nat.mul_le_mul_right (k+m+k*m) (show j+2≤J+2 by omega)])
  exact ⟨hN,(Nat.le_mul_of_pos_left _ (Finset.card_pos.mpr ⟨p0,hp0⟩)).trans hN⟩

/-- The split exposes an actual original incident point and child
multiplicity for the preceding block: the next induction step
never assumes independence of directions. -/
theorem regular_step_first_witness {k m j n l M N:ℕ}(hlE:j-n=l)
    {P:Finset (Param (k+m))}{S:Param (k+m)→Finset (Lattice (k*m))}{t γ C:ℝ}
    (R:FurstRegularStep k m j n l M N P S t γ C)(q:Param (k+m))(hq:q∈R.split.Q):
    ∃p∈P,∃g:Lattice (k*m),0<R.split.Hz q∧0<R.split.Mz q∧R.split.Mz q≤ stickyDirectionCap k m l∧
      R.split.Hz q≤((S p).filter fun v=>directionParent j l v=g).card∧M≤ stickyDirectionLoss N*R.split.Hz q*R.split.Mz q:=by
  let D:=R.split
  obtain ⟨z,hz⟩:=(R.zoom_regular q hq).1
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
  have hpP:=R.P0_sub (Finset.mem_filter.mp (D.W_sub q hq hp)).1
  have hMz:=D.Mz_pos q hq
  have hHz:=D.Hz_pos q hq
  obtain ⟨g,hg⟩:=Finset.card_pos.mp (by rw [D.Z_card q hq p hp];exact hMz)
  have hCap:D.Mz q≤ stickyDirectionCap k m l:=by
    have H:=signed_grid_card (D.Z q p) (j:=j-n) (fun g hg i=>abs_le.mpr ⟨by linarith [(R.zoom_dir q hq p hp g hg i).1],(R.zoom_dir q hq p hp g hg i).2⟩)
    rwa [D.Z_card q hq p hp,hlE] at H
  have hHz':D.Hz q≤((S p).filter fun v=>directionParent j l v=g).card:=by
    have H:=D.zoom_multiplicity q hq p hp g hg
    rw [hlE] at H
    exact H.trans (Finset.card_le_card (Finset.filter_subset_filter _ (D.fine_sub q hq p hp)))
  exact ⟨p,hpP,g,hHz,hMz,hCap,hHz',D.zoom_size q hq⟩

/-- Multiply the actual normalized split inequality and adjacent
gain, preserving the cardinality ratio as a telescoping potential. -/
lemma sticky_path_scalar_step {δ u κ m mn Dmax Fc Fz F0 Mc M P L:ℝ}{h:ℕ}
    (hδ:0 < δ)(hm:0 < m)(hmn:0 < mn)(hD:0 < Dmax)(hM:0 < M)(hMc:0 < Mc)(hP:0 < P)(hL:0 < L)
    (hF0:0 ≤ F0)(hFz:0 ≤ Fz)(hFc:0 ≤ Fc)(hκ:0 ≤ κ)
    (hProd:Fc*Fz*M≤P*F0*Mc*m)
    (hRec:δ^(-u*(h:ℝ))*(mn/Dmax)^κ≤(P*L)^h*(Fc/Mc))
    (hGain:δ^(-u)*(m/mn)^κ≤L*(Fz/m)):
    δ^(-u*((h+1:ℕ):ℝ))*(m/Dmax)^κ ≤(P*L)^(h+1)*(F0/M):=by
  have hRatio: (Fc/Mc)*(Fz/m) ≤ P*(F0/M):=by
    rw [div_mul_div_comm, ←mul_div_assoc]
    exact (div_le_div_iff₀ (mul_pos hMc hm) hM).2 (by convert hProd using 1 <;> ring)
  have H:=mul_le_mul hRec hGain (by positivity) (by positivity)
  have H1:((mn/Dmax)^κ)*((m/mn)^κ)=(m/Dmax)^κ:=by
    rw [←Real.mul_rpow (div_nonneg hmn.le hD.le) (div_nonneg hm.le hmn.le)]
    congr 1
    field_simp <;> ring
  have H2:δ^(-u*(h:ℝ))*(mn/Dmax)^κ*(δ^(-u)*(m/mn)^κ)=
      δ^(-u*((h+1:ℕ):ℝ))*(m/Dmax)^κ:=by
    rw [show δ^(-u*(h:ℝ))*(mn/Dmax)^κ*(δ^(-u)*(m/mn)^κ)=
      (δ^(-u*(h:ℝ))*δ^(-u))*((mn/Dmax)^κ*(m/mn)^κ) by ring,H1,←Real.rpow_add hδ]
    push_cast
    congr 2
    ring
  rw [H2] at H
  refine H.trans ?_
  calc
    _=(P*L)^h*L*((Fc/Mc)*(Fz/m)):=by ring
    _≤(P*L)^h*L*(P*(F0/M)):=mul_le_mul_of_nonneg_left hRatio (by positivity)
    _=_:=by rw [pow_succ];ring

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchLinearInterpolation -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def clampBranch (n:ℕ)(b:ℕ→ℝ):ℕ→ℝ:=fun i=>b (min i n)

lemma clampBranch_increment {n:ℕ}{b:ℕ→ℝ}{D:ℝ}(hD:0 ≤ D)
    (h:∀i<n,0 ≤ b (i+1)-b i∧b (i+1)-b i ≤ D):
    ∀i,0 ≤ clampBranch n b (i+1)-clampBranch n b i∧clampBranch n b (i+1)-clampBranch n b i ≤ D:=by
  intro i
  by_cases hi:i<n
  · unfold clampBranch
    rw [min_eq_left (by omega:i+1 ≤ n),min_eq_left hi.le]
    exact h i hi
  · unfold clampBranch
    rw [min_eq_right (by omega:n ≤ i+1),min_eq_right (le_of_not_gt hi),sub_self]
    exact ⟨le_rfl,hD⟩

lemma branch_discrete_diff {b:ℕ→ℝ}{D:ℝ}
    (h:∀i,0 ≤ b (i+1)-b i∧b (i+1)-b i ≤ D){i j:ℕ}(hij:i ≤ j):
    0 ≤ b j-b i∧b j-b i ≤ D*((j:ℝ)-(i:ℝ)):=by
  obtain ⟨l,rfl⟩:=Nat.exists_eq_add_of_le hij
  induction l with
  |zero=>simp
  |succ l ih=>
    have ih':=ih (by omega)
    obtain ⟨h0,h1⟩:=h (i+l)
    rw [←Nat.add_assoc]
    refine ⟨by linarith only [ih'.1,h0],?_⟩
    push_cast
    push_cast at ih'
    nlinarith only [ih'.2,h1]

def branchLineNonneg (b:ℕ→ℝ)(x:ℝ):ℝ:=
  b ⌊x⌋₊+(x-(⌊x⌋₊:ℝ))*(b (⌊x⌋₊+1)-b ⌊x⌋₊)

def branchLine (b:ℕ→ℝ)(x:ℝ):ℝ:=branchLineNonneg b (max x 0)

lemma branchLineNonneg_left {b:ℕ→ℝ}{D x:ℝ}(hx:0 ≤ x)
    (h:∀i,0 ≤ b (i+1)-b i∧b (i+1)-b i ≤ D):
    0 ≤ branchLineNonneg b x-b ⌊x⌋₊∧branchLineNonneg b x-b ⌊x⌋₊ ≤ D*(x-(⌊x⌋₊:ℝ)):=by
  have H:0 ≤ x-(⌊x⌋₊:ℝ):=sub_nonneg.mpr (Nat.floor_le hx)
  have hInc:=h ⌊x⌋₊
  unfold branchLineNonneg
  rw [add_sub_cancel_left]
  exact ⟨mul_nonneg H hInc.1,(mul_le_mul_of_nonneg_left hInc.2 H).trans_eq (by ring)⟩

lemma branchLineNonneg_right {b:ℕ→ℝ}{D x:ℝ}(hx:0 ≤ x)
    (h:∀i,0 ≤ b (i+1)-b i∧b (i+1)-b i ≤ D):
    0 ≤ b (⌊x⌋₊+1)-branchLineNonneg b x∧b (⌊x⌋₊+1)-branchLineNonneg b x ≤ D*((⌊x⌋₊:ℝ)+1-x):=by
  have H:0 ≤ (⌊x⌋₊:ℝ)+1-x:=sub_nonneg.mpr (Nat.lt_floor_add_one x).le
  have hInc:=h ⌊x⌋₊
  unfold branchLineNonneg
  rw [show b (⌊x⌋₊+1)-(b ⌊x⌋₊+(x-(⌊x⌋₊:ℝ))*(b (⌊x⌋₊+1)-b ⌊x⌋₊))=((⌊x⌋₊:ℝ)+1-x)*(b (⌊x⌋₊+1)-b ⌊x⌋₊) by ring]
  exact ⟨mul_nonneg H hInc.1,(mul_le_mul_of_nonneg_left hInc.2 H).trans_eq (by ring)⟩

lemma branchLineNonneg_diff {b:ℕ→ℝ}{D x y:ℝ}(hx:0 ≤ x)(hxy:x ≤ y)
    (h:∀i,0 ≤ b (i+1)-b i∧b (i+1)-b i ≤ D):
    0 ≤ branchLineNonneg b y-branchLineNonneg b x∧branchLineNonneg b y-branchLineNonneg b x ≤ D*(y-x):=by
  have hF:⌊x⌋₊ ≤ ⌊y⌋₊:=Nat.floor_mono hxy
  by_cases he:⌊x⌋₊=⌊y⌋₊
  · unfold branchLineNonneg
    rw [he,show b ⌊y⌋₊+(y-(⌊y⌋₊:ℝ))*(b (⌊y⌋₊+1)-b ⌊y⌋₊)-
      (b ⌊y⌋₊+(x-(⌊y⌋₊:ℝ))*(b (⌊y⌋₊+1)-b ⌊y⌋₊))=(y-x)*(b (⌊y⌋₊+1)-b ⌊y⌋₊) by ring]
    exact ⟨mul_nonneg (sub_nonneg.mpr hxy) (h _).1,(mul_le_mul_of_nonneg_left (h _).2 (sub_nonneg.mpr hxy)).trans_eq (by ring)⟩
  · have hI:⌊x⌋₊+1 ≤ ⌊y⌋₊:=by omega
    have hX:=branchLineNonneg_right hx h
    have hY:=branchLineNonneg_left (hx.trans hxy) h
    have hMid:=branch_discrete_diff h hI
    push_cast at hMid
    exact ⟨by linarith only [hX.1,hMid.1,hY.1],by nlinarith only [hX.2,hMid.2,hY.2]⟩

/-- Actual global piecewise-linear interpolation of a nondecreasing
finite branching sequence, constant outside the nonnegative
range, with preserved Lipschitz bound and exact integer values. -/
theorem branchLine_actual {b:ℕ→ℝ}{D:ℝ≥0}
    (h:∀i,0 ≤ b (i+1)-b i∧b (i+1)-b i ≤ (D:ℝ)):
    Monotone (branchLine b)∧LipschitzWith D (branchLine b)∧∀i:ℕ,branchLine b (i:ℝ)=b i:=by
  have hMon:Monotone (branchLine b):=by
    intro x y hxy
    unfold branchLine
    exact sub_nonneg.mp (branchLineNonneg_diff (le_max_right _ _) (max_le_max_right 0 hxy) h).1
  refine ⟨hMon,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have H:dist (max x 0) (max y 0) ≤ dist x y:=by
      simpa using (LipschitzWith.id.max_const (0:ℝ)).dist_le_mul x y
    by_cases hxy:x ≤ y
    · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hMon hxy))]
      have hD:=branchLineNonneg_diff (le_max_right _ _) (max_le_max_right 0 hxy) h
      unfold branchLine
      rw [neg_sub]
      refine hD.2.trans ?_
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (max_le_max_right 0 hxy)),neg_sub] at H
      exact mul_le_mul_of_nonneg_left H D.coe_nonneg
    · have hyx:y ≤ x:=le_of_lt (lt_of_not_ge hxy)
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hMon hyx))]
      have hD:=branchLineNonneg_diff (le_max_right _ _) (max_le_max_right 0 hyx) h
      unfold branchLine
      refine hD.2.trans ?_
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (max_le_max_right 0 hyx))] at H
      exact mul_le_mul_of_nonneg_left H D.coe_nonneg
  · intro i
    simp [branchLine,branchLineNonneg,max_eq_left (Nat.cast_nonneg i)]

theorem finite_branchLine_actual (n:ℕ)(b:ℕ→ℝ)(D:ℝ≥0)
    (h:∀i<n,0 ≤ b (i+1)-b i∧b (i+1)-b i ≤ (D:ℝ)):
    Monotone (branchLine (clampBranch n b))∧LipschitzWith D (branchLine (clampBranch n b))∧
      ∀i ≤ n,branchLine (clampBranch n b) (i:ℝ)=b i:=by
  obtain ⟨hm,hLip,hInt⟩:=branchLine_actual (D:=D) (clampBranch_increment D.coe_nonneg h)
  exact ⟨hm,hLip,fun i hi=>by rw [hInt,clampBranch,min_eq_left hi]⟩

end
end R339.CSWZ

end

/-! ## R339.CSWZBranchAffineInterpolation -/

@[expose] public section
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2000000

/-- Interpolation of an actual affine lower bound, with no extra
grid rounding loss. It uses both adjacent integer endpoint values. -/
lemma finite_branchLine_affine_lower (n:ℕ)(b:ℕ→ℝ)(A B:ℝ)
    (h:∀i≤n,A*(i:ℝ)+B≤b i):
    ∀x∈Icc (0:ℝ) (n:ℝ),A*x+B≤branchLine (clampBranch n b) x:=by
  intro x hx
  have hx0:0≤x:=hx.1
  have hi:⌊x⌋₊≤n:=by
    exact_mod_cast ((Nat.floor_le hx0).trans hx.2)
  by_cases he:⌊x⌋₊=n
  · have hEq:x=(n:ℝ):=le_antisymm hx.2 (by simpa only [he] using Nat.floor_le hx0)
    rw [hEq]
    simpa [branchLine,branchLineNonneg,clampBranch] using h n le_rfl
  · have hi1:⌊x⌋₊+1≤n:=by omega
    let w:ℝ:=x-(⌊x⌋₊:ℝ)
    have hw0:0≤w:=sub_nonneg.mpr (Nat.floor_le hx0)
    have hw1:w≤1:=by unfold w;linarith only [Nat.lt_floor_add_one x]
    have H0:=mul_le_mul_of_nonneg_left (h ⌊x⌋₊ hi) (sub_nonneg.mpr hw1)
    have H1:=mul_le_mul_of_nonneg_left (h (⌊x⌋₊+1) hi1) hw0
    unfold branchLine branchLineNonneg
    simp only [max_eq_left hx0,clampBranch,min_eq_left hi,min_eq_left hi1]
    push_cast at H1
    have Hx:A*x+B=(1-w)*(A*(⌊x⌋₊:ℝ)+B)+w*(A*((⌊x⌋₊:ℝ)+1)+B):=by unfold w;ring
    change A*x+B ≤ b ⌊x⌋₊+w*(b (⌊x⌋₊+1)-b ⌊x⌋₊)
    rw [Hx]
    nlinarith only [H0,H1]

lemma finite_branchLine_affine_upper (n:ℕ)(b:ℕ→ℝ)(A B:ℝ)
    (h:∀i≤n,b i≤A*(i:ℝ)+B):
    ∀x∈Icc (0:ℝ) (n:ℝ),branchLine (clampBranch n b) x≤A*x+B:=by
  intro x hx
  have hx0:0≤x:=hx.1
  have hi:⌊x⌋₊≤n:=by exact_mod_cast ((Nat.floor_le hx0).trans hx.2)
  by_cases he:⌊x⌋₊=n
  · have hEq:x=(n:ℝ):=le_antisymm hx.2 (by simpa only [he] using Nat.floor_le hx0)
    rw [hEq]
    simpa [branchLine,branchLineNonneg,clampBranch] using h n le_rfl
  · have hi1:⌊x⌋₊+1≤n:=by omega
    let w:ℝ:=x-(⌊x⌋₊:ℝ)
    have hw0:0≤w:=sub_nonneg.mpr (Nat.floor_le hx0)
    have hw1:w≤1:=by unfold w;linarith only [Nat.lt_floor_add_one x]
    have H0:=mul_le_mul_of_nonneg_left (h ⌊x⌋₊ hi) (sub_nonneg.mpr hw1)
    have H1:=mul_le_mul_of_nonneg_left (h (⌊x⌋₊+1) hi1) hw0
    unfold branchLine branchLineNonneg
    simp only [max_eq_left hx0,clampBranch,min_eq_left hi,min_eq_left hi1]
    push_cast at H1
    have Hx:A*x+B=(1-w)*(A*(⌊x⌋₊:ℝ)+B)+w*(A*((⌊x⌋₊:ℝ)+1)+B):=by unfold w;ring
    change b ⌊x⌋₊+w*(b (⌊x⌋₊+1)-b ⌊x⌋₊)≤A*x+B
    rw [Hx]
    nlinarith only [H0,H1]

/-- Terminal lower-tail bound at every real scale follows from the
actual discrete inequalities on a finite integer profile. -/
lemma finite_branchLine_terminal_upper {n:ℕ}{b:ℕ→ℝ}{D:ℝ≥0}
    (hb:∀i<n,0≤b (i+1)-b i∧b (i+1)-b i≤(D:ℝ))
    (k e:ℝ)(hTail:∀i≤n,b n-b i≤k*((n:ℝ)-(i:ℝ))+e):
    ∀x∈Icc (0:ℝ) (n:ℝ),
      branchLine (clampBranch n b) n-branchLine (clampBranch n b) x≤k*((n:ℝ)-x)+e:=by
  have hL:=finite_branchLine_affine_lower n b k (b n-k*(n:ℝ)-e)
    (fun i hi=>by have H:=hTail i hi;nlinarith only [H])
  intro x hx
  rw [(finite_branchLine_actual n b D hb).2.2 n le_rfl]
  have H:=hL x hx
  nlinarith only [H]
end
end R339.CSWZ

end

/-! ## R339.CSWZActualBranchProfile -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology NNReal ENNReal
noncomputable section
set_option maxHeartbeats 4000000

def macroLog (B:ℕ):ℝ:=(B:ℝ)*Real.log 2
def cubeBranchLog {d:ℕ}(B:ℕ)(P:Finset (Param d))(i:ℕ):ℝ:=
  Real.log ((cubeParent B i P).card:ℝ)/macroLog B

lemma macroLog_pos {B:ℕ}(hB:0<B):0 < macroLog B:=mul_pos (Nat.cast_pos.mpr hB) (Real.log_pos (by norm_num))
lemma baseScale_log (B n:ℕ):Real.log (baseScale B n)=-(macroLog B)*(n:ℝ):=by
  unfold baseScale dyScale macroLog
  rw [Real.log_pow,Real.log_inv]
  push_cast
  ring

lemma cubeBranchLog_step {d B n:ℕ}{P:Finset (Param d)}(hB:0<B)
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    (hHalf:∀p∈P,∀i,0≤p i∧p i<1){i:ℕ}(hi:i<n):
    0≤cubeBranchLog B P (i+1)-cubeBranchLog B P i∧cubeBranchLog B P (i+1)-cubeBranchLog B P i≤(d:ℝ):=by
  have hP:=cubeUniform_nonempty hU
  have hPi:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=i)
  obtain ⟨R,hR,hFib⟩:=(cubeUniform_levels hPg hU).2 i hi
  obtain ⟨u,hu⟩:=hP.image (snap (baseScale B i))
  have HU:=cubeChildren_count_bound (cubeParent_grid B (i+1) P) (cubeParent_half hHalf) u
    (by rw [cubeParent_nested (Nat.le_succ i)];exact hu)
  rw [hFib u hu] at HU
  have hStep:(cubeParent B (i+1) P).card=(cubeParent B i P).card*R:=by
    rw [cubeChildren_card_sum B i,cubeParent_nested (Nat.le_succ i),Finset.sum_congr rfl (fun u hu=>hFib u hu)]
    simp
  have hR0:0<(R:ℝ):=by exact_mod_cast hR
  have hR1:1≤(R:ℝ):=by exact_mod_cast (Nat.succ_le_of_lt hR)
  have hRU':(R:ℝ)≤(((2:ℝ)^B)^d):=by exact_mod_cast HU
  have hE:cubeBranchLog B P (i+1)-cubeBranchLog B P i=Real.log (R:ℝ)/macroLog B:=by
    unfold cubeBranchLog
    rw [hStep,Nat.cast_mul,Real.log_mul hPi.ne' hR0.ne']
    ring
  rw [hE]
  refine ⟨div_nonneg (Real.log_nonneg hR1) (macroLog_pos hB).le,?_⟩
  apply (div_le_iff₀ (macroLog_pos hB)).mpr
  have H:=Real.log_le_log hR0 hRU'
  rw [Real.log_pow,Real.log_pow] at H
  unfold macroLog
  simpa [mul_assoc] using H

/-- Actual continuous branching profile in the source dimension d,
with exact integer logarithms and Lipschitz slope at every real scale. -/
theorem actual_cube_branch_profile {d B n:ℕ}{P:Finset (Param d)}(hB:0<B)
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    (hHalf:∀p∈P,∀i,0≤p i∧p i<1):
    let f:=branchLine (clampBranch n (cubeBranchLog B P))
    Monotone f∧LipschitzWith (d:ℝ≥0) f∧f 0=0∧
      (∀i≤n,f (i:ℝ)=cubeBranchLog B P i)∧
      f n=Real.log (P.card:ℝ)/macroLog B:=by
  let f:=branchLine (clampBranch n (cubeBranchLog B P))
  have H:=finite_branchLine_actual n (cubeBranchLog B P) (d:ℝ≥0)
    (fun i hi=>by simpa only [NNReal.coe_natCast] using cubeBranchLog_step hB hPg hU hHalf hi)
  have h0:f 0=0:=by
    have H0:=H.2.2 0 (Nat.zero_le n)
    rw [Nat.cast_zero] at H0
    unfold f
    rw [H0,cubeBranchLog,cubeParent_zero_card (cubeUniform_nonempty hU) hHalf]
    simp
  refine ⟨H.1,H.2.1,h0,H.2.2,?_⟩
  rw [H.2.2 n le_rfl,cubeBranchLog,cubeParent_id hPg]

lemma cubeBranchLog_frostman {d B n:ℕ}{P:Finset (Param d)}(hB:0<B)
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    {t C:ℝ}(hC:0<C)(hF:LiteralGridFrostman (baseScale B n) t C (B*n) P):
    ∀i≤n,t*(i:ℝ)-Real.log C/macroLog B≤cubeBranchLog B P i:=by
  intro i hi
  have H:=uniform_frostman_coarse_count hPg hU hC hF hi
  have hCard:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast parentCard_pos P (cubeUniform_nonempty hU) (n:=i)
  have HL:=Real.log_le_log (by norm_num:0<(1:ℝ)) H
  rw [Real.log_one,Real.log_mul (mul_ne_zero hC.ne' (Real.rpow_pos_of_pos (baseScale_pos B i) t).ne') hCard.ne',
    Real.log_mul hC.ne' (Real.rpow_pos_of_pos (baseScale_pos B i) t).ne',Real.log_rpow (baseScale_pos B i),baseScale_log] at HL
  unfold cubeBranchLog
  apply (le_div_iff₀ (macroLog_pos hB)).mpr
  rw [sub_mul,div_mul_cancel₀ _ (macroLog_pos hB).ne']
  nlinarith only [HL]

lemma cubeBranchLog_KT_tail {d B n:ℕ}{P:Finset (Param d)}(hB:0<B)
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    {t C:ℝ}(hC:0<C)(hKT:LiteralGridKatzTao (baseScale B n) t C (B*n) P):
    ∀i≤n,cubeBranchLog B P n-cubeBranchLog B P i≤t*((n:ℝ)-(i:ℝ))+Real.log C/macroLog B:=by
  intro i hi
  have hP:=cubeUniform_nonempty hU
  obtain ⟨u,hu⟩:=hP.image (snap (baseScale B i))
  obtain ⟨v,hv⟩:=cubeParent_grid B i P u hu
  have hRatio:=descendant_ratio hPg hU hi le_rfl hu
  rw [hv,desc_eq_filter_grid,cubeParent_id hPg] at hRatio
  have HK:=hKT (B*i) (Nat.mul_le_mul_left _ hi) v
  rw [gridPoint_card (baseScale_pos B n) (gridPoint_subset hPg (Finset.filter_subset _ _))] at HK
  change ((P.filter fun x=>x∈gridCell (baseScale B i) v).card:ℝ)≤C*(baseScale B i/baseScale B n)^t at HK
  rw [hRatio] at HK
  have hN:0<(P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hI:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast (parentCard_pos P hP (n:=i))
  have hLog:=Real.log_le_log (div_pos hN hI) HK
  rw [Real.log_div hN.ne' hI.ne',
      Real.log_mul hC.ne' (Real.rpow_pos_of_pos (div_pos (baseScale_pos B i) (baseScale_pos B n)) t).ne',
      Real.log_rpow (div_pos (baseScale_pos B i) (baseScale_pos B n)),
      Real.log_div (baseScale_pos B i).ne' (baseScale_pos B n).ne',baseScale_log,baseScale_log] at hLog
  unfold cubeBranchLog
  rw [cubeParent_id hPg,←sub_div]
  apply (div_le_iff₀ (macroLog_pos hB)).mpr
  rw [add_mul,div_mul_cancel₀ _ (macroLog_pos hB).ne']
  nlinarith only [hLog]

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstGainArithmetic -/

@[expose] public section
namespace R339.CSWZ
open scoped Classical BigOperators NNReal
noncomputable section
set_option maxHeartbeats 2000000
/-- Exact normalized ratio multiplication, preserving the actual
positive shading sizes. -/
lemma denseGain_product_arith {L a b P F Fc Fz M Mc Mz:ℝ}
    (hL:0<L)(hP:0<P)(hM:0<M)(hMc:0<Mc)(hMz:0<Mz)
    (hFz:0≤Fz)(hFc:0≤Fc)
    (hCoarse:Real.exp (L*a)*Mc≤Fc)(hFine:Real.exp (L*b)*Mz≤Fz)
    (hProd:Fc*Fz*M≤P*F*Mc*Mz):
    Real.exp (L*(a+b-Real.log P/L))*M≤F:=by
  have hMProd:Real.exp (L*a)*Real.exp (L*b)*Mc*Mz*M≤Fc*Fz*M:=by
    have H:=mul_le_mul hCoarse hFine (by positivity) hFc
    convert mul_le_mul_of_nonneg_right H hM.le using 1 <;> ring
  rw [←Real.exp_add,←mul_add] at hMProd
  have hE:Real.exp (L*(a+b-Real.log P/L))=Real.exp (L*(a+b))/P:=by
    rw [show L*(a+b-Real.log P/L)=L*(a+b)-Real.log P by field_simp [hL.ne'] <;> ring,
      Real.exp_sub,Real.exp_log hP]
  rw [hE]
  have h := hMProd.trans hProd
  apply (mul_le_mul_iff_left₀ (mul_pos (mul_pos hP hMc) hMz)).mp
  convert h using 1 <;> (try field_simp [hP.ne']) <;> ring

end
end R339.CSWZ

end

/-! ## R339.CSWZGridDirectionStrict -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 2000000
def StrictGridDirection {d:ℕ}(j:ℕ)(g:Lattice d):Prop:=
  ∀i,0≤gridCenter (dyScale j) g i∧gridCenter (dyScale j) g i<1

lemma strictGridDirection_unit {d j:ℕ}{g:Lattice d}(h:StrictGridDirection j g):
    gridCenter (dyScale j) g∈unitCube d:=fun i=>⟨(h i).1,(h i).2.le⟩

lemma strictGridDirection_parent {d j n:ℕ}(g:Lattice d)(h:StrictGridDirection j g):
    StrictGridDirection n (directionParent j n g):=by
  have H:∀i,0≤gridCenter (dyScale j) g i∧gridCenter (dyScale j) g i<1:=h
  intro i
  have hG:gridCenter (dyScale n) (directionParent j n g) i≤gridCenter (dyScale j) g i:=
    ((gridCell_iff (dyScale_pos n) _ _).mpr rfl i).1
  exact ⟨(snap_unit (dyScale_pos n) (strictGridDirection_unit h) i).1,hG.trans_lt (H i).2⟩

end
end R339.CSWZ

end

/-! ## R339.CSWZFurstDensityGain -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

/-- An actual local normalized affine-cell gain, for every dense
subconfiguration of the specified genuine uniform point reference.
The exponent is measured in B-level log units. -/
def DenseFurstGain (B k m j:ℕ)(U:Finset (Param (k+m)))(γ C a:ℝ):Prop:=
  ∀P:Finset (Param (k+m)),P.Nonempty→P⊆U→(U.card:ℝ) ≤ C*P.card→
  ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
  (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection (B*j) g)→
  (∀p∈P,directionGridSpread (B*j) (S p) γ C)→
  Real.exp (macroLog B*a)*(M:ℝ) ≤ (affineGridFamily (B*j) P S).card

lemma denseGain_trivial (B k m j:ℕ)(U:Finset (Param (k+m)))(γ C:ℝ):
    DenseFurstGain B k m j U γ C 0:=by
  intro P hP hPU hDensity M hM S hS hDir hSp
  obtain ⟨p,hp⟩:=hP
  have H:=affineGridFamily_shading_lower (j:=B*j) (S:=S) hp
  rw [hS p hp] at H
  simpa only [mul_zero,Real.exp_zero,one_mul] using (show (M:ℝ) ≤ (affineGridFamily (B*j) P S).card by exact_mod_cast H)

lemma denseGain_mono_constant {B k m j:ℕ}{U:Finset (Param (k+m))}{γ C C' a:ℝ}
    (hC:C ≤ C')(H:DenseFurstGain B k m j U γ C' a):
    DenseFurstGain B k m j U γ C a:=by
  intro P hP hPU hDensity M hM S hS hDir hSp
  exact H P hP hPU (hDensity.trans (mul_le_mul_of_nonneg_right hC (Nat.cast_nonneg _))) M hM S hS hDir
    (fun p hp=>directionGridSpread_mono_constant hC (hSp p hp))

lemma denseGain_mono_exponent {B k m j:ℕ}{U:Finset (Param (k+m))}{γ C a a':ℝ}
    (hB:0 < B)(ha:a ≤ a')(H:DenseFurstGain B k m j U γ C a'):
    DenseFurstGain B k m j U γ C a:=by
  intro P hP hPU hDensity M hM S hS hDir hSp
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ha (macroLog_pos hB).le))
    (Nat.cast_nonneg _)).trans (H P hP hPU hDensity M hM S hS hDir hSp)

/-- Actual density-preserving geometric split receives the two
separate local estimates, with an explicit logarithmic loss. No
independence of shadings or approximate point-grid identity. -/
theorem actual_denseGain_split {B k m j n Jbase:ℕ}(hB:0 < B)(hn:n ≤ j)(hj:j ≤ Jbase)
    (U:Finset (Param (k+m)))(hUg:GridPoints (baseScale B j) U)(hU:CubeUniform B j U)
    (hBox:∀p∈U,p∈unitCube (k+m))(γ C a b:ℝ)(hC:1 ≤ C):
    let N:=(B*Jbase+2)*(k+m+k*m)
    let K:=regularStepLoss (k+m) N 0
    DenseFurstGain B k m n (cubeParent B n U) γ (K*C) a →
    (∀q∈cubeParent B n U,DenseFurstGain B k m (j-n) (uniformZoomLevel B n (j-n) U q) γ (K*C) b) →
    DenseFurstGain B k m j U γ C (a+b-Real.log (furstProductLoss k m N)/macroLog B):=by
  let N:=(B*Jbase+2)*(k+m+k*m)
  let K:=regularStepLoss (k+m) N 0
  dsimp only
  intro HC HF P hPn hPU hDensity M hM S hS hDir hSp
  have hDirU:∀p∈P,∀g∈S p,gridCenter (dyScale (B*j)) g∈unitCube (k*m):=fun p hp g hg=>strictGridDirection_unit (hDir p hp g hg)
  obtain ⟨hN,hMN⟩:=actual_grid_configuration_bound (Nat.mul_le_mul_left B hj) P hPn
    (gridPoint_subset hUg hPU) (fun p hp=>hBox p (hPU hp)) S M hS hDirU
  obtain ⟨R⟩:=actual_furst_density_step hn U P hUg hU hBox hPU hPn S M N hM hMN hN γ C hC hDensity hS hDirU hSp
  let D:=R.split
  have hK:=regularStepLoss_bounds (k+m) N 0
  have hC0:0 ≤ C:=by linarith
  have hcSp:∀q∈D.Q,directionGridSpread (B*n) (D.T q) γ (K*C):=fun q hq=>
    directionGridSpread_mono_constant (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.1 hC0) (D.T_spread q hq)
  have hCoarseDir:∀q∈D.Q,∀g∈D.T q,StrictGridDirection (B*n) g:=by
    intro q hq g hg
    obtain ⟨p,hp,v,hv,rfl⟩:=D.T_parent q hq g hg
    exact strictGridDirection_parent v (hDir p (R.P0_sub (Finset.mem_filter.mp hp).1) v hv)
  have hCoarse:=HC D.Q R.Q_nonempty R.Q_sub R.Q_density D.Mc D.Mc_pos D.T D.T_card hCoarseDir hcSp
  obtain ⟨q,hq⟩:=R.Q_nonempty
  let Z:=zoomPoints (B*n) q (D.W q)
  let SZ:=zoomShadings (B*n) q (D.Z q)
  have hZpos:Z.Nonempty:=(R.zoom_nonempty q hq).image _
  have hZsub:Z⊆uniformZoomLevel B n (j-n) U q:=R.zoom_sub q hq
  have hZdensity:((uniformZoomLevel B n (j-n) U q).card:ℝ) ≤ K*C*Z.card:=by
    rw [show Z.card=(D.W q).card from zoomPoints_card _ _ _]
    exact R.zoom_density q hq
  have hZcard:∀x∈Z,(SZ x).card=D.Mz q:=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    unfold SZ zoomShadings
    rw [zoomMap_inv]
    exact D.Z_card q hq p hp
  have hScale:B*j-B*n=B*(j-n):=(Nat.mul_sub_left_distrib _ _ _).symm
  have hZdir:∀x∈Z,∀g∈SZ x,StrictGridDirection (B*(j-n)) g:=by
    intro x hx g hg
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    unfold SZ zoomShadings at hg
    rw [zoomMap_inv] at hg
    rw [←hScale]
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (D.Z_parent q hq p hp hg)
    exact strictGridDirection_parent v (hDir p (R.P0_sub (Finset.mem_filter.mp (D.W_sub q hq hp)).1) v (D.fine_sub q hq p hp hv))
  have hzSp:∀x∈Z,directionGridSpread (B*(j-n)) (SZ x) γ (K*C):=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    unfold SZ zoomShadings
    rw [zoomMap_inv,←hScale]
    exact directionGridSpread_mono_constant (mul_le_mul_of_nonneg_right hK.2.2.2.2.2.2 hC0) (D.Z_spread q hq p hp)
  have hFine:=HF q (R.Q_sub hq) Z hZpos hZsub hZdensity (D.Mz q) (D.Mz_pos q hq) SZ hZcard hZdir hzSp
  have hProd:=D.product q hq
  rw [hScale] at hProd
  have hMono:(affineGridFamily (B*j) R.P0 S).card ≤ (affineGridFamily (B*j) P S).card:=
    Finset.card_le_card (affineGridFamily_mono R.P0_sub (fun _ _=>Finset.Subset.refl _))
  have hP':(affineGridFamily (B*n) D.Q D.T).card*(affineGridFamily (B*(j-n)) Z SZ).card*M≤
      furstProductLoss k m N*(affineGridFamily (B*j) P S).card*D.Mc*D.Mz q:=
    hProd.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hMono)))
  exact denseGain_product_arith (macroLog_pos hB) (by unfold furstProductLoss furstLoss;positivity)
    (by exact_mod_cast hM) (by exact_mod_cast D.Mc_pos) (by exact_mod_cast D.Mz_pos q hq)
    (by positivity) (by positivity) hCoarse hFine (by exact_mod_cast hP')

end
end R339.CSWZ

end

/-! ## R339.CSWZTranslateEnrich -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

lemma translateUnion_box {d J R:ℕ}{P:Finset (Param d)}(hHalf:∀p∈P,∀i,0≤p i∧p i<1)
    (ω:Fin R→ShiftGrid d J):∀p∈translateUnion P R shiftPoint ω,∀i,0≤p i∧p i<2:=by
  intro x hx i
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hx
  have hp:=hHalf v.2.val v.2.property i
  have hz:=shiftPoint_half (ω v.1) i
  change 0≤v.2.val i+shiftPoint (ω v.1) i∧v.2.val i+shiftPoint (ω v.1) i<2
  exact ⟨add_nonneg hp.1 hz.1,by linarith [hp.2,hz.2]⟩
lemma translateUnion_grid {d J R:ℕ}{P:Finset (Param d)}(hPg:GridPoints (dyScale J) P)(ω:Fin R→ShiftGrid d J):
    GridPoints (dyScale J) (translateUnion P R shiftPoint ω):=by
  intro x hx
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨u,hu⟩:=hPg v.2.val v.2.property
  refine ⟨u+(fun i=>((ω v.1 i).val:ℤ)),?_⟩
  change v.2.val+shiftPoint (ω v.1)=_
  rw [hu]
  funext i
  simp [gridCenter,shiftPoint,add_mul]
lemma translate_box_cell_index {d J i:ℕ}(hi:i≤J){x:Param d}(hx:∀j,0≤x j∧x j<2)
    {u:Lattice d}(hu:x∈gridCell (dyScale i) u):u∈latticeBox d ((2:ℤ)*(2:ℤ)^J):=by
  rw [←(gridCell_iff (dyScale_pos i) _ _).mp hu]
  apply gridIndex_mem_box (dyScale_pos i) (by positivity)
  intro j
  have H:=hx j
  rw [abs_of_nonneg H.1]
  have he:((2:ℤ)*(2:ℤ)^J:ℝ)*dyScale J=2:=by
    push_cast
    have H':(2:ℝ)^J*dyScale J=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
    nlinarith
  push_cast
  exact H.2.le.trans (he.symm.le.trans (mul_le_mul_of_nonneg_left (dyScale_le i J hi) (show 0≤(((2:ℤ)*(2:ℤ)^J):ℝ) by positivity)))

/-- Actual finite Katz–Tao translation enrichment (CSWZ II Lemma
3.2 probability part). Produces a concrete union of independent
shift choices, with true distinct-point lower bound, simultaneously
all dyadic cube local cardinality upper bounds, and the exact cost
of the number of shifts. -/
theorem katzTao_translate_enrich (d:ℕ){t ε:ℝ}(ht:0<t)(hε:0<ε)(hGap:0<(d:ℝ)-t-ε):
    ∃J0:ℕ,∀J≥J0,∀P:Finset (Param d),P.Nonempty→GridPoints (dyScale J) P→
      (∀p∈P,∀i,0≤p i∧p i<1)→LiteralGridKatzTao (dyScale J) t ((dyScale J)^(-ε)) J P→
      ∃R:ℕ,0<R∧∃ω:Fin R→ShiftGrid d J,
        (dyScale J)^(-t)≤((R*P.card:ℕ):ℝ)∧
        ((R*P.card:ℕ):ℝ)≤2*(dyScale J)^(-ε)*(dyScale J)^(-t)∧
        (dyScale J)^(-t)/2≤(translateUnion P R shiftPoint ω).card∧
        GridPoints (dyScale J) (translateUnion P R shiftPoint ω)∧
        (∀i≤J,∀u:Lattice d,(((translateUnion P R shiftPoint ω).filter fun p=>p∈gridCell (dyScale i) u).card:ℝ)≤
          (5:ℝ)^d*(dyScale J)^(-2*ε)*(dyScale i/dyScale J)^t):=by
  obtain ⟨J0,hTail⟩:=eventually_atTop.mp (translate_failure_eventually d hε hGap)
  refine ⟨J0,?_⟩
  intro J hJ P hP hPg hHalf hKT
  let δ:=dyScale J
  let C:=δ^(-ε)
  have hδ:=dyScale_pos J
  have hδ1:δ≤1:=by unfold δ dyScale;exact pow_le_one₀ (by norm_num) (by norm_num)
  have hC:0<C:=Real.rpow_pos_of_pos hδ _
  have hC1:1≤C:=by rw [show C=δ^(-ε) by rfl,←Real.rpow_zero δ]; exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hP0:0<(P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hPupper:(P.card:ℝ)≤C*δ^(-t):=by
    have H:=hKT 0 (Nat.zero_le J) (0:Lattice d)
    have he:P.filter (fun x=>x∈gridCell (dyScale 0) (0:Lattice d))=P:=Finset.filter_true_of_mem fun p hp i=>by
      simpa [dyScale,gridCell,Pi.zero_apply] using hHalf p hp i
    rw [he,gridPoint_card hδ hPg] at H
    change (P.card:ℝ)≤C*(dyScale 0/δ)^t at H
    rw [show dyScale 0=1 by norm_num [dyScale],one_div,Real.inv_rpow hδ.le,←Real.rpow_neg hδ.le] at H
    exact H
  let R:=⌈δ^(-t)/(P.card:ℝ)⌉₊
  have hR0:0<R:=Nat.one_le_iff_ne_zero.mp (Nat.one_le_ceil_iff.mpr (div_pos (Real.rpow_pos_of_pos hδ _) hP0)) |> Nat.pos_of_ne_zero
  let V:ℝ:=(R*P.card:ℕ)
  have hVlow:δ^(-t)≤V:=by
    have H:=Nat.le_ceil (δ^(-t)/(P.card:ℝ))
    exact_mod_cast (div_le_iff₀ hP0).mp H
  have hVup:V≤2*C*δ^(-t):=by
    have H:(R:ℝ)<δ^(-t)/(P.card:ℝ)+1:=Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg hδ.le (-t)) hP0.le)
    have H':(R:ℝ)*(P.card:ℝ)<δ^(-t)+(P.card:ℝ):=by
      have H'':=(mul_lt_mul_of_pos_right H hP0)
      rw [add_mul,div_mul_cancel₀ _ hP0.ne',one_mul] at H''
      exact H''
    dsimp [V];push_cast
    linarith [mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hδ.le (-t))]
  let T:Finset (Fin (J+1)×Lattice d):=Finset.univ.product (latticeBox d (2*(2:ℤ)^J))
  let X:=fun p:Fin (J+1)×Lattice d=>fun z:ShiftGrid d J=>(occupancy P (dyScale p.1.val) p.2 z:ℝ)
  let L:=fun p:Fin (J+1)×Lattice d=>(5:ℝ)^d*C*(dyScale p.1.val/δ)^t
  let μ:=fun p:Fin (J+1)×Lattice d=>(5:ℝ)^d*(P.card:ℝ)*(dyScale p.1.val)^d
  let H:=δ^(-ε)
  have hL:∀i∈T,0<L i:=by intro i hi;unfold L;exact mul_pos (mul_pos (by positivity) hC) (Real.rpow_pos_of_pos (div_pos (dyScale_pos _) hδ) _)
  have hX:∀i∈T,∀z,0≤X i z∧X i z≤L i:=by
    intro i hi z
    exact ⟨Nat.cast_nonneg _,occupancy_KT_bound (Nat.le_of_lt_succ i.1.isLt) hPg hKT z i.2⟩
  have hμ:∀i∈T,∑z,X i z≤(Fintype.card (ShiftGrid d J):ℝ)*μ i:=by
    intro i hi
    exact (occupancy_mean_bound (Nat.le_of_lt_succ i.1.isLt) P i.2).trans_eq (by unfold μ;ring)
  have hMean:∀i∈T,(R:ℝ)*μ i/L i≤2:=by
    intro i hi
    have hr:=dyScale_pos i.1.val
    have hr1:dyScale i.1.val≤1:=by unfold dyScale;exact pow_le_one₀ (by norm_num) (by norm_num)
    have Hpow:(dyScale i.1.val)^d≤(dyScale i.1.val)^t:=by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
    apply (div_le_iff₀ (hL i hi)).mpr
    have hVR: (R:ℝ)*(P.card:ℝ)≤2*C*δ^(-t):=by exact_mod_cast hVup
    unfold μ L
    calc
      _=(5:ℝ)^d*((R:ℝ)*(P.card:ℝ))*(dyScale i.1.val)^d:=by ring
      _≤(5:ℝ)^d*(2*C*δ^(-t))*(dyScale i.1.val)^t:=mul_le_mul (mul_le_mul_of_nonneg_left hVR (by positivity)) Hpow (by positivity) (by positivity)
      _=_:=by rw [Real.div_rpow hr.le hδ.le,Real.rpow_neg hδ.le,div_eq_mul_inv];ring
  have hColl:2*V/(Fintype.card (ShiftGrid d J):ℝ)≤4*δ^((d:ℝ)-t-ε):=by
    rw [shiftGrid_card];push_cast
    rw [dyScale_nat_rpow J d,Real.rpow_neg hδ.le]
    have h1:0<δ^(d:ℝ):=Real.rpow_pos_of_pos hδ _
    rw [div_inv_eq_mul]
    calc
      _≤2*(2*C*δ^(-t))*δ^(d:ℝ):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVup (by norm_num)) h1.le
      _=_:=by
        have he:δ^((d:ℝ)-t-ε)=δ^(-ε)*δ^(-t)*δ^(d:ℝ):=by rw [←Real.rpow_add hδ,←Real.rpow_add hδ];congr 1;ring
        rw [he];dsimp [C];ring
  have hFail:2*V/(Fintype.card (ShiftGrid d J):ℝ)+(T.card:ℝ)*Real.exp (2*(Real.exp 1-1)-H)<1:=
    (add_le_add hColl (mul_le_mul_of_nonneg_right (translate_test_card_bound d J) (Real.exp_pos _).le)).trans_lt (hTail J hJ)
  obtain ⟨ω,hω,hGood⟩:=translate_select P hP R hR0 shiftPoint shiftPoint_injective T X L μ H hL hX hμ hMean hFail
  refine ⟨R,hR0,ω,hVlow,hVup,(div_le_div_of_nonneg_right hVlow (by norm_num)).trans hω,translateUnion_grid hPg ω,?_⟩
  intro i hi u
  let X0:=translateUnion P R shiftPoint ω
  let Q:=X0.filter fun p=>p∈gridCell (dyScale i) u
  by_cases hQ:Q.Nonempty
  · obtain ⟨p,hp⟩:=hQ
    obtain ⟨hpX,hpC⟩:=Finset.mem_filter.mp hp
    have hu:u∈latticeBox d (2*(2:ℤ)^J):=translate_box_cell_index hi (translateUnion_box hHalf ω p hpX) hpC
    let z:Fin (J+1)×Lattice d:=(⟨i,Nat.lt_succ_of_le hi⟩,u)
    have hz:z∈T:=Finset.mem_product.mpr ⟨Finset.mem_univ _,hu⟩
    have Hgood:=hGood z hz
    have Hocc:=translateUnion_occupancy_le P (dyScale i) u ω
    refine (show (Q.card:ℝ)≤∑l:Fin R,X z (ω l) by dsimp [Q,X,z,X0];exact_mod_cast Hocc).trans (Hgood.le.trans_eq ?_)
    unfold L H C
    change (5:ℝ)^d*δ^(-ε)*(dyScale i/δ)^t*δ^(-ε)=_
    rw [show δ^(-2*ε)=δ^(-ε)*δ^(-ε) by rw [←Real.rpow_add hδ];congr 1;ring]
    ring
  · have he:Q=∅:=Finset.not_nonempty_iff_eq_empty.mp hQ
    change (Q.card:ℝ)≤_
    rw [he,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg (div_nonneg (dyScale_pos i).le hδ.le) _)
end
end R339.CSWZ

end

/-! ## R339.CSWZTranslateNormalize -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

def unitOrigin {d:ℕ}(u:Lattice d):Param d:=fun i=>(u i:ℝ)
def unitShiftCode {d:ℕ}(i:ℕ)(u:Lattice d):Lattice d:=fun l=>u l*(2:ℤ)^i
lemma unitShiftCode_center {d:ℕ}(i:ℕ)(u:Lattice d):
    gridCenter (dyScale i) (unitShiftCode i u)=unitOrigin u:=by
  funext l
  simp only [gridCenter,unitShiftCode,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,unitOrigin]
  have H:(2:ℝ)^i*dyScale i=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
  rw [mul_assoc,H,mul_one]
lemma unitShift_grid_iff {d:ℕ}(i:ℕ)(u v:Lattice d)(x:Param d):
    x-unitOrigin u∈gridCell (dyScale i) v↔x∈gridCell (dyScale i) (v+unitShiftCode i u):=by
  simp only [gridCell,Set.mem_setOf_eq,Pi.sub_apply,Pi.add_apply,Int.cast_add]
  have H:=congrFun (unitShiftCode_center i u)
  constructor <;> intro h l <;>
    have he:=H l <;> change ((unitShiftCode i u l:ℤ):ℝ)*dyScale i=unitOrigin u l at he <;>
    have hl:=h l <;> constructor <;> linarith [hl.1,hl.2]
lemma unitShift_gridPoint {d:ℕ}(J:ℕ)(u:Lattice d){x:Param d}(hx:∃v:Lattice d,x=gridCenter (dyScale J) v):
    ∃w:Lattice d,x-unitOrigin u=gridCenter (dyScale J) w:=by
  obtain ⟨v,rfl⟩:=hx
  refine ⟨v-unitShiftCode J u,?_⟩
  rw [←unitShiftCode_center J u]
  funext l
  simp [gridCenter,sub_mul]
lemma unitShift_half {d:ℕ}(u:Lattice d){x:Param d}(hx:x∈gridCell 1 u):
    ∀i,0≤(x-unitOrigin u) i∧(x-unitOrigin u) i<1:=by
  intro i
  have H:=hx i
  change 0≤x i-(u i:ℝ)∧x i-(u i:ℝ)<1
  constructor <;> linarith [H.1,H.2]

lemma large_unit_cell {d:ℕ}{P:Finset (Param d)}(hP:P.Nonempty)(hBox:∀p∈P,∀i,0≤p i∧p i<2):
    ∃u:Lattice d,P.card≤(5:ℕ)^d*(P.filter fun p=>p∈gridCell 1 u).card:=by
  let A:=latticeBox d 2
  let f:=fun u:Lattice d=>(P.filter fun p=>p∈gridCell 1 u).card
  have hMap:∀p∈P,gridIndex 1 p∈A:=by
    intro p hp
    apply gridIndex_mem_box (by norm_num) (by norm_num)
    intro i
    rw [abs_of_nonneg (hBox p hp i).1]
    norm_num
    exact (hBox p hp i).2.le
  obtain ⟨p,hp⟩:=hP
  have hA:A.Nonempty:=⟨_,hMap p hp⟩
  obtain ⟨u,hu,hMax⟩:=Finset.exists_max_image A f hA
  refine ⟨u,?_⟩
  have H:P.card=∑v∈A,f v:=by
    rw [Finset.card_eq_sum_card_fiberwise hMap]
    apply Finset.sum_congr rfl
    intro v hv
    unfold f
    simp_rw [gridCell_iff (by norm_num:0<(1:ℝ))]
  calc
    _=∑v∈A,f v:=H
    _≤∑v∈A,f u:=Finset.sum_le_sum fun v hv=>hMax v hv
    _=A.card*f u:=by simp
    _=_:=by rw [show A.card=5^d from latticeBox_card (by norm_num:0≤(2:ℤ))]

/-- Actual extraction and integer normalization of a large unit cube
in the enriched translation union. Grid alignment makes every dyadic
Frostman test exact (up to the explicit normalization constant). -/
theorem normalize_enriched_union {d J:ℕ}{P:Finset (Param d)}(hP:P.Nonempty)(hPg:GridPoints (dyScale J) P)
    (hBox:∀p∈P,∀i,0≤p i∧p i<2){t ε:ℝ}
    (hLow:(dyScale J)^(-t)/2≤(P.card:ℝ))
    (hUp:∀i≤J,∀u:Lattice d,((P.filter fun p=>p∈gridCell (dyScale i) u).card:ℝ)≤(5:ℝ)^d*(dyScale J)^(-2*ε)*(dyScale i/dyScale J)^t):
    ∃u:Lattice d,let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
      Q.Nonempty∧(∀p∈Q,∀i,0≤p i∧p i<1)∧GridPoints (dyScale J) Q∧
      (dyScale J)^(-t)/(2*(5:ℝ)^d)≤Q.card∧
      LiteralGridFrostman (dyScale J) t (2*(5:ℝ)^(2*d)*(dyScale J)^(-2*ε)) J Q:=by
  obtain ⟨u,hu⟩:=large_unit_cell hP hBox
  refine ⟨u,?_⟩
  dsimp
  let δ:=dyScale J
  let Y:=P.filter fun p=>p∈gridCell 1 u
  let Q:=Y.image (fun p=>p-unitOrigin u)
  have hCard:Q.card=Y.card:=Finset.card_image_of_injective _ (fun x y h=>by have H:=congrArg (fun z:Param d=>z+unitOrigin u) h;simpa using H)
  have hδ:=dyScale_pos J
  have hQlow:δ^(-t)/(2*(5:ℝ)^d)≤(Q.card:ℝ):=by
    have H:(P.card:ℝ)≤(5:ℝ)^d*(Y.card:ℝ):=by exact_mod_cast hu
    have h1:δ^(-t)/2≤(5:ℝ)^d*(Y.card:ℝ):=hLow.trans H
    rw [hCard]
    rw [div_le_iff₀ (by positivity:0<2*(5:ℝ)^d)]
    linarith
  have hQ:Q.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (div_pos (Real.rpow_pos_of_pos hδ _) (by positivity:0<2*(5:ℝ)^d)).trans_le hQlow)
  have hQh:∀p∈Q,∀i,0≤p i∧p i<1:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact unitShift_half u (Finset.mem_filter.mp hx).2
  have hQg:GridPoints δ Q:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact unitShift_gridPoint J u (hPg x (Finset.mem_filter.mp hx).1)
  refine ⟨hQ,hQh,hQg,hQlow,?_⟩
  intro i hi v
  have hSub:Q.filter (fun x=>x∈gridCell (dyScale i) v)⊆(P.filter fun x=>x∈gridCell (dyScale i) (v+unitShiftCode i u)).image (fun x=>x-unitOrigin u):=by
    intro y hy
    obtain ⟨hyQ,hyC⟩:=Finset.mem_filter.mp hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hyQ
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,(unitShift_grid_iff i u v x).mp hyC⟩,rfl⟩
  have hCard:((Q.filter fun x=>x∈gridCell (dyScale i) v).card:ℝ)≤((P.filter fun x=>x∈gridCell (dyScale i) (v+unitShiftCode i u)).card:ℝ):=by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
  rw [gridPoint_card hδ hQg,gridPoint_card hδ (gridPoint_subset hQg (Finset.filter_subset _ _))]
  have hM:=hUp i hi (v+unitShiftCode i u)
  have hD:δ^(-t)≤(Q.card:ℝ)*(2*(5:ℝ)^d):=(div_le_iff₀ (by positivity)).mp hQlow
  calc
    _≤_:=hCard
    _≤_:=hM
    _=(5:ℝ)^d*δ^(-2*ε)*(dyScale i)^t*δ^(-t):=by
      rw [Real.div_rpow (dyScale_pos i).le hδ.le,Real.rpow_neg hδ.le,div_eq_mul_inv];ring
    _≤(5:ℝ)^d*δ^(-2*ε)*(dyScale i)^t*((Q.card:ℝ)*(2*(5:ℝ)^d)):=mul_le_mul_of_nonneg_left hD (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg (dyScale_pos i).le _))
    _=_:=by rw [show (5:ℝ)^(2*d)=(5:ℝ)^d*(5:ℝ)^d by rw [Nat.mul_comm 2 d,pow_mul];ring];ring
end
end R339.CSWZ

end

/-! ## R339.CSWZDoubleCount -/

@[expose] public section
namespace R339.CSWZ
open Finset Set
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def degree {P F:Type*} [DecidableEq P][DecidableEq F] (T:Finset F)(Q:F→Finset P)(p:P):ℕ:=
  (T.filter fun g=>p∈Q g).card
lemma degree_le {P F:Type*}[DecidableEq P][DecidableEq F](T:Finset F)(Q:F→Finset P)(p:P):degree T Q p≤T.card:=Finset.card_le_card (Finset.filter_subset _ _)
lemma double_count {P F:Type*}[DecidableEq P][DecidableEq F](P0:Finset P)(T:Finset F)(Q:F→Finset P)
    (hQ:∀g∈T,Q g⊆P0):
    ∑p∈P0,(degree T Q p:ℝ)=∑g∈T,((Q g).card:ℝ):=by
  have H:∀p:P,(degree T Q p:ℝ)=∑g∈T,if p∈Q g then 1 else 0:=by
    intro p
    simp [degree,Finset.sum_boole]
  rw [Finset.sum_congr rfl (fun p _=>H p),Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g hg
  have he:P0.filter (fun p=>p∈Q g)=Q g:=by ext p;exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨hQ g hg h,h⟩⟩
  have hi:P0∩Q g=Q g:=Finset.inter_eq_right.mpr (hQ g hg)
  simpa [Finset.sum_boole] using congrArg (fun s:Finset P=>(s.card:ℝ)) hi

/-- Real incidence double counting, selecting a high-degree subset
and an exact uniformly-sized shading on every retained point. No
regularity/rank condition is assumed about the original incidences. -/
theorem uniform_shading {P F:Type*}[DecidableEq P][DecidableEq F]
    (P0:Finset P)(T:Finset F)(Q:F→Finset P)(hP:P0.Nonempty)(hT:T.Nonempty)
    {a:ℝ}(ha:0<a)(ha1:a≤1)(hQ:∀g∈T,Q g⊆P0)
    (hLarge:∀g∈T,a*(P0.card:ℝ)≤(Q g).card):
    ∃P1⊆P0, (a/2)*(P0.card:ℝ)≤P1.card∧P1.Nonempty∧
      ∃M:ℕ,0<M∧(a/2)*(T.card:ℝ)≤M∧
        ∃S:P→Finset F,∀p∈P1,S p⊆T∧(S p).card=M∧∀g∈S p,p∈Q g:=by
  let P1:=P0.filter fun p=>(a/2)*(T.card:ℝ)≤(degree T Q p:ℝ)
  let L:=P0.filter fun p=>¬(a/2)*(T.card:ℝ)≤(degree T Q p:ℝ)
  have hSplit:∑p∈P0,(degree T Q p:ℝ)=(∑p∈P1,(degree T Q p:ℝ))+(∑p∈L,(degree T Q p:ℝ)):=
    (Finset.sum_filter_add_sum_filter_not P0 _ _).symm
  have hSum:a*(P0.card:ℝ)*(T.card:ℝ)≤∑p∈P0,(degree T Q p:ℝ):=by
    rw [double_count P0 T Q hQ]
    simpa [nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using Finset.sum_le_sum hLarge
  have hHigh:∑p∈P1,(degree T Q p:ℝ)≤(P1.card:ℝ)*(T.card:ℝ):=by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum fun p (_:p∈P1)=>show (degree T Q p:ℝ)≤(T.card:ℝ) by exact_mod_cast degree_le T Q p)
  have hLow:∑p∈L,(degree T Q p:ℝ)≤(P0.card:ℝ)*((a/2)*(T.card:ℝ)):=by
    calc
      _≤∑p∈L,(a/2)*(T.card:ℝ):=Finset.sum_le_sum fun p hp=> (lt_of_not_ge (Finset.mem_filter.mp hp).2).le
      _=(L.card:ℝ)*((a/2)*(T.card:ℝ)):=by simp [nsmul_eq_mul]
      _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)) (by positivity)
  have hT0:0<(T.card:ℝ):=by exact_mod_cast hT.card_pos
  have hP0:0<(P0.card:ℝ):=by exact_mod_cast hP.card_pos
  have hCard:(a/2)*(P0.card:ℝ)≤P1.card:=by
    apply le_of_mul_le_mul_right _ hT0
    linarith [hSum,hHigh,hLow,hSplit]
  have hP1:P1.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (mul_pos (show 0<a/2 by linarith) hP0).trans_le hCard)
  let M:=⌈(a/2)*(T.card:ℝ)⌉₊
  have hM:(a/2)*(T.card:ℝ)≤M:=Nat.le_ceil _
  have hMP:0<M:=by exact_mod_cast (mul_pos (show 0<a/2 by linarith) hT0).trans_le hM
  have hChoose:∀p:P,∃S:Finset F,p∈P1→S⊆T∧S.card=M∧∀g∈S,p∈Q g:=by
    intro p
    by_cases hp:p∈P1
    · have hDeg:(a/2)*(T.card:ℝ)≤(degree T Q p:ℝ):=(Finset.mem_filter.mp hp).2
      have hMd:M≤(T.filter fun g=>p∈Q g).card:=Nat.ceil_le.mpr hDeg
      obtain ⟨S,hS,hSc⟩:=Finset.exists_subset_card_eq hMd
      exact ⟨S,fun _=>⟨hS.trans (Finset.filter_subset _ _),hSc,fun g hg=>(Finset.mem_filter.mp (hS hg)).2⟩⟩
    · exact ⟨∅,fun h=>(hp h).elim⟩
  choose S hS using hChoose
  exact ⟨P1,Finset.filter_subset _ _,hCard,hP1,M,hMP,hM,S,hS⟩
end
end R339.CSWZ

end

/-! ## R339.CSWZFurstNormalization -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma literalSpread_subset_budget {B N k m:ℕ}{F S:Finset (Fin (k*m)→ℕ)}
    {s C C':ℝ}(hSF:S⊆F)(hC:C*(F.card:ℝ)≤C'*(S.card:ℝ))
    (h:LiteralSpread B N F s C):LiteralSpread B N S s C':=by
  intro T hT ℓ hSing
  refine (h T (hT.trans hSF) ℓ hSing).trans ?_
  calc
    _=C*(F.card:ℝ)*(2:ℝ)^(-s*(ℓ:ℝ)):=by ring
    _≤C'*(S.card:ℝ)*(2:ℝ)^(-s*(ℓ:ℝ)):=mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by norm_num) _)
    _=_:=by ring
lemma literalFrostman_subset_budget {d J:ℕ}{δ t C C':ℝ}{P Q:Finset (Param d)}
    (hδ:0<δ)(hGrid:GridPoints δ P)(hQP:Q⊆P)(hC:C*(P.card:ℝ)≤C'*(Q.card:ℝ))
    (h:LiteralGridFrostman δ t C J P):LiteralGridFrostman δ t C' J Q:=by
  intro i hi u
  have hSub:Q.filter (fun x=>x∈gridCell (dyScale i) u)⊆P.filter (fun x=>x∈gridCell (dyScale i) u):=
    Finset.filter_subset_filter _ hQP
  have hCard:projectionCoverCount δ (Q.filter fun x=>x∈gridCell (dyScale i) u)≤
      projectionCoverCount δ (P.filter fun x=>x∈gridCell (dyScale i) u):=Finset.card_le_card (Finset.image_subset_image hSub)
  have hF:=h i hi u
  rw [gridPoint_card hδ hGrid] at hF
  rw [gridPoint_card hδ (gridPoint_subset hGrid hQP)]
  calc
    _≤_:=by exact_mod_cast hCard
    _≤_:=hF
    _=C*(P.card:ℝ)*(dyScale i)^t:=by ring
    _≤C'*(Q.card:ℝ)*(dyScale i)^t:=mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (dyScale_pos i).le _)
    _=_:=by ring

/-- Finite normalized Furstenberg incidence estimate from CSWZ II,
Theorem 1.6, specialized to exactly M slopes per point. The result is
written as the sum of projected fiber grid counts; equivalently the
cardinality of the set of slope/intercept dyadic cells. It is NOT
assumed in any unconditional theorem. -/
def NormalizedFurstenbergInput (B k m:ℕ):Prop:=
    ∀s t η:ℝ,0< s→s≤1→0<t→t≤k→0<η→∃ε:ℝ,∃J:ℕ,0<ε∧
    ∀N≥J,∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
    ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,p∈unitCube (k+m))→GridPoints (baseScale B N) P→
    LiteralGridFrostman (baseScale B N) t ((baseScale B N)^(-ε)) (B*N) P→
    ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Fin (k*m)→ℕ),
    (∀p∈P,S p⊆F∧(S p).card=M∧LiteralSpread B N (S p) s ((baseScale B N)^(-ε)))→
    (baseScale B N)^(η-t)*(M:ℝ)≤
      ∑g∈F,(projectionCoverCount (baseScale B N) ((P.filter fun p=>g∈S p).image (coordinateProjection (directionCenter B N g))):ℝ)

lemma power_budget {δ ε ε0 C:ℝ}(hδ:0<δ)(hδ1:δ≤1)(he:0<ε)(hE:3*ε≤ε0)
    (hC:0≤C)(hSmall:2*C*δ^ε≤1):C*δ^(-ε)≤δ^(-ε0)*(δ^ε/2):=by
  have ha:0<δ^ε:=Real.rpow_pos_of_pos hδ _
  have H:δ^(-(3*ε))≤δ^(-ε0):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have H':δ^(-(3*ε))*(δ^ε/2)=(δ^ε)⁻¹*(δ^ε)⁻¹/2:=by
    rw [show -(3*ε)=(-ε)+(-ε)+(-ε) by ring,Real.rpow_add hδ,Real.rpow_add hδ,Real.rpow_neg hδ.le]
    field_simp [ha.ne'] <;> ring
  calc
    _≤(δ^ε)⁻¹*(δ^ε)⁻¹/2:=by
      rw [Real.rpow_neg hδ.le]
      have hEq:(δ^ε)⁻¹*(δ^ε)⁻¹/2=1/(2*(δ^ε)^2):=by field_simp [ha.ne'] <;> ring
      rw [hEq,←div_eq_mul_inv,div_le_div_iff₀ ha (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hSmall ha.le]
    _=δ^(-(3*ε))*(δ^ε/2):=H'.symm
    _≤_:=mul_le_mul_of_nonneg_right H (by positivity)
lemma projection_power_gap {δ ε η t K:ℝ}(hδ:0<δ)(hδ1:δ≤1)(he:0<ε)(hη:4*ε≤η)
    (hK:0≤K)(hSmall:2*K*δ^ε<1):
    K*δ^(η-t)<δ^(η/2-t)*(δ^ε/2):=by
  have H:δ^(η/2)≤δ^(ε+ε):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  rw [Real.rpow_add hδ] at H
  have ha:0<δ^ε:=Real.rpow_pos_of_pos hδ _
  have hBound:K*δ^(η/2)<δ^ε/2:= (mul_le_mul_of_nonneg_left H hK).trans_lt (by nlinarith [mul_lt_mul_of_pos_right hSmall ha])
  have hEq:δ^(η-t)=δ^(η/2-t)*δ^(η/2):=by rw [←Real.rpow_add hδ];congr 1;ring
  rw [hEq,←mul_assoc,mul_comm K _,mul_assoc]
  exact mul_lt_mul_of_pos_left hBound (Real.rpow_pos_of_pos hδ _)
end
end R339.CSWZ

end

/-! ## R339.CSWZProjectionFromFurst -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual finite projection consequence of the normalized general
Furstenberg estimate (CSWZ II, §3.16), including arbitrary separated
finite source sets, all θ within one of the original cells, and every
large subset Q. The only unproved premise is the stronger general
point-dependent Furstenberg theorem itself. -/
theorem cswz_discrete_of_general_furstenberg {B k m:ℕ}(hB:0<B)
    (hExt:NormalizedFurstenbergInput B k m):CSWZDiscreteInput B k m:=by
  intro β t η hβ ht htk hη
  let s:=min β 1
  have hs:0< s:=lt_min hβ (by norm_num)
  obtain ⟨ε0,J0,he0,hFurst⟩:=hExt s t (η/2) hs (min_le_right _ _) ht htk.le (by linarith)
  let ε:=min (ε0/4) (η/8)
  have he:0<ε:=lt_min (by linarith) (by linarith)
  have hE:3*ε≤ε0:=by linarith [min_le_left (ε0/4) (η/8)]
  have hEta:4*ε≤η:=by linarith [min_le_right (ε0/4) (η/8)]
  let K:ℝ:=((4*m+5:ℕ)^k:ℕ)
  have hK:0<K:=by dsimp [K];positivity
  let C:ℝ:=max ((4:ℝ)^t) (max K 1)
  have Cpos:0<C:=lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) t) (le_max_left _ _)
  have hCt:(4:ℝ)^t≤C:=le_max_left _ _
  have hCK:K≤C:=(le_max_left _ _).trans (le_max_right _ _)
  have hC1:1≤C:=(le_max_right _ _).trans (le_max_right _ _)
  have hT:=baseScale_positive_power_tendsto hB he
  have hBound:∀ᶠ N:ℕ in atTop,(baseScale B N)^ε<(2*C)⁻¹:=hT.eventually (gt_mem_nhds (inv_pos.mpr (mul_pos (by norm_num) Cpos)))
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hBound
  refine ⟨ε,1,max (max J0 J1) 1,he,by norm_num,?_⟩
  intro N hN F hF hCube hSpread P hP hPunit hSep hDF
  let δ:=baseScale B N
  let a:=δ^ε
  have hδ:0<δ:=baseScale_pos B N
  have hδ1:δ<1:=baseScale_lt_one (Nat.mul_pos hB (by omega))
  have ha:0<a:=Real.rpow_pos_of_pos hδ _
  have ha1:a≤1:=Real.rpow_le_one hδ.le hδ1.le he.le
  have hSmall:2*C*a<1:=by
    have H:=hJ1 N (by omega: J1≤N)
    change a<(2*C)⁻¹ at H
    rw [←one_div,lt_div_iff₀ (by positivity:0<2*C),mul_comm] at H
    exact H
  have hSmallC:2*(4:ℝ)^t*a≤1:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCt (by norm_num)) ha.le).trans hSmall.le
  have hSmall1:2*1*a≤1:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC1 (by norm_num)) ha.le).trans hSmall.le
  have hSmallK:2*K*a<1:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCK (by norm_num)) ha.le).trans_lt hSmall
  have hBudgetC:(4:ℝ)^t*δ^(-ε)≤δ^(-ε0)*(a/2):=power_budget hδ hδ1.le he hE (Real.rpow_nonneg (by norm_num) _) hSmallC
  have hBudget1:δ^(-ε)≤δ^(-ε0)*(a/2):=by simpa using power_budget hδ hδ1.le he hE (show 0≤(1:ℝ) by norm_num) hSmall1
  -- Contradiction: every slope cube has a direction and a large
  -- subset with projection count below the proposed threshold.
  by_contra! hBad
  have hChoose:∀g:Fin (k*m)→ℕ,∃θ:Param (k*m),∃Q:Finset (Param (k+m)),g∈F→
      θ∈baseCell (2^B) N g∧Q⊆P∧a*(P.card:ℝ)≤Q.card∧
      (projectionCoverCount δ (Q.image (coordinateProjection θ)):ℝ)<δ^(η-t):=by
    intro g
    by_cases hg:g∈F
    · obtain ⟨θ,hθ,Q,hQ,hCard,hProj⟩:=hBad g hg
      refine ⟨θ,Q,fun _=>⟨hθ,hQ,hCard,?_⟩⟩
      simpa using hProj
    · exact ⟨0,∅,fun hgF=>(hg hgF).elim⟩
  choose θ Q hQ using hChoose
  let Pgrid:=P.image (snap δ)
  let Qgrid:=fun g=> (Q g).image (snap δ)
  have hPg:GridPoints δ Pgrid:=snap_grid δ P
  have hPgN:Pgrid.Nonempty:=hP.image _
  have hPgU:∀p∈Pgrid,p∈unitCube (k+m):=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    exact snap_unit hδ (hPunit p hp)
  have hPgCard:Pgrid.card=P.card:=Finset.card_image_of_injOn (snap_injOn hδ hSep)
  have hQSub:∀g∈F,Qgrid g⊆Pgrid:=fun g hg=>Finset.image_subset_image (hQ g hg).2.1
  have hQLarge:∀g∈F,a*(Pgrid.card:ℝ)≤(Qgrid g).card:=by
    intro g hg
    have hQcard: (Qgrid g).card=(Q g).card:=Finset.card_image_of_injOn (snap_injOn hδ (separated_subset hSep (hQ g hg).2.1))
    rw [hPgCard,hQcard]
    exact (hQ g hg).2.2.1
  obtain ⟨P1,hP1,hP1Card,hP1N,M,hM,hMCard,S,hS⟩:=uniform_shading Pgrid F Qgrid hPgN hF ha ha1 hQSub hQLarge
  have hP1Grid:GridPoints δ P1:=gridPoint_subset hPg hP1
  have hP1U:∀p∈P1,p∈unitCube (k+m):=fun p hp=>hPgU p (hP1 hp)
  have hPgFrost:LiteralGridFrostman δ t (δ^(-ε)*(4:ℝ)^t) (B*N) Pgrid:=snap_literal_frostman hSep hDF
  have hP1Frost:LiteralGridFrostman δ t (δ^(-ε0)) (B*N) P1:=by
    apply literalFrostman_subset_budget hδ hPg hP1 _ hPgFrost
    calc
      _=((4:ℝ)^t*δ^(-ε))*(Pgrid.card:ℝ):=by ring
      _≤δ^(-ε0)*(a/2)*(Pgrid.card:ℝ):=mul_le_mul_of_nonneg_right hBudgetC (Nat.cast_nonneg _)
      _≤_:=by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP1Card (Real.rpow_nonneg hδ.le _)
  have hOrigSpread:LiteralSpread B N F s (δ^(-ε)):=
    discreteSpread_literal hF (min_le_left _ _) (Real.rpow_nonneg hδ.le _) hSpread
  have hSprop:∀p∈P1,S p⊆F∧(S p).card=M∧LiteralSpread B N (S p) s (δ^(-ε0)):=by
    intro p hp
    obtain ⟨hSF,hSC,hSinc⟩:=hS p hp
    refine ⟨hSF,hSC,literalSpread_subset_budget hSF ?_ hOrigSpread⟩
    rw [hSC]
    calc
      _≤δ^(-ε0)*(a/2)*(F.card:ℝ):=mul_le_mul_of_nonneg_right hBudget1 (Nat.cast_nonneg _)
      _≤_:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hMCard (Real.rpow_nonneg hδ.le _)
  have hLower:=hFurst N (by omega) F hF hCube P1 hP1N hP1U hP1Grid hP1Frost M hM S hSprop
  have hOneUpper:∀g∈F,(projectionCoverCount δ ((P1.filter fun p=>g∈S p).image (coordinateProjection (directionCenter B N g))):ℝ)≤K*δ^(η-t):=by
    intro g hg
    have hSub:P1.filter (fun p=>g∈S p)⊆Qgrid g:=fun p hp=>(hS p (Finset.mem_filter.mp hp).1).2.2 g (Finset.mem_filter.mp hp).2
    have hθU:θ g∈unitCube (k*m):=hCube (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hg,(hQ g hg).1⟩⟩)
    have hCount:=snap_projection_bound (hQ g hg).1 hθU (Q g) (fun p hp=>hPunit p ((hQ g hg).2.1 hp))
    calc
      _≤(projectionCoverCount δ ((Qgrid g).image (coordinateProjection (directionCenter B N g))):ℝ):=by
        exact_mod_cast Finset.card_le_card (Finset.image_subset_image (Finset.image_subset_image hSub))
      _≤(projectionCoverCount δ ((Q g).image (coordinateProjection (θ g))):ℝ)*K:=by dsimp [K,Qgrid,δ];exact_mod_cast hCount
      _≤_:=by rw [mul_comm];exact mul_le_mul_of_nonneg_left (hQ g hg).2.2.2.le hK.le
  have hUpper:(∑g∈F,(projectionCoverCount δ ((P1.filter fun p=>g∈S p).image (coordinateProjection (directionCenter B N g))):ℝ))≤(F.card:ℝ)*(K*δ^(η-t)):=by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum hOneUpper
  have hMin:δ^(η/2-t)*(a/2)*(F.card:ℝ)≤δ^(η/2-t)*(M:ℝ):=by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hMCard (Real.rpow_nonneg hδ.le _)
  have hGap:K*δ^(η-t)<δ^(η/2-t)*(a/2):=projection_power_gap hδ hδ1.le he hEta hK.le hSmallK
  have hFPos:0<(F.card:ℝ):=by exact_mod_cast hF.card_pos
  have hContr: (F.card:ℝ)*(K*δ^(η-t))<δ^(η/2-t)*(a/2)*(F.card:ℝ):=by
    rw [mul_comm (F.card:ℝ)]
    exact mul_lt_mul_of_pos_right hGap hFPos
  exact not_le_of_gt hContr (hMin.trans (hLower.trans hUpper))
end
end R339.CSWZ

end
