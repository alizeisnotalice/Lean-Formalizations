module

public import R339.CSWZSlabletMidGeometry
public import R339.CSWZFurstRegularGeometry
public import Mathlib
public import R339.CSWZGaussianQuadratic
public import R339.CSWZRankTreeEntropyInput
public import R339.CSWZProjectionFromFurst
public import R339.CSWZUniformZoomProfile

/-! ## R339.CSWZSlabletInitialRefine -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma mem_fiberSet_actual {I A:Type*}{T:Finset I}{Z:I→A}{a:A}{z:I}:z∈fiberSet T Z a↔z∈T∧Z z=a:=Finset.mem_filter

lemma mem_image_actual {I A:Type*}{d:DecidableEq A}{T:Finset I}{f:I→A}{a:A}:a∈@Finset.image I A d f T↔∃z∈T,f z=a:=@Finset.mem_image I A d f T a

def pointSlabLabel {k m:ℕ}(j n:ℕ)(z:ActualIncidence k m):Param (k+m)×AffineGridCode k m:=
  (z.1,coarseAffineForPair j n z)

def localSlabDirections {k m:ℕ}(j n:ℕ)(I:Finset (ActualIncidence k m))
    (p:Param (k+m))(F:AffineGridCode k m):Finset (Lattice (k*m)):=
  (fiberSet I (pointSlabLabel j n) (p,F)).image (fun z=>slabletGridShift j n z.2 F.1)

lemma localSlabDirections_card {k m:ℕ}(j n:ℕ)(I:Finset (ActualIncidence k m))
    (p:Param (k+m))(F:AffineGridCode k m):
    (localSlabDirections j n I p F).card=(fiberSet I (pointSlabLabel j n) (p,F)).card:=by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have h1:x.1=p:=congrArg Prod.fst (mem_fiberSet_actual.mp hx).2
  have h2:y.1=p:=congrArg Prod.fst (mem_fiberSet_actual.mp hy).2
  exact Prod.ext (h1.trans h2.symm) (slabletGridShift_inj j n F.1 he)

lemma localSlabDirections_mono {k m j n:ℕ}{I I':Finset (ActualIncidence k m)}(hI:I'⊆I)
    (p:Param (k+m))(F:AffineGridCode k m):
    localSlabDirections j n I' p F⊆localSlabDirections j n I p F:=
  Finset.image_subset_image (fun z hz=>mem_fiberSet_actual.mpr ⟨hI (mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2⟩)

lemma localSlabDirections_strict {k m j n:ℕ}(hn:n ≤ j)(I:Finset (ActualIncidence k m))
    (p:Param (k+m))(F:AffineGridCode k m):
    ∀g∈localSlabDirections j n I p F,StrictGridDirection (j-n) g:=by
  intro g hg
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hg
  have HF:coarseAffineForPair j n z=F:=congrArg Prod.snd (mem_fiberSet_actual.mp hz).2
  rw [←HF]
  exact slabletShift_parent_strict hn z.2

/-- Actual initial nonsticky incidence refinement. Good coarse slope
fibers retain half the incidences; selecting one exact affine
parent retains a dimension-only factor. Each retained point and
each occupied point/slab fiber has its own actual spread estimate. -/
theorem actual_initial_slablet_refine {k m j n:ℕ}(hn:n ≤ j)
    (P:Finset (Param (k+m)))(hBox:∀p∈P,p∈unitCube (k+m))
    (S:Param (k+m)→Finset (Lattice (k*m)))(γ C:ℝ)(hC:0 < C)
    (hDir:∀p∈P,∀g∈S p,StrictGridDirection j g)
    (hSp:∀p∈P,directionGridSpread j (S p) γ C):
    let K:ℝ:=((4*m+5:ℕ)^k:ℝ)
    let Cfine:ℝ:=K*(2*(8:ℝ)^(k*m)*(j+2)*C)
    ∃T:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,T p⊆S p)∧
      (∀p∈P,(S p).card ≤ 2*K*(T p).card)∧
      (∀p∈P,∀g∈T p,∀g'∈T p,directionParent j n g=directionParent j n g'→
        coarseAffineForPair j n (p,g)=coarseAffineForPair j n (p,g'))∧
      (∀p∈P,directionGridSpread j (T p) γ (2*K*C))∧
      ∀p F,(p,F)∈(actualIncidences P T).image (pointSlabLabel j n)→
        directionGridSpread (j-n) (localSlabDirections j n (actualIncidences P T) p F) γ Cfine:=by
  let K:ℝ:=((4*m+5:ℕ)^k:ℝ)
  let C0:ℝ:=2*(8:ℝ)^(k*m)*(j+2)*C
  let Cfine:=K*C0
  have hK:0 < K:=by unfold K;positivity
  have hC0:0 < C0:=by unfold C0;positivity
  have hAll:∀p:Param (k+m),∃G:Finset (Lattice (k*m)),p∈P→
      G⊆S p∧((S p).card:ℝ)/2 ≤ G.card∧∀u∈G.image (directionParent j n),
        directionGridSpread (j-n) ((clusterFiber G (directionParent j n) u).image (fun g=>slabletGridShift j n g u)) γ C0:=by
    intro p
    by_cases hp:p∈P
    · obtain ⟨G,hGS,hMass,hGood⟩:=actual_good_direction_fibers hn (S p) γ C hC (hSp p hp)
      exact ⟨G,fun _=>⟨hGS,hMass,hGood⟩⟩
    · exact ⟨∅,fun h=>(hp h).elim⟩
  choose G hG using hAll
  have hAll2:∀p:Param (k+m),∃T:Finset (Lattice (k*m)),∃f:Lattice (k*m)→AffineGridCode k m,p∈P→
      T⊆G p∧((G p).card:ℝ) ≤ K*T.card∧(∀g∈T,coarseAffineForPair j n (p,g)=f (directionParent j n g))∧
      (∀u∈(G p).image (directionParent j n),((clusterFiber (G p) (directionParent j n) u).card:ℝ) ≤ K*(clusterFiber T (directionParent j n) u).card):=by
    intro p
    by_cases hp:p∈P
    · obtain ⟨T,hTG,f,hMass,hMap,hFib⟩:=actual_slablet_affine_select hn p (hBox p hp) (G p) (fun g hg=>hDir p hp g ((hG p hp).1 hg))
      exact ⟨T,f,fun _=>⟨hTG,hMass,hMap,hFib⟩⟩
    · exact ⟨∅,fun _=>0,fun h=>(hp h).elim⟩
  choose T f hT using hAll2
  have hSub:∀p∈P,T p⊆S p:=fun p hp=>(hT p hp).1.trans (hG p hp).1
  have hMass:∀p∈P,((S p).card:ℝ) ≤ 2*K*(T p).card:=by
    intro p hp
    have H1:=(hG p hp).2.1
    have H2:=(hT p hp).2.1
    linarith only [H1,H2]
  refine ⟨T,hSub,hMass,?_,?_,?_⟩
  · intro p hp g hg g' hg' he
    rw [(hT p hp).2.2.1 g hg,(hT p hp).2.2.1 g' hg',he]
  · intro p hp
    exact directionGridSpread_restrict hC.le (hSub p hp) (2*K) (by positivity) (hMass p hp) (hSp p hp)
  · intro p F hPF
    obtain ⟨z,hz,hEq⟩:=Finset.mem_image.mp hPF
    have hp:z.1=p:=congrArg Prod.fst hEq
    have hF:coarseAffineForPair j n z=F:=congrArg Prod.snd hEq
    have hpp:p∈P:=hp ▸ (actualIncidences_mem.mp hz).1
    let u:=F.1
    have hu:directionParent j n z.2=u:=congrArg Prod.fst hF
    have hg:z.2∈T p:=hp ▸ (actualIncidences_mem.mp hz).2
    have hGu:u∈(G p).image (directionParent j n):=Finset.mem_image.mpr ⟨z.2,(hT p hpp).1 hg,hu⟩
    let V:=clusterFiber (T p) (directionParent j n) u
    let W:=clusterFiber (G p) (directionParent j n) u
    have HF:f p u=F:=by
      have H:coarseAffineForPair j n (p,z.2)=F:=by rw [←hp];exact hF
      rw [(hT p hpp).2.2.1 z.2 hg,hu] at H
      exact H
    have HE:localSlabDirections j n (actualIncidences P T) p F=V.image (fun g=>slabletGridShift j n g u):=by
      ext g
      constructor
      · intro hg
        obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hg
        have hwp:w.1=p:=congrArg Prod.fst (mem_fiberSet_actual.mp hw).2
        have hwF:coarseAffineForPair j n w=F:=congrArg Prod.snd (mem_fiberSet_actual.mp hw).2
        have hwU:directionParent j n w.2=u:=congrArg Prod.fst hwF
        have hwT:w.2∈T p:=hwp ▸ (actualIncidences_mem.mp (mem_fiberSet_actual.mp hw).1).2
        exact Finset.mem_image.mpr ⟨w.2,mem_clusterFiber.mpr ⟨hwT,hwU⟩,rfl⟩
      · intro hg
        obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hg
        obtain ⟨hvT,hvU⟩:=mem_clusterFiber.mp hv
        refine Finset.mem_image.mpr ⟨(p,v),mem_fiberSet_actual.mpr ⟨actualIncidences_mem.mpr ⟨hpp,hvT⟩,?_⟩,rfl⟩
        apply Prod.ext
        · rfl
        · change coarseAffineForPair j n (p,v)=F
          rw [(hT p hpp).2.2.1 v hvT,hvU,HF]
    have hVW:V⊆W:=fun x hx=>mem_clusterFiber.mpr ⟨(hT p hpp).1 (mem_clusterFiber.mp hx).1,(mem_clusterFiber.mp hx).2⟩
    have hFib:((W.card:ℝ)) ≤ K*V.card:=(hT p hpp).2.2.2 u hGu
    rw [HE]
    apply directionGridSpread_restrict hC0.le (Finset.image_subset_image hVW) K hK.le _ ((hG p hpp).2.2 u hGu)
    rw [Finset.card_image_of_injective _ (slabletGridShift_inj j n u),Finset.card_image_of_injective _ (slabletGridShift_inj j n u)]
    exact hFib
end
end R339.CSWZ

end

/-! ## R339.CSWZSparseCriticalScale -/

@[expose] public section
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

def sparseScale (n J i:ℕ):ℕ:=i*n/J

lemma sparseScale_mono (n J:ℕ):Monotone (sparseScale n J):=by
  intro i j hij
  unfold sparseScale
  exact Nat.div_le_div_right (Nat.mul_le_mul_right n hij)
lemma sparseScale_zero (n J:ℕ):sparseScale n J 0=0:=by simp [sparseScale]
lemma sparseScale_end (n J:ℕ)(hJ:0 < J):sparseScale n J J=n:=by unfold sparseScale;rw [Nat.mul_comm,Nat.mul_div_cancel _ hJ]
lemma sparseScale_le {n J i:ℕ}(hJ:0 < J)(hi:i ≤ J):sparseScale n J i ≤ n:=by exact (sparseScale_mono n J hi).trans_eq (sparseScale_end n J hJ)
lemma sparseScale_step (n J i:ℕ)(hJ:0 < J):sparseScale n J (i+1)  ≤  sparseScale n J i+n/J+1:=by
  unfold sparseScale
  have h1:=Nat.mod_lt (i*n) hJ
  have h2:=Nat.mod_lt n hJ
  have he1:=Nat.div_add_mod (i*n) J
  have he2:=Nat.div_add_mod n J
  have H:((i+1)*n/J)*J < (i*n/J+n/J+2)*J:=by
    calc
      _ ≤ (i+1)*n:=Nat.div_mul_le_self _ _
      _=i*n+n:=by ring
      _=(i*n/J)*J+(n/J)*J+(i*n%J+n%J):=by nlinarith only [he1,he2]
      _ < (i*n/J+n/J+2)*J:=by rw [Nat.add_mul,Nat.add_mul];omega
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right H)

/-- Every intermediate integer level has an actual previous sparse
level within the prescribed bounded gap. Both endpoints are kept. -/
theorem sparseScale_previous {n J a i:ℕ}(hJ:0 < J)(ha:a ≤ J)(hi:i  ≤  sparseScale n J a):
    ∃h ≤ a,sparseScale n J h ≤ i ∧ i  ≤  sparseScale n J h+n/J+1:=by
  let A:=(Finset.range (a+1)).filter fun h=>sparseScale n J h ≤ i
  have hA:A.Nonempty:=⟨0,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by simp [sparseScale_zero]⟩⟩
  obtain ⟨h,hh,hMax⟩:=Finset.exists_max_image A id hA
  obtain ⟨hha,hhi⟩:=Finset.mem_filter.mp hh
  have hha':h ≤ a:=by have H:=Finset.mem_range.mp hha;omega
  refine ⟨h,hha',hhi,?_⟩
  by_cases he:h=a
  · subst h
    exact hi.trans (Nat.le_add_right _ _) |>.trans (Nat.le_succ _)
  · have hNext:h+1 ≤ a:=by omega
    have hN:i  <  sparseScale n J (h+1):=by
      apply Classical.byContradiction
      intro HH
      have H:(h+1) ∈ A:=Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),le_of_not_gt HH⟩
      have H2:=hMax (h+1) H
      simp only [id_eq] at H2
      omega
    have hStep:=sparseScale_step n J h hJ
    omega

/-- Critical drop over the genuine sampled physical scales (not
their index numbers), source CSWZ II (3.26)-(3.31). -/
theorem sparse_actual_critical_scale (n J:ℕ)(hJ:0 < J)(g:ℕ → ℝ)(hg:Monotone g)(hg0:g 0=0)
    {k σ:ℝ}(hk:0 < k)(hσ:0 ≤ σ):
    ∃a ≤ J,∃R:ℝ,0 ≤ R ∧ R=k*(sparseScale n J a:ℝ)-g a ∧ 
      (∀h ≤ J,k*(sparseScale n J h:ℝ)-g h ≤ R) ∧ 
      (∀h ≤ J,g a-g h ≤ k*((sparseScale n J a:ℝ)-(sparseScale n J h:ℝ))) ∧ 
      (R ≤ σ*(n:ℝ)  →  ∀h ≤ J,k*(sparseScale n J h:ℝ)-σ*(n:ℝ) ≤ g h) ∧ 
      (σ*(n:ℝ) ≤ R  →  σ*(n:ℝ)/k ≤ (sparseScale n J a:ℝ) ∧ g a ≤ (k-σ)*(sparseScale n J a:ℝ)):=by
  let A:=Finset.range (J+1)
  let f:=fun h=>k*(sparseScale n J h:ℝ)-g h
  obtain ⟨a,ha,hMax⟩:=Finset.exists_max_image A f ⟨0,Finset.mem_range.mpr (by omega)⟩
  have haJ:a ≤ J:=by have H:=Finset.mem_range.mp ha;omega
  let R:=f a
  have hR:0 ≤ R:=by
    have H:=hMax 0 (Finset.mem_range.mpr (by omega))
    simpa [R,f,sparseScale_zero,hg0] using H
  have hAll:∀h ≤ J,f h ≤ R:=fun h hh=>hMax h (Finset.mem_range.mpr (by omega))
  refine ⟨a,haJ,R,hR,rfl,hAll,?_,?_,?_⟩
  · intro h hh
    have H:=hAll h hh
    unfold R f at H
    nlinarith only [H]
  · intro hR h hh
    have H:=hAll h hh
    unfold f at H
    linarith only [hR,H]
  · intro hR
    have hga:0 ≤ g a:=by rw [←hg0];exact hg (Nat.zero_le _)
    have hA:(sparseScale n J a:ℝ) ≤ n:=by exact_mod_cast sparseScale_le hJ haJ
    have hσA:=mul_le_mul_of_nonneg_left hA hσ
    unfold R f at hR
    exact ⟨(div_le_iff₀ hk).mpr (by nlinarith only [hR,hga]),by nlinarith only [hR,hσA]⟩
end
end R339.CSWZ

end

/-! ## R339.CSWZActualSparseCellProfile -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- All positive levels are actual dyadic cells of physical points;
the level-zero symbol is the full base fiber. -/
def sparseCellTree {I A:Type*}{d:ℕ}(n J:ℕ)(Y:I→A)(x:I→Param d)(i:ℕ)(z:I):A×Lattice d:=
  (Y z,if i=0 then 0 else gridIndex (dyScale (sparseScale n J i)) (x z))

def sparseGridPoints {I A:Type*}{d:ℕ}(T:Finset I)(n J a:ℕ)(Y:I→A)(x:I→Param d)(y:A):Finset (Param d):=
  (fiberSet T Y y).image (fun z=>snap (dyScale (sparseScale n J a)) (x z))

lemma sparseCellTree_nested {I A:Type*}{d:ℕ}(n J:ℕ)(Y:I→A)(x:I→Param d):
    NestedMaps (sparseCellTree n J Y x):=by
  intro h a ha z z' he
  have hF:Y z=Y z' := congrArg (fun p : A×Lattice d=>p.1) he
  apply Prod.ext hF
  by_cases hh:h=0
  · simp [sparseCellTree,hh]
  · have ha0:a≠0:=by omega
    have hd:=congrArg Prod.snd he
    change (if a=0 then 0 else gridIndex (dyScale (sparseScale n J a)) (x z))=
      (if a=0 then 0 else gridIndex (dyScale (sparseScale n J a)) (x z')) at hd
    simp only [if_neg ha0] at hd
    change (if h=0 then 0 else gridIndex (dyScale (sparseScale n J h)) (x z))=
      (if h=0 then 0 else gridIndex (dyScale (sparseScale n J h)) (x z'))
    simp only [if_neg hh]
    apply gridCenter_injective (dyScale_pos _)
    change snap (dyScale (sparseScale n J h)) (x z)=snap (dyScale (sparseScale n J h)) (x z')
    rw [←snap_nested (sparseScale_mono n J ha) (x z),←snap_nested (sparseScale_mono n J ha) (x z')]
    have HH:snap (dyScale (sparseScale n J a)) (x z)=snap (dyScale (sparseScale n J a)) (x z'):=congrArg (gridCenter _) hd
    rw [HH]

lemma sparseGridPoints_grid {I A:Type*}{d:ℕ}(T:Finset I)(n J a:ℕ)(Y:I→A)(x:I→Param d)(y:A):
    GridPoints (dyScale (sparseScale n J a)) (sparseGridPoints T n J a Y x y):=by
  intro p hp
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hp
  exact ⟨gridIndex _ (x z),rfl⟩

/-- At a positive sparse target level, the true number of occupied
physical point cells inside an original tree fiber is exactly the
number of its descendant labels. -/
lemma sparseCell_desc_card {I A:Type*}{d:ℕ}(T:Finset I)(n J h a:ℕ)(ha:0 < a)
    (Y:I→A)(x:I→Param d)(w:A×Lattice d):
    ((fiberSet T (sparseCellTree n J Y x h) w).image (fun z=>snap (dyScale (sparseScale n J a)) (x z))).card=
      (descSet T (sparseCellTree n J Y x) h a w).card:=by
  letI : DecidableEq (A×Lattice d) := fun a b=>Classical.propDecidable (a=b)
  let Z:=sparseCellTree n J Y x
  let R:=fiberSet T (Z h) w
  let C:=descSet T Z h a w
  let e:=fun v:A×Lattice d=>gridCenter (dyScale (sparseScale n J a)) v.2
  have hA:∀z,e (Z a z)=snap (dyScale (sparseScale n J a)) (x z):=by
    intro z
    unfold e Z sparseCellTree
    simp only [if_neg (Nat.ne_of_gt ha)]
    rfl
  have HE:C.image e=R.image (fun z=>snap (dyScale (sparseScale n J a)) (x z)):=by
    unfold C descSet R
    rw [Finset.image_image]
    exact Finset.image_congr (fun z _=>hA z)
  have hInj:Set.InjOn e (C:Set (A×Lattice d)):=by
    intro v hv v' hv' he
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨z',hz',rfl⟩:=Finset.mem_image.mp hv'
    apply Prod.ext
    · exact (congrArg Prod.fst (Finset.mem_filter.mp hz).2).trans (congrArg Prod.fst (Finset.mem_filter.mp hz').2).symm
    · exact gridCenter_injective (dyScale_pos _) he
  rw [←HE,Finset.card_image_of_injOn hInj]

lemma sparseGridPoints_root_card {I A:Type*}{d:ℕ}(T:Finset I)(n J a:ℕ)(ha:0 < a)(Y:I→A)(x:I→Param d)(y:A):
    (sparseGridPoints T n J a Y x y).card=
      (descSet T (sparseCellTree n J Y x) 0 a (y,0)).card:=by
  have H:fiberSet T (sparseCellTree n J Y x 0) (y,0)=fiberSet T Y y:=by
    ext z;simp [fiberSet,sparseCellTree]
  rw [←sparseCell_desc_card T n J 0 a ha Y x (y,0),H]
  rfl

/-- All intermediate real geometric dyadic cells are controlled by
a preceding sampled tree fiber. No assumed uniformity at unsampled
levels is needed. -/
theorem sparseGridPoints_cell_domination {I A:Type*}{d:ℕ}(T:Finset I)(n J h a i:ℕ)
    (ha:0 < a)(hhi:sparseScale n J h ≤ i)(hia:i ≤ sparseScale n J a)
    (Y:I→A)(x:I→Param d)(y:A)(v:Lattice d)
    (hW:((sparseGridPoints T n J a Y x y).filter fun p=>p∈gridCell (dyScale i) v).Nonempty):
    ∃w∈T.image (sparseCellTree n J Y x h),
      ((sparseGridPoints T n J a Y x y).filter fun p=>p∈gridCell (dyScale i) v).card≤
      (descSet T (sparseCellTree n J Y x) h a w).card:=by
  letI : DecidableEq (A×Lattice d) := fun a b=>Classical.propDecidable (a=b)
  let r:=dyScale (sparseScale n J a)
  let Z:=sparseCellTree n J Y x
  let P:=sparseGridPoints T n J a Y x y
  let W:=P.filter fun p=>p∈gridCell (dyScale i) v
  obtain ⟨p,hp⟩:=hW
  obtain ⟨hpP,hpC⟩:=Finset.mem_filter.mp hp
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hpP
  have hzT: z∈T:=(Finset.mem_filter.mp hz).1
  let w:=Z h z
  refine ⟨w,?_,?_⟩
  · have hDE:(fun a b:A×Lattice d=>instDecidableEqProd a b)=(fun a b:A×Lattice d=>Classical.propDecidable (a=b)):=Subsingleton.elim _ _
    rw [hDE]
    exact Finset.mem_image_of_mem _ hzT
  rw [←sparseCell_desc_card T n J h a ha Y x w]
  apply Finset.card_le_card
  intro p' hp'
  obtain ⟨hp'P,hp'C⟩:=Finset.mem_filter.mp hp'
  obtain ⟨z',hz',rfl⟩:=Finset.mem_image.mp hp'P
  refine Finset.mem_image.mpr ⟨z',Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz').1,?_⟩,rfl⟩
  apply Prod.ext
  · exact (Finset.mem_filter.mp hz').2.trans (Finset.mem_filter.mp hz).2.symm
  · change (if h=0 then 0 else gridIndex (dyScale (sparseScale n J h)) (x z'))=
      (if h=0 then 0 else gridIndex (dyScale (sparseScale n J h)) (x z))
    by_cases hh:h=0
    · simp [hh]
    · simp only [if_neg hh]
      apply gridCenter_injective (dyScale_pos _)
      change snap (dyScale (sparseScale n J h)) (x z')=snap (dyScale (sparseScale n J h)) (x z)
      have hpE:snap (dyScale i) (snap r (x z))=gridCenter (dyScale i) v:=congrArg _ ((gridCell_iff (dyScale_pos i) _ _).mp hpC)
      have hp'E:snap (dyScale i) (snap r (x z'))=gridCenter (dyScale i) v:=congrArg _ ((gridCell_iff (dyScale_pos i) _ _).mp hp'C)
      have HE:snap (dyScale i) (x z')=snap (dyScale i) (x z):=by
        rw [←snap_nested hia (x z'),←snap_nested hia (x z),hp'E,hpE]
      rw [←snap_nested hhi (x z'),←snap_nested hhi (x z),HE]

lemma sparseProfile_card_upper {c:ℕ}{u E:ℝ}(hc:0 < c)
    (H:|Real.log (c:ℝ)/Real.log 2-u| ≤ E):
    (c:ℝ) ≤ (2:ℝ)^(u+E):=by
  have hC:0 < (c:ℝ):=by exact_mod_cast hc
  have hLog:0 < Real.log 2:=Real.log_pos (by norm_num)
  have H1:Real.log (c:ℝ)/Real.log 2 ≤ u+E:=by linarith only [(abs_le.mp H).2]
  have H2:Real.log (c:ℝ) ≤ (u+E)*Real.log 2:=(div_le_iff₀ hLog).mp H1
  have HE:=Real.exp_le_exp.mpr H2
  rw [Real.exp_log hC] at HE
  rw [Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
  simpa [mul_comm] using HE

lemma sparseProfile_card_lower {c:ℕ}{u E:ℝ}(hc:0 < c)
    (H:|Real.log (c:ℝ)/Real.log 2-u| ≤ E):
    (2:ℝ)^(u-E) ≤ (c:ℝ):=by
  have hC:0 < (c:ℝ):=by exact_mod_cast hc
  have hLog:0 < Real.log 2:=Real.log_pos (by norm_num)
  have H1:u-E ≤ Real.log (c:ℝ)/Real.log 2:=by linarith only [(abs_le.mp H).1]
  have H2:(u-E)*Real.log 2 ≤ Real.log (c:ℝ):=(le_div_iff₀ hLog).mp H1
  have HE:=Real.exp_le_exp.mpr H2
  rw [Real.exp_log hC] at HE
  rw [Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
  simpa [mul_comm] using HE

/-- Actual cardinal upper estimate at every positive sampled level. -/
theorem sparseGridPoints_card_upper {I A:Type*}{d:ℕ}
    (T:Finset I)(n J a:ℕ)(ha:0 < a)(haJ:a ≤ J)(Y:I→A)(x:I→Param d)(g:ℕ→ℝ)(hg0:g 0=0)
    (E:ℝ)(H:∀h a:ℕ,h ≤ a→a ≤ J→∀w∈T.image (sparseCellTree n J Y x h),
      |Real.log ((descSet T (sparseCellTree n J Y x) h a w).card:ℝ)/Real.log 2-(g a-g h)| ≤ E)
    {y:A}(hy:y∈T.image Y):
    (sparseGridPoints T n J a Y x y).card ≤ (2:ℝ)^(g a+E):=by
  have hy0:(y,0)∈T.image (sparseCellTree n J Y x 0):=by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨z,hz,by simp [sparseCellTree]⟩
  have HH:=H 0 a (Nat.zero_le _) haJ (y,0) hy0
  rw [hg0,sub_zero,←sparseGridPoints_root_card T n J a ha Y x y] at HH
  have hP:(sparseGridPoints T n J a Y x y).Nonempty:=by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz,rfl⟩)⟩
  exact sparseProfile_card_upper hP.card_pos HH

/-- Actual cardinal lower estimate, complementary to the upper estimate. -/
theorem sparseGridPoints_card_lower {I A:Type*}{d:ℕ}
    (T:Finset I)(n J a:ℕ)(ha:0 < a)(haJ:a ≤ J)(Y:I→A)(x:I→Param d)(g:ℕ→ℝ)(hg0:g 0=0)
    (E:ℝ)(H:∀h a:ℕ,h ≤ a → a ≤ J → ∀w∈T.image (sparseCellTree n J Y x h),
      |Real.log ((descSet T (sparseCellTree n J Y x) h a w).card:ℝ)/Real.log 2-(g a-g h)| ≤ E)
    {y:A}(hy:y∈T.image Y):
    (2:ℝ)^(g a-E) ≤ (sparseGridPoints T n J a Y x y).card:=by
  have hy0:(y,0)∈T.image (sparseCellTree n J Y x 0):=by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨z,hz,by simp [sparseCellTree]⟩
  have HH:=H 0 a (Nat.zero_le _) haJ (y,0) hy0
  rw [hg0,sub_zero,←sparseGridPoints_root_card T n J a ha Y x y] at HH
  have hP:(sparseGridPoints T n J a Y x y).Nonempty:=by
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hz,rfl⟩)⟩
  exact sparseProfile_card_lower hP.card_pos HH

/-- Intermediate physical cell cardinality via the actual preceding
sampled scale. Works on arbitrary grids, not only the unit cube. -/
theorem sparseGridPoints_count {I A:Type*}{d:ℕ}
    (T:Finset I)(n J a i:ℕ)(hJ:0 < J)(ha:0 < a)(haJ:a ≤ J)
    (hi:i ≤ sparseScale n J a)(Y:I→A)(x:I→Param d)(g:ℕ→ℝ)(E:ℝ)
    (H:∀h a:ℕ,h ≤ a → a ≤ J → ∀w∈T.image (sparseCellTree n J Y x h),
      |Real.log ((descSet T (sparseCellTree n J Y x) h a w).card:ℝ)/Real.log 2-(g a-g h)| ≤ E)
    (y:A)(v:Lattice d):
    ∃h ≤ a,sparseScale n J h ≤ i ∧ i ≤ sparseScale n J h+n/J+1 ∧
      ((sparseGridPoints T n J a Y x y).filter fun p=>p∈gridCell (dyScale i) v).card ≤
        (2:ℝ)^(g a-g h+E):=by
  obtain ⟨h,hha,hhi,hGap⟩:=sparseScale_previous hJ haJ hi
  refine ⟨h,hha,hhi,hGap,?_⟩
  let W:=(sparseGridPoints T n J a Y x y).filter fun p=>p∈gridCell (dyScale i) v
  change (W.card:ℝ) ≤ _
  by_cases hh:W.Nonempty
  · obtain ⟨w,hw,hCard⟩:=sparseGridPoints_cell_domination T n J h a i ha hhi hi Y x y v hh
    have hpos:0 < (descSet T (sparseCellTree n J Y x) h a w).card:=hh.card_pos.trans_le hCard
    exact (show (W.card:ℝ) ≤ (descSet T (sparseCellTree n J Y x) h a w).card by exact_mod_cast hCard).trans (sparseProfile_card_upper hpos (H h a hha haJ w hw))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hh,Finset.card_empty,Nat.cast_zero]
    positivity

lemma sparseDyScale_rpow (i:ℕ)(t:ℝ):
    (dyScale i)^t=(2:ℝ)^(-t*(i:ℝ)):=by
  rw [dyScale_pow_exp,Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
  congr 1
  ring

/-- Small critical-drop case: exact Katz–Tao/Frostman cells at every
physical scale, with explicit loss caused ONLY by the sparse scale
gap and the actual descendant regularity factor. -/
theorem sparseGridPoints_frostman {I A:Type*}{d:ℕ}
    (T:Finset I)(n J a:ℕ)(hJ:0 < J)(ha:0 < a)(haJ:a ≤ J)(Y:I→A)(x:I→Param d)
    (g:ℕ→ℝ)(hg0:g 0=0)(E:ℝ)
    (H:∀h a:ℕ,h ≤ a → a ≤ J → ∀w∈T.image (sparseCellTree n J Y x h),
      |Real.log ((descSet T (sparseCellTree n J Y x) h a w).card:ℝ)/Real.log 2-(g a-g h)| ≤ E)
    {k D:ℝ}(hk:0 ≤ k)(hDrop:∀h ≤ J,k*(sparseScale n J h:ℝ)-D ≤ g h)
    {y:A}(hy:y∈T.image Y):
    LiteralGridFrostman (dyScale (sparseScale n J a)) k
      ((2:ℝ)^(D+2*E+k*((n/J+1:ℕ):ℝ))) (sparseScale n J a)
      (sparseGridPoints T n J a Y x y):=by
  let P:=sparseGridPoints T n J a Y x y
  let δ:=dyScale (sparseScale n J a)
  have hPg:GridPoints δ P:=sparseGridPoints_grid T n J a Y x y
  have hCard:=sparseGridPoints_card_lower T n J a ha haJ Y x g hg0 E H hy
  intro i hi v
  rw [gridPoint_card (dyScale_pos _) (gridPoint_subset hPg (Finset.filter_subset _ _)),
      gridPoint_card (dyScale_pos _) hPg,sparseDyScale_rpow]
  obtain ⟨h,hha,hhi,hGap,hCount⟩:=sparseGridPoints_count T n J a i hJ ha haJ hi Y x g E H y v
  have hG:(i:ℝ) ≤ (sparseScale n J h:ℝ)+((n/J+1:ℕ):ℝ):=by exact_mod_cast (show i ≤ sparseScale n J h+(n/J+1) by omega)
  have hE:g a-g h+E ≤ D+2*E+k*((n/J+1:ℕ):ℝ)-k*(i:ℝ)+(g a-E):=by
    have H1:=hDrop h (hha.trans haJ)
    have H2:=mul_le_mul_of_nonneg_left hG hk
    linarith
  calc
    _ ≤ (2:ℝ)^(g a-g h+E):=hCount
    _ ≤ (2:ℝ)^(D+2*E+k*((n/J+1:ℕ):ℝ)-k*(i:ℝ)+(g a-E)):=Real.rpow_le_rpow_of_exponent_le (by norm_num) hE
    _ = ((2:ℝ)^(D+2*E+k*((n/J+1:ℕ):ℝ)))*((2:ℝ)^(-k*(i:ℝ)))*((2:ℝ)^(g a-E)):=by rw [←Real.rpow_add (by norm_num:0 < (2:ℝ)),←Real.rpow_add (by norm_num:0 < (2:ℝ))];congr 1;ring
    _ ≤ _:=mul_le_mul_of_nonneg_left hCard (by positivity)

/-- Maximum critical-drop scale: genuine literal KT bound over all
physical cells of the actual occupied slablet points. -/
theorem sparseGridPoints_KT {I A:Type*}{d:ℕ}
    (T:Finset I)(n J a:ℕ)(hJ:0 < J)(ha:0 < a)(haJ:a ≤ J)(Y:I→A)(x:I→Param d)
    (g:ℕ→ℝ)(E:ℝ)
    (H:∀h a:ℕ,h ≤ a → a ≤ J → ∀w∈T.image (sparseCellTree n J Y x h),
      |Real.log ((descSet T (sparseCellTree n J Y x) h a w).card:ℝ)/Real.log 2-(g a-g h)| ≤ E)
    {k:ℝ}(hk:0 ≤ k)(hCrit:∀h ≤ a,g a-g h ≤ k*((sparseScale n J a:ℝ)-(sparseScale n J h:ℝ)))
    (y:A):
    LiteralGridKatzTao (dyScale (sparseScale n J a)) k
      ((2:ℝ)^(E+k*((n/J+1:ℕ):ℝ))) (sparseScale n J a)
      (sparseGridPoints T n J a Y x y):=by
  let P:=sparseGridPoints T n J a Y x y
  let δ:=dyScale (sparseScale n J a)
  have hPg:GridPoints δ P:=sparseGridPoints_grid T n J a Y x y
  intro i hi v
  rw [gridPoint_card (dyScale_pos _) (gridPoint_subset hPg (Finset.filter_subset _ _)),
    Real.div_rpow (dyScale_pos _).le (dyScale_pos _).le,sparseDyScale_rpow,sparseDyScale_rpow,
    ←Real.rpow_sub (by norm_num:0 < (2:ℝ)),←Real.rpow_add (by norm_num:0 < (2:ℝ))]
  obtain ⟨h,hha,hhi,hGap,hCount⟩:=sparseGridPoints_count T n J a i hJ ha haJ hi Y x g E H y v
  have hG:(i:ℝ) ≤ (sparseScale n J h:ℝ)+((n/J+1:ℕ):ℝ):=by exact_mod_cast (show i ≤ sparseScale n J h+(n/J+1) by omega)
  refine hCount.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have H1:=hCrit h hha
  have H2:=mul_le_mul_of_nonneg_left hG hk
  linarith
end
end R339.CSWZ

end

/-! ## R339.CSWZJointHeterogeneousTrees -/

@[expose] public section
namespace R339.CSWZ
open Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma fiberSet_comp_inj {I A B:Type*}(J:Finset I)(f:I→A)(e:A→B)(he:Function.Injective e)(a:A):
    fiberSet J (e∘f) (e a)=fiberSet J f a:=by
  ext x
  simp only [fiberSet,Finset.mem_filter,Function.comp_apply]
  exact and_congr_right fun _=>he.eq_iff

lemma protected_comp_extract {I A B:Type*}(J T:Finset I)(f:I→A)(e:A→B)(he:Function.Injective e)(κ:ℝ)
    (h:Protected J T (e∘f) κ):
    Protected J T f κ:=by
  intro a ha
  have HE:e a∈T.image (e∘f):=by
    obtain ⟨x,hx,hxa⟩:=Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨x,hx,congrArg e hxa⟩
  simpa only [fiberSet_comp_inj J f e he a,fiberSet_comp_inj T f e he a] using h (e a) HE

lemma comparable_comp_extract {I A B:Type*}(J:Finset I)(f:I→A)(e:A→B)(he:Function.Injective e)(K:ℝ)
    (h:∀a∈J.image (e∘f),∀b∈J.image (e∘f),(fiberSet J (e∘f) a).card≤K*(fiberSet J (e∘f) b).card):
    ∀a∈J.image f,∀b∈J.image f,(fiberSet J f a).card≤K*(fiberSet J f b).card:=by
  intro a ha b hb
  obtain ⟨x,hx,hxa⟩:=Finset.mem_image.mp ha
  obtain ⟨y,hy,hyb⟩:=Finset.mem_image.mp hb
  have HA:e a∈J.image (e∘f):=Finset.mem_image.mpr ⟨x,hx,congrArg e hxa⟩
  have HB:e b∈J.image (e∘f):=Finset.mem_image.mpr ⟨y,hy,congrArg e hyb⟩
  simpa only [fiberSet_comp_inj J f e he a,fiberSet_comp_inj J f e he b] using h (e a) HA (e b) HB

lemma descSet_comp_card {I A B:Type*}(J:Finset I)(Z:ℕ→I→A)(e:A→B)(he:Function.Injective e)
    (h j:ℕ)(a:A):
    (descSet J (fun i=>e∘Z i) h j (e a)).card=(descSet J Z h j a).card:=by
  unfold descSet
  rw [fiberSet_comp_inj J (Z h) e he a,←Finset.image_image,Finset.card_image_of_injective _ he]

lemma branching_comp_extract {I A B:Type*}(J:Finset I)(Z:ℕ→I→A)(e:A→B)(he:Function.Injective e)
    (n:ℕ)(L E:ℝ)(g:ℕ→ℝ)
    (h:∀i j:ℕ,i≤j→j≤n→∀a∈J.image (e∘Z i),
      |Real.log ((descSet J (fun r=>e∘Z r) i j a).card:ℝ)/Real.log L-(g j-g i)|≤E):
    ∀i j:ℕ,i≤j→j≤n→∀a∈J.image (Z i),
      |Real.log ((descSet J Z i j a).card:ℝ)/Real.log L-(g j-g i)|≤E:=by
  intro i j hij hj a ha
  obtain ⟨x,hx,hxa⟩:=Finset.mem_image.mp ha
  have HA:e a∈J.image (e∘Z i):=Finset.mem_image.mpr ⟨x,hx,congrArg e hxa⟩
  simpa only [descSet_comp_card J Z e he i j a] using h i j hij hj (e a) HA

def jointHeterogeneousMap {I A B C:Type*}(X:ℕ→I→A)(Y:ℕ→I→B)(Z:I→C)
    (r:Fin 3)(i:ℕ)(x:I):A⊕(B⊕C):=
  if r.val=0 then Sum.inl (X i x) else
    if r.val=1 then Sum.inr (Sum.inl (Y i x)) else Sum.inr (Sum.inr (Z x))

lemma jointHeterogeneousMap_nested {I A B C:Type*}{X:ℕ→I→A}{Y:ℕ→I→B}(Z:I→C)
    (hX:NestedMaps X)(hY:NestedMaps Y)(r:Fin 3):
    NestedMaps (jointHeterogeneousMap X Y Z r):=by
  intro i j hij x y he
  unfold jointHeterogeneousMap at he ⊢
  by_cases h0:r.val=0
  · simp only [h0,if_true,Sum.inl.injEq] at he ⊢
    exact hX i j hij x y he
  · by_cases h1:r.val=1
    · simp only [h0,h1,one_ne_zero,if_false,if_true,Sum.inr.injEq,Sum.inl.injEq] at he ⊢
      exact hY i j hij x y he
    · simpa only [h0,h1,if_false] using he

/-- Actual simultaneous regularization of two heterogeneous nested
trees, plus an additional protected map, with no restriction on the
codomain types. Each original fiber and descendant set is counted
exactly (tagged embeddings are injective). -/
theorem actual_two_tree_protected_refinement {I A B C:Type*}
    (J:Finset I)(hJ:J.Nonempty)(X:ℕ→I→A)(Y:ℕ→I→B)(Z:I→C)
    (hX:NestedMaps X)(hY:NestedMaps Y)(n:ℕ){L:ℝ}(hL:1<L):
    let H:ℝ:=(Nat.log 2 J.card+1:ℕ)
    let κ:ℝ:=1/(2*((3*(n+1):ℕ):ℝ)*H^(3*(n+1)))
    let E:ℝ:=2*Real.log (2/κ)/Real.log L
    ∃U⊆J,U.Nonempty∧(J.card:ℝ)/(2*H^(3*(n+1)))≤U.card∧
      Protected J U Z κ∧
      (∀i≤n,Protected J U (X i) κ)∧(∀i≤n,Protected J U (Y i) κ)∧
      (∀a∈U.image Z,∀b∈U.image Z,(fiberSet U Z a).card≤(2/κ)*(fiberSet U Z b).card)∧
      (∀i≤n,∀a∈U.image (X i),∀b∈U.image (X i),(fiberSet U (X i) a).card≤(2/κ)*(fiberSet U (X i) b).card)∧
      (∀i≤n,∀a∈U.image (Y i),∀b∈U.image (Y i),(fiberSet U (Y i) a).card≤(2/κ)*(fiberSet U (Y i) b).card)∧
      (∃g:ℕ→ℝ,Monotone g∧g 0=0∧∀i j:ℕ,i≤j→j≤n→∀a∈U.image (X i),
        |Real.log ((descSet U X i j a).card:ℝ)/Real.log L-(g j-g i)|≤E)∧
      (∃g:ℕ→ℝ,Monotone g∧g 0=0∧∀i j:ℕ,i≤j→j≤n→∀a∈U.image (Y i),
        |Real.log ((descSet U Y i j a).card:ℝ)/Real.log L-(g j-g i)|≤E):=by
  let f:=jointHeterogeneousMap X Y Z
  let eX:A→A⊕(B⊕C):=Sum.inl
  let eY:B→A⊕(B⊕C):=Sum.inr∘Sum.inl
  let eZ:C→A⊕(B⊕C):=Sum.inr∘Sum.inr
  have heX:Function.Injective eX:=Sum.inl_injective
  have heY:Function.Injective eY:=Sum.inr_injective.comp Sum.inl_injective
  have heZ:Function.Injective eZ:=Sum.inr_injective.comp Sum.inr_injective
  have hfX:f (0:Fin 3)=fun i=>eX∘X i:=rfl
  have hfY:f (1:Fin 3)=fun i=>eY∘Y i:=rfl
  have hfZ:f (2:Fin 3)=fun _=>eZ∘Z:=rfl
  obtain ⟨U,hUJ,hUN,hRet,hProt,hComp,hBranch⟩:=
    joint_tree_regularize (R:=3) (by norm_num) J hJ f (jointHeterogeneousMap_nested Z hX hY) n hL
  dsimp only at hRet hProt hComp hBranch ⊢
  have hPX:=hProt (0:Fin 3)
  have hPY:=hProt (1:Fin 3)
  have hPZ:=hProt (2:Fin 3) 0 (Nat.zero_le n)
  have hCX:=hComp (0:Fin 3)
  have hCY:=hComp (1:Fin 3)
  have hCZ:=hComp (2:Fin 3) 0 (Nat.zero_le n)
  obtain ⟨g,hg,hg0,hgA⟩:=hBranch (0:Fin 3)
  obtain ⟨gy,hgy,hgy0,hgyA⟩:=hBranch (1:Fin 3)
  rw [hfX] at hPX hCX hgA
  rw [hfY] at hPY hCY hgyA
  rw [hfZ] at hPZ hCZ
  refine ⟨U,hUJ,hUN,hRet,protected_comp_extract J U Z eZ heZ _ hPZ,
    (fun i hi=>protected_comp_extract J U (X i) eX heX _ (hPX i hi)),
    (fun i hi=>protected_comp_extract J U (Y i) eY heY _ (hPY i hi)),
    comparable_comp_extract U Z eZ heZ _ hCZ,
    (fun i hi=>comparable_comp_extract U (X i) eX heX _ (hCX i hi)),
    (fun i hi=>comparable_comp_extract U (Y i) eY heY _ (hCY i hi)),
    ⟨g,hg,hg0,branching_comp_extract U X eX heX n L _ g hgA⟩,
    ⟨gy,hgy,hgy0,branching_comp_extract U Y eY heY n L _ gy hgyA⟩⟩
end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletRegularization -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def slabPointTree {k m:ℕ}(j n J:ℕ):
    ℕ→ActualIncidence k m→AffineGridCode k m×Lattice (k+m):=
  sparseCellTree (j-n) J (coarseAffineForPair j n) (slabletLocalPoint j n)

def slabDirectionTree {k m:ℕ}(j n J:ℕ)(h:ℕ)(z:ActualIncidence k m):
    (Param (k+m)×AffineGridCode k m)×Lattice (k*m):=
  (pointSlabLabel j n z,directionParent j (n+sparseScale (j-n) J h) z.2)

lemma slabPointTree_nested {k m:ℕ}(j n J:ℕ):
    NestedMaps (slabPointTree (k:=k) (m:=m) j n J):=
  sparseCellTree_nested _ _ _ _

lemma slabDirectionTree_nested {k m:ℕ}(j n J:ℕ):
    NestedMaps (slabDirectionTree (k:=k) (m:=m) j n J):=by
  intro a b ha x y he
  have hL:pointSlabLabel j n x=pointSlabLabel j n y:=congrArg (fun z:(Param (k+m)×AffineGridCode k m)×Lattice (k*m)=>z.1) he
  apply Prod.ext hL
  have hD:directionParent j (n+sparseScale (j-n) J b) x.2=
      directionParent j (n+sparseScale (j-n) J b) y.2:=congrArg (fun z:(Param (k+m)×AffineGridCode k m)×Lattice (k*m)=>z.2) he
  have hN:n+sparseScale (j-n) J a ≤ n+sparseScale (j-n) J b:=Nat.add_le_add_left (sparseScale_mono _ _ ha) _
  change directionParent j (n+sparseScale (j-n) J a) x.2=directionParent j (n+sparseScale (j-n) J a) y.2
  rw [←directionParent_nested hN x.2,←directionParent_nested hN y.2,hD]

def slabRootEmbed {k m:ℕ}(z:Param (k+m)×AffineGridCode k m):
    (Param (k+m)×AffineGridCode k m)×Lattice (k*m):=(z,z.2.1)

lemma slabRootEmbed_injective {k m:ℕ}:Function.Injective (slabRootEmbed (k:=k) (m:=m)):=
  fun _ _ h=>congrArg Prod.fst h

lemma slabDirectionTree_zero {k m:ℕ}(j n J:ℕ):
    slabDirectionTree (k:=k) (m:=m) j n J 0=slabRootEmbed∘pointSlabLabel j n:=by
  funext z
  unfold slabDirectionTree
  rw [sparseScale_zero,Nat.add_zero]
  rfl

def incidencePointDirections {k m:ℕ}(I:Finset (ActualIncidence k m))(p:Param (k+m)):Finset (Lattice (k*m)):=
  (fiberSet I Prod.fst p).image Prod.snd

lemma incidencePointDirections_card {k m:ℕ}(I:Finset (ActualIncidence k m))(p:Param (k+m)):
    (incidencePointDirections I p).card=(fiberSet I Prod.fst p).card:=by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  exact Prod.ext ((mem_fiberSet_actual.mp hx).2.trans (mem_fiberSet_actual.mp hy).2.symm) he

lemma incidencePointDirections_mono {k m:ℕ}{I T:Finset (ActualIncidence k m)}(h:I⊆T)(p:Param (k+m)):
    incidencePointDirections I p⊆incidencePointDirections T p:=by
  intro g hg
  obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hg
  exact mem_image_actual.mpr ⟨z,mem_fiberSet_actual.mpr ⟨h (mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2⟩,rfl⟩

lemma incidencePointDirections_initial {k m:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))
    (p:Param (k+m))(hp:p∈P):incidencePointDirections (actualIncidences P S) p=S p:=by
  ext g
  constructor
  · intro hg
    obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hg
    exact (mem_fiberSet_actual.mp hz).2 ▸ (actualIncidences_mem.mp (mem_fiberSet_actual.mp hz).1).2
  · intro hg
    exact mem_image_actual.mpr ⟨(p,g),mem_fiberSet_actual.mpr ⟨actualIncidences_mem.mpr ⟨hp,hg⟩,rfl⟩,rfl⟩

/-- Protection on a point/slab fiber survives exactly as a density
lower bound on the normalized direction labels; these are not
incidence multiplicities. -/
theorem protected_localSlab_spread {k m j n:ℕ}{I T:Finset (ActualIncidence k m)}
    (hT:T⊆I){κ γ C:ℝ}(hκ:0 < κ)(hC:0 ≤ C)
    (hP:Protected I T (pointSlabLabel j n) κ)
    (H:∀p F,(p,F)∈I.image (pointSlabLabel j n)→
      directionGridSpread (j-n) (localSlabDirections j n I p F) γ C):
    ∀p F,(p,F)∈T.image (pointSlabLabel j n)→
      directionGridSpread (j-n) (localSlabDirections j n T p F) γ (κ⁻¹*C):=by
  intro p F hp
  have hCount:=hP (p,F) (mem_image_actual.mpr (mem_image_actual.mp hp))
  have hCard:((localSlabDirections j n I p F).card:ℝ) ≤ κ⁻¹*(localSlabDirections j n T p F).card:=by
    rw [localSlabDirections_card,localSlabDirections_card]
    calc
      _≤(fiberSet T (pointSlabLabel j n) (p,F)).card / κ:=(le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hCount)
      _=_:=by rw [div_eq_mul_inv,mul_comm]
  exact directionGridSpread_restrict hC (localSlabDirections_mono hT p F) κ⁻¹ (inv_nonneg.mpr hκ.le) hCard
    (H p F (Finset.image_subset_image hT hp))

theorem protected_pointDirections_spread {k m j:ℕ}{I T:Finset (ActualIncidence k m)}
    (hT:T⊆I){κ γ C:ℝ}(hκ:0 < κ)(hC:0 ≤ C)
    (hP:Protected I T (Prod.fst:ActualIncidence k m→Param (k+m)) κ)
    (H:∀p∈I.image Prod.fst,directionGridSpread j (incidencePointDirections I p) γ C):
    ∀p∈T.image Prod.fst,directionGridSpread j (incidencePointDirections T p) γ (κ⁻¹*C):=by
  intro p hp
  have hCount:=hP p (mem_image_actual.mpr (mem_image_actual.mp hp))
  have hCard:((incidencePointDirections I p).card:ℝ) ≤ κ⁻¹*(incidencePointDirections T p).card:=by
    rw [incidencePointDirections_card,incidencePointDirections_card]
    calc
      _≤(fiberSet T (Prod.fst:ActualIncidence k m→Param (k+m)) p).card / κ:=(le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using hCount)
      _=_:=by rw [div_eq_mul_inv,mul_comm]
  exact directionGridSpread_restrict hC (incidencePointDirections_mono hT p) κ⁻¹ (inv_nonneg.mpr hκ.le) hCard
    (H p (Finset.image_subset_image hT hp))

/-- The normalized actual fine-direction descendants in each
point/slab fiber are in exact bijection with the values of the
direction tree. The shift at every physical scale is an integer
translation, and is injective. -/
theorem localSlabDirections_desc_card {k m j n J a:ℕ}(hn:n ≤ j)(hJ:0 < J)(ha:a ≤ J)
    (I:Finset (ActualIncidence k m))(p:Param (k+m))(F:AffineGridCode k m):
    ((localSlabDirections j n I p F).image (directionParent (j-n) (sparseScale (j-n) J a))).card=
      (descSet I (slabDirectionTree j n J) 0 a (slabRootEmbed (p,F))).card:=by
  let h:=sparseScale (j-n) J a
  let Z:=slabDirectionTree (k:=k) (m:=m) j n J
  let W:=fiberSet I (pointSlabLabel j n) (p,F)
  let V:=descSet I Z 0 a (slabRootEmbed (p,F))
  let e:=fun v:(Param (k+m)×AffineGridCode k m)×Lattice (k*m)=>slabletGridShift (n+h) n v.2 F.1
  have Hroot:fiberSet I (Z 0) (slabRootEmbed (p,F))=W:=by
    unfold Z W
    rw [slabDirectionTree_zero]
    exact fiberSet_comp_inj I _ _ slabRootEmbed_injective _
  have HE:V.image e=(localSlabDirections j n I p F).image (directionParent (j-n) h):=by
    have eZ:∀z:ActualIncidence k m,e (Z a z)=directionParent (j-n) h (slabletGridShift j n z.2 F.1):=by
      intro z
      change slabletGridShift (n+h) n (directionParent j (n+h) z.2) F.1=_
      exact (slabletShift_parent hn (sparseScale_le hJ ha) _ _).symm
    ext g
    constructor
    · intro hg
      obtain ⟨v,hv,rfl⟩:=mem_image_actual.mp hg
      obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hv
      have hzW:z∈W:=Hroot ▸ hz
      exact mem_image_actual.mpr ⟨slabletGridShift j n z.2 F.1,mem_image_actual.mpr ⟨z,hzW,rfl⟩,(eZ z).symm⟩
    · intro hg
      obtain ⟨v,hv,rfl⟩:=mem_image_actual.mp hg
      obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hv
      exact mem_image_actual.mpr ⟨Z a z,mem_image_actual.mpr ⟨z,Hroot.symm ▸ hz,rfl⟩,eZ z⟩
  have hInj:Set.InjOn e ↑V:=by
    intro x hx y hy he
    unfold V descSet at hx hy
    obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hx
    obtain ⟨z',hz',rfl⟩:=mem_image_actual.mp hy
    have hz0:z∈W:=Hroot ▸ hz
    have hz'0:z'∈W:=Hroot ▸ hz'
    apply Prod.ext
    · exact ((mem_fiberSet_actual.mp hz0).2).trans ((mem_fiberSet_actual.mp hz'0).2).symm
    · exact slabletGridShift_inj (n+h) n F.1 he
  rw [←HE,Finset.card_image_of_injOn hInj]
end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletPrepared -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual two distinct sparse trees, protected physical points and
point/slab labels, with spread preserved on every actual normalized
direction family. This is the quantitative combinatorial core of
CSWZ II Prop. 3.13. -/
theorem actual_slablet_joint_regularize {k m j n:ℕ}
    (I:Finset (ActualIncidence k m))(hI:I.Nonempty)(J:ℕ)
    {γ CP CF:ℝ}(hCP:0 ≤ CP)(hCF:0 ≤ CF)
    (hPS:∀p∈I.image Prod.fst,directionGridSpread j (incidencePointDirections I p) γ CP)
    (hFS:∀p F,(p,F)∈I.image (pointSlabLabel j n)→
      directionGridSpread (j-n) (localSlabDirections j n I p F) γ CF):
    let L:ℝ:=(Nat.log 2 I.card+1:ℕ)
    let κ:ℝ:=1/(2*((3*(J+1):ℕ):ℝ)*L^(3*(J+1)))
    let E:ℝ:=2*Real.log (2/κ)/Real.log 2
    ∃T⊆I,T.Nonempty∧(I.card:ℝ)/(2*L^(3*(J+1))) ≤ T.card∧
      Protected I T (Prod.fst:ActualIncidence k m→Param (k+m)) κ∧
      Protected I T (pointSlabLabel j n) κ∧
      (∀p∈T.image Prod.fst,directionGridSpread j (incidencePointDirections T p) γ (κ⁻¹*CP))∧
      (∀p F,(p,F)∈T.image (pointSlabLabel j n)→
        directionGridSpread (j-n) (localSlabDirections j n T p F) γ (κ⁻¹*CF))∧
      (∀p∈T.image Prod.fst,∀q∈T.image Prod.fst,
        ((incidencePointDirections T p).card:ℝ) ≤ (2/κ)*(incidencePointDirections T q).card)∧
      (∀p F,(p,F)∈T.image (pointSlabLabel j n)→∀q G,(q,G)∈T.image (pointSlabLabel j n)→
        ((localSlabDirections j n T p F).card:ℝ) ≤ (2/κ)*(localSlabDirections j n T q G).card)∧
      (∃g:ℕ→ℝ,Monotone g∧g 0=0∧∀a b:ℕ,a ≤ b→b ≤ J→∀w∈T.image (slabPointTree j n J a),
        |Real.log ((descSet T (slabPointTree j n J) a b w).card:ℝ)/Real.log 2-(g b-g a)| ≤ E)∧
      (∃g:ℕ→ℝ,Monotone g∧g 0=0∧∀a b:ℕ,a ≤ b→b ≤ J→∀w∈T.image (slabDirectionTree j n J a),
        |Real.log ((descSet T (slabDirectionTree j n J) a b w).card:ℝ)/Real.log 2-(g b-g a)| ≤ E):=by
  let L:ℝ:=(Nat.log 2 I.card+1:ℕ)
  let κ:ℝ:=1/(2*((3*(J+1):ℕ):ℝ)*L^(3*(J+1)))
  have hκ:0 < κ:=by unfold κ L;positivity
  obtain ⟨T,hTI,hTN,hRet,hP,hX,hY,hPC,hXC,hYC,hBX,hBY⟩:=
    actual_two_tree_protected_refinement I hI (slabPointTree j n J) (slabDirectionTree j n J) Prod.fst
      (slabPointTree_nested j n J) (slabDirectionTree_nested j n J) J (L:=2) (by norm_num)
  have hY0:=hY 0 (Nat.zero_le J)
  have hYC0:=hYC 0 (Nat.zero_le J)
  rw [slabDirectionTree_zero] at hY0 hYC0
  have hPF:=protected_comp_extract I T (pointSlabLabel j n) slabRootEmbed slabRootEmbed_injective κ hY0
  have hFC:=comparable_comp_extract T (pointSlabLabel j n) slabRootEmbed slabRootEmbed_injective (2/κ) hYC0
  refine ⟨T,hTI,hTN,hRet,hP,hPF,protected_pointDirections_spread hTI hκ hCP hP hPS,
    protected_localSlab_spread hTI hκ hCF hPF hFS,?_,?_,?_,?_⟩
  · intro p hp q hq
    rw [incidencePointDirections_card,incidencePointDirections_card]
    exact hPC p (mem_image_actual.mpr (mem_image_actual.mp hp)) q (mem_image_actual.mpr (mem_image_actual.mp hq))
  · intro p F hp q G hq
    rw [localSlabDirections_card,localSlabDirections_card]
    exact hFC (p,F) (mem_image_actual.mpr (mem_image_actual.mp hp)) (q,G) (mem_image_actual.mpr (mem_image_actual.mp hq))
  · obtain ⟨g,hMon,hg0,H⟩:=hBX
    exact ⟨g,hMon,hg0,fun a b hab hb w hw=>H a b hab hb w (mem_image_actual.mpr (mem_image_actual.mp hw))⟩
  · obtain ⟨g,hMon,hg0,H⟩:=hBY
    exact ⟨g,hMon,hg0,fun a b hab hb w hw=>H a b hab hb w (mem_image_actual.mpr (mem_image_actual.mp hw))⟩

def pointSlabLabels {k m:ℕ}(j n:ℕ)(I:Finset (ActualIncidence k m))(p:Param (k+m)):Finset (AffineGridCode k m):=
  (fiberSet I Prod.fst p).image (coarseAffineForPair j n)

lemma pointSlabLabels_mem {k m j n:ℕ}{I:Finset (ActualIncidence k m)}{p:Param (k+m)}{F:AffineGridCode k m}:
    F∈pointSlabLabels j n I p↔(p,F)∈I.image (pointSlabLabel j n):=by
  constructor
  · intro h
    obtain ⟨z,hz,hF⟩:=Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,Prod.ext (mem_fiberSet_actual.mp hz).2 hF⟩
  · intro h
    obtain ⟨z,hz,he⟩:=Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,congrArg Prod.fst he⟩,congrArg Prod.snd he⟩

lemma pointSlabLabels_card_sum {k m j n:ℕ}(I:Finset (ActualIncidence k m))(p:Param (k+m)):
    (incidencePointDirections I p).card=∑F∈pointSlabLabels j n I p,(localSlabDirections j n I p F).card:=by
  rw [incidencePointDirections_card]
  let W:=fiberSet I Prod.fst p
  rw [Finset.card_eq_sum_card_fiberwise (fun z hz=>Finset.mem_image_of_mem (coarseAffineForPair j n) hz)]
  apply Finset.sum_congr rfl
  intro F hF
  rw [localSlabDirections_card]
  have HE:W.filter (fun z=>coarseAffineForPair j n z=F)=fiberSet I (pointSlabLabel j n) (p,F):=by
    ext z
    simp only [W,fiberSet,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hz,hp⟩,hF⟩
      exact ⟨hz,Prod.ext hp hF⟩
    · rintro ⟨hz,he⟩
      exact ⟨⟨hz,congrArg Prod.fst he⟩,congrArg Prod.snd he⟩
  rw [HE]

/-- Exact count comparison using both protected regularizations:
coarse slab counts across points are comparable by the product of
the two actual fiber comparability factors, not their square. -/
theorem pointSlabLabels_comparable {k m j n:ℕ}(I:Finset (ActualIncidence k m))
    {K L:ℝ}(hK:0 ≤ K)(hL:0 ≤ L)
    (hPC:∀p∈I.image Prod.fst,∀q∈I.image Prod.fst,
      ((incidencePointDirections I p).card:ℝ) ≤ K*(incidencePointDirections I q).card)
    (hFC:∀p F,(p,F)∈I.image (pointSlabLabel j n)→∀q G,(q,G)∈I.image (pointSlabLabel j n)→
      ((localSlabDirections j n I p F).card:ℝ) ≤ L*(localSlabDirections j n I q G).card):
    ∀p∈I.image Prod.fst,∀q∈I.image Prod.fst,
      ((pointSlabLabels j n I p).card:ℝ) ≤ K*L*(pointSlabLabels j n I q).card:=by
  intro p hp q hq
  let A:=pointSlabLabels j n I p
  let B:=pointSlabLabels j n I q
  let w:=fun p F=>((localSlabDirections j n I p F).card:ℝ)
  let M:=fun p=>((incidencePointDirections I p).card:ℝ)
  have hSum:∀p,M p=∑F∈pointSlabLabels j n I p,w p F:=fun p=>by unfold M w;exact_mod_cast pointSlabLabels_card_sum (j:=j) (n:=n) I p
  have hDouble:(A.card:ℝ)*M q ≤ L*(B.card:ℝ)*M p:=by
    rw [hSum p,hSum q]
    calc
      _=∑_F∈A,∑G∈B,w q G:=by simp [nsmul_eq_mul,B]
      _ ≤ ∑F∈A,∑_G∈B,L*w p F:=Finset.sum_le_sum fun F hF=>Finset.sum_le_sum fun G hG=>hFC q G (pointSlabLabels_mem.mp hG) p F (pointSlabLabels_mem.mp hF)
      _=_:=by simp [nsmul_eq_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm,B,A]
  have hMp:0 < M q:=by
    unfold M
    rw [incidencePointDirections_card]
    exact_mod_cast fiberSet_pos I (Prod.fst:ActualIncidence k m→Param (k+m)) (mem_image_actual.mpr (mem_image_actual.mp hq))
  apply (mul_le_mul_iff_left₀ hMp).mp
  exact hDouble.trans ((mul_le_mul_of_nonneg_left (hPC p hp q hq) (mul_nonneg hL (Nat.cast_nonneg _))).trans_eq (by ring))
end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletCoarseDirections -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- A genuine nonuniform parent-direction transfer: comparable
nonzero child counts suffice; no exact uniformity assumption. -/
theorem actual_parent_spread_comparable {k m j n:ℕ}(hn:n ≤ j)
    (S:Finset (Lattice (k*m)))(hS:S.Nonempty){γ C K:ℝ}(hC:0 ≤ C)(hK:0 < K)
    (H:directionGridSpread j S γ C)
    (hComp:∀u∈S.image (directionParent j n),∀v∈S.image (directionParent j n),
      (((S.filter fun g=>directionParent j n g=u).card):ℝ) ≤ K*(S.filter fun g=>directionParent j n g=v).card):
    directionGridSpread n (S.image (directionParent j n)) γ (K*C):=by
  let A:=S.image (directionParent j n)
  let f:=fun u=>(S.filter fun g=>directionParent j n g=u).card
  obtain ⟨u,hu,hMin⟩:=Finset.exists_min_image A f (hS.image _)
  let h:=f u
  have hh:0 < h:=by
    obtain ⟨g,hg,he⟩:=Finset.mem_image.mp hu
    exact Finset.card_pos.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,he⟩⟩
  have hAll:∀v∈A,h ≤ f v:=hMin
  have hCard:(S.card:ℝ) ≤ K*(h:ℝ)*A.card:=by
    rw [Finset.card_eq_sum_card_fiberwise (fun g hg=>Finset.mem_image_of_mem (directionParent j n) hg),Nat.cast_sum]
    calc
      _ ≤ ∑_v∈A,K*(h:ℝ):=Finset.sum_le_sum (fun v hv=>hComp v hv u hu)
      _=_:=by simp [nsmul_eq_mul];ring
  let P:Finset Unit:={()}
  have hMass:K⁻¹*(∑p∈P,S.card:ℝ) ≤ (h:ℝ)*A.card:=by
    simp only [P,Finset.sum_singleton]
    rw [mul_comm,←div_eq_mul_inv]
    exact (div_le_iff₀ hK).mpr (hCard.trans_eq (by ring))
  have H0:=direction_almost_cover_spread hn P (fun _=>S) A h hh γ C K⁻¹
    (inv_pos.mpr hK) hC (fun _ _=>H)
    (fun v hv=>by simpa only [P,Finset.sum_singleton] using hAll v hv) hMass
  simpa only [div_inv_eq_mul,mul_comm] using H0

/-- Uniqueness of a retained coarse affine slab over each physical
point and slope cell. This property is inherited by arbitrary
subsets of the explicitly selected initial incidences. -/
def UniqueSlabPerSlope {k m:ℕ}(j n:ℕ)(I:Finset (ActualIncidence k m)):Prop:=
  ∀x∈I,∀y∈I,x.1=y.1→directionParent j n x.2=directionParent j n y.2→
    coarseAffineForPair j n x=coarseAffineForPair j n y

lemma UniqueSlabPerSlope_mono {k m j n:ℕ}{I T:Finset (ActualIncidence k m)}(h:T⊆I)
    (H:UniqueSlabPerSlope j n I):UniqueSlabPerSlope j n T:=
  fun x hx y hy=>H x (h hx) y (h hy)

lemma pointSlabLabels_directions {k m j n:ℕ}(I:Finset (ActualIncidence k m))(p:Param (k+m)):
    (pointSlabLabels j n I p).image Prod.fst=(incidencePointDirections I p).image (directionParent j n):=by
  unfold pointSlabLabels incidencePointDirections
  rw [Finset.image_image,Finset.image_image]
  rfl

lemma pointSlabLabels_card_direction {k m j n:ℕ}(I:Finset (ActualIncidence k m))
    (H:UniqueSlabPerSlope j n I)(p:Param (k+m)):
    (pointSlabLabels j n I p).card=((incidencePointDirections I p).image (directionParent j n)).card:=by
  rw [←pointSlabLabels_directions]
  symm
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  obtain ⟨z,hz,hzx⟩:=Finset.mem_image.mp hx
  obtain ⟨z',hz',hzy⟩:=Finset.mem_image.mp hy
  rw [←hzx,←hzy] at he ⊢
  exact H z (mem_fiberSet_actual.mp hz).1 z' (mem_fiberSet_actual.mp hz').1
    ((mem_fiberSet_actual.mp hz).2.trans (mem_fiberSet_actual.mp hz').2.symm) he

/-- Actual point/slab direction cardinal equals the fine-child
count in that point's unique corresponding coarse slope cell. -/
theorem localSlabDirections_coarse_fiber_card {k m j n:ℕ}(I:Finset (ActualIncidence k m))
    (H:UniqueSlabPerSlope j n I)(p:Param (k+m))(F:AffineGridCode k m)
    (hF:F∈pointSlabLabels j n I p):
    ((incidencePointDirections I p).filter fun g=>directionParent j n g=F.1).card=
      (localSlabDirections j n I p F).card:=by
  obtain ⟨z,hz,hzF⟩:=Finset.mem_image.mp hF
  have hzp:z.1=p:=(mem_fiberSet_actual.mp hz).2
  have hzI:z∈I:=(mem_fiberSet_actual.mp hz).1
  let W:=fiberSet I (pointSlabLabel j n) (p,F)
  have HE:(incidencePointDirections I p).filter (fun g=>directionParent j n g=F.1)=W.image Prod.snd:=by
    ext g
    constructor
    · intro hg
      obtain ⟨hgP,hgF⟩:=Finset.mem_filter.mp hg
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hgP
      have hxp:x.1=p:=(mem_fiberSet_actual.mp hx).2
      have hxF:coarseAffineForPair j n x=F:=by
        rw [←hzF]
        exact H x (mem_fiberSet_actual.mp hx).1 z hzI (hxp.trans hzp.symm) (hgF.trans (congrArg Prod.fst hzF).symm)
      exact Finset.mem_image.mpr ⟨x,mem_fiberSet_actual.mpr ⟨(mem_fiberSet_actual.mp hx).1,Prod.ext hxp hxF⟩,rfl⟩
    · intro hg
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hg
      have hxp:x.1=p:=congrArg Prod.fst (mem_fiberSet_actual.mp hx).2
      have hxF:coarseAffineForPair j n x=F:=congrArg Prod.snd (mem_fiberSet_actual.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x,mem_fiberSet_actual.mpr ⟨(mem_fiberSet_actual.mp hx).1,hxp⟩,rfl⟩,congrArg Prod.fst hxF⟩
  rw [HE,localSlabDirections_card]
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have hxp:x.1=p:=congrArg Prod.fst (mem_fiberSet_actual.mp hx).2
  have hyp:y.1=p:=congrArg Prod.fst (mem_fiberSet_actual.mp hy).2
  exact Prod.ext (hxp.trans hyp.symm) he

theorem actual_slablet_coarse_spread {k m j n:ℕ}(hn:n ≤ j)(I:Finset (ActualIncidence k m))
    (HU:UniqueSlabPerSlope j n I){γ C L:ℝ}(hC:0 ≤ C)(hL:0 < L)
    (hSp:∀p∈I.image Prod.fst,directionGridSpread j (incidencePointDirections I p) γ C)
    (hFC:∀p F,(p,F)∈I.image (pointSlabLabel j n)→∀q G,(q,G)∈I.image (pointSlabLabel j n)→
        ((localSlabDirections j n I p F).card:ℝ) ≤ L*(localSlabDirections j n I q G).card):
    ∀p∈I.image Prod.fst,directionGridSpread n ((incidencePointDirections I p).image (directionParent j n)) γ (L*C):=by
  intro p hp
  have hS:(incidencePointDirections I p).Nonempty:=Finset.card_pos.mp (by
    rw [incidencePointDirections_card]
    exact fiberSet_pos I (Prod.fst:ActualIncidence k m→Param (k+m)) (mem_image_actual.mpr (mem_image_actual.mp hp)))
  apply actual_parent_spread_comparable hn _ hS hC hL (hSp p hp)
  intro u hu v hv
  rw [←pointSlabLabels_directions] at hu hv
  obtain ⟨F,hF,rfl⟩:=Finset.mem_image.mp hu
  obtain ⟨G,hG,rfl⟩:=Finset.mem_image.mp hv
  rw [localSlabDirections_coarse_fiber_card I HU p F hF,localSlabDirections_coarse_fiber_card I HU p G hG]
  exact hFC p F (pointSlabLabels_mem.mp hF) p G (pointSlabLabels_mem.mp hG)
end
end R339.CSWZ

end

/-! ## R339.CSWZBoundedUnitCharts -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Actual bounded chart extraction, valid with negative coordinates
as needed after anisotropic slablet normalization. -/
theorem largest_bounded_unit_cell {d:ℕ}(R:ℕ){P:Finset (Param d)}(hP:P.Nonempty)
    (hBox:∀p∈P,∀i,|p i| ≤ (R:ℝ)):
    ∃u:Lattice d,P.card ≤ (2*R+3)^d*(P.filter fun p=>p∈gridCell 1 u).card:=by
  let A:=latticeBox d (R+1:ℕ)
  let f:=fun u:Lattice d=>(P.filter fun p=>p∈gridCell 1 u).card
  have hMap:∀p∈P,gridIndex 1 p∈A:=by
    intro p hp
    exact gridIndex_mem_box (by norm_num) (by positivity) (fun i=>(hBox p hp i).trans (by push_cast;linarith))
  obtain ⟨p,hp⟩:=hP
  have hA:A.Nonempty:=⟨_,hMap p hp⟩
  obtain ⟨u,hu,hMax⟩:=Finset.exists_max_image A f hA
  refine ⟨u,?_⟩
  have H:P.card=∑v∈A,f v:=by
    rw [Finset.card_eq_sum_card_fiberwise hMap]
    apply Finset.sum_congr rfl
    intro v hv
    unfold f
    simp_rw [gridCell_iff (by norm_num:0 < (1:ℝ))]
  have hCard:A.card=(2*R+3)^d:=by
    unfold A
    rw [latticeBox_card (by positivity)]
    congr 1 <;> omega
  calc
    _=∑v∈A,f v:=H
    _ ≤ ∑v∈A,f u:=Finset.sum_le_sum hMax
    _=A.card*f u:=by simp
    _=_:=by rw [hCard]

/-- True integer chart normalization, with identical fine lattice
cells and all coarser dyadic-cell counts. -/
theorem actual_bounded_unit_normalize {d J:ℕ}(R:ℕ){P:Finset (Param d)}
    (hP:P.Nonempty)(hPg:GridPoints (dyScale J) P)(hBox:∀p∈P,∀i,|p i| ≤ (R:ℝ)):
    ∃u:Lattice d,let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
      Q.Nonempty∧(∀q∈Q,∀i,0 ≤ q i∧q i < 1)∧GridPoints (dyScale J) Q∧
      (P.card:ℝ) ≤ ((2*R+3:ℕ):ℝ)^d*Q.card∧(Q.card ≤ P.card)∧(∀q∈Q,q+unitOrigin u∈P)∧
      (∀i ≤ J,∀v:Lattice d,
        (projectionCoverCount (dyScale J) (Q.filter fun p=>p∈gridCell (dyScale i) v):ℝ)≤
        (projectionCoverCount (dyScale J) (P.filter fun p=>p∈gridCell (dyScale i) (v+unitShiftCode i u)):ℝ)):=by
  obtain ⟨u,hu⟩:=largest_bounded_unit_cell R hP hBox
  let W:=P.filter fun p=>p∈gridCell 1 u
  let Q:=W.image (fun p=>p-unitOrigin u)
  have hInj:Function.Injective (fun p:Param d=>p-unitOrigin u):=fun a b h=>by
    have H:=congrArg (fun z:Param d=>z+unitOrigin u) h
    simpa only [sub_add_cancel] using H
  have hCard:Q.card=W.card:=Finset.card_image_of_injective _ hInj
  have hCardP:(P.card:ℝ) ≤ ((2*R+3:ℕ):ℝ)^d*Q.card:=by rw [hCard];exact_mod_cast hu
  have hQN:Q.Nonempty:=by
    apply Finset.card_pos.mp
    by_contra! H
    rw [show Q.card=0 by omega,Nat.cast_zero,mul_zero] at hCardP
    exact (not_le_of_gt (show 0 < (P.card:ℝ) by exact_mod_cast hP.card_pos)) hCardP
  have hQG:GridPoints (dyScale J) Q:=by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact unitShift_gridPoint J u (hPg p (Finset.mem_filter.mp hp).1)
  refine ⟨u,hQN,?_,hQG,hCardP,hCard.trans_le (Finset.card_le_card (Finset.filter_subset _ _)),?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact unitShift_half u (Finset.mem_filter.mp hp).2
  · intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    rw [sub_add_cancel]
    exact (Finset.mem_filter.mp hp).1
  · intro i hi v
    have HSub:Q.filter (fun x=>x∈gridCell (dyScale i) v)⊆
        (P.filter (fun x=>x∈gridCell (dyScale i) (v+unitShiftCode i u))).image (fun p=>p-unitOrigin u):=by
      intro q hq
      obtain ⟨hqQ,hqC⟩:=Finset.mem_filter.mp hq
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hqQ
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(unitShift_grid_iff i u v p).mp hqC⟩,rfl⟩
    rw [gridPoint_card (dyScale_pos J) (gridPoint_subset hPg (Finset.filter_subset _ _)),
      gridPoint_card (dyScale_pos J) (gridPoint_subset hQG (Finset.filter_subset _ _))]
    exact_mod_cast (Finset.card_le_card HSub).trans_eq (Finset.card_image_of_injective _ hInj)

/-- Positive affine-grid family under actual integer translation.
One original affine cell pays at most 5^k translated cells; incidence
point representatives and direction labels are not changed. -/
theorem actual_positive_unit_translate_count {k m J:ℕ}
    (P Q:Finset (Param (k+m)))(u:Lattice (k+m))
    (S:Param (k+m)→Finset (Lattice (k*m)))
    (hQ:∀q∈Q,q+unitOrigin u∈P):
    (affineGridFamily J Q (fun q=>S (q+unitOrigin u))).card ≤ (5:ℕ)^k*(affineGridFamily J P S).card:=by
  let δ:=dyScale J
  let A:=affineGridFamily J P S
  let N:=fun c:AffineGridCode k m=>affineCoarseNeighbors 2
    (c.1,gridIndex δ (gridCenter δ c.2-coordinateProjection (gridCenter δ c.1) (unitOrigin u)))
  have hδ:=dyScale_pos J
  have hSub:affineGridFamily J Q (fun q=>S (q+unitOrigin u))⊆A.biUnion N:=by
    intro c hc
    obtain ⟨q,hq,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
    let p:=q+unitOrigin u
    let c:=affinePairCode J p g
    have hc:c∈A:=affineGridFamily_mem.mpr ⟨p,hQ q hq,g,hg,rfl⟩
    refine Finset.mem_biUnion.mpr ⟨c,hc,?_⟩
    unfold N affineCoarseNeighbors
    refine Finset.mem_image.mpr ⟨_,gridNeighbors_mem ?_,rfl⟩
    intro i
    let θ:=gridCenter δ g
    have hE:coordinateProjection θ q=coordinateProjection θ p-coordinateProjection θ (unitOrigin u):=by
      unfold p
      rw [coordinateProjection_add,add_sub_cancel_right]
    have hD:dist (coordinateProjection θ q)
        (gridCenter δ (gridIndex δ (coordinateProjection θ p))-coordinateProjection θ (unitOrigin u)) ≤ (1:ℕ)*δ:=by
      rw [hE,dist_sub_right]
      change dist (coordinateProjection θ p) (snap δ (coordinateProjection θ p))≤(1:ℕ)*δ
      simpa only [Nat.cast_one,one_mul] using (show dist (coordinateProjection θ p) (snap δ (coordinateProjection θ p))≤δ from snap_dist hδ _)
    exact_mod_cast gridIndex_near hδ _ _ 1 hD i
  have hN:∀c∈A,(N c).card=5^k:=fun c _=>by rw [affineCoarseNeighbors_card (by norm_num)];rfl
  calc
    _ ≤ ∑c∈A,(N c).card:=(Finset.card_le_card hSub).trans Finset.card_biUnion_le
    _=∑_c∈A,5^k:=Finset.sum_congr rfl hN
    _=_:=by simp;ring
end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletLocalShadings -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4500000

def actualSlabletPoints {k m:ℕ}(j n h:ℕ)(I:Finset (ActualIncidence k m))(F:AffineGridCode k m):Finset (Param (k+m)):=
  (fiberSet I (coarseAffineForPair j n) F).image (fun z=>snap (dyScale h) (slabletLocalPoint j n z))

def actualSlabletDirectionsAt {k m:ℕ}(j n h:ℕ)(I:Finset (ActualIncidence k m))(p:Param (k+m))(F:AffineGridCode k m):Finset (Lattice (k*m)):=
  (localSlabDirections j n I p F).image (directionParent (j-n) h)

lemma actualSlabletPoints_grid {k m j n h:ℕ}(I:Finset (ActualIncidence k m))(F:AffineGridCode k m):
    GridPoints (dyScale h) (actualSlabletPoints j n h I F):=by
  intro x hx
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
  exact ⟨gridIndex _ (slabletLocalPoint j n z),rfl⟩

lemma actualSlabletPoints_sparse {k m j n J a:ℕ}(I:Finset (ActualIncidence k m))(F:AffineGridCode k m):
    actualSlabletPoints j n (sparseScale (j-n) J a) I F=
      sparseGridPoints I (j-n) J a (coarseAffineForPair j n) (slabletLocalPoint j n) F:=rfl

lemma actualSlabletPoints_box {k m j n h:ℕ}(hn:n ≤ j)
    (I:Finset (ActualIncidence k m))(hP:∀z∈I,z.1∈unitCube (k+m))(F:AffineGridCode k m):
    ∀x∈actualSlabletPoints j n h I F,∀i,|x i| ≤ ((m+2:ℕ):ℝ):=by
  intro x hx i
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
  have hzI:z∈I:=(mem_fiberSet_actual.mp hz).1
  let p:=slabletLocalPoint j n z
  have H:∀i,|p i| ≤ (m:ℝ)+1:=by
    intro i
    refine Fin.addCases (fun a=>slabletLocalPoint_left_box hn z (hP z hzI) a) (fun a=>?_) i
    unfold p slabletLocalPoint
    rw [slabletMap_right]
    have H:=hP z hzI (Fin.natAdd k a)
    rw [abs_of_nonneg H.1]
    linarith only [H.2,Nat.cast_nonneg (α:=ℝ) m]
  have hD:|snap (dyScale h) p i-p i| ≤ dyScale h:=
    (dist_le_pi_dist (snap (dyScale h) p) p i).trans (by rw [dist_comm];exact snap_dist (dyScale_pos h) p)
  have hD1:=dyScale_le_one h
  change |snap (dyScale h) p i| ≤ _
  rw [←sub_add_cancel (snap (dyScale h) p i) (p i)]
  exact (abs_add_le _ _).trans (by push_cast;linarith only [H i,hD,hD1])

/-- Actual normalized slablet point and direction labels determine
a genuine original incidence whose coarse affine label lies within
a fixed dimensional neighborhood. Choosing a representative point
for each occupied slablet causes no extra point multiplicity. -/
theorem actual_local_slablet_shadings {k m j n h:ℕ}(hn:n ≤ j)(hh:h ≤ j-n)
    (I:Finset (ActualIncidence k m))(hP:∀z∈I,z.1∈unitCube (k+m))
    (F:AffineGridCode k m)(M:ℕ)(hM:0 < M){γ C K:ℝ}(hC:0 ≤ C)(hK:0 ≤ K)
    (hCard:∀p,(p,F)∈I.image (pointSlabLabel j n)→
        M ≤ (actualSlabletDirectionsAt j n h I p F).card∧
        ((actualSlabletDirectionsAt j n h I p F).card:ℝ) ≤ K*M)
    (hSp:∀p,(p,F)∈I.image (pointSlabLabel j n)→
        directionGridSpread h (actualSlabletDirectionsAt j n h I p F) γ C):
    let P:=actualSlabletPoints j n h I F
    let A:=(fiberSet I (coarseAffineForPair j n) F).image (fun z=>affineCodeParent j (n+h) (affinePairCode j z.1 z.2))
    ∃S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)∧(∀p∈P,∀g∈S p,StrictGridDirection h g)∧
      (∀p∈P,directionGridSpread h (S p) γ (K*C))∧
      (affineGridFamily h P S).card ≤ (4*m+5)^k*A.card:=by
  let P:=actualSlabletPoints j n h I F
  let A:=(fiberSet I (coarseAffineForPair j n) F).image (fun z=>affineCodeParent j (n+h) (affinePairCode j z.1 z.2))
  have hRep:∀p:Param (k+m),∃z:ActualIncidence k m,p∈P→
    z∈I∧coarseAffineForPair j n z=F∧snap (dyScale h) (slabletLocalPoint j n z)=p:=by
    intro p
    by_cases hp:p∈P
    · obtain ⟨z,hz,he⟩:=Finset.mem_image.mp hp
      exact ⟨z,fun _=>⟨(mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2,he⟩⟩
    · exact ⟨0,fun H=>(hp H).elim⟩
  choose z0 hRep using hRep
  let V:=fun p=>actualSlabletDirectionsAt j n h I (z0 p).1 F
  have hPF:∀p∈P,((z0 p).1,F)∈I.image (pointSlabLabel j n):=fun p hp=>
    Finset.mem_image.mpr ⟨z0 p,(hRep p hp).1,Prod.ext rfl (hRep p hp).2.1⟩
  have hChoose:∀p:Param (k+m),∃S:Finset (Lattice (k*m)),p∈P→S⊆V p∧S.card=M:=by
    intro p
    by_cases hp:p∈P
    · obtain ⟨S,hS,hSc⟩:=Finset.exists_subset_card_eq (hCard _ (hPF p hp)).1
      exact ⟨S,fun _=>⟨hS,hSc⟩⟩
    · exact ⟨∅,fun H=>(hp H).elim⟩
  choose S hS using hChoose
  have hSub:∀p∈P,S p⊆V p:=fun p hp=>(hS p hp).1
  have hSc:∀p∈P,(S p).card=M:=fun p hp=>(hS p hp).2
  have hSstrict:∀p∈P,∀g∈S p,StrictGridDirection h g:=by
    intro p hp g hg
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (hSub p hp hg)
    exact strictGridDirection_parent v (localSlabDirections_strict hn I _ _ v hv)
  have hSsp:∀p∈P,directionGridSpread h (S p) γ (K*C):=by
    intro p hp
    apply directionGridSpread_restrict hC (hSub p hp) K hK _ (hSp _ (hPF p hp))
    rw [hSc p hp]
    exact (hCard _ (hPF p hp)).2
  refine ⟨S,hSc,hSstrict,hSsp,?_⟩
  let f:=fun c:AffineGridCode k m=>(slabletGridShift (n+h) n c.1 F.1,slabletGridShift (n+h) n c.2 F.2)
  let N:=fun c:AffineGridCode k m=>affineCoarseNeighbors (2*m+2:ℕ) (f c)
  have hCover:affineGridFamily h P S⊆A.biUnion N:=by
    intro c hc
    obtain ⟨p,hp,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (hSub p hp hg)
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hv
    have hzp:z.1=(z0 p).1:=congrArg (fun v:Param (k+m)×AffineGridCode k m=>v.1) (mem_fiberSet_actual.mp hz).2
    have hzF:coarseAffineForPair j n z=F:=congrArg Prod.snd (mem_fiberSet_actual.mp hz).2
    have hzI:z∈I:=(mem_fiberSet_actual.mp hz).1
    have hLoc:slabletLocalPoint j n z=slabletLocalPoint j n (z0 p):=by
      unfold slabletLocalPoint
      rw [hzF,(hRep p hp).2.1,hzp]
    let c:=affineCodeParent j (n+h) (affinePairCode j z.1 z.2)
    have hc:c∈A:=Finset.mem_image.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hzI,hzF⟩,rfl⟩
    have H:=slablet_parent_near hn hh z (hP z hzI)
    have HE:=slabletFineAffine_parent_exact hn hh z
    dsimp only at H HE
    rw [hzF,hLoc,(hRep p hp).2.2] at H
    rw [hzF] at HE
    change affineCodeParent (j-n) h (slabletFineAffine j n z)=f c at HE
    rw [HE] at H
    exact Finset.mem_biUnion.mpr ⟨c,hc,affineCoarseNeighbors_symm H⟩
  have hN:∀c∈A,(N c).card=(4*m+5)^k:=by
    intro c hc
    unfold N
    rw [affineCoarseNeighbors_card (by positivity)]
    have HE:(2*((2*m+2:ℕ):ℤ)+1).toNat=4*m+5:=by omega
    rw [HE]
  calc
    _ ≤ ∑c∈A,(N c).card:=(Finset.card_le_card hCover).trans Finset.card_biUnion_le
    _=∑_c∈A,(4*m+5)^k:=Finset.sum_congr rfl hN
    _=_:=by simp;ring
end
end R339.CSWZ

end

/-! ## R339.CSWZArbitrarySparseGain -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- Actual sparse point theorem (CSWZ II Lemma 3.5(ii) geometry): all
physical dyadic depths, arbitrary finite point-dependent shadings,
not only uniform point sets or depths divisible by a macro block.
The earlier actual KT exponent is the sole self-improvement input. -/
theorem actual_arbitrary_sparse_gain {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η t:ℝ}(hs:0 < s)(hs1:s ≤ 1)(hη:0 < η)(ht:0 < t)(htk:t < (k:ℝ))
    (hKT:PositiveKTFurst 1 k m s η):
    ∃ε ρ:ℝ,0 < ε∧0 < ρ∧ρ<η∧∃J:ℕ,∀j ≥ J,
      ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,∀i,0 ≤ p i∧p i<1)→
      GridPoints (dyScale j) P→(P.card:ℝ) ≤ dyScale j^(-t)→
      LiteralGridKatzTao (dyScale j) (k:ℝ) ((dyScale j)^(-ε)) j P→
      ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
        (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection j g)→
        (∀p∈P,directionGridSpread j (S p) s ((dyScale j)^(-ε)))→
      (dyScale j)^(η-ρ)*(P.card:ℝ)*(M:ℝ) ≤ (affineGridFamily j P S).card:=by
  let t':ℝ:=(t+(k:ℝ))/2
  have ht':0<t':=by unfold t';linarith only [ht,htk]
  have ht'k:t'<(k:ℝ):=by unfold t';linarith only [htk]
  have htt':t<t':=by unfold t';linarith only [htk]
  obtain ⟨eU,ρU,heU,hρU,hAll⟩:=actual_uniform_sparse_gain_allB hk hm hs hs1 hη ht' ht'k hKT
  let r:=min ρU (η/2)
  have hr:0<r:=lt_min hρU (by positivity)
  have hrU:r≤ρU:=min_le_left _ _
  have hrη:r≤η/2:=min_le_right _ _
  let ε:=eU/4
  let ρ:=r/2
  let ζ:=r/8
  have hε:0<ε:=by unfold ε;positivity
  have hρ:0<ρ:=by unfold ρ;positivity
  have hζη:0<ζ:=by unfold ζ;positivity
  have hρη:ρ<η:=by unfold ρ;linarith only [hη,hrη]
  have hgap:0<r-ρ-ζ:=by unfold ρ ζ;linarith only [hr]
  have hEgap:0<eU-ε:=by unfold ε;linarith only [heU]
  obtain ⟨B,hB,hLoss⟩:=actual_macro_extract_budget (k+m) hζη
  obtain ⟨J0,hGain⟩:=hAll B hB
  let Kp:ℝ:=(2:ℝ)^((B+2)*(k+m))
  let Kd:ℝ:=(2:ℝ)^((B+2)*(k*m))
  let Kf:ℝ:=((4*m+5:ℕ)^k:ℝ)
  let Cp:ℝ:=(dyScale B)^(-ε)*((dyScale B)⁻¹)^(k:ℝ)
  let Cd:ℝ:=Kd^2*(dyScale B)^(-ε)
  let Cs:ℝ:=(dyScale B)^(-t)
  have hKp:0<Kp:=by unfold Kp;positivity
  have hKd:0<Kd:=by unfold Kd;positivity
  have hKf:0<Kf:=by unfold Kf;positivity
  have hCp:0≤Cp:=mul_nonneg (Real.rpow_nonneg (dyScale_pos B).le _) (Real.rpow_nonneg (inv_nonneg.mpr (dyScale_pos B).le) _)
  have hCd:0≤Cd:=mul_nonneg (sq_nonneg Kd) (Real.rpow_nonneg (dyScale_pos B).le _)
  have hCs:0≤Cs:=Real.rpow_nonneg (dyScale_pos B).le _
  have hEventually:∀ᶠ n:ℕ in atTop,J0≤n∧Cp ≤ (baseScale B n)^(-(eU-ε))∧Cd ≤ (baseScale B n)^(-(eU-ε))∧
      Cs ≤ (baseScale B n)^(-(t'-t))∧Kf*Kp*Kd ≤ (baseScale B n)^(-(r-ρ-ζ)):=by
    filter_upwards [eventually_ge_atTop J0,baseScale_fixed_budget hB hCp hEgap,
      baseScale_fixed_budget hB hCd hEgap,baseScale_fixed_budget hB hCs (sub_pos.mpr htt'),
      baseScale_fixed_budget hB (mul_nonneg (mul_nonneg hKf.le hKp.le) hKd.le) hgap] with n h0 h1 h2 h3 h4
    exact ⟨h0,h1,h2,h3,h4⟩
  obtain ⟨J,hJ⟩:=eventually_atTop.mp hEventually
  refine ⟨ε,ρ,hε,hρ,hρη,J*B,?_⟩
  intro j hj P hP hHalf hPg hSize hPKT M hM S hS hDir hSp
  let n:=j/B
  let N:=B*n
  let δ:=baseScale B n
  have hδ:0<δ:=baseScale_pos B n
  have hδ1:δ≤1:=dyScale_le_one _
  have hn:J≤n:=(Nat.le_div_iff_mul_le hB).mpr hj
  obtain ⟨hJ0,hB1,hB2,hB3,hB4⟩:=hJ n hn
  obtain ⟨hN,hGap,hScale⟩:=macro_depth_decomp (j:=j) hB
  change N≤j at hN
  change j-N<B at hGap
  have hScale':dyScale N=δ:=rfl
  have hKbound:∀d:ℕ,(depthFiberBound d j N:ℝ)≤(2:ℝ)^((B+2)*d):=by
    intro d
    unfold depthFiberBound
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega : j-N+2≤B+2))
  have hPcoarse:dyScale N≤1:=dyScale_le_one _
  let Q:=P.image (snap (dyScale N))
  have hQn:Q.Nonempty:=hP.image _
  have hQG:GridPoints δ Q:=snap_grid _ _
  have hQHalf:∀p∈Q,∀i,0≤p i∧p i<1:=by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact actual_snap_half (hHalf p hp)
  obtain ⟨U,hUQ,hUniform,hLossU⟩:=cube_uniform_extract (B:=B) n Q hQn hQG hQHalf
  have hUn:U.Nonempty:=cubeUniform_nonempty hUniform
  have hUG:=gridPoint_subset hQG hUQ
  have hUHalf:∀p∈U,∀i,0≤p i∧p i<1:=fun p hp=>hQHalf p (hUQ hp)
  have hCoarseSize:(U.card:ℝ) ≤ δ^(-t'):=by
    have H:(U.card:ℝ) ≤ P.card:=by exact_mod_cast (Finset.card_le_card hUQ).trans Finset.card_image_le
    calc
      _≤dyScale j^(-t):=H.trans hSize
      _≤Cs*δ^(-t):=macro_depth_negPower hB ht.le
      _≤δ^(-(t+(t'-t))):=baseScale_mul_negPower_le hB3
      _=_:=by congr 1;ring
  have hBranchSize:=baseScale_card_branch_upper hB hUG hUn hCoarseSize
  have hQKT0:=actual_depth_KT hN hPg (Real.rpow_nonneg (dyScale_pos j).le (-ε)) hPKT
  have hKTc:(dyScale j)^(-ε)*(dyScale N/dyScale j)^(k:ℝ) ≤ δ^(-eU):=by
    have H1:=macro_depth_negPower (j:=j) hB hε.le
    have H2:=Real.rpow_le_rpow (div_nonneg (dyScale_pos N).le (dyScale_pos j).le)
      (macro_depth_ratio (j:=j) hB) (Nat.cast_nonneg k)
    calc
      _ ≤ (dyScale B)^(-ε)*δ^(-ε)*((dyScale B)⁻¹)^(k:ℝ):=
        mul_le_mul H1 H2 (Real.rpow_nonneg (div_nonneg (dyScale_pos N).le (dyScale_pos j).le) _) (mul_nonneg (Real.rpow_nonneg (dyScale_pos B).le _) (Real.rpow_nonneg hδ.le _))
      _=Cp*δ^(-ε):=by unfold Cp;ring
      _≤δ^(-(ε+(eU-ε))):=baseScale_mul_negPower_le hB1
      _=_:=by congr 1;ring
  have hUKT:LiteralGridKatzTao δ (k:ℝ) (δ^(-eU)) N U:=
    actual_gridKT_subset_const hδ hQG hUQ hKTc hQKT0
  have hBranchTail:=baseScale_KT_tail_small hB hUG hUniform hUKT
  have hDense:=hGain n hJ0 U hUG hUniform hUHalf hBranchTail hBranchSize
  have hBox:∀p∈P,p∈unitCube (k+m):=fun p hp i=>⟨(hHalf p hp i).1,(hHalf p hp i).2.le⟩
  obtain ⟨M',hM',hMM',T,hT,hTd,hTsp,hCount⟩:=actual_depth_shading_coarsen hN P hP hBox M hM S s
    ((dyScale j)^(-ε)) (Real.rpow_nonneg (dyScale_pos j).le _) hS hDir hSp
  have hMle:(M:ℝ)≤Kd*M':=hMM'.trans (mul_le_mul_of_nonneg_right (hKbound _) (Nat.cast_nonneg _))
  have hTconst:((depthFiberBound (k*m) j N:ℝ)^2)*(dyScale j)^(-ε)≤δ^(-eU):=by
    calc
      _≤Kd^2*((dyScale B)^(-ε)*δ^(-ε)):=mul_le_mul
        (pow_le_pow_left₀ (by positivity) (hKbound _) 2) (macro_depth_negPower hB hε.le)
        (Real.rpow_nonneg (dyScale_pos j).le _) (by positivity)
      _=Cd*δ^(-ε):=by unfold Cd;ring
      _≤δ^(-(ε+(eU-ε))):=baseScale_mul_negPower_le hB2
      _=_:=by congr 1;ring
  have hTspU:∀p∈U,directionGridSpread N (T p) s (δ^(-eU)):=fun p hp=>
    directionGridSpread_mono_constant hTconst (hTsp p (hUQ hp))
  have hDensity:(U.card:ℝ)≤δ^(-eU)*U.card:=by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (baseScale_negPower_one_le B n heU.le) (Nat.cast_nonneg (α:=ℝ) U.card)
  have HG:=hDense U hUn (Finset.Subset.rfl) hDensity M' hM' T
    (fun p hp=>hT p (hUQ hp)) (fun p hp=>hTd p (hUQ hp)) hTspU
  have heq:Real.exp (macroLog B*(cubeBranchLog B U n-(η-ρU)*(n:ℝ)))=(U.card:ℝ)*δ^(η-ρU):=by
    rw [show macroLog B*(cubeBranchLog B U n-(η-ρU)*(n:ℝ))=
      macroLog B*cubeBranchLog B U n+macroLog B*(-(η-ρU)*(n:ℝ)) by ring,Real.exp_add,
      ←cubeBranchLog_cardExp hB hUG hUn,←baseScale_macroExp]
  rw [heq] at HG
  have hGainR:δ^(η-r)*(U.card:ℝ)*(M':ℝ)≤Kf*((affineGridFamily j P S).card:ℝ):=by
    have H0:δ^(η-r)≤δ^(η-ρU):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hrU])
    have HF:(affineGridFamily N U T).card≤(affineGridFamily N Q T).card:=by
      apply Finset.card_le_card
      intro c hc
      obtain ⟨p,hp,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
      exact affineGridFamily_mem.mpr ⟨p,hUQ hp,g,hg,rfl⟩
    have Hcount:((affineGridFamily N U T).card:ℝ)≤Kf*((affineGridFamily j P S).card:ℝ):=by
      unfold Kf
      exact_mod_cast HF.trans hCount
    exact (show _≤(U.card:ℝ)*δ^(η-ρU)*(M':ℝ) by rw [mul_comm (U.card:ℝ)];gcongr).trans (HG.trans Hcount)
  have hPcard:(P.card:ℝ)≤Kp*δ^(-ζ)*(U.card:ℝ):=by
    have H0:(P.card:ℝ)≤(depthFiberBound (k+m) j N:ℝ)*Q.card:=by exact_mod_cast point_depth_parent_card hN P hPg
    have H1:(Q.card:ℝ)≤(((2*(B*(k+m)+1):ℕ):ℝ)^n)*(U.card:ℝ):=by exact_mod_cast hLossU
    have H2:(Q.card:ℝ)≤δ^(-ζ)*U.card:=H1.trans (mul_le_mul_of_nonneg_right (hLoss n) (Nat.cast_nonneg _))
    exact H0.trans (calc
      _≤Kp*(δ^(-ζ)*U.card):=mul_le_mul (hKbound _) H2 (Nat.cast_nonneg _) hKp.le
      _=_:=by ring)
  have hScaleMono:dyScale j^(η-ρ)≤δ^(η-ρ):=Real.rpow_le_rpow (dyScale_pos j).le (dyScale_le _ _ hN) (by linarith only [hρη])
  have hCoeff:Kf*(δ^(η-ρ)*(Kp*δ^(-ζ))*Kd)≤δ^(η-r):=by
    calc
      _=(Kf*Kp*Kd)*(δ^(η-ρ)*δ^(-ζ)):=by ring
      _=(Kf*Kp*Kd)*δ^(η-ρ-ζ):=by rw [←Real.rpow_add hδ];congr 2 <;> ring
      _≤δ^(-(r-ρ-ζ))*δ^(η-ρ-ζ):=mul_le_mul_of_nonneg_right hB4 (Real.rpow_nonneg hδ.le _)
      _=_:=by rw [←Real.rpow_add hδ];congr 1;ring
  apply (le_of_mul_le_mul_left ?_ hKf)
  calc
    _≤Kf*(δ^(η-ρ)*(Kp*δ^(-ζ)*U.card)*(Kd*M')):=by gcongr
    _=Kf*(δ^(η-ρ)*(Kp*δ^(-ζ))*Kd)*(U.card:ℝ)*(M':ℝ):=by ring
    _≤δ^(η-r)*(U.card:ℝ)*(M':ℝ):=by gcongr
    _≤_:=hGainR
end
end R339.CSWZ

end

/-! ## R339.CSWZPositiveCriticalTransfer -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000
theorem halfReflect_Frostman_exact {k m J:ℕ}{P:Finset (Param (k+m))}(hP:GridPoints (dyScale J) P)
    {t C:ℝ}(hKT:LiteralGridFrostman (dyScale J) t C J P):
    LiteralGridFrostman (dyScale J) t C J (P.image (halfReflectOutput (dyScale J))):=by
  intro i hi v
  let R:=halfReflectOutput (k:=k) (m:=m) (dyScale J)
  have HE:(P.image R).filter (fun x=>x∈gridCell (dyScale i) v)=
      (P.filter fun p=>p∈gridCell (dyScale i) (halfReflectLabel i v)).image R:=by
    ext x
    constructor
    · intro hx
      obtain ⟨hxP,hx⟩:=Finset.mem_filter.mp hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hxP
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,(halfReflect_cell_iff hi (hP p hp)).mp hx⟩,rfl⟩
    · intro hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨hpP,hpV⟩:=Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,(halfReflect_cell_iff hi (hP p hpP)).mpr hpV⟩
  have H:=hKT i hi (halfReflectLabel i v)
  rw [gridPoint_card (dyScale_pos J) (gridPoint_subset hP (Finset.filter_subset _ _)),gridPoint_card (dyScale_pos J) hP] at H
  rw [gridPoint_card (dyScale_pos J) (gridPoint_subset (halfReflect_grid hP) (Finset.filter_subset _ _)),HE,
    Finset.card_image_of_injective _ (halfReflect_invol (dyScale J)).injective,
    gridPoint_card (dyScale_pos J) (halfReflect_grid hP),Finset.card_image_of_injective _ (halfReflect_invol (dyScale J)).injective]
  exact H

/-- Critical Frostman gain in the actual positive projection chart, with
strictly half-open direction cells and arbitrary point-dependent
shadings. -/
def PositiveCriticalFurst (B k m:ℕ)(s η:ℝ):Prop:=
  ∀ρ:ℝ,0 < ρ→∃ε:ℝ,∃J:ℕ,0 < ε∧
    ∀j ≥ J,∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,∀i,0 ≤ p i∧p i < 1)→
    GridPoints (baseScale B j) P→
    LiteralGridFrostman (baseScale B j) (k:ℝ) ((baseScale B j)^(-ε)) (B*j) P→
    ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection (B*j) g)→
      (∀p∈P,directionGridSpread (B*j) (S p) s ((baseScale B j)^(-ε)))→
      (baseScale B j)^(η+ρ-(k:ℝ))*(M:ℝ) ≤ (affineGridFamily (B*j) P S).card

theorem CriticalFurst_positive {B k m:ℕ}(hB:0 < B){s η:ℝ}(hKT:CriticalFurst B k m s η):
    PositiveCriticalFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε,J0,he,hEst⟩:=hKT (ρ/2) (by linarith)
  have hTail:∀ᶠ j:ℕ in atTop,(baseScale B j)^(ρ/2) < ((5:ℝ)^k)⁻¹:=
    (baseScale_positive_power_tendsto hB (by linarith:0 < ρ/2)).eventually (gt_mem_nhds (by positivity))
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨ε,max J0 J1,he,?_⟩
  intro j hj P hP hHalf hPg hPKT M hM S hS hDir hSp
  let δ:=baseScale B j
  let R:=halfReflectOutput (k:=k) (m:=m) δ
  let Q:=P.image R
  let F:=(P.biUnion S).image natDirection
  let S':=fun p=>(S (R p)).image natDirection
  have hδ:=baseScale_pos B j
  have hQ:Q.Nonempty:=hP.image _
  have hQG:GridPoints δ Q:=halfReflect_grid hPg
  have hQHalf:∀p∈Q,∀i,0 ≤ p i∧p i < 1:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact halfReflect_half (hPg x hx) (hHalf x hx)
  have hQKT:LiteralGridFrostman δ (k:ℝ) (δ^(-ε)) (B*j) Q:=halfReflect_Frostman_exact hPg hPKT
  have hF:F.Nonempty:=by
    obtain ⟨p,hp⟩:=hP
    have hSpos:0 < (S p).card:=by rw [hS p hp];exact hM
    obtain ⟨g,hg⟩:=Finset.card_pos.mp hSpos
    exact ⟨natDirection g,Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,hg⟩)⟩
  have hFC:cellUnion (2^B) j F⊆unitCube (k*m):=natDirection_unitCells _ (fun g hg=>by
    obtain ⟨p,hp,hg⟩:=Finset.mem_biUnion.mp hg;exact hDir p hp g hg)
  have hS':∀p∈Q,S' p⊆F∧(S' p).card=M∧LiteralSpread B j (S' p) s (δ^(-ε)):=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    unfold S'
    rw [show R (R x)=x from halfReflect_invol δ x]
    refine ⟨Finset.image_subset_image (fun g hg=>Finset.mem_biUnion.mpr ⟨x,hx,hg⟩),?_,?_⟩
    · rw [Finset.card_image_of_injOn (natDirection_injOn (hDir x hx)),hS x hx]
    · exact natDirection_literalSpread (hDir x hx) (hSp x hx)
  have hQBox:∀p∈Q,p∈unitCube (k+m):=fun p hp i=>⟨(hQHalf p hp i).1,(hQHalf p hp i).2.le⟩
  have hLow:=hEst j ((le_max_left _ _).trans hj) F hF hFC Q hQ hQBox hQG hQKT M hM S' hS'
  have hUp:((affineCellCount (B:=B) (N:=j) F Q S').card:ℝ) ≤ (5:ℝ)^k*(affineGridFamily (B*j) P S).card:=by
    exact_mod_cast positive_affine_count_reflected P S hDir
  have hSmall:(5:ℝ)^k*δ^(ρ/2) ≤ 1:=by
    have H:=hJ1 j ((le_max_right _ _).trans hj)
    change δ^(ρ/2) < ((5:ℝ)^k)⁻¹ at H
    exact (lt_of_lt_of_le (mul_lt_mul_of_pos_left H (by positivity)) (by rw [mul_inv_cancel₀ (by positivity)])).le
  have hFinal:(5:ℝ)^k*(δ^(η+ρ-(k:ℝ))*(M:ℝ)) ≤ δ^(η+ρ/2-(k:ℝ))*(M:ℝ):=by
    rw [show δ^(η+ρ-(k:ℝ))=δ^(ρ/2)*δ^(η+ρ/2-(k:ℝ)) by rw [←Real.rpow_add hδ];congr 1;ring]
    calc
      _=((5:ℝ)^k*δ^(ρ/2))*(δ^(η+ρ/2-(k:ℝ))*(M:ℝ)):=by ring
      _ ≤ _:=mul_le_of_le_one_left (by positivity) hSmall
  exact le_of_mul_le_mul_left (hFinal.trans (hLow.trans hUp)) (by positivity:0 < (5:ℝ)^k)


end
end R339.CSWZ

end

/-! ## R339.CSWZBoundedLocalGains -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4500000

/-- Critical lower bound on a fixed bounded translated chart. The
normalization uses an actual largest occupied integer cube, preserving
all fine point-grid counts and actual direction labels. -/
theorem actual_bounded_critical_gain {k m:ℕ}{s η:ℝ}
    (hCrit:PositiveCriticalFurst 1 k m s η)(R:ℕ){ρ:ℝ}(hρ:0<ρ):
    ∃ε:ℝ,0<ε∧∃J:ℕ,∀j ≥ J,∀P:Finset (Param (k+m)),P.Nonempty→
      GridPoints (dyScale j) P→(∀p∈P,∀i,|p i| ≤ (R:ℝ))→
      LiteralGridFrostman (dyScale j) (k:ℝ) ((dyScale j)^(-ε)) j P→
      ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection j g)→
      (∀p∈P,directionGridSpread j (S p) s ((dyScale j)^(-ε)))→
      (dyScale j)^(η+ρ-(k:ℝ))*(M:ℝ)≤(affineGridFamily j P S).card:=by
  unfold PositiveCriticalFurst at hCrit
  simp only [baseScale,one_mul] at hCrit
  obtain ⟨e,J0,he,H⟩:=hCrit (ρ/2) (by positivity)
  let ε:=e/2
  have hε:0<ε:=by unfold ε;positivity
  let K:ℝ:=((2*R+3:ℕ):ℝ)^(k+m)
  let A:ℝ:=(5:ℝ)^k
  have hK:0≤K:=by unfold K;positivity
  have hA:0<A:=by unfold A;positivity
  have hTail:∀ᶠ j:ℕ in atTop,K≤(dyScale j)^(-ε)∧A≤(dyScale j)^(-(ρ/2)):=by
    filter_upwards [(subexpBudget_const hK).2 ε hε,(subexpBudget_const hA.le).2 (ρ/2) (by positivity)] with j h1 h2
    exact ⟨h1,h2⟩
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨ε,hε,max J0 J1,?_⟩
  intro j hj P hP hPg hBox hPF M hM S hS hDir hSp
  obtain ⟨hKP,hAP⟩:=hJ1 j ((le_max_right _ _).trans hj)
  obtain ⟨u,hQn,hQHalf,hQg,hCount,hQcard,hQsub,hCells⟩:=actual_bounded_unit_normalize R hP hPg hBox
  let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
  let V:=fun q=>S (q+unitOrigin u)
  have hF:LiteralGridFrostman (dyScale j) (k:ℝ) ((dyScale j)^(-e)) j Q:=by
    intro i hi v
    have HL:=hCells i hi v
    have HP:=hPF i hi (v+unitShiftCode i u)
    rw [gridPoint_card (dyScale_pos j) hPg] at HP
    rw [gridPoint_card (dyScale_pos j) hQg]
    have hK':(dyScale j)^(-ε)*K ≤ (dyScale j)^(-e):=by
      calc
        _≤(dyScale j)^(-ε)*(dyScale j)^(-ε):=mul_le_mul_of_nonneg_left hKP (Real.rpow_nonneg (dyScale_pos j).le _)
        _=_:=by rw [←Real.rpow_add (dyScale_pos j)];congr 1;unfold ε;ring
    refine HL.trans (HP.trans ?_)
    calc
      _≤ (dyScale j)^(-ε)*(dyScale i)^(k:ℝ)*(K*Q.card):=mul_le_mul_of_nonneg_left hCount (mul_nonneg (Real.rpow_nonneg (dyScale_pos j).le _) (Real.rpow_nonneg (dyScale_pos i).le _))
      _=((dyScale j)^(-ε)*K)*(dyScale i)^(k:ℝ)*Q.card:=by ring
      _≤_:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg (dyScale_pos i).le _)) (Nat.cast_nonneg _)
  have hSC:∀q∈Q,(V q).card=M:=fun q hq=>hS _ (hQsub q hq)
  have hSD:∀q∈Q,∀g∈V q,StrictGridDirection j g:=fun q hq g hg=>hDir _ (hQsub q hq) g hg
  have hSpC:(dyScale j)^(-ε)≤(dyScale j)^(-e):=Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by unfold ε;linarith only [he])
  have hVS:∀q∈Q,directionGridSpread j (V q) s ((dyScale j)^(-e)):=fun q hq=>
    directionGridSpread_mono_constant hSpC (hSp _ (hQsub q hq))
  have HG:dyScale j^(η+ρ/2-(k:ℝ))*(M:ℝ) ≤ (affineGridFamily j Q V).card:=by
    simpa only [baseScale,one_mul] using H j ((le_max_left _ _).trans hj) Q hQn hQHalf hQg hF M hM V hSC hSD hVS
  have hTrans:((affineGridFamily j Q V).card:ℝ)≤A*((affineGridFamily j P S).card:ℝ):=by
    unfold A V
    exact_mod_cast actual_positive_unit_translate_count P Q u S hQsub
  apply (le_of_mul_le_mul_left ?_ hA)
  calc
    _≤dyScale j^(-(ρ/2))*(dyScale j^(η+ρ-(k:ℝ))*(M:ℝ)):=mul_le_mul_of_nonneg_right hAP (mul_nonneg (Real.rpow_nonneg (dyScale_pos j).le _) (Nat.cast_nonneg _))
    _=dyScale j^(η+ρ/2-(k:ℝ))*(M:ℝ):=by rw [←mul_assoc,←Real.rpow_add (dyScale_pos j)];congr 2;ring
    _≤_:=HG.trans hTrans

/-- Sparse KT gain on a genuine fixed bounded anisotropic chart.
Point count as well as affine-cell count is preserved up to the actual
integer chart cover, paid from a strictly positive gain reserve. -/
theorem actual_bounded_sparse_gain {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η t:ℝ}(hs:0 < s)(hs1:s≤1)(hη:0 < η)(ht:0 < t)(htk:t < (k:ℝ))
    (hKT:PositiveKTFurst 1 k m s η)(R:ℕ):
    ∃ε ρ:ℝ,0<ε∧0<ρ∧ρ<η∧∃J:ℕ,∀j ≥ J,∀P:Finset (Param (k+m)),P.Nonempty→
      GridPoints (dyScale j) P→(∀p∈P,∀i,|p i| ≤ (R:ℝ))→
      (P.card:ℝ)≤dyScale j^(-t)→
      LiteralGridKatzTao (dyScale j) (k:ℝ) ((dyScale j)^(-ε)) j P→
      ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection j g)→
      (∀p∈P,directionGridSpread j (S p) s ((dyScale j)^(-ε)))→
      (dyScale j)^(η-ρ)*(P.card:ℝ)*(M:ℝ)≤(affineGridFamily j P S).card:=by
  obtain ⟨ε,r,hε,hr,hrη,J0,H⟩:=actual_arbitrary_sparse_gain hk hm hs hs1 hη ht htk hKT
  let ρ:=r/2
  have hρ:0<ρ:=by unfold ρ;positivity
  have hρη:ρ<η:=by unfold ρ;linarith only [hη,hrη]
  let K:ℝ:=((2*R+3:ℕ):ℝ)^(k+m)
  let A:ℝ:=(5:ℝ)^k
  have hK:0≤K:=by unfold K;positivity
  have hA:0<A:=by unfold A;positivity
  have hTail:∀ᶠ j:ℕ in atTop,A*K≤(dyScale j)^(-(r/2)):=
    (subexpBudget_const (mul_nonneg hA.le hK)).2 (r/2) (by positivity)
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨ε,ρ,hε,hρ,hρη,max J0 J1,?_⟩
  intro j hj P hP hPg hBox hSize hPKT M hM S hS hDir hSp
  obtain ⟨u,hQn,hQHalf,hQg,hCount,hQcard,hQsub,hCells⟩:=actual_bounded_unit_normalize R hP hPg hBox
  let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
  let V:=fun q=>S (q+unitOrigin u)
  have hF:LiteralGridKatzTao (dyScale j) (k:ℝ) ((dyScale j)^(-ε)) j Q:=fun i hi v=>
    (hCells i hi v).trans (hPKT i hi (v+unitShiftCode i u))
  have hQSize:(Q.card:ℝ)≤dyScale j^(-t):=(show (Q.card:ℝ)≤(P.card:ℝ) by exact_mod_cast hQcard).trans hSize
  have HG:=H j ((le_max_left _ _).trans hj) Q hQn hQHalf hQg hQSize hF M hM V
    (fun q hq=>hS _ (hQsub q hq)) (fun q hq g hg=>hDir _ (hQsub q hq) g hg) (fun q hq=>hSp _ (hQsub q hq))
  have hTrans:((affineGridFamily j Q V).card:ℝ)≤A*((affineGridFamily j P S).card:ℝ):=by
    unfold A V
    exact_mod_cast actual_positive_unit_translate_count P Q u S hQsub
  have hB:=hJ1 j ((le_max_right _ _).trans hj)
  apply (le_of_mul_le_mul_left ?_ hA)
  calc
    _≤A*(dyScale j^(η-ρ)*(K*Q.card)*(M:ℝ)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCount (Real.rpow_nonneg (dyScale_pos j).le _)) (Nat.cast_nonneg _)) hA.le
    _=(A*K)*dyScale j^(η-ρ)*(Q.card:ℝ)*(M:ℝ):=by ring
    _≤(dyScale j)^(-(r/2))*dyScale j^(η-ρ)*(Q.card:ℝ)*(M:ℝ):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (dyScale_pos j).le _)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    _=dyScale j^(η-r)*(Q.card:ℝ)*(M:ℝ):=by rw [←Real.rpow_add (dyScale_pos j)];congr 3;unfold ρ;ring
    _≤_:=HG.trans hTrans
end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletUnionShadings -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

def slabletUnionDirections {k m:ℕ}(j n h:ℕ)(I:Finset (ActualIncidence k m))(F:AffineGridCode k m)(x:Param (k+m)):Finset (Lattice (k*m)):=
  actualFiberImage I (slabletPointLabel j n h) (slabletMidDirection j n h) (F,x)

lemma slabletPointLabel_mem {k m j n h:ℕ}{I:Finset (ActualIncidence k m)}{F:AffineGridCode k m}{x:Param (k+m)}:
    (F,x)∈I.image (slabletPointLabel j n h)↔x∈actualSlabletPoints j n h I F:=by
  constructor
  · intro hx
    obtain ⟨z,hz,he⟩:=Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,congrArg Prod.fst he⟩,congrArg Prod.snd he⟩
  · intro hx
    obtain ⟨z,hz,he⟩:=Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,Prod.ext (mem_fiberSet_actual.mp hz).2 he⟩

/-- Genuine union of normalized intermediate directions over each
occupied anisotropic slablet, NOT an arbitrarily chosen original
point's direction set. This preserves exactly the union needed for
CSWZ II (3.39). -/
theorem actual_union_slablet_shadings {k m j n h:ℕ}(hn:n≤j)(hh:h≤j-n)
    (I:Finset (ActualIncidence k m))(hP:∀z∈I,z.1∈unitCube (k+m))
    (F:AffineGridCode k m)(M:ℕ)(hM:0<M){s C K:ℝ}(hC:0≤C)(hK:0≤K)
    (hCard:∀x∈actualSlabletPoints j n h I F,M≤(slabletUnionDirections j n h I F x).card∧
      ((slabletUnionDirections j n h I F x).card:ℝ)≤K*M)
    (hSp:∀x∈actualSlabletPoints j n h I F,directionGridSpread h (slabletUnionDirections j n h I F x) s C):
    let P:=actualSlabletPoints j n h I F
    let A:=actualFiberImage I (coarseAffineForPair j n) (slabletMidAffine j n h) F
    ∃S:Param (k+m)→Finset (Lattice (k*m)),
      (∀x∈P,(S x).card=M)∧(∀x∈P,∀g∈S x,StrictGridDirection h g)∧
      (∀x∈P,directionGridSpread h (S x) s (K*C))∧
      (affineGridFamily h P S).card≤(4*m+5)^k*A.card:=by
  let P:=actualSlabletPoints j n h I F
  let V:=slabletUnionDirections j n h I F
  let A:=actualFiberImage I (coarseAffineForPair j n) (slabletMidAffine j n h) F
  have hChoose:∀x:Param (k+m),∃W:Finset (Lattice (k*m)),x∈P→W⊆V x∧W.card=M:=by
    intro x
    by_cases hx:x∈P
    · obtain ⟨W,hW,hWc⟩:=Finset.exists_subset_card_eq (hCard x hx).1
      exact ⟨W,fun _=>⟨hW,hWc⟩⟩
    · exact ⟨∅,fun H=>(hx H).elim⟩
  choose S hS using hChoose
  have hSub:∀x∈P,S x⊆V x:=fun x hx=>(hS x hx).1
  have hSc:∀x∈P,(S x).card=M:=fun x hx=>(hS x hx).2
  have hSd:∀x∈P,∀g∈S x,StrictGridDirection h g:=by
    intro x hx g hg
    obtain ⟨z,hz,hX,he⟩:=actualFiberImage_mem.mp (hSub x hx hg)
    rw [←he]
    exact slabletMidDirection_strict (k:=k) (m:=m) hn z
  have hSs:∀x∈P,directionGridSpread h (S x) s (K*C):=by
    intro x hx
    apply directionGridSpread_restrict hC (hSub x hx) K hK _ (hSp x hx)
    rw [hSc x hx]
    exact (hCard x hx).2
  refine ⟨S,hSc,hSd,hSs,?_⟩
  let N:=fun c:AffineGridCode k m=>affineCoarseNeighbors (2*m+2:ℕ) (slabletAffineShift n h F c)
  have hCov:affineGridFamily h P S⊆A.biUnion N:=by
    intro c hc
    obtain ⟨x,hx,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
    obtain ⟨z,hz,hX,he⟩:=actualFiberImage_mem.mp (hSub x hx hg)
    have hF:coarseAffineForPair j n z=F:=congrArg Prod.fst hX
    have hx':snap (dyScale h) (slabletLocalPoint j n z)=x:=congrArg Prod.snd hX
    have H:=slablet_parent_near hn hh z (hP z hz)
    have HE:=slabletFineAffine_parent_exact hn hh z
    change affineCodeParent (j-n) h (slabletFineAffine j n z)=slabletAffineShift n h (coarseAffineForPair j n z) (slabletMidAffine j n h z) at HE
    change affineCodeParent (j-n) h (slabletFineAffine j n z)∈
      affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode h (snap (dyScale h) (slabletLocalPoint j n z)) (slabletMidDirection j n h z)) at H
    rw [HE,hF,hx',he] at H
    exact Finset.mem_biUnion.mpr ⟨slabletMidAffine j n h z,actualFiberImage_mem.mpr ⟨z,hz,hF,rfl⟩,affineCoarseNeighbors_symm H⟩
  have hN:∀c∈A,(N c).card=(4*m+5)^k:=by
    intro c hc
    unfold N
    rw [affineCoarseNeighbors_card (by positivity)]
    congr 1
    omega
  calc
    _≤∑c∈A,(N c).card:=(Finset.card_le_card hCov).trans Finset.card_biUnion_le
    _=∑_c∈A,(4*m+5)^k:=Finset.sum_congr rfl hN
    _=_:=by simp;ring

/-- The actual sparse local affine gain (3.39), with all slablet
families in the fixed bounded anisotropic chart and point-dependent
union direction shadings. -/
theorem actual_slablet_sparse_mid_gain {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η t:ℝ}(hs:0< s)(hs1:s≤1)(hη:0<η)(ht:0<t)(htk:t<(k:ℝ))
    (hKT:PositiveKTFurst 1 k m s η):
    ∃ε ρ:ℝ,0<ε∧0<ρ∧ρ<η∧∃J:ℕ,∀j n h:ℕ,n≤j→h≤j-n→J≤h→
    ∀I:Finset (ActualIncidence k m),(∀z∈I,z.1∈unitCube (k+m))→
    ∀F∈I.image (coarseAffineForPair j n),∀M:ℕ,0<M→∀C K:ℝ,0≤C→0≤K→K*C≤dyScale h^(-ε)→
    (∀x∈actualSlabletPoints j n h I F,M≤(slabletUnionDirections j n h I F x).card∧
      ((slabletUnionDirections j n h I F x).card:ℝ)≤K*M)→
    (∀x∈actualSlabletPoints j n h I F,directionGridSpread h (slabletUnionDirections j n h I F x) s C)→
    ((actualSlabletPoints j n h I F).card:ℝ)≤dyScale h^(-t)→
    LiteralGridKatzTao (dyScale h) (k:ℝ) (dyScale h^(-ε)) h (actualSlabletPoints j n h I F)→
    dyScale h^(η-ρ)*((actualSlabletPoints j n h I F).card:ℝ)*(M:ℝ)≤
      ((4*m+5:ℕ)^k:ℝ)*(actualFiberImage I (coarseAffineForPair j n) (slabletMidAffine j n h) F).card:=by
  obtain ⟨ε,ρ,hε,hρ,hρη,J,H⟩:=actual_bounded_sparse_gain hk hm hs hs1 hη ht htk hKT (m+2)
  refine ⟨ε,ρ,hε,hρ,hρη,J,?_⟩
  intro j n h hn hh hj I hP F hF M hM C K hC hK hKC hCard hSp hSize hPKT
  let P:=actualSlabletPoints j n h I F
  obtain ⟨S,hS,hSd,hSs,hCount⟩:=actual_union_slablet_shadings hn hh I hP F M hM hC hK hCard hSp
  have hPN:P.Nonempty:=by
    obtain ⟨z,hz,hzF⟩:=Finset.mem_image.mp hF
    exact (show (fiberSet I (coarseAffineForPair j n) F).Nonempty from ⟨z,mem_fiberSet_actual.mpr ⟨hz,hzF⟩⟩).image _
  have hPG:=actualSlabletPoints_grid (j:=j) (n:=n) (h:=h) I F
  have hBox:=actualSlabletPoints_box hn I hP F (h:=h)
  have HG:=H h hj P hPN hPG hBox hSize hPKT M hM S hS hSd (fun x hx=>directionGridSpread_mono_constant hKC (hSs x hx))
  exact HG.trans (by exact_mod_cast hCount)
end
end R339.CSWZ

end

/-! ## R339.CSWZTreeLossBudget -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact reciprocal protection parameter in the finite simultaneous
fiber regularization theorem. The incidence count may vary arbitrarily
with scale, subject only to the actual finite polynomial-exponential
cardinality bound of the geometric grid. -/
def protectedTreeLoss (R N:ℕ):ℝ:=2*(R:ℝ)*((Nat.log 2 N+1:ℕ):ℝ)^R

lemma protectedTreeLoss_nonneg (R N:ℕ):0≤protectedTreeLoss R N:=by unfold protectedTreeLoss;positivity

theorem protectedTreeLoss_subpower (D R:ℕ){a:ℝ}(ha:0<a):
    ∀ᶠ j:ℕ in atTop,∀N:ℕ,N≤2^((j+2)*D)→protectedTreeLoss R N≤dyScale j^(-a):=by
  have hPoly:SubexpBudget (fun j=>2*(R:ℝ)*(((j:ℝ)+2)*(D:ℝ)+1)^R):=by
    repeat' first | apply subexpBudget_mul | apply subexpBudget_add | apply subexpBudget_pow
    all_goals first | exact subexpBudget_natCast | apply subexpBudget_const;positivity
  filter_upwards [hPoly.2 a ha] with j hj
  intro N hN
  have hLog:Nat.log 2 N ≤ (j+2)*D:=by
    have H:=Nat.log_mono_right (b:=2) hN
    rwa [Nat.log_pow (by norm_num)] at H
  refine (show protectedTreeLoss R N ≤ 2*(R:ℝ)*(((j:ℝ)+2)*(D:ℝ)+1)^R from ?_).trans hj
  unfold protectedTreeLoss
  have H:((Nat.log 2 N+1:ℕ):ℝ)≤((j:ℝ)+2)*(D:ℝ)+1:=by exact_mod_cast Nat.succ_le_succ hLog
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) H _) (by positivity)

lemma dyScale_rpow_eq_two (j:ℕ)(a:ℝ):dyScale j^(-a)=(2:ℝ)^(a*(j:ℝ)):=by
  rw [dyScale_pow_exp,Real.rpow_def_of_pos (by norm_num:0<(2:ℝ))]
  congr 1
  ring

/-- Actual error in descendant logarithms is sublinear uniformly for
the genuine finite tree refinement with a fixed number of maps. -/
theorem protectedTreeLog_sublinear (D R:ℕ)(hR:0<R){a:ℝ}(ha:0<a):
    ∀ᶠ j:ℕ in atTop,∀N:ℕ,N≤2^((j+2)*D)→
      2*protectedTreeLoss R N≤dyScale j^(-a)∧
      2*Real.log (2*protectedTreeLoss R N)/Real.log 2≤(2*a)*(j:ℝ):=by
  filter_upwards [protectedTreeLoss_subpower D R (a:=a/2) (by positivity),
    (subexpBudget_const (show 0≤(2:ℝ) by norm_num)).2 (a/2) (by positivity)] with j hL h2
  intro N hN
  have hB:2*protectedTreeLoss R N≤dyScale j^(-a):=by
    calc
      _≤dyScale j^(-(a/2))*dyScale j^(-(a/2)):=mul_le_mul h2 (hL N hN) (protectedTreeLoss_nonneg _ _) (Real.rpow_nonneg (dyScale_pos j).le _)
      _=_:=by rw [←Real.rpow_add (dyScale_pos j)];congr 1;ring
  have h2L:0<2*protectedTreeLoss R N:=by unfold protectedTreeLoss;positivity
  have H:=Real.log_le_log h2L hB
  rw [dyScale_rpow_eq_two,Real.log_rpow (by norm_num:0<(2:ℝ))] at H
  refine ⟨hB,(div_le_iff₀ (Real.log_pos (by norm_num))).mpr ?_⟩
  nlinarith only [H]
end
end R339.CSWZ

end

/-! ## R339.CSWZNonstickyPrep -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

theorem actualIncidence_point_sum {k m:ℕ}(I:Finset (ActualIncidence k m)):
    I.card=∑p∈I.image Prod.fst,(incidencePointDirections I p).card:=by
  rw [actual_cluster_card_sum I Prod.fst (I.image Prod.fst) (fun z hz=>Finset.mem_image_of_mem _ hz)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [incidencePointDirections_card]
  rfl

/-- Full actual prepared non-sticky incidence configuration; all
point and affine labels retain their original finite geometry.
The loss power is arbitrary and independent of the non-sticky scale. -/
structure PreparedNonsticky (k m j n J M:ℕ)(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Lattice (k*m)))(s C L E:ℝ) where
  I:Finset (ActualIncidence k m)
  nonempty:I.Nonempty
  sub:I⊆actualIncidences P S
  unique:UniqueSlabPerSlope j n I
  density:(P.card:ℝ)≤L*(I.image Prod.fst).card
  mass:∀p∈I.image Prod.fst,(M:ℝ)≤L*(incidencePointDirections I p).card
  pointSpread:∀p∈I.image Prod.fst,directionGridSpread j (incidencePointDirections I p) s (L*C)
  slabSpread:∀p F,(p,F)∈I.image (pointSlabLabel j n)→directionGridSpread (j-n) (localSlabDirections j n I p F) s (L*C)
  pointComparable:∀p∈I.image Prod.fst,∀q∈I.image Prod.fst,((incidencePointDirections I p).card:ℝ)≤L*(incidencePointDirections I q).card
  slabComparable:∀p F,(p,F)∈I.image (pointSlabLabel j n)→∀q G,(q,G)∈I.image (pointSlabLabel j n)→
    ((localSlabDirections j n I p F).card:ℝ)≤L*(localSlabDirections j n I q G).card
  gx:ℕ→ℝ
  gxMono:Monotone gx
  gx0:gx 0=0
  gxDesc:∀a b:ℕ,a≤b→b≤J→∀w∈I.image (slabPointTree j n J a),
    |Real.log ((descSet I (slabPointTree j n J) a b w).card:ℝ)/Real.log 2-(gx b-gx a)|≤E
  gy:ℕ→ℝ
  gyMono:Monotone gy
  gy0:gy 0=0
  gyDesc:∀a b:ℕ,a≤b→b≤J→∀w∈I.image (slabDirectionTree j n J a),
    |Real.log ((descSet I (slabDirectionTree j n J) a b w).card:ℝ)/Real.log 2-(gy b-gy a)|≤E

/-- Actual initial refinement and both sparse trees with arbitrary
subpower losses and uniform sublinear branching error. -/
theorem actual_nonsticky_prepare (k m J:ℕ){a:ℝ}(ha:0<a):
    ∃J0:ℕ,∀j≥J0,∀n≤j,∀P:Finset (Param (k+m)),P.Nonempty→
      GridPoints (dyScale j) P→(∀p∈P,p∈unitCube (k+m))→
      ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection j g)→
      ∀s C:ℝ,0<C→(∀p∈P,directionGridSpread j (S p) s C)→
      ∃E:ℝ,E≤a*(j:ℝ)∧Nonempty (PreparedNonsticky k m j n J M P S s C (dyScale j^(-a)) E):=by
  let R:=3*(J+1)
  let D:=k+m+k*m
  let K:ℝ:=((4*m+5:ℕ)^k:ℝ)
  have hK:0<K:=by unfold K;positivity
  have hK1:1≤K:=by unfold K;exact_mod_cast Nat.one_le_pow k (4*m+5) (by omega)
  have hR:0<R:=by unfold R;positivity
  let W:=fun j:ℕ=>4*K*(8:ℝ)^(k*m)*((j:ℝ)+2)
  have hPol:SubexpBudget W:=by
    unfold W
    apply subexpBudget_mul (subexpBudget_const (by positivity))
    exact subexpBudget_add subexpBudget_natCast (subexpBudget_const (by norm_num))
  let b:=a/4
  have hb:0<b:=by unfold b;positivity
  have hEvent:∀ᶠ j:ℕ in atTop,W j≤dyScale j^(-b)∧
      ∀N:ℕ,N≤2^((j+2)*D)→2*protectedTreeLoss R N≤dyScale j^(-b)∧
      2*Real.log (2*protectedTreeLoss R N)/Real.log 2≤(2*b)*(j:ℝ):=by
    filter_upwards [hPol.2 b hb,protectedTreeLog_sublinear D R hR hb] with j hW hLog
    exact ⟨hW,hLog⟩
  obtain ⟨J0,hJ⟩:=eventually_atTop.mp hEvent
  refine ⟨J0,?_⟩
  intro j hj n hn P hPn hPg hBox M hM S hS hDir s C hC hSp
  obtain ⟨T,hTS,hMass,hUnique,hTSsp,hTSslab⟩:=actual_initial_slablet_refine hn P hBox S s C hC hDir hSp
  let U:=actualIncidences P T
  let V:=actualIncidences P S
  have hTV:U⊆V:=fun z hz=>actualIncidences_mem.mpr ⟨(actualIncidences_mem.mp hz).1,
    hTS _ (actualIncidences_mem.mp hz).1 (actualIncidences_mem.mp hz).2⟩
  have hUn:U.Nonempty:=by
    obtain ⟨p,hp⟩:=hPn
    have H:=hMass p hp
    rw [hS p hp] at H
    have hTn:0<(T p).card:=by
      by_contra! h0
      rw [show (T p).card=0 by omega,Nat.cast_zero,mul_zero] at H
      exact (not_le_of_gt (show 0<(M:ℝ) by exact_mod_cast hM)) H
    obtain ⟨g,hg⟩:=Finset.card_pos.mp hTn
    exact ⟨(p,g),actualIncidences_mem.mpr ⟨hp,hg⟩⟩
  have hVcard:V.card=P.card*M:=by
    unfold V
    rw [actualIncidences_card]
    calc
      _=∑_p∈P,M:=Finset.sum_congr rfl fun p hp=>hS p hp
      _=_:=by simp
  have hUbound:U.card≤2^((j+2)*D):=by
    have H:=(actual_grid_configuration_bound (j:=j) (J:=j) le_rfl P hPn hPg hBox S M hS
      (fun p hp g hg=>strictGridDirection_unit (hDir p hp g hg))).1
    rw [←hVcard] at H
    exact (Finset.card_le_card hTV).trans H
  let Q:=protectedTreeLoss R U.card
  let κ:=1/Q
  let E:=2*Real.log (2*Q)/Real.log 2
  let L:=dyScale j^(-a)
  have hQ:0<Q:=by unfold Q protectedTreeLoss;positivity
  have hκ:0<κ:=one_div_pos.mpr hQ
  have hL:0<L:=Real.rpow_pos_of_pos (dyScale_pos j) _
  have hW:W j≤dyScale j^(-b):=(hJ j hj).1
  have hQ2:2*Q≤dyScale j^(-b):=((hJ j hj).2 U.card hUbound).1
  have hE:E≤(2*b)*(j:ℝ):=((hJ j hj).2 U.card hUbound).2
  have hQL:W j*Q≤L:=by
    have hQ1:Q≤dyScale j^(-b):=by nlinarith only [hQ2,hQ]
    calc
      _≤dyScale j^(-b)*dyScale j^(-b):=mul_le_mul hW hQ1 hQ.le (Real.rpow_nonneg (dyScale_pos j).le _)
      _=dyScale j^(-(2*b)):=by rw [←Real.rpow_add (dyScale_pos j)];congr 1;ring
      _≤L:=Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one _) (by unfold b;linarith only [ha])
  have hWK:2*K≤W j:=by
    have H:1≤(8:ℝ)^(k*m):=one_le_pow₀ (by norm_num)
    unfold W
    calc
      _≤4*K:=by linarith only [hK]
      _=4*K*1*1:=by ring
      _≤_:=mul_le_mul (mul_le_mul_of_nonneg_left H (by positivity)) (by linarith only [Nat.cast_nonneg (α:=ℝ) j]:1≤(j:ℝ)+2) (by positivity) (by positivity)
  have hWF:K*(2*(8:ℝ)^(k*m)*((j:ℝ)+2))≤W j:=by
    unfold W
    have H:0≤K*(2*(8:ℝ)^(k*m)*((j:ℝ)+2)):=by positivity
    nlinarith only [H]
  have hW2:2≤W j:=(show 2≤2*K by linarith only [hK1]).trans hWK
  have hLmass:2*K*Q≤L:=(mul_le_mul_of_nonneg_right hWK hQ.le).trans hQL
  have hLfine:Q*(K*(2*(8:ℝ)^(k*m)*((j:ℝ)+2)))≤L:=by rw [mul_comm];exact (mul_le_mul_of_nonneg_right hWF hQ.le).trans hQL
  have hLcomp:2*Q≤L:=(mul_le_mul_of_nonneg_right hW2 hQ.le).trans hQL
  have hUPoint:∀p∈U.image Prod.fst,directionGridSpread j (incidencePointDirections U p) s (2*K*C):=by
    intro p hp
    obtain ⟨z,hz,hzp⟩:=mem_image_actual.mp hp
    have hpP:p∈P:=hzp ▸ (actualIncidences_mem.mp hz).1
    rw [incidencePointDirections_initial P T p hpP]
    exact hTSsp p hpP
  obtain ⟨I,hIU,hIn,hRet,hProt,hProtF,hPS,hFS,hPC,hFC,hX,hY⟩:=
    actual_slablet_joint_regularize U hUn J (by positivity:0≤2*K*C) (by positivity:0≤K*(2*(8:ℝ)^(k*m)*(j+2)*C)) hUPoint hTSslab
  -- Normalize the exact protection coefficient and logarithmic loss
  have hKappa:1/(2*((3*(J+1):ℕ):ℝ)*((Nat.log 2 U.card+1:ℕ):ℝ)^(3*(J+1)))=κ:=rfl
  rw [hKappa] at hProt hProtF hPS hFS hPC hFC hX hY
  have hInv:κ⁻¹=Q:=by unfold κ;rw [one_div,inv_inv]
  have hDiv:2/κ=2*Q:=by rw [div_eq_mul_inv,hInv]
  rw [hInv] at hPS hFS
  rw [hDiv] at hPC hFC
  have hMassI:∀p∈I.image Prod.fst,(M:ℝ)≤L*(incidencePointDirections I p).card:=by
    intro p hp
    obtain ⟨z,hz,hzp⟩:=mem_image_actual.mp hp
    have hpP:p∈P:=hzp ▸ (actualIncidences_mem.mp (hIU hz)).1
    have H:=hMass p hpP
    rw [hS p hpP] at H
    have HP:=hProt p (mem_image_actual.mpr (mem_image_actual.mp hp))
    rw [←incidencePointDirections_card,←incidencePointDirections_card] at HP
    rw [incidencePointDirections_initial P T p hpP] at HP
    have HT:((T p).card:ℝ)≤Q*(incidencePointDirections I p).card:=by
      calc
        _≤((incidencePointDirections I p).card:ℝ)/κ:=(le_div_iff₀ hκ).mpr (by simpa only [mul_comm] using HP)
        _=_:=by rw [div_eq_mul_inv,hInv,mul_comm]
    exact H.trans ((mul_le_mul_of_nonneg_left HT (by positivity)).trans_eq (by ring) |>.trans (mul_le_mul_of_nonneg_right hLmass (Nat.cast_nonneg _)))
  have hIUpper:I.card≤(I.image Prod.fst).card*M:=by
    rw [actualIncidence_point_sum]
    calc
      _≤∑_p∈I.image Prod.fst,M:=Finset.sum_le_sum fun p hp=>by
        obtain ⟨z,hz,hzp⟩:=mem_image_actual.mp hp
        have hpP:p∈P:=hzp ▸ (actualIncidences_mem.mp (hTV (hIU hz))).1
        rw [←hS p hpP,←incidencePointDirections_initial P S p hpP]
        exact Finset.card_le_card (incidencePointDirections_mono (hIU.trans hTV) p)
      _=_:=by simp
  have hULower:(P.card:ℝ)*(M:ℝ)≤2*K*U.card:=by
    rw [actualIncidences_card,Nat.cast_sum,Finset.mul_sum]
    have H:∑_p∈P,(M:ℝ)≤∑p∈P,2*K*(T p).card:=Finset.sum_le_sum fun p hp=>by rw [←hS p hp];exact hMass p hp
    simpa only [Finset.sum_const,nsmul_eq_mul] using H
  have hRetQ:(U.card:ℝ)≤Q*I.card:=by
    have H:0<2*((Nat.log 2 U.card+1:ℕ):ℝ)^R:=by positivity
    have H0:((U.card:ℝ)/(2*((Nat.log 2 U.card+1:ℕ):ℝ)^R))≤I.card:=hRet
    have H1: (U.card:ℝ)≤(I.card:ℝ)*(2*((Nat.log 2 U.card+1:ℕ):ℝ)^R):=(div_le_iff₀ H).mp H0
    unfold Q protectedTreeLoss
    have HR:1≤(R:ℝ):=by exact_mod_cast hR
    exact H1.trans (by nlinarith only [HR,mul_nonneg (Nat.cast_nonneg (α:=ℝ) I.card) (pow_nonneg (by positivity:0≤((Nat.log 2 U.card+1:ℕ):ℝ)) R)])
  have hDensity:(P.card:ℝ)≤L*(I.image Prod.fst).card:=by
    apply (le_of_mul_le_mul_right ?_ (show 0<(M:ℝ) by exact_mod_cast hM))
    calc
      _≤2*K*U.card:=hULower
      _≤2*K*(Q*I.card):=mul_le_mul_of_nonneg_left hRetQ (by positivity)
      _≤2*K*(Q*((I.image Prod.fst).card*M)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast hIUpper) hQ.le) (by positivity)
      _=(2*K*Q)*(I.image Prod.fst).card*M:=by ring
      _≤_:=by gcongr
  obtain ⟨gx,hgx,hgx0,hgxD⟩:=hX
  obtain ⟨gy,hgy,hgy0,hgyD⟩:=hY
  have hEE:E≤a*(j:ℝ):=hE.trans (by unfold b; nlinarith only [ha,Nat.cast_nonneg (α:=ℝ) j])
  refine ⟨E,hEE,⟨⟨I,hIn,hIU.trans hTV,?_,hDensity,hMassI,?_,?_,?_,?_,gx,hgx,hgx0,?_,gy,hgy,hgy0,?_⟩⟩⟩
  · intro z hz w hw hp he
    have hzU:=actualIncidences_mem.mp (hIU hz)
    have hwU:=actualIncidences_mem.mp (hIU hw)
    obtain ⟨p,g⟩:=z
    obtain ⟨q,v⟩:=w
    change p=q at hp
    subst q
    exact hUnique p hzU.1 g hzU.2 v hwU.2 he
  · intro p hp
    apply directionGridSpread_mono_constant _ (hPS p hp)
    calc
      _=(2*K*Q)*C:=by ring
      _≤_:=mul_le_mul_of_nonneg_right hLmass hC.le
  · intro p F hp
    apply directionGridSpread_mono_constant _ (hFS p F hp)
    calc
      _=(Q*(K*(2*(8:ℝ)^(k*m)*((j:ℝ)+2))))*C:=by ring
      _≤_:=mul_le_mul_of_nonneg_right hLfine hC.le
  · intro p hp q hq
    exact (hPC p hp q hq).trans (mul_le_mul_of_nonneg_right hLcomp (Nat.cast_nonneg _))
  · intro p F hp q G hq
    exact (hFC p F hp q G hq).trans (mul_le_mul_of_nonneg_right hLcomp (Nat.cast_nonneg _))
  · intro a b hab hb w hw
    have H:=hgxD a b hab hb w hw
    simpa only [E,hDiv] using H
  · intro a b hab hb w hw
    have H:=hgyD a b hab hb w hw
    simpa only [E,hDiv] using H
end
end R339.CSWZ

end

/-! ## R339.CSWZSlabletGainProduct -/

@[expose] public section
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1500000

/-- Genuine fine-image counts partition exactly by a deterministic
parent label. This explicit equality eliminates all multiplicity
losses when multiplying a coarse affine gain by local fine gains. -/
theorem actual_parent_image_fiber_sum {I F C:Type*}[DecidableEq F][DecidableEq C]
    (T:Finset I)(Y:I→F)(p:F→C):
    (T.image Y).card=∑a∈T.image (p∘Y),(actualFiberImage T (p∘Y) Y a).card:=by
  let A:=T.image Y
  let B:=T.image (p∘Y)
  have hP:∀x∈A,p x∈B:=by
    intro x hx
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_image_of_mem _ hz
  have hE:∀a:C,A.filter (fun x=>p x=a)=actualFiberImage T (p∘Y) Y a:=by
    intro a
    ext x
    constructor
    · intro hx
      obtain ⟨hxA,hxa⟩:=Finset.mem_filter.mp hx
      obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hxA
      exact actualFiberImage_mem.mpr ⟨z,hz,hxa,rfl⟩
    · intro hx
      obtain ⟨z,hz,hza,rfl⟩:=actualFiberImage_mem.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz,hza⟩
  have HE:A.card=∑a∈B,(A.filter fun x=>p x=a).card:=Finset.card_eq_sum_card_fiberwise hP
  simpa only [hE,A,B] using HE

/-- Exact two-scale count product for actual children and parents.
The two supplied bounds are separate genuine local geometric
estimates; the proof does not assume independence. -/
theorem actual_nested_two_gain {I F C:Type*}[DecidableEq F][DecidableEq C]
    (T:Finset I)(Y:I→F)(p:F→C)
    {G H Mc Mf M Kc Kf K:ℝ}
    (hG:0≤G)(hH:0≤H)(hMc:0≤Mc)(hMf:0≤Mf)(hKc:0≤Kc)(hKf:0≤Kf)(hK:0≤K)
    (hCoarse:G*Mc≤Kc*(T.image (p∘Y)).card)
    (hFine:∀a∈T.image (p∘Y),H*Mf≤Kf*(actualFiberImage T (p∘Y) Y a).card)
    (hMass:M≤K*Mc*Mf):
    G*H*M≤K*Kc*Kf*(T.image Y).card:=by
  have hSum:((T.image (p∘Y)).card:ℝ)*(H*Mf) ≤ Kf*((T.image Y).card:ℝ):=by
    have hU:=Finset.sum_le_sum hFine
    rw [Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at hU
    have HE:((T.image Y).card:ℝ)=∑a∈T.image (p∘Y),((actualFiberImage T (p∘Y) Y a).card:ℝ):=by exact_mod_cast actual_parent_image_fiber_sum T Y p
    rwa [←HE] at hU
  calc
    _≤G*H*(K*Mc*Mf):=mul_le_mul_of_nonneg_left hMass (mul_nonneg hG hH)
    _=K*(G*Mc)*(H*Mf):=by ring
    _≤K*(Kc*(T.image (p∘Y)).card)*(H*Mf):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCoarse hK) (mul_nonneg hH hMf)
    _=K*Kc*(((T.image (p∘Y)).card:ℝ)*(H*Mf)):=by ring
    _≤K*Kc*(Kf*(T.image Y).card):=mul_le_mul_of_nonneg_left hSum (mul_nonneg hK hKc)
    _=_:=by ring

end
end R339.CSWZ

end
