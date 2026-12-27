module

public import R339.CSWZFiniteLawConvolution
public import R339.CSWZLiteralProjection
public import Mathlib
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Combinatorics.Additive.RuzsaCovering
public import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! ## R339.CSWZEntropyTruncation -/

@[expose] public section
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000
local instance (priority:=2000) {I:Type*}:DecidableEq (Option I):=Classical.decEq _

def truncationLabel {I:Type*}(p:I→Prop)(i:I):Option I:=if p i then some i else none

lemma truncation_weight_good {I:Type*}(T:Finset I)(w:I→ℝ)(p:I→Prop){i:I}(hi:i∈T)(hp:p i):
    pushWeight T w (truncationLabel p) (some i)=w i:=by
  unfold pushWeight
  have he:T.filter (fun j=>truncationLabel p j=some i)={i}:=by
    ext j
    simp only [Finset.mem_filter,Finset.mem_singleton]
    unfold truncationLabel
    split
    · simp only [Option.some.injEq]
      constructor
      · exact fun h=>h.2
      · rintro rfl;exact ⟨hi,rfl⟩
    · simp
      intro hj
      exact False.elim (by subst j;contradiction)
  rw [he,Finset.sum_singleton]

lemma truncation_weight_bad {I:Type*}(T:Finset I)(w:I→ℝ)(p:I→Prop):
    pushWeight T w (truncationLabel p) none=∑i∈T.filter (fun i=>¬p i),w i:=by
  unfold pushWeight
  apply Finset.sum_congr
  · ext i;simp [truncationLabel]
  · simp

lemma truncation_image {I:Type*}(T:Finset I)(p:I→Prop):
    T.image (truncationLabel p)=((T.filter p).image some)∪
      (if (T.filter fun i=>¬p i).Nonempty then {none} else ∅):=by
  ext z
  cases z with
  |none=>
    simp only [Finset.mem_image,Finset.mem_union,Finset.mem_filter,reduceCtorEq,false_and,and_false,exists_false,false_or]
    by_cases h:(T.filter fun i=>¬p i).Nonempty
    · simp only [h,if_true,Finset.mem_singleton]
      obtain ⟨i,hi⟩:=h
      exact ⟨fun _=>trivial,fun _=>⟨i,(Finset.mem_filter.mp hi).1,by simp [truncationLabel,(Finset.mem_filter.mp hi).2]⟩⟩
    · simp only [h,if_false,Finset.notMem_empty,iff_false]
      intro ⟨i,hi,he⟩
      by_cases H:p i
      · simp [truncationLabel,H] at he
      · exact h ⟨i,Finset.mem_filter.mpr ⟨hi,H⟩⟩
  |some i=>
    simp only [Finset.mem_image,Finset.mem_union,Finset.mem_filter,Option.some.injEq]
    have hNone: some i∉(if (T.filter fun i=>¬p i).Nonempty then ({none}:Finset (Option I)) else ∅):=by split <;> simp
    rw [or_iff_left hNone]
    constructor
    · rintro ⟨j,hj,hE⟩
      by_cases H:p j
      · simp [truncationLabel,H] at hE
        exact ⟨j,⟨hj,H⟩,hE⟩
      · simp [truncationLabel,H] at hE
    · rintro ⟨j,⟨hj,H⟩,rfl⟩
      exact ⟨j,hj,by simp [truncationLabel,H]⟩

lemma shannon_truncate_formula {I:Type*}(T:Finset I)(w:I→ℝ)(p:I→Prop):
    shannon (T.image (truncationLabel p)) (pushWeight T w (truncationLabel p))=
      shannon (T.filter p) w+Real.negMulLog (∑i∈T.filter (fun i=>¬p i),w i):=by
  rw [truncation_image]
  unfold shannon
  rw [Finset.sum_union]
  · rw [Finset.sum_image (fun i hi j hj h=>Option.some.inj h)]
    have hG:∀i∈T.filter p,Real.negMulLog (pushWeight T w (truncationLabel p) (some i))=Real.negMulLog (w i):=by
      intro i hi
      rw [truncation_weight_good T w p (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hG]
    congr 1
    by_cases h:(T.filter fun i=>¬p i).Nonempty
    · simp [h,truncation_weight_bad]
    · rw [if_neg h,Finset.sum_empty,Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty,Real.negMulLog_zero]
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
    by_cases h:(T.filter fun i=>¬p i).Nonempty <;> simp [h] at hz'

lemma shannon_truncate_loss {I:Type*}(T:Finset I)(w:I→ℝ)(p:I→Prop):
    shannon T w-shannon (T.image (truncationLabel p)) (pushWeight T w (truncationLabel p))=
      shannon (T.filter fun i=>¬p i) w-Real.negMulLog (∑i∈T.filter (fun i=>¬p i),w i):=by
  rw [shannon_truncate_formula]
  unfold shannon
  rw [←Finset.sum_filter_add_sum_filter_not (s:=T) (p:=p)]
  ring

/-- Discarding an aligned outside region cannot increase the
entropy gain between two genuinely nested partitions. The inside
labels remain distinct and the outside labels are each coalesced
to one atom at both scales. -/
theorem shannon_truncated_increment_le {I J:Type*}(T:Finset I)(w:I→ℝ)(g:I→J)
    (hw:∀i∈T,0≤w i)(p:I→Prop)(q:J→Prop)(hPQ:∀i∈T,p i↔q (g i)):
    shannon (T.image (truncationLabel p)) (pushWeight T w (truncationLabel p))-
      shannon ((T.image g).image (truncationLabel q)) (pushWeight (T.image g) (pushWeight T w g) (truncationLabel q))≤
      shannon T w-shannon (T.image g) (pushWeight T w g):=by
  let U:=T.filter (fun i=>¬p i)
  let V:=(T.image g).filter (fun j=>¬q j)
  have hV:U.image g=V:=by
    ext j
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨hi,hp⟩:=Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hi,fun H=>hp ((hPQ i hi).mpr H)⟩
    · intro h
      obtain ⟨hJ,hq⟩:=Finset.mem_filter.mp h
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hJ
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,fun H=>hq ((hPQ i hi).mp H)⟩,rfl⟩
  have hW:∀j∈V,pushWeight U w g j=pushWeight T w g j:=by
    intro j hj
    unfold pushWeight
    apply Finset.sum_congr
    · ext i
      simp only [U,Finset.mem_filter]
      exact ⟨fun H=>⟨H.1.1,H.2⟩,fun H=>⟨⟨H.1,fun hp=>(Finset.mem_filter.mp hj).2 (by rw [←H.2];exact (hPQ i H.1).mp hp)⟩,H.2⟩⟩
    · simp
  have hMass:∑j∈V,pushWeight T w g j=∑i∈U,w i:=by
    rw [Finset.sum_congr rfl (fun j hj=>(hW j hj).symm),←hV,pushWeight_sum]
  have hE:shannon V (pushWeight T w g)≤ shannon U w:=by
    unfold shannon
    rw [Finset.sum_congr rfl (fun j hj=>congrArg Real.negMulLog (hW j hj).symm),←hV]
    exact shannon_push_le U w g (fun i hi=>hw i (Finset.mem_filter.mp hi).1)
  have h1:=shannon_truncate_loss T w p
  have h2:=shannon_truncate_loss (T.image g) (pushWeight T w g) q
  change _=shannon U w-Real.negMulLog (∑i∈U,w i) at h1
  change _=shannon V (pushWeight T w g)-Real.negMulLog (∑j∈V,pushWeight T w g j) at h2
  rw [hMass] at h2
  linarith

end
end R339.CSWZ

end

/-! ## R339.CSWZFinitePartitionEntropy -/

@[expose] public section
namespace R339.CSWZ
open MeasureTheory Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 3000000

lemma pushWeight_comp_inj {I J K:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(g:J→K)(hg:Function.Injective g)(j:J):
    pushWeight S w (g∘f) (g j)=pushWeight S w f j:=by
  unfold pushWeight
  apply Finset.sum_congr
  · ext i
    simp only [Finset.mem_filter,Function.comp_apply,hg.eq_iff]
  · simp

lemma partitionEntropy_inj {I J K:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(g:J→K)(hg:Function.Injective g):
    partitionEntropy S w (g∘f)=partitionEntropy S w f:=by
  unfold partitionEntropy shannon
  rw [←Finset.image_image,Finset.sum_image (fun x hx y hy h=>hg h)]
  simp_rw [pushWeight_comp_inj S w f g hg]

variable {E J:Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [Fintype J]

/-- Cell entropy of a genuine finite probability measure equals
Shannon entropy of its actual finite point-label partition, with
all empty cells removed at no entropy cost. -/
theorem finiteLaw_cellEntropy (P:FinProbability E)(Q:FiniteCells J E)(f:E→J)
    (hF:∀x∈P.points,∀j,x∈Q.cell j↔f x=j):
    cellEntropy P.law Q=partitionEntropy P.points P.weights f:=by
  have hW:∀j,cellWeight P.law Q j=pushWeight P.points P.weights f j:=by
    intro j
    unfold cellWeight FinProbability.law
    rw [show (finiteLaw P.points P.weights id (Q.cell j)).toReal=
      (finiteLaw P.points P.weights id).real (Q.cell j) from rfl,finiteLaw_apply_real _ _ _ P.nonneg _ (Q.measurable j)]
    unfold pushWeight
    apply Finset.sum_congr
    · ext x
      simp only [Finset.mem_filter,id_eq]
      exact ⟨fun H=>⟨H.1,(hF x H.1 j).mp H.2⟩,fun H=>⟨H.1,(hF x H.1 j).mpr H.2⟩⟩
    · simp
  unfold cellEntropy partitionEntropy shannon
  simp_rw [hW]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j hj hnot
  have he:P.points.filter (fun x=>f x=j)=∅:=by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hnot (Finset.mem_image.mpr ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩)
  simp [pushWeight,he]

end
end R339.CSWZ

end

/-! ## R339.CSWZRotatedGridEntropy -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory ProbabilityTheory Finset Set
open scoped Classical BigOperators ENNReal NNReal RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d×Lattice d):=Classical.decEq _

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def orthGridCode {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h:ℝ)(x:E):Lattice d:=
  fun i=>⌊(basisCoord b i x-a i)/h⌋
def orthGridEntropy {d:ℕ}(P:FinProbability E)(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ)(h:ℝ):ℝ:=
  partitionEntropy P.points P.weights (orthGridCode b a h)

lemma orthGrid_coordinate_bounds {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h)(x:E)(i:Fin d):
    a i+(orthGridCode b a h x i:ℝ)*h≤basisCoord b i x∧
      basisCoord b i x<a i+((orthGridCode b a h x i:ℝ)+1)*h:=by
  have H:=Int.floor_le ((basisCoord b i x-a i)/h)
  have H':=Int.lt_floor_add_one ((basisCoord b i x-a i)/h)
  exact ⟨by have :=(le_div_iff₀ hh).mp H;simpa [orthGridCode,add_comm] using (show a i+((⌊(basisCoord b i x-a i)/h⌋:ℤ):ℝ)*h≤basisCoord b i x by linarith),
    by have :=(div_lt_iff₀ hh).mp H';change basisCoord b i x<a i+((⌊(basisCoord b i x-a i)/h⌋:ℤ)+1)*h at *;linarith⟩

lemma orthGrid_same_cell_norm {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h)(x y:E)
    (he:orthGridCode b a h x=orthGridCode b a h y):‖x-y‖≤(d:ℝ)*h:=by
  refine (basis_norm_le_sum b (x-y)).trans ?_
  calc
    _≤∑_i:Fin d,h:=by
      apply Finset.sum_le_sum
      intro i _
      rw [map_sub,abs_le]
      have H1:=orthGrid_coordinate_bounds b a hh x i
      have H2:=orthGrid_coordinate_bounds b a hh y i
      rw [he] at H1
      exact ⟨by linarith [H1.1,H2.2],by linarith [H1.2,H2.1]⟩
    _=_:=by simp

lemma orthGrid_neighbor {d:ℕ}(b c:OrthonormalBasis (Fin d) ℝ E)(a a':Fin d→ℝ){h:ℝ}(hh:0<h)(x y:E)
    (he:orthGridCode b a h x=orthGridCode b a h y):
    orthGridCode c a' h y∈gridNeighbors ((d:ℤ)+1) (orthGridCode c a' h x):=by
  apply gridNeighbors_mem
  intro i
  have H:=orthGrid_same_cell_norm b a hh x y he
  have hCoord:|basisCoord c i x-basisCoord c i y|≤(d:ℝ)*h:=by
    rw [←map_sub]
    have hC:|basisCoord c i (x-y)|≤‖x-y‖:=by
      change |inner ℝ (c i) (x-y)|≤_
      simpa [c.orthonormal.1 i] using abs_real_inner_le_norm (c i) (x-y)
    exact hC.trans H
  have Hx:=orthGrid_coordinate_bounds c a' hh x i
  have Hy:=orthGrid_coordinate_bounds c a' hh y i
  rw [abs_le] at hCoord ⊢
  constructor
  · by_contra! H
    have H':((orthGridCode c a' h y i:ℤ):ℝ)+(d:ℝ)+2≤(orthGridCode c a' h x i:ℝ):=by exact_mod_cast (show orthGridCode c a' h y i+(d:ℤ)+2≤orthGridCode c a' h x i by omega)
    nlinarith [mul_le_mul_of_nonneg_right H' hh.le,Hx.1,Hy.2,hCoord.2]
  · by_contra! H
    have H':((orthGridCode c a' h x i:ℤ):ℝ)+(d:ℝ)+2≤(orthGridCode c a' h y i:ℝ):=by exact_mod_cast (show orthGridCode c a' h x i+(d:ℤ)+2≤orthGridCode c a' h y i by omega)
    nlinarith [mul_le_mul_of_nonneg_right H' hh.le,Hy.1,Hx.2,hCoord.1]

lemma orthGrid_joint_fiber_bound {d:ℕ}(P:Finset E)(b c:OrthonormalBasis (Fin d) ℝ E)(a a':Fin d→ℝ){h:ℝ}(hh:0<h)
    (z:Lattice d):
    ((P.image (fun x=>(orthGridCode b a h x,orthGridCode c a' h x))).filter (fun p=>p.1=z)).card≤(2*d+3)^d:=by
  let S:=(P.image (fun x=>(orthGridCode b a h x,orthGridCode c a' h x))).filter (fun p=>p.1=z)
  by_cases hS:S.Nonempty
  · obtain ⟨p,hp⟩:=hS
    obtain ⟨hxImg,hz⟩:=Finset.mem_filter.mp hp
    obtain ⟨x,hx,hex⟩:=Finset.mem_image.mp hxImg
    have hInj:Set.InjOn Prod.snd (S:Set (Lattice d×Lattice d)):=by
      intro p hp q hq H
      apply Prod.ext
      · exact (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm
      · exact H
    have hSub:S.image Prod.snd⊆gridNeighbors ((d:ℤ)+1) (orthGridCode c a' h x):=by
      intro v hv
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hv
      obtain ⟨qy,hqz⟩:=Finset.mem_filter.mp hq
      obtain ⟨y,hy,hey⟩:=Finset.mem_image.mp qy
      rw [←hey]
      exact orthGrid_neighbor b c a a' hh x y (by rw [show orthGridCode b a h x=p.1 from congrArg Prod.fst hex,show orthGridCode b a h y=q.1 from congrArg Prod.fst hey,hz,hqz])
    have H: S.card≤(gridNeighbors ((d:ℤ)+1) (orthGridCode c a' h x)).card:=by
      rw [←Finset.card_image_of_injOn hInj]
      exact Finset.card_le_card hSub
    rw [gridNeighbors_card (by positivity)] at H
    have he:(2*((d:ℤ)+1)+1).toNat=2*d+3:=by omega
    change S.card≤(2*d+3)^d
    simpa only [he] using H
  · have h0:S=∅:=Finset.not_nonempty_iff_eq_empty.mp hS
    rw [show _=S.card from rfl,h0,Finset.card_empty]
    exact Nat.zero_le _

/-- Rotation/translation grid comparison on any actual finite
probability measure, at the same length. Each coarse cell has
a dimension-only bounded number of intersecting cells. -/
theorem orthGrid_entropy_oneway {d:ℕ}(P:FinProbability E)(b c:OrthonormalBasis (Fin d) ℝ E)
    (a a':Fin d→ℝ){h:ℝ}(hh:0<h):
    orthGridEntropy P c a' h≤orthGridEntropy P b a h+Real.log ((2*d+3)^d:ℕ):=by
  let f:=orthGridCode b a h
  let g:=orthGridCode c a' h
  let S:=P.points.image (fun x=>(f x,g x))
  let w:=pushWeight P.points P.weights (fun x=>(f x,g x))
  have hw:∀p∈S,0≤w p:=fun p hp=>pushWeight_nonneg _ _ _ P.nonneg p
  have hSum:∑p∈S,w p=1:=(pushWeight_sum P.points P.weights (fun x=>(f x,g x))).trans P.mass
  have hF:shannon (S.image Prod.fst) (pushWeight S w Prod.fst)=orthGridEntropy P b a h:=by
    have hwF:pushWeight S w Prod.fst=pushWeight P.points P.weights f:=funext (pushWeight_comp P.points P.weights (fun x=>(f x,g x)) Prod.fst)
    have hsF:S.image Prod.fst=P.points.image f:=by unfold S;rw [Finset.image_image];rfl
    rw [hwF,hsF]
    rfl
  have hG:shannon (S.image Prod.snd) (pushWeight S w Prod.snd)=orthGridEntropy P c a' h:=by
    have hwG:pushWeight S w Prod.snd=pushWeight P.points P.weights g:=funext (pushWeight_comp P.points P.weights (fun x=>(f x,g x)) Prod.snd)
    have hsG:S.image Prod.snd=P.points.image g:=by unfold S;rw [Finset.image_image];rfl
    rw [hwG,hsG]
    rfl
  have hUp:=shannon_bounded_refinement S w Prod.fst hw hSum (show 0<(2*d+3)^d by positivity)
    (fun z _=>by simpa [S,f,g] using orthGrid_joint_fiber_bound P.points b c a a' hh z)
  have hUp':shannon S w-orthGridEntropy P b a h≤Real.log ((2*d+3)^d:ℕ):=by simpa only [hF] using hUp
  have hLo:=shannon_push_le S w Prod.snd hw
  have hLo':orthGridEntropy P c a' h≤ shannon S w:=by simpa only [hG] using hLo
  linarith

theorem orthGrid_entropy_comparison {d:ℕ}(P:FinProbability E)(b c:OrthonormalBasis (Fin d) ℝ E)
    (a a':Fin d→ℝ){h:ℝ}(hh:0<h):
    |orthGridEntropy P c a' h-orthGridEntropy P b a h|≤Real.log ((2*d+3)^d:ℕ):=by
  rw [abs_le]
  exact ⟨by linarith [orthGrid_entropy_oneway P c b a' a hh],by linarith [orthGrid_entropy_oneway P b c a a' hh]⟩

end
end R339.CSWZ

end

/-! ## R339.CSWZActualGridTruncation -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 4000000
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
local instance (priority:=2000) {d:ℕ}:DecidableEq (Option (Lattice d)):=Classical.decEq _
local instance (priority:=2000) {d N:ℕ}:DecidableEq (Option (Fin d→Fin N)):=Classical.decEq _

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def codeGridParent {d:ℕ}(M:ℕ)(z:Lattice d):Lattice d:=fun i=>z i/(M:ℤ)
def codeGridInside {d:ℕ}(N:ℕ)(z:Lattice d):Prop:=∀i,0≤z i∧z i<N

lemma orthGrid_parent_code {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:Fin d→ℝ){h:ℝ}(hh:0<h)(M:ℕ)(hM:0<M)(x:E):
    orthGridCode b a h x=codeGridParent M (orthGridCode b a (h/M) x):=by
  funext i
  have hM':0<(M:ℝ):=by exact_mod_cast hM
  have hMZ:0<(M:ℤ):=by exact_mod_cast hM
  let z:ℤ:=orthGridCode b a (h/M) x i
  let q:ℤ:=z/(M:ℤ)
  have hL:q*(M:ℤ)≤z:=Int.ediv_mul_le _ hMZ.ne'
  have hR:z+1≤(q+1)*(M:ℤ):=by
    have H:=Int.mul_ediv_add_emod z (M:ℤ)
    have H':=Int.emod_lt_of_pos z hMZ
    change (M:ℤ)*q+z%(M:ℤ)=z at H
    rw [mul_comm (M:ℤ) q] at H
    rw [add_mul,one_mul]
    omega
  have HL:(q:ℝ)*(M:ℝ)≤(z:ℝ):=by exact_mod_cast hL
  have HR:(z:ℝ)+1≤((q:ℝ)+1)*(M:ℝ):=by exact_mod_cast hR
  have hFine:=orthGrid_coordinate_bounds b a (h:=h/M) (by positivity) x i
  change a i+(z:ℝ)*(h/M)≤basisCoord b i x∧basisCoord b i x<a i+((z:ℝ)+1)*(h/M) at hFine
  have hMul:(M:ℝ)*(h/M)=h:=by field_simp
  have H1:=mul_le_mul_of_nonneg_right HL (show 0≤h/M by positivity)
  have H2:=mul_le_mul_of_nonneg_right HR (show 0≤h/M by positivity)
  rw [mul_assoc,hMul] at H1 H2
  change ⌊(basisCoord b i x-a i)/h⌋=q
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hh).mpr (by linarith [hFine.1]),(div_lt_iff₀ hh).mpr (by linarith [hFine.2])⟩

lemma code_inside_iff_box {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)(N:ℕ)(x:E):
    codeGridInside N (orthGridCode b (fun _=>a) h x)↔x∈rectGridBox b a h N:=by
  constructor
  · intro H i
    have ⟨h0,hN⟩:=H i
    have h0':0≤(orthGridCode b (fun _=>a) h x i:ℝ):=by exact_mod_cast h0
    have hN':(orthGridCode b (fun _=>a) h x i:ℝ)+1≤N:=by exact_mod_cast (show orthGridCode b (fun _=>a) h x i+1≤(N:ℤ) by omega)
    have Hb:=orthGrid_coordinate_bounds b (fun _=>a) hh x i
    exact ⟨by linarith [mul_nonneg h0' hh.le,Hb.1],by linarith [mul_le_mul_of_nonneg_right hN' hh.le,Hb.2]⟩
  · intro H i
    have Hb:=orthGrid_coordinate_bounds b (fun _=>a) hh x i
    have hi:=H i
    constructor
    · by_contra! hneg
      have H':(orthGridCode b (fun _=>a) h x i:ℝ)+1≤0:=by exact_mod_cast (show orthGridCode b (fun _=>a) h x i+1≤(0:ℤ) by omega)
      linarith [mul_nonpos_of_nonpos_of_nonneg H' hh.le,Hb.2,hi.1]
    · by_contra! hneg
      have H':(N:ℝ)≤(orthGridCode b (fun _=>a) h x i:ℝ):=by exact_mod_cast hneg
      linarith [mul_le_mul_of_nonneg_right H' hh.le,Hb.1,hi.2]

def finiteGridLabel {d:ℕ}(N:ℕ)(z:Lattice d):Option (Fin d→Fin N):=
  if H:codeGridInside N z then some (fun i=>⟨(z i).toNat,by
    have hi:=H i
    have he:((z i).toNat:ℤ)=z i:=Int.toNat_of_nonneg hi.1
    exact_mod_cast (show ((z i).toNat:ℤ)<(N:ℤ) by rw [he];exact hi.2)⟩)
  else none

def finiteGridEmbed {d N:ℕ}:Option (Fin d→Fin N)→Option (Lattice d):=
  Option.map fun i j=>(i j).val

lemma finiteGridEmbed_inj {d N:ℕ}:Function.Injective (finiteGridEmbed (d:=d) (N:=N)):=by
  intro x y H
  cases x <;> cases y <;> simp [finiteGridEmbed] at H ⊢
  funext i
  apply Fin.ext
  exact_mod_cast congrFun H i

lemma finiteGridEmbed_truncation {d:ℕ}(N:ℕ)(z:Lattice d):
    finiteGridEmbed (finiteGridLabel N z)=truncationLabel (codeGridInside N) z:=by
  unfold finiteGridLabel truncationLabel
  by_cases H:codeGridInside N z
  · simp only [H,dif_pos,if_true,finiteGridEmbed,Option.map_some]
    congr 1
    funext i
    exact Int.toNat_of_nonneg (H i).1
  · simp [H,finiteGridEmbed]

lemma gridCode_iff_finiteCell {d N:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)(x:E)(i:Fin d→Fin N):
    x∈rectGridCell b a h i↔orthGridCode b (fun _=>a) h x=(fun j=>(i j).val: Lattice d):=by
  constructor
  · intro H
    funext j
    have hi:=H j
    change a+((i j).val:ℝ)*h≤basisCoord b j x∧basisCoord b j x<a+((i j).val+1:ℝ)*h at hi
    change ⌊(basisCoord b j x-a)/h⌋=(i j).val
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨(le_div_iff₀ hh).mpr (by linarith [hi.1]),(div_lt_iff₀ hh).mpr (by linarith [hi.2])⟩
  · intro H j
    have Hb:=orthGrid_coordinate_bounds b (fun _=>a) hh x j
    rw [H] at Hb
    simpa [lineGridCell] using Hb

lemma finiteGridLabel_cell {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)(N:ℕ)(x:E)
    (i:Option (Fin d→Fin N)):
    x∈(rectGridPartition b a hh N).cell i↔finiteGridLabel N (orthGridCode b (fun _=>a) h x)=i:=by
  let z:=orthGridCode b (fun _=>a) h x
  cases i with
  |none=>
    change x∉rectGridBox b a h N↔finiteGridLabel N z=none
    rw [←code_inside_iff_box b a hh N]
    unfold finiteGridLabel
    by_cases H:codeGridInside N z <;> simp [H,z]
  |some i=>
    change x∈rectGridCell b a h i↔finiteGridLabel N z=some i
    rw [gridCode_iff_finiteCell b a hh x i]
    constructor
    · intro H
      have H':codeGridInside N z:=by
        unfold z
        rw [H]
        intro j
        exact ⟨by positivity,by change ((i j).val:ℤ)<(N:ℤ);exact_mod_cast (i j).isLt⟩
      unfold finiteGridLabel
      rw [dif_pos H']
      congr 1
      funext j
      apply Fin.ext
      change (z j).toNat=(i j).val
      simp [z,H]
    · intro H
      have H':codeGridInside N z:=by
        by_contra hn
        rw [finiteGridLabel,dif_neg hn] at H
        cases H
      have he:=congrArg finiteGridEmbed H
      rw [finiteGridEmbed_truncation,show truncationLabel (codeGridInside N) z=some z from if_pos H'] at he
      exact Option.some.inj he

lemma finite_grid_entropy_as_truncation {d:ℕ}(P:FinProbability E)(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)(N:ℕ):
    cellEntropy P.law (rectGridPartition b a hh N)=
      partitionEntropy P.points P.weights (truncationLabel (codeGridInside N)∘orthGridCode b (fun _=>a) h):=by
  rw [finiteLaw_cellEntropy P (rectGridPartition b a hh N) (finiteGridLabel N∘orthGridCode b (fun _=>a) h)
    (fun x _ i=>finiteGridLabel_cell b a hh N x i)]
  rw [←partitionEntropy_inj _ _ _ finiteGridEmbed finiteGridEmbed_inj]
  congr 1
  funext x
  exact finiteGridEmbed_truncation N _

lemma partitionEntropy_compose {U V W:Type*}(S:Finset U)(w:U→ℝ)(f:U→V)(g:V→W):
    partitionEntropy (S.image f) (pushWeight S w f) g=partitionEntropy S w (g∘f):=by
  unfold partitionEntropy
  rw [Finset.image_image,show pushWeight (S.image f) (pushWeight S w f) g=pushWeight S w (g∘f) from funext (pushWeight_comp S w f g)]

/-- Actual full-grid entropy increment dominates the aligned
bounded-grid increment, with no tail-entropy loss on the
unbounded outside cell. -/
theorem orthGrid_trunc_increment {d:ℕ}(P:FinProbability E)(b:OrthonormalBasis (Fin d) ℝ E)(a:ℝ){h:ℝ}(hh:0<h)(N M:ℕ)(hM:0<M):
    cellEntropy P.law (rectGridPartition b a (h:=h/M) (by positivity) (N*M))-
      cellEntropy P.law (rectGridPartition b a hh N)≤
      orthGridEntropy P b (fun _=>a) (h/M)-orthGridEntropy P b (fun _=>a) h:=by
  let f:=orthGridCode b (fun _=>a) (h/M)
  let g:=codeGridParent (d:=d) M
  let T:=P.points.image f
  let w:=pushWeight P.points P.weights f
  have hg:g∘f=orthGridCode b (fun _=>a) h:=funext fun x=>(orthGrid_parent_code b (fun _=>a) hh M hM x).symm
  have hPQ:∀z∈T,codeGridInside (N*M) z↔codeGridInside N (g z):=by
    intro z hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    change codeGridInside (N*M) (orthGridCode b (fun _=>a) (h/M) x)↔codeGridInside N ((g∘f) x)
    rw [hg,code_inside_iff_box b a (by positivity),code_inside_iff_box b a hh]
    have he:((N*M:ℕ):ℝ)*(h/M)=N*h:=by push_cast;field_simp <;> ring
    have he':rectGridBox b a (h/M) (N*M)=rectGridBox b a h N:=by unfold rectGridBox;rw [he]
    rw [he']
  have H:=shannon_truncated_increment_le T w g (fun z hz=>pushWeight_nonneg _ _ _ P.nonneg z)
    (codeGridInside (N*M)) (codeGridInside N) hPQ
  rw [finite_grid_entropy_as_truncation P b a (by positivity),finite_grid_entropy_as_truncation P b a hh]
  change partitionEntropy T w (truncationLabel (codeGridInside (N*M)))-
    partitionEntropy (T.image g) (pushWeight T w g) (truncationLabel (codeGridInside N))≤
    shannon T w-partitionEntropy T w g at H
  rw [partitionEntropy_compose T w g (truncationLabel (codeGridInside N))] at H
  unfold T w at H
  rw [partitionEntropy_compose,partitionEntropy_compose,partitionEntropy_compose,Function.comp_assoc,hg] at H
  exact H

end
end R339.CSWZ

end

/-! ## R339.CSWZDependentChoice -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4500000

def neighbors {I:Type*}(A:Finset I)(E:I→I→Prop)(v:I):Finset I:=A.filter fun u=>E u v
def commonNeighbors {I:Type*}(A:Finset I)(E:I→I→Prop)(u v:I):Finset I:=A.filter fun x=>E u x∧E v x
def edges {I:Type*}(A:Finset I)(E:I→I→Prop):Finset (I×I):=(A×ˢA).filter fun p=>E p.1 p.2
def badPairs {I:Type*}(A U:Finset I)(E:I→I→Prop)(l:ℝ):Finset (I×I):=(U×ˢU).filter fun p=>((commonNeighbors A E p.1 p.2).card:ℝ)<l*A.card

lemma edge_sum {I:Type*}(A:Finset I)(E:I→I→Prop):
    (edges A E).card=∑v∈A,(neighbors A E v).card:=by
  let F:=edges A E
  change F.card=_
  have H:F.card=∑v∈A,(F.filter fun p=>p.2=v).card:=Finset.card_eq_sum_card_fiberwise (fun p hp=>(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)
  rw [H]
  apply Finset.sum_congr rfl
  intro v hv
  let T:=F.filter fun p=>p.2=v
  have he:T.image Prod.fst=neighbors A E v:=by
    ext u
    constructor
    · intro h
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨hpF,hEq⟩:=Finset.mem_filter.mp hp
      obtain ⟨hpA,hE⟩:=Finset.mem_filter.mp hpF
      rw [hEq] at hE
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpA).1,hE⟩
    · intro hu
      obtain ⟨huA,huE⟩:=Finset.mem_filter.mp hu
      exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA,hv⟩,huE⟩,rfl⟩,rfl⟩
  have hI:Set.InjOn (Prod.fst:I×I→I) T:=by
    intro p hp q hq h
    exact Prod.ext h ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm)
  rw [←he,Finset.card_image_of_injOn hI]

lemma bad_pair_sum {I:Type*}(A:Finset I)(E:I→I→Prop)(l:ℝ)(hl:0≤l):
    ∑v∈A,((badPairs A (neighbors A E v) E l).card:ℝ)≤l*(A.card:ℝ)^3:=by
  let D:=badPairs A A E l
  have he:∀v:I,(badPairs A (neighbors A E v) E l)=D.filter fun p=>E p.1 v∧E p.2 v:=by
    intro v
    ext p
    simp only [badPairs,neighbors,D,Finset.mem_filter,Finset.mem_product]
    tauto
  simp_rw [he,←Finset.sum_boole]
  rw [Finset.sum_comm]
  calc
    _=∑p∈D,((commonNeighbors A E p.1 p.2).card:ℝ):=by simp only [commonNeighbors];simp_rw [Finset.sum_boole]
    _≤∑p∈D,l*(A.card:ℝ):=Finset.sum_le_sum fun p hp=>(Finset.mem_filter.mp hp).2.le
    _≤∑p∈A×ˢA,l*(A.card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _=>mul_nonneg hl (Nat.cast_nonneg _)
    _=_:=by rw [show A×ˢA=A×ˢA from rfl,Finset.sum_const,Finset.card_product];norm_num [nsmul_eq_mul];ring

/-- A genuine finite dependent random choice bound with explicit
parameters. One neighborhood has size Ω(density*|A|) and the number
of bad ordered pairs is at most |U|²/32. -/
theorem choose_dense_neighborhood {I:Type*}(A:Finset I)(hA:A.Nonempty)(E:I→I→Prop)
    {θ:ℝ}(hθ:0<θ)(hθ1:θ≤1)(hEdges:θ*(A.card:ℝ)^2≤(edges A E).card):
    ∃v∈A,let U:=neighbors A E v
      θ*(A.card:ℝ)/2≤(U.card:ℝ)∧
      ((badPairs A U E (θ^2/64)).card:ℝ)≤(U.card:ℝ)^2/32:=by
  let N:ℝ:=A.card
  have hN:0<N:=by unfold N;exact_mod_cast hA.card_pos
  let F:=fun v:I=>((neighbors A E v).card:ℝ)
  let B:=fun v:I=>((badPairs A (neighbors A E v) E (θ^2/64)).card:ℝ)
  have hE:θ*N^2≤∑v∈A,F v:=by simpa [F,N,edge_sum,Nat.cast_sum] using hEdges
  have hCS:(∑v∈A,F v)^2≤N*(∑v∈A,(F v)^2):=by
    simpa [N] using Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) A (fun _=>1) F
  have hSum:θ^2*N^3≤∑v∈A,(F v)^2:=by
    apply le_of_mul_le_mul_left _ hN
    have H:(θ*N^2)^2≤(∑v∈A,F v)^2:=sq_le_sq.mpr (by rwa [abs_of_nonneg (by positivity:0≤θ*N^2),abs_of_nonneg (Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _)])
    nlinarith [H.trans hCS]
  have hBad:∑v∈A,B v≤(θ^2/64)*N^3:=bad_pair_sum A E (θ^2/64) (by positivity)
  let V:=fun v:I=>(F v)^2-32*B v
  have hV:θ^2*N^3/2≤∑v∈A,V v:=by
    unfold V
    rw [Finset.sum_sub_distrib,←Finset.mul_sum]
    linarith
  obtain ⟨v,hv,hMax⟩:=Finset.exists_max_image A V hA
  have hMaxSum:∑u∈A,V u≤N*V v:=by
    exact (Finset.sum_le_sum fun u hu=>hMax u hu).trans_eq (by simp [N])
  have hGood:θ^2*N^2/2≤V v:=le_of_mul_le_mul_left (by nlinarith [hV.trans hMaxSum]) hN
  have hB:0≤B v:=by unfold B;positivity
  have hF:0≤F v:=by unfold F;positivity
  have hs:θ*N/2≤F v:=by
    by_contra! hc
    have H:0≤θ*N/2-F v:=sub_nonneg.mpr hc.le
    have H':0≤θ*N/2+F v:=by positivity
    have hd:=mul_nonneg H H'
    have hθN:0<θ*N:=mul_pos hθ hN
    have he:0<(θ*N)^2:=sq_pos_of_pos hθN
    dsimp [V] at hGood
    nlinarith
  refine ⟨v,hv,hs,?_⟩
  change B v≤(F v)^2/32
  dsimp [V] at hGood
  nlinarith

def goodCore {I:Type*}(A U:Finset I)(E:I→I→Prop)(l:ℝ):Finset I:=
  U.filter fun u=>((U.filter fun v=>((commonNeighbors A E u v).card:ℝ)<l*A.card).card:ℝ)≤(U.card:ℝ)/4

lemma bad_degree_sum {I:Type*}(A U:Finset I)(E:I→I→Prop)(l:ℝ):
    (badPairs A U E l).card=∑u∈U,(U.filter fun v=>((commonNeighbors A E u v).card:ℝ)<l*A.card).card:=by
  let b:=fun u v:I=>((commonNeighbors A E u v).card:ℝ)<l*A.card
  have h:(badPairs A U E l)=(U.biUnion fun u=>(U.filter (b u)).image (Prod.mk u)):=by
    ext p
    simp only [badPairs,Finset.mem_filter,Finset.mem_product,Finset.mem_biUnion,Finset.mem_image,b]
    constructor
    · intro hp
      exact ⟨p.1,hp.1.1,p.2,⟨hp.1.2,hp.2⟩,by simp⟩
    · rintro ⟨u,hu,v,hv,rfl⟩
      exact ⟨⟨hu,hv.1⟩,hv.2⟩
  rw [h,Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro u hu
    exact Finset.card_image_of_injective _ (Prod.mk_right_injective u)
  · intro u hu v hv hne
    unfold Function.onFun
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨y,hy,he⟩:=Finset.mem_image.mp hq
    exact hne (congrArg Prod.fst he).symm

lemma commonNeighbors_comm {I:Type*}(A:Finset I)(E:I→I→Prop)(u v:I):
    commonNeighbors A E u v=commonNeighbors A E v u:=by ext x;simp [commonNeighbors,and_comm,and_left_comm]

/-- Pruning high bad degree vertices keeps seven eighths of the
chosen neighborhood. Each pair in the core has a large set of
intermediate vertices with large common-neighbor counts to both. -/
theorem prune_dense_neighborhood {I:Type*}(A U:Finset I)(hU:U.Nonempty)(E:I→I→Prop)(l:ℝ)
    (hBad:((badPairs A U E l).card:ℝ)≤(U.card:ℝ)^2/32):
    let V:=goodCore A U E l
    V⊆U∧(7/8:ℝ)*(U.card:ℝ)≤V.card∧
      ∀a∈V,∀b∈V,(U.card:ℝ)/2≤((U.filter fun x=>l*A.card≤(commonNeighbors A E a x).card∧l*A.card≤(commonNeighbors A E b x).card).card:ℝ):=by
  dsimp
  let V:=goodCore A U E l
  let F:=fun u:I=>U.filter fun x=>((commonNeighbors A E u x).card:ℝ)<l*A.card
  have hV:V⊆U:=Finset.filter_subset _ _
  have hUpos:0<(U.card:ℝ):=by exact_mod_cast hU.card_pos
  have hSum:∑u∈U,((F u).card:ℝ)≤(U.card:ℝ)^2/32:=by
    simpa [F,bad_degree_sum,Nat.cast_sum] using hBad
  have hBadV:(((U\V).card:ℝ))≤(U.card:ℝ)/8:=by
    apply le_of_mul_le_mul_right _ hUpos
    have H:(U\V).card*(U.card:ℝ)/4≤∑u∈U,((F u).card:ℝ):=by
      calc
        _=∑u∈U\V,(U.card:ℝ)/4:=by simp;ring
        _≤∑u∈U\V,((F u).card:ℝ):=by
          apply Finset.sum_le_sum
          intro u hu
          have H:¬((F u).card:ℝ)≤(U.card:ℝ)/4:=fun h=>(Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1,h⟩)
          exact (not_le.mp H).le
        _≤_:=Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _=>Nat.cast_nonneg _
    linarith [H.trans hSum]
  have hCard:((U\V).card:ℝ)+(V.card:ℝ)=(U.card:ℝ):=by exact_mod_cast Finset.card_sdiff_add_card_eq_card hV
  refine ⟨hV,by linarith,?_⟩
  intro a ha b hb
  let W:=U.filter fun x=>l*(A.card:ℝ)≤(commonNeighbors A E a x).card∧l*(A.card:ℝ)≤(commonNeighbors A E b x).card
  have hSub:U\W⊆F a∪F b:=by
    intro x hx
    obtain ⟨hxU,hxW⟩:=Finset.mem_sdiff.mp hx
    have H:¬(l*(A.card:ℝ)≤(commonNeighbors A E a x).card∧l*(A.card:ℝ)≤(commonNeighbors A E b x).card):=fun h=>hxW (Finset.mem_filter.mpr ⟨hxU,h⟩)
    push_neg at H
    by_cases h:l*(A.card:ℝ)≤(commonNeighbors A E a x).card
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxU,H h⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxU,not_le.mp h⟩)
  have hBadW:((U\W).card:ℝ)≤(F a).card+(F b).card:=by exact_mod_cast (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  have hA:((F a).card:ℝ)≤(U.card:ℝ)/4:=(Finset.mem_filter.mp ha).2
  have hB:((F b).card:ℝ)≤(U.card:ℝ)/4:=(Finset.mem_filter.mp hb).2
  have hCardW:((U\W).card:ℝ)+(W.card:ℝ)=(U.card:ℝ):=by exact_mod_cast Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  change (U.card:ℝ)/2≤(W.card:ℝ)
  linarith
end
end R339.CSWZ

end

/-! ## R339.CSWZSymmetryEnergy -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 3500000

def diffRep {G:Type*}[AddCommGroup G](A:Finset G)(s:G):Finset G:=
  A.filter fun a=>a+s∈A
def symmetrySet {G:Type*}[AddCommGroup G](A:Finset G)(τ:ℝ):Finset G:=
  (A-A).filter fun s=>τ*(A.card:ℝ)≤(diffRep A s).card

lemma diffRep_le {G:Type*}[AddCommGroup G](A:Finset G)(s:G):(diffRep A s).card≤A.card:=Finset.card_filter_le _ _
lemma diffRep_mem_diff {G:Type*}[AddCommGroup G]{A:Finset G}{s:G}(h:(diffRep A s).Nonempty):s∈A-A:=by
  obtain ⟨a,ha⟩:=h
  obtain ⟨h1,h2⟩:=Finset.mem_filter.mp ha
  exact Finset.mem_sub.mpr ⟨a+s,h2,a,h1,by abel⟩

lemma symm_iff {G:Type*}[AddCommGroup G]{A:Finset G}(hA:A.Nonempty){τ:ℝ}(hτ:0<τ){s:G}:
    s∈symmetrySet A τ↔τ*(A.card:ℝ)≤(diffRep A s).card:=by
  constructor
  · exact fun h=>(Finset.mem_filter.mp h).2
  · intro h
    have hpos:0<((diffRep A s).card:ℝ):=(mul_pos hτ (by exact_mod_cast hA.card_pos)).trans_le h
    exact Finset.mem_filter.mpr ⟨diffRep_mem_diff (Finset.card_pos.mp (by exact_mod_cast hpos)),h⟩

lemma diffRep_total {G:Type*}[AddCommGroup G](A:Finset G):
    ∑s∈A-A,(diffRep A s).card=A.card^2:=by
  let f:=fun p:G×G=>p.1-p.2
  have hIm:(A.product A).image f=A-A:=by
    ext x
    simp only [Finset.mem_image,Finset.mem_product,Finset.mem_sub]
    exact ⟨fun ⟨p,hp,he⟩=>⟨p.1,(Finset.mem_product.mp hp).1,p.2,(Finset.mem_product.mp hp).2,he⟩,fun ⟨a,ha,b,hb,he⟩=>⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,he⟩⟩
  have H: (A.product A).card=∑s∈A-A,((A.product A).filter fun p=>f p=s).card:=Finset.card_eq_sum_card_fiberwise (fun p hp=>hIm ▸ Finset.mem_image_of_mem f hp)
  have hEq:∀s,((A.product A).filter fun p=>f p=s).card=(diffRep A s).card:=by
    intro s
    have he:((A.product A).filter fun p=>f p=s).image Prod.snd=diffRep A s:=by
      ext b
      constructor
      · intro h
        obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp h
        obtain ⟨hpA,hEq⟩:=Finset.mem_filter.mp hp
        have he:p.2+s=p.1:=by dsimp [f] at hEq;rw [←hEq];abel
        exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpA).2,he.symm ▸ (Finset.mem_product.mp hpA).1⟩
      · intro hb
        obtain ⟨hbA,hbS⟩:=Finset.mem_filter.mp hb
        exact Finset.mem_image.mpr ⟨(b+s,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbS,hbA⟩,by dsimp [f];abel⟩,rfl⟩
    have hInj:Set.InjOn (Prod.snd:G×G→G) ((A.product A).filter fun p=>f p=s):=by
      intro p hp q hq h
      have hp' :=(Finset.mem_filter.mp hp).2
      have hq':=(Finset.mem_filter.mp hq).2
      apply Prod.ext _ h
      dsimp [f] at hp' hq'
      rw [←sub_add_cancel p.1 p.2,hp',←sub_add_cancel q.1 q.2,hq',h]
    rw [←he,Finset.card_image_of_injOn hInj]
  rw [show A.product A=A×ˢA from rfl,Finset.card_product] at H
  rw [pow_two]
  exact (Finset.sum_congr rfl fun s _=>(hEq s).symm).trans H.symm

lemma symmetry_card_bound {G:Type*}[AddCommGroup G](A:Finset G)(hA:A.Nonempty){τ:ℝ}(hτ:0<τ):
    (symmetrySet A τ).card*τ≤(A.card:ℝ):=by
  have hApos:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  apply le_of_mul_le_mul_right _ hApos
  calc
    _=∑s∈symmetrySet A τ,τ*(A.card:ℝ):=by simp;ring
    _≤∑s∈symmetrySet A τ,((diffRep A s).card:ℝ):=Finset.sum_le_sum fun s hs=>(Finset.mem_filter.mp hs).2
    _≤∑s∈A-A,((diffRep A s).card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _=>Nat.cast_nonneg _
    _=(A.card:ℝ)*(A.card:ℝ):=by exact_mod_cast (diffRep_total A).trans (pow_two A.card)

/-- Joint witness counts from true common-neighbour fibres, and
the Cauchy–Schwarz lower bound. This is the actual combinatorial
symmetry step used by the asymmetric BSG proof. -/
def commonRep {G:Type*}[AddCommGroup G](A:Finset G)(s t:G):Finset G:=
  A.filter fun a=>a+s∈A∧a+t∈A

lemma common_le_diff {G:Type*}[AddCommGroup G](A:Finset G)(s t:G):
    (commonRep A s t).card≤(diffRep A (s-t)).card:=by
  have hSub:(commonRep A s t).image (fun a=>a+t)⊆diffRep A (s-t):=by
    intro b hb
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hb
    obtain ⟨haA,h1,h2⟩:=Finset.mem_filter.mp ha
    have he:a+t+(s-t)=a+s:=by abel
    exact Finset.mem_filter.mpr ⟨h2,he.symm ▸ h1⟩
  rw [←Finset.card_image_of_injective _ (add_left_injective t)]
  exact Finset.card_le_card hSub

lemma common_le {G:Type*}[AddCommGroup G](A:Finset G)(s t:G):(commonRep A s t).card≤A.card:=Finset.card_filter_le _ _

lemma common_sum_squares {G:Type*}[AddCommGroup G](A S:Finset G):
    ∑p∈S.product S,((commonRep A p.1 p.2).card:ℝ)=
      ∑a∈A,(((S.filter fun s=>a+s∈A).card:ℝ)^2):=by
  have hEq:∀s t:G,((commonRep A s t).card:ℝ)=∑a∈A, if a+s∈A then if a+t∈A then (1:ℝ) else 0 else 0:=by
    intro s t
    rw [show (fun a:G=>if a+s∈A then if a+t∈A then (1:ℝ) else 0 else 0)=(fun a=>if a+s∈A∧a+t∈A then (1:ℝ) else 0) by funext a;by_cases h:a+s∈A <;> by_cases h':a+t∈A <;> simp [h,h'],Finset.sum_boole]
    rfl
  rw [show S.product S=S×ˢS from rfl,Finset.sum_product]
  simp_rw [hEq,Finset.sum_comm (s:=S) (t:=A)]
  apply Finset.sum_congr rfl
  intro a ha
  have h1:(∑s∈S,if a+s∈A then (1:ℝ) else 0)=((S.filter fun s=>a+s∈A).card:ℝ):=by rw [Finset.sum_boole]
  rw [←h1,pow_two,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  by_cases h:a+x∈A <;> by_cases h':a+y∈A <;> simp [h,h']

lemma neighbor_sum {G:Type*}[AddCommGroup G](A S:Finset G):
    ∑a∈A,((S.filter fun s=>a+s∈A).card:ℝ)=∑s∈S,((diffRep A s).card:ℝ):=by
  simp only [diffRep]
  simp_rw [←Finset.sum_boole]
  rw [Finset.sum_comm]

/-- Ben Green's symmetry set lemma (the actual finite proof, with
Cauchy-Schwarz and popularity counting). -/
theorem symmetry_popular_differences {G:Type*}[AddCommGroup G](A S:Finset G)(hA:A.Nonempty)
    {τ:ℝ}(hτ:0<τ)(hS:S⊆symmetrySet A τ):
    (τ^2/2)*(S.card:ℝ)^2≤(((S.product S).filter fun p=>p.1-p.2∈symmetrySet A (τ^2/2)).card:ℝ):=by
  let F:=fun a:G=>((S.filter fun s=>a+s∈A).card:ℝ)
  have hApos:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  have hSum:τ*(A.card:ℝ)*(S.card:ℝ)≤∑a∈A,F a:=by
    rw [neighbor_sum]
    calc
      _=∑s∈S,τ*(A.card:ℝ):=by simp;ring
      _≤_:=Finset.sum_le_sum fun s hs=>(symm_iff hA hτ).mp (hS hs)
  have hCS:(∑a∈A,F a)^2≤(A.card:ℝ)*(∑a∈A,(F a)^2):=by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq (R:=ℝ) A (fun _=>1) F
  have hLower:τ^2*(A.card:ℝ)*(S.card:ℝ)^2≤∑p∈S.product S,((commonRep A p.1 p.2).card:ℝ):=by
    rw [common_sum_squares]
    apply le_of_mul_le_mul_right _ hApos
    have h0:0≤τ*(A.card:ℝ)*(S.card:ℝ):=by positivity
    have H:(τ*(A.card:ℝ)*(S.card:ℝ))^2≤(∑a∈A,F a)^2:=by
      exact sq_le_sq.mpr (by rwa [abs_of_nonneg h0,abs_of_nonneg (Finset.sum_nonneg fun _ _=>Nat.cast_nonneg _)])
    nlinarith [H.trans hCS]
  let T:= (S.product S).filter fun p=>p.1-p.2∈symmetrySet A (τ^2/2)
  have hT:T⊆S.product S:=Finset.filter_subset _ _
  have hU:∑p∈S.product S,((commonRep A p.1 p.2).card:ℝ)≤
      (A.card:ℝ)*(T.card:ℝ)+(τ^2/2)*(A.card:ℝ)*(S.card:ℝ)^2:=by
    have he:∑p∈S.product S,((commonRep A p.1 p.2).card:ℝ)=
        (∑p∈T,((commonRep A p.1 p.2).card:ℝ))+∑p∈(S.product S)\T,((commonRep A p.1 p.2).card:ℝ):=by
      rw [add_comm,Finset.sum_sdiff hT]
    rw [he]
    apply add_le_add
    · calc
        _≤∑p∈T,(A.card:ℝ):=Finset.sum_le_sum fun p _=>by exact_mod_cast common_le A p.1 p.2
        _=_:=by simp;ring
    · calc
        _≤∑p∈(S.product S)\T,(τ^2/2)*(A.card:ℝ):=by
          apply Finset.sum_le_sum
          intro p hp
          have hnot:p.1-p.2∉symmetrySet A (τ^2/2):=fun h=>(Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,h⟩)
          have hbad:=not_le.mp (mt (symm_iff hA (by positivity:0<τ^2/2)).mpr hnot)
          exact (show ((commonRep A p.1 p.2).card:ℝ)≤(diffRep A (p.1-p.2)).card by exact_mod_cast common_le_diff A p.1 p.2).trans hbad.le
        _≤∑p∈S.product S,(τ^2/2)*(A.card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _=>by positivity
        _=_:=by simp [Finset.card_product];ring
  apply le_of_mul_le_mul_right _ hApos
  change (τ^2/2)*(S.card:ℝ)^2*(A.card:ℝ)≤(T.card:ℝ)*(A.card:ℝ)
  linarith [hLower.trans hU]
end
end R339.CSWZ

end

/-! ## R339.CSWZEnergyPopular -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise Combinatorics.Additive
noncomputable section
set_option maxHeartbeats 4000000

lemma addEnergy_diff_sum {G:Type*}[AddCommGroup G](A B:Finset G):
    Finset.addEnergy A B=∑p∈B×ˢB,(diffRep A (p.1-p.2)).card:=by
  let T:=((A×ˢA)×ˢ(B×ˢB)).filter fun x:(G×G)×G×G=>x.1.1+x.2.1=x.1.2+x.2.2
  change T.card=_
  rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.snd) (t:=B×ˢB) (fun p hp=>(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2)]
  apply Finset.sum_congr rfl
  intro p hp
  let F:=T.filter fun z=>z.2=p
  have hIm:F.image (fun z=>z.1.1)=diffRep A (p.1-p.2):=by
    ext a
    constructor
    · intro ha
      obtain ⟨⟨⟨a,b⟩,c,d⟩,hz,rfl⟩:=Finset.mem_image.mp ha
      obtain ⟨hzT,hcd⟩:=Finset.mem_filter.mp hz
      obtain ⟨hProd,hEq⟩:=Finset.mem_filter.mp hzT
      obtain ⟨haA,hbA⟩:=Finset.mem_product.mp (Finset.mem_product.mp hProd).1
      have H:a+(p.1-p.2)=b:=by
        change (c,d)=p at hcd
        rw [←hcd]
        change a+c=b+d at hEq
        calc
          _=(a+c)-d:=by abel
          _=(b+d)-d:=congrArg (fun z:G=>z-d) hEq
          _=b:=by abel
      exact Finset.mem_filter.mpr ⟨haA,H.symm ▸ hbA⟩
    · intro ha
      obtain ⟨haA,haB⟩:=Finset.mem_filter.mp ha
      refine Finset.mem_image.mpr ⟨((a,a+(p.1-p.2)),p),Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨haA,haB⟩,hp⟩,?_⟩,rfl⟩,rfl⟩
      change a+p.1=(a+(p.1-p.2))+p.2
      abel
  have hInj:Set.InjOn (fun z:(G×G)×G×G=>z.1.1) F:=by
    intro x hx y hy he
    have hxP: x.2=p:=(Finset.mem_filter.mp hx).2
    have hyP:y.2=p:=(Finset.mem_filter.mp hy).2
    have hxE:= (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hyE:= (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2
    apply Prod.ext _ (hxP.trans hyP.symm)
    refine Prod.ext he ?_
    change x.1.1=y.1.1 at he
    change x.1.1+x.2.1=x.1.2+x.2.2 at hxE
    change y.1.1+y.2.1=y.1.2+y.2.2 at hyE
    rw [hxP,he,←hyP,hyE] at hxE
    exact add_right_cancel hxE.symm
  rw [←hIm,Finset.card_image_of_injOn hInj]

theorem energy_popular_pairs {G:Type*}[AddCommGroup G](A B:Finset G)(hA:A.Nonempty)
    {τ:ℝ}(hτ:0<τ)(hE:τ*(A.card:ℝ)*(B.card:ℝ)^2≤Finset.addEnergy A B):
    (τ/2)*(B.card:ℝ)^2≤(((B×ˢB).filter fun p=>p.1-p.2∈symmetrySet A (τ/2)).card:ℝ):=by
  let T:=(B×ˢB).filter fun p=>p.1-p.2∈symmetrySet A (τ/2)
  have hApos:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  have hT:T⊆B×ˢB:=Finset.filter_subset _ _
  have hUp:(Finset.addEnergy A B:ℝ)≤(A.card:ℝ)*(T.card:ℝ)+(τ/2)*(A.card:ℝ)*(B.card:ℝ)^2:=by
    rw [addEnergy_diff_sum,Nat.cast_sum,←Finset.sum_sdiff hT]
    rw [add_comm]
    apply add_le_add
    · calc
        _≤∑p∈T,(A.card:ℝ):=Finset.sum_le_sum fun p _=>by exact_mod_cast diffRep_le A (p.1-p.2)
        _=_:=by simp;ring
    · calc
        _≤∑p∈(B×ˢB)\T,(τ/2)*(A.card:ℝ):=by
          apply Finset.sum_le_sum
          intro p hp
          have hnot:p.1-p.2∉symmetrySet A (τ/2):=fun h=>(Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1,h⟩)
          exact (not_le.mp (mt (symm_iff hA (by positivity:0<τ/2)).mpr hnot)).le
        _≤∑p∈B×ˢB,(τ/2)*(A.card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _=>by positivity
        _=_:=by simp [Finset.card_product];ring
  apply le_of_mul_le_mul_right _ hApos
  change τ/2*(B.card:ℝ)^2*(A.card:ℝ)≤(T.card:ℝ)*(A.card:ℝ)
  linarith [hE.trans hUp]

end
end R339.CSWZ

end

/-! ## R339.CSWZBSGPaths -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4500000

def fourPath {I:Type*}(A U:Finset I)(E:I→I→Prop)(a b:I):Finset (I×I×I):=
  U.biUnion fun x=>((commonNeighbors A E a x)×ˢ(commonNeighbors A E b x)).image (Prod.mk x)

lemma fourPath_card {I:Type*}(A U:Finset I)(E:I→I→Prop)(a b:I):
    (fourPath A U E a b).card=∑x∈U,(commonNeighbors A E a x).card*(commonNeighbors A E b x).card:=by
  unfold fourPath
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun x hx=>by rw [Finset.card_image_of_injective _ (Prod.mk_right_injective x),Finset.card_product]
  · intro x hx y hy hne
    unfold Function.onFun
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨v,hv,he⟩:=Finset.mem_image.mp hq
    exact hne (congrArg Prod.fst he).symm

lemma fourPath_lower {I:Type*}(A U:Finset I)(E:I→I→Prop)(a b:I){l:ℝ}(hl:0≤l)
    (h: (U.card:ℝ)/2≤((U.filter fun x=>l*(A.card:ℝ)≤(commonNeighbors A E a x).card∧l*(A.card:ℝ)≤(commonNeighbors A E b x).card).card:ℝ)):
    (U.card:ℝ)/2*(l*(A.card:ℝ))^2≤(fourPath A U E a b).card:=by
  let W:=U.filter fun x=>l*(A.card:ℝ)≤(commonNeighbors A E a x).card∧l*(A.card:ℝ)≤(commonNeighbors A E b x).card
  have h0:0≤l*(A.card:ℝ):=mul_nonneg hl (Nat.cast_nonneg _)
  rw [fourPath_card,Nat.cast_sum]
  calc
    _≤(W.card:ℝ)*(l*(A.card:ℝ))^2:=mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _=∑x∈W,(l*(A.card:ℝ))^2:=by simp
    _≤∑x∈W,(((commonNeighbors A E a x).card*(commonNeighbors A E b x).card:ℕ):ℝ):=by
      apply Finset.sum_le_sum
      intro x hx
      push_cast
      rw [pow_two]
      exact mul_le_mul (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2 h0 (Nat.cast_nonneg _)
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _=>Nat.cast_nonneg _

def diffQuad {G:Type*}[AddCommGroup G](D:Finset G):Finset (G×G×G×G):=
  D×ˢD×ˢD×ˢD
def diffQuadVal {G:Type*}[AddCommGroup G](p:G×G×G×G):G:=p.1-p.2.1+p.2.2.1-p.2.2.2
def diffQuadFiber {G:Type*}[AddCommGroup G](D:Finset G)(z:G):Finset (G×G×G×G):=
  (diffQuad D).filter fun p=>diffQuadVal p=z

lemma common_unpack {I:Type*}(A:Finset I)(E:I→I→Prop)(a x u:I)(h:u∈commonNeighbors A E a x):u∈A∧E a u∧E x u:=Finset.mem_filter.mp h

lemma paths_le_diffQuad {G:Type*}[AddCommGroup G](A U D:Finset G)(a b:G):
    (fourPath A U (fun x y=>x-y∈D) a b).card≤(diffQuadFiber D (a-b)).card:=by
  classical
  let f:=fun p:G×G×G=>(a-p.2.1,p.1-p.2.1,p.1-p.2.2,b-p.2.2)
  have hf:Function.Injective f:=by
    intro x y h
    have h1: a-x.2.1=a-y.2.1:=congrArg Prod.fst h
    have h2:x.2.1=y.2.1:=sub_right_inj.mp h1
    have h3:x.1-x.2.1=y.1-y.2.1:=congrArg (fun p:G×G×G×G=>p.2.1) h
    rw [h2] at h3
    have h4:x.1=y.1:=sub_left_inj.mp h3
    have h5:b-x.2.2=b-y.2.2:=congrArg (fun p:G×G×G×G=>p.2.2.2) h
    exact Prod.ext h4 (Prod.ext h2 (sub_right_inj.mp h5))
  have hSub:(fourPath A U (fun x y=>x-y∈D) a b).image f⊆diffQuadFiber D (a-b):=by
    intro p hp
    obtain ⟨⟨x,u,v⟩,hq,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨x',hx',hp⟩:=Finset.mem_biUnion.mp hq
    obtain ⟨⟨u',v'⟩,huv,he⟩:=Finset.mem_image.mp hp
    have h1:x'=x:=congrArg Prod.fst he
    have h2:u'=u:=congrArg (fun p:G×G×G=>p.2.1) he
    have h3:v'=v:=congrArg (fun p:G×G×G=>p.2.2) he
    subst x';subst u';subst v'
    obtain ⟨hu,hv⟩:=Finset.mem_product.mp huv
    obtain ⟨huA,hau,hxu⟩:=common_unpack A (fun x y=>x-y∈D) a x u hu
    obtain ⟨hvA,hbv,hxv⟩:=common_unpack A (fun x y=>x-y∈D) b x v hv
    apply Finset.mem_filter.mpr
    refine ⟨?_,?_⟩
    · exact Finset.mem_product.mpr ⟨hau,Finset.mem_product.mpr ⟨hxu,Finset.mem_product.mpr ⟨hxv,hbv⟩⟩⟩
    · unfold f diffQuadVal
      dsimp
      abel
  rw [←Finset.card_image_of_injective _ hf]
  exact Finset.card_le_card hSub

/-- General difference-set BSG path receiver. The actual path
quadruples lie in the popular difference set to the fourth
Cartesian power, with distinct endpoint differences disjoint. -/
theorem four_path_difference_bound {G:Type*}[AddCommGroup G](A U D V:Finset G){L:ℝ}
    (hL:∀a∈V,∀b∈V,L≤(fourPath A U (fun x y=>x-y∈D) a b).card):
    L*((V-V).card:ℝ)≤(D.card:ℝ)^4:=by
  have H:∀z∈V-V,L≤(diffQuadFiber D z).card:=by
    intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_sub.mp hz
    exact (hL a ha b hb).trans (by exact_mod_cast paths_le_diffQuad A U D a b)
  calc
    _=∑z∈V-V,L:=by simp;ring
    _≤∑z∈V-V,((diffQuadFiber D z).card:ℝ):=Finset.sum_le_sum H
    _≤(D.card:ℝ)^4:=by
      -- Same fiber bound over arbitrary target finset.
      have he:∑z∈V-V,(diffQuadFiber D z).card=((V-V).biUnion (diffQuadFiber D)).card:=by
        rw [Finset.card_biUnion]
        intro x hx y hy hne
        unfold Function.onFun
        rw [Finset.disjoint_left]
        intro p hp hq
        exact hne ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
      have hSub:(V-V).biUnion (diffQuadFiber D)⊆diffQuad D:=by
        intro p hp
        obtain ⟨q,hq,hpq⟩:=Finset.mem_biUnion.mp hp
        exact (Finset.mem_filter.mp hpq).1
      have hNat:∑z∈V-V,(diffQuadFiber D z).card≤D.card^4:=by rw [he];exact (Finset.card_le_card hSub).trans_eq (by simp [diffQuad,Finset.card_product,pow_succ,Nat.mul_comm,Nat.mul_left_comm])
      exact_mod_cast hNat
end
end R339.CSWZ

end

/-! ## R339.CSWZSymmetricBSG -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4000000

/-- Exact fully finite Balog–Szemerédi–Gowers: a large energy set
contains an actual large subset with small difference set. Our
explicit constants come from length-four path multiplicity; no
external BSG theorem is used. -/
theorem symmetric_BSG {G:Type*}[AddCommGroup G](A:Finset G)(hA:A.Nonempty)
    {θ:ℝ}(hθ:0<θ)(hθ1:θ≤1)
    (hE:2*θ*(A.card:ℝ)^3≤(Finset.addEnergy A A:ℝ)):
    ∃V⊆A,V.Nonempty∧θ*(A.card:ℝ)/4≤V.card∧
      ((V-V).card:ℝ)≤16384*θ^(-9:ℤ)*(A.card:ℝ):=by
  let N:ℝ:=A.card
  let D:=symmetrySet A θ
  let E:=fun a b:G=>a-b∈D
  have hN:0<N:=by unfold N;exact_mod_cast hA.card_pos
  have hD:((D.card:ℝ))*θ≤N:=symmetry_card_bound A hA hθ
  have hEdges:θ*N^2≤(edges A E).card:=by
    have H:=energy_popular_pairs A A hA (show 0<2*θ by positivity) (show 2*θ*(A.card:ℝ)*(A.card:ℝ)^2≤Finset.addEnergy A A by linarith)
    have he:edges A E=(A×ˢA).filter fun p=>p.1-p.2∈symmetrySet A (2*θ/2):=by
      ext p
      simp only [edges,E,D,Finset.mem_filter,show 2*θ/2=θ by ring]
    rw [he]
    simpa [N,show 2*θ/2=θ by ring] using H
  obtain ⟨v,hv,hUlow,hBad⟩:=choose_dense_neighborhood A hA E hθ hθ1 hEdges
  let U:=neighbors A E v
  let l:=θ^2/64
  have hl:0<l:=by unfold l;positivity
  have hU:U.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (show 0<θ*N/2 by positivity).trans_le hUlow)
  obtain ⟨hVU,hVlow,hCommon⟩:=prune_dense_neighborhood A U hU E l hBad
  let V:=goodCore A U E l
  have hsub:∀(E:G→G→Prop)(v:G),neighbors A E v⊆A:=fun E v=>Finset.filter_subset _ _
  have hVsub:V⊆A:=hVU.trans (hsub E v)
  have hVL:θ*N/4≤(V.card:ℝ):=by nlinarith [hUlow,hVlow]
  have hVN:V.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (show 0<θ*N/4 by positivity).trans_le hVL)
  let L:ℝ:=θ^5*N^3/16384
  have hL:∀a∈V,∀b∈V,L≤(fourPath A U E a b).card:=by
    intro a ha b hb
    have H:=fourPath_lower A U E a b hl.le (hCommon a ha b hb)
    refine le_trans ?_ H
    calc
      L=θ*N/4*(l*N)^2:=by unfold L l;ring
      _≤((U.card:ℝ)/2)*(l*N)^2:=mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hMain:=four_path_difference_bound A U D V hL
  have hD':(D.card:ℝ)≤N/θ:=(le_div_iff₀ hθ).mpr hD
  have hP:L*((V-V).card:ℝ)≤(N/θ)^4:=hMain.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hD' _)
  have hLP:0<L:=by unfold L;positivity
  refine ⟨V,hVsub,hVN,hVL,?_⟩
  apply le_of_mul_le_mul_left _ hLP
  refine hP.trans_eq ?_
  unfold L
  rw [zpow_neg]
  change (N/θ)^4=θ^5*N^3/16384*(16384*(θ^9)⁻¹*N)
  field_simp [hθ.ne'] <;> ring <;> rfl
end
end R339.CSWZ

end

/-! ## R339.CSWZProtectedRefinement -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def fiberSet {I A:Type*}(J:Finset I)(Z:I→A)(y:A):Finset I:=J.filter fun x=>Z x=y

def Protected {I A:Type*}(J T:Finset I)(Z:I→A)(κ:ℝ):Prop:=
  ∀y∈T.image Z,κ*((fiberSet J Z y).card:ℝ)≤(fiberSet T Z y).card

lemma protected_mul {I A:Type*}{J T U:Finset I}{Z:I→A}{κ κ':ℝ}
    (hUT:U⊆T)(hκ':0≤κ')(h1:Protected J T Z κ)(h2:Protected T U Z κ'):
    Protected J U Z (κ*κ'):=by
  intro y hy
  have hT:=Finset.image_subset_image hUT hy
  have H:=mul_le_mul_of_nonneg_left (h1 y hT) hκ'
  rw [←mul_assoc,mul_comm κ' κ] at H
  exact H.trans (h2 y hy)

def fiberPotential {I:Type*}{R:ℕ}{A:Fin R→Type*}(J T:Finset I)(Z:(i:Fin R)→I→A i):ℕ:=
  ∑i:Fin R, (J.filter fun x=>Z i x ∈ T.image (Z i)).card

lemma fiberPotential_le {I:Type*}{R:ℕ}{A:Fin R→Type*}(J T:Finset I)(Z:(i:Fin R)→I→A i):
    fiberPotential J T Z≤R*J.card:=by
  unfold fiberPotential
  exact (Finset.sum_le_sum fun i _=>Finset.card_filter_le _ _).trans_eq (by simp)
lemma fiberPotential_mono {I:Type*}{R:ℕ}{A:Fin R→Type*}(J:Finset I){T U:Finset I}(Z:(i:Fin R)→I→A i)(h:T⊆U):
    fiberPotential J T Z≤fiberPotential J U Z:=by
  unfold fiberPotential
  apply Finset.sum_le_sum
  intro i _
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hxJ,hxZ⟩:=Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hxJ,Finset.image_subset_image h hxZ⟩

lemma fiberPotential_drop {I:Type*}{R:ℕ}{A:Fin R→Type*}(J T:Finset I)(Z:(i:Fin R)→I→A i)
    (i:Fin R)(y:A i)(hy:y∈T.image (Z i)):
    fiberPotential J (T.filter fun x=>Z i x≠y) Z+(fiberSet J (Z i) y).card≤fiberPotential J T Z:=by
  let U:=T.filter fun x=>Z i x≠y
  let S:=fun j:Fin R=>J.filter fun x=>Z j x∈U.image (Z j)
  let V:=fun j:Fin R=>J.filter fun x=>Z j x∈T.image (Z j)
  let F:=fiberSet J (Z i) y
  have hSub:∀j,S j⊆V j:=fun j x hx=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1,Finset.image_subset_image (Finset.filter_subset _ _) (Finset.mem_filter.mp hx).2⟩
  have hD:Disjoint (S i) F:=by
    rw [Finset.disjoint_left]
    intro x hx hxF
    have he:Z i x=y:=(Finset.mem_filter.mp hxF).2
    obtain ⟨z,hz,hzEq⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hx).2
    exact (Finset.mem_filter.mp hz).2 (hzEq.trans he)
  have hUF:S i∪F⊆V i:=by
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact hSub i h
    · obtain ⟨h1,h2⟩:=Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨h1,h2.symm ▸ hy⟩
  have hI:(S i).card+F.card≤(V i).card:=by rw [←Finset.card_union_of_disjoint hD];exact Finset.card_le_card hUF
  have H:∑j:Fin R,((S j).card+if j=i then F.card else 0)≤∑j:Fin R,(V j).card:=by
    apply Finset.sum_le_sum
    intro j _
    by_cases he:j=i
    · subst j;simpa using hI
    · simpa [he] using (Finset.card_le_card (hSub j))
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq'] at H
  simpa [fiberPotential,U,S,V,F] using H

/-- Genuine simultaneous protected-fiber pruning. The incidence-card
loss is controlled by the potential of surviving original fibers,
so repeated pruning cannot double-charge a fiber. -/
theorem protected_refine_potential {I:Type*}{R:ℕ}{A:Fin R→Type*}(J T:Finset I)(Z:(i:Fin R)→I→A i)
    (κ:ℝ)(hκ:0≤κ):
    ∃U⊆T,(∀i,Protected J U (Z i) κ)∧
      (T.card:ℝ)≤(U.card:ℝ)+κ*((fiberPotential J T Z:ℝ)-fiberPotential J U Z):=by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases h:∀i,Protected J T (Z i) κ
    · exact ⟨T,Finset.Subset.refl _,h,by simp⟩
    · unfold Protected at h
      push_neg at h
      obtain ⟨i,y,hy,hBad⟩:=h
      let V:=T.filter fun x=>Z i x≠y
      have hV:T.card=V.card+(fiberSet T (Z i) y).card:=by
        have h:=Finset.card_filter_add_card_filter_not (s:=T) (p:=fun x=>Z i x=y)
        simpa [V,fiberSet,Nat.add_comm] using h.symm
      have hF:(fiberSet T (Z i) y).Nonempty:=by
        obtain ⟨x,hx,hxy⟩:=Finset.mem_image.mp hy
        exact ⟨x,Finset.mem_filter.mpr ⟨hx,hxy⟩⟩
      have hSS:V⊂T:=Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _,fun h=>by rw [h] at hV; have H:=hF.card_pos;omega⟩
      obtain ⟨U,hUT,hProt,hLoss⟩:=ih V hSS
      have hDrop:=fiberPotential_drop J T Z i y hy
      have hDropR:((fiberPotential J V Z:ℝ)+(fiberSet J (Z i) y).card:ℝ)≤fiberPotential J T Z:=by exact_mod_cast hDrop
      refine ⟨U,hUT.trans hSS.subset,hProt,?_⟩
      have hCard:(T.card:ℝ)=(V.card:ℝ)+(fiberSet T (Z i) y).card:=by exact_mod_cast hV
      have hDrop':κ*(fiberPotential J V Z:ℝ)+κ*((fiberSet J (Z i) y).card:ℝ)≤κ*(fiberPotential J T Z:ℝ):=by
        rw [←mul_add];exact mul_le_mul_of_nonneg_left hDropR hκ
      linarith

/-- CSWZ II Lemma 3.10 for arbitrary finite incidence set and
heterogeneously typed maps. Exactly half of the initial refinement
survives and every remaining fiber is protected at the source ratio. -/
theorem simultaneous_protected_refine {I:Type*}{R:ℕ}(hR:0<R){A:Fin R→Type*}(J T:Finset I)(hT:T.Nonempty)(hTJ:T⊆J)
    (Z:(i:Fin R)→I→A i):
    ∃U⊆T,((T.card:ℝ)/2≤(U.card:ℝ))∧U.Nonempty∧
      ∀i,Protected J U (Z i) ((T.card:ℝ)/(2*(R:ℝ)*(J.card:ℝ))):=by
  have hJ:J.Nonempty:=hT.mono hTJ
  let κ:ℝ:=(T.card:ℝ)/(2*(R:ℝ)*(J.card:ℝ))
  have hκ:0≤κ:=by unfold κ;positivity
  obtain ⟨U,hU,hProt,hLoss⟩:=protected_refine_potential J T Z κ hκ
  have hB:κ*(fiberPotential J T Z:ℝ)≤(T.card:ℝ)/2:=by
    have h1:κ*(fiberPotential J T Z:ℝ)≤κ*((R:ℝ)*(J.card:ℝ)):=mul_le_mul_of_nonneg_left (by exact_mod_cast fiberPotential_le J T Z) hκ
    refine h1.trans_eq ?_
    unfold κ
    field_simp [show (R:ℝ)≠0 by exact_mod_cast hR.ne',show (J.card:ℝ)≠0 by exact_mod_cast hJ.card_pos.ne'] <;> ring
  have hLow:(T.card:ℝ)/2≤(U.card:ℝ):=by
    have H:=mul_nonneg hκ (Nat.cast_nonneg (fiberPotential J U Z))
    linarith
  have hUN:U.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (div_pos (by exact_mod_cast hT.card_pos:0<(T.card:ℝ)) (by norm_num:0<(2:ℝ))).trans_le hLow)
  exact ⟨U,hU,hLow,hUN,hProt⟩

end
end R339.CSWZ

end

/-! ## R339.CSWZJointFiberPigeonhole -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4200000

lemma fiberSet_pos {I A:Type*}(J:Finset I)(Z:I→A){y:A}(hy:y∈J.image Z):
    0<(fiberSet J Z y).card:=by
  obtain ⟨x,hx,hxy⟩:=Finset.mem_image.mp hy
  exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hxy⟩⟩

lemma fiberSet_card_le {I A:Type*}{J T:Finset I}(h:T⊆J)(Z:I→A)(y:A):
    (fiberSet T Z y).card≤(fiberSet J Z y).card:=Finset.card_le_card (fun x hx=>Finset.mem_filter.mpr ⟨h (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩)

lemma log_fiber_lt {I A:Type*}(J:Finset I)(Z:I→A)(x:I):
    Nat.log 2 ((fiberSet J Z (Z x)).card)<Nat.log 2 J.card+1:=by
  exact Nat.lt_succ_of_le (Nat.log_mono_right (Finset.card_filter_le _ _))

lemma dyadic_class_fiber {I A:Type*}(J:Finset I)(Z:I→A){y z:A}
    (hy:y∈J.image Z)(hz:z∈J.image Z)
    (he:Nat.log 2 ((fiberSet J Z y).card)=Nat.log 2 ((fiberSet J Z z).card)):
    (fiberSet J Z y).card<2*(fiberSet J Z z).card:=by
  have h1:=Nat.lt_pow_succ_log_self (by norm_num:1<2) ((fiberSet J Z y).card)
  have h2:=Nat.pow_log_le_self 2 (fiberSet_pos J Z hz).ne'
  rw [he,pow_succ,Nat.mul_comm] at h1
  exact h1.trans_le (Nat.mul_le_mul_left 2 h2)

/-- Exact simultaneous dyadic class selection for arbitrary finite
incidence maps, with a logarithmic number of bins per map. -/
theorem joint_fiber_dyadic_class {I:Type*}{R:ℕ}{A:Fin R→Type*}(J:Finset I)(hJ:J.Nonempty)
    (Z:(i:Fin R)→I→A i):
    ∃T⊆J,T.Nonempty∧J.card≤(Nat.log 2 J.card+1)^R*T.card∧
      ∀i,∀y∈T.image (Z i),∀z∈T.image (Z i),
        (fiberSet J (Z i) y).card<2*(fiberSet J (Z i) z).card:=by
  let L:=Nat.log 2 J.card+1
  let bin:=fun x:I=>fun i:Fin R=>(⟨Nat.log 2 ((fiberSet J (Z i) (Z i x)).card),log_fiber_lt J (Z i) x⟩:Fin L)
  let W:=fun b:Fin R→Fin L=>J.filter fun x=>bin x=b
  obtain ⟨x,hx⟩:=hJ
  obtain ⟨b,hb,hMax⟩:=Finset.exists_max_image Finset.univ (fun b=>(W b).card) (⟨bin x,Finset.mem_univ _⟩)
  let T:=W b
  have hCount:J.card≤L^R*T.card:=by
    calc
      _=∑v:Fin R→Fin L,(W v).card:=Finset.card_eq_sum_card_fiberwise (fun x hx=>Finset.mem_univ _)
      _≤∑v:Fin R→Fin L,T.card:=Finset.sum_le_sum fun v _=>hMax v (Finset.mem_univ _)
      _=_:=by simp [Fintype.card_fun]
  have hT:T.Nonempty:=Finset.card_pos.mp (by by_contra! H;rw [show T.card=0 by omega,mul_zero] at hCount;exact (not_le_of_gt (Finset.card_pos.mpr ⟨x,hx⟩)) hCount)
  refine ⟨T,Finset.filter_subset _ _,hT,hCount,?_⟩
  intro i y hy z hz
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hy
  obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp hz
  have hEq:bin a=bin e:=(Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp he).2.symm
  have hLog:=congrArg Fin.val (congrFun hEq i)
  exact dyadic_class_fiber J (Z i) (Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1)
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mp he).1) hLog

/-- Uniform protected fibers with explicit finite constants, the
first half of CSWZ II Lemma 3.12. No asymptotic or selection premise
is assumed. Additional maps may be included in the same family. -/
theorem joint_fiber_protect_uniform {I:Type*}{R:ℕ}(hR:0<R){A:Fin R→Type*}(J:Finset I)(hJ:J.Nonempty)
    (Z:(i:Fin R)→I→A i):
    let L:ℝ:=(Nat.log 2 J.card+1:ℕ)
    let κ:ℝ:=1/(2*(R:ℝ)*L^R)
    ∃U⊆J,U.Nonempty∧(J.card:ℝ)/(2*L^R)≤U.card∧
      (∀i,Protected J U (Z i) κ)∧
      ∀i,∀y∈U.image (Z i),∀z∈U.image (Z i),(fiberSet U (Z i) y).card≤(2/κ)*(fiberSet U (Z i) z).card:=by
  dsimp
  obtain ⟨T,hTJ,hT,hCount,hClass⟩:=joint_fiber_dyadic_class J hJ Z
  obtain ⟨U,hUT,hUlow,hU,hProt⟩:=simultaneous_protected_refine hR J T hT hTJ Z
  have hJpos:0<(J.card:ℝ):=by exact_mod_cast hJ.card_pos
  let L:ℝ:=(Nat.log 2 J.card+1:ℕ)
  let κ:ℝ:=1/(2*(R:ℝ)*L^R)
  have hL:0<L:=by unfold L;positivity
  have hRpos:0<(R:ℝ):=by exact_mod_cast hR
  have hκ:0<κ:=div_pos zero_lt_one (mul_pos (mul_pos (by norm_num) hRpos) (pow_pos hL _))
  have hCountR:(J.card:ℝ)≤L^R*(T.card:ℝ):=by unfold L;exact_mod_cast hCount
  have hU':(J.card:ℝ)/(2*L^R)≤(U.card:ℝ):=by
    apply (div_le_iff₀ (by positivity:0<2*L^R)).mpr
    have H:=mul_le_mul_of_nonneg_left hUlow (show 0≤2*L^R by positivity)
    linarith
  have hκlow:κ≤(T.card:ℝ)/(2*(R:ℝ)*(J.card:ℝ)):=by
    unfold κ
    rw [div_le_div_iff₀ (by positivity:0<2*(R:ℝ)*L^R) (by positivity:0<2*(R:ℝ)*(J.card:ℝ))]
    have H:=mul_le_mul_of_nonneg_left hCountR (by positivity:0≤2*(R:ℝ))
    linarith
  have hP:∀i,Protected J U (Z i) κ:=by
    intro i y hy
    exact (mul_le_mul_of_nonneg_right hκlow (Nat.cast_nonneg _)).trans (hProt i y hy)
  refine ⟨U,hUT.trans hTJ,hU,hU',hP,?_⟩
  intro i y hy z hz
  have hyT:=Finset.image_subset_image hUT hy
  have hzT:=Finset.image_subset_image hUT hz
  have hd:((fiberSet U (Z i) y).card:ℝ)≤2*((fiberSet J (Z i) z).card:ℝ):=by
    exact_mod_cast (fiberSet_card_le (hUT.trans hTJ) (Z i) y).trans (hClass i y hyT z hzT).le
  have hp:=hP i z hz
  rw [show (2/κ:ℝ)*(fiberSet U (Z i) z).card=2*((fiberSet U (Z i) z).card/κ) by ring]
  exact hd.trans (mul_le_mul_of_nonneg_left ((le_div_iff₀ hκ).mpr (by linarith [hp])) (by norm_num))
end
end R339.CSWZ

end

/-! ## R339.CSWZDifferenceRegular -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4500000

lemma diff_fiber_exact {G:Type*}[AddCommGroup G](B:Finset G)(s:G):
    ((B×ˢB).filter fun p=>p.1-p.2=s).card=(diffRep B s).card:=by
  let T:=(B×ˢB).filter fun p=>p.1-p.2=s
  have h:T.image Prod.snd=diffRep B s:=by
    ext b
    constructor
    · intro hb
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hb
      obtain ⟨hpB,hEq⟩:=Finset.mem_filter.mp hp
      have he:p.2+s=p.1:=by rw [←hEq];abel
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpB).2,he.symm ▸ (Finset.mem_product.mp hpB).1⟩
    · intro hb
      obtain ⟨h1,h2⟩:=Finset.mem_filter.mp hb
      refine Finset.mem_image.mpr ⟨(b+s,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2,h1⟩,?_⟩,rfl⟩
      change b+s-b=s
      abel
  have hI:Set.InjOn (Prod.snd:G×G→G) T:=by
    intro p hp q hq h
    apply Prod.ext _ h
    have hp':p.1-p.2=s:=(Finset.mem_filter.mp hp).2
    have hq':q.1-q.2=s:=(Finset.mem_filter.mp hq).2
    rw [←sub_add_cancel p.1 p.2,hp',←sub_add_cancel q.1 q.2,hq',h]
  rw [←h,Finset.card_image_of_injOn hI]

lemma diff_subset_sum {G:Type*}[AddCommGroup G](B D:Finset G):
    ((B×ˢB).filter fun p=>p.1-p.2∈D).card=∑z∈D,(diffRep B z).card:=by
  let T:=(B×ˢB).filter fun p=>p.1-p.2∈D
  let f:=fun p:G×G=>p.1-p.2
  have h:T.card=∑z∈D,(T.filter fun p=>f p=z).card:=Finset.card_eq_sum_card_fiberwise fun p hp=>(Finset.mem_filter.mp hp).2
  rw [h]
  apply Finset.sum_congr rfl
  intro z hz
  have he:T.filter (fun p=>f p=z)=(B×ˢB).filter (fun p=>p.1-p.2=z):=by
    ext p
    simp only [T,f,Finset.mem_filter]
    constructor
    · exact fun ⟨⟨h1,_⟩,h2⟩=>⟨h1,h2⟩
    · exact fun ⟨h1,h2⟩=>⟨⟨h1,h2.symm ▸ hz⟩,h2⟩
  rw [he,diff_fiber_exact]
/-- Weighted dyadic regularization of a popular difference set:
every retained difference has genuine representations in previous
set, not a relaxed or assumed multiplicity. -/
theorem regular_difference_class {G:Type*}[AddCommGroup G](B D:Finset G)(hB:B.Nonempty)
    {τ:ℝ}(hτ:0<τ)(hPop:τ*(B.card:ℝ)^2≤(((B×ˢB).filter fun p=>p.1-p.2∈D).card:ℝ)):
    let c:ℝ:=τ/(2*((Nat.log 2 (B.card^2)+1:ℕ):ℝ))
    ∃X⊆D,X.Nonempty∧c*(B.card:ℝ)≤X.card∧
      ∀x∈X,c*(B.card:ℝ)^2≤(X.card:ℝ)*(diffRep B x).card:=by
  dsimp
  let J:Finset (G×G):=(B×ˢB).filter fun p=>p.1-p.2∈D
  let f:=fun p:G×G=>p.1-p.2
  have hBpos:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hJN:J.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (mul_pos hτ (sq_pos_of_pos hBpos)).trans_le hPop)
  obtain ⟨T,hTJ,hTN,hTCount,hClass⟩:=joint_fiber_dyadic_class (R:=1) (A:=fun _=>G) J hJN (fun _=>f)
  let X:=T.image f
  have hX:X.Nonempty:=hTN.image _
  have hXD:X⊆D:=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hTJ hp)).2
  let L:ℝ:=(Nat.log 2 (B.card^2)+1:ℕ)
  let c:ℝ:=τ/(2*L)
  have hL:0<L:=by unfold L;positivity
  have hc:0<c:=by unfold c;positivity
  have hCount:(J.card:ℝ)≤L*(T.card:ℝ):=by
    have H:J.card≤B.card^2:=by exact (Finset.card_filter_le _ _).trans_eq (by simp [Finset.card_product,pow_two])
    have H':(Nat.log 2 J.card+1)≤Nat.log 2 (B.card^2)+1:=Nat.add_le_add_right (Nat.log_mono_right H) _
    rw [pow_one] at hTCount
    unfold L
    exact_mod_cast hTCount.trans (Nat.mul_le_mul_right _ H')
  have hFiber:∀x∈X,(fiberSet J f x).card=(diffRep B x).card:=by
    intro x hx
    have hxD:=hXD hx
    have he:fiberSet J f x=(B×ˢB).filter fun p=>p.1-p.2=x:=by
      ext p
      simp only [fiberSet,J,f,Finset.mem_filter]
      constructor
      · exact fun ⟨⟨h1,_⟩,h2⟩=>⟨h1,h2⟩
      · exact fun ⟨h1,h2⟩=>⟨⟨h1,h2.symm ▸ hxD⟩,h2⟩
    rw [he,diff_fiber_exact]
  have hTsum:(T.card:ℝ)=∑x∈X,((fiberSet T f x).card:ℝ):=by exact_mod_cast Finset.card_eq_sum_card_fiberwise (fun p hp=>Finset.mem_image_of_mem f hp)
  have hAll:∀x∈X,c*(B.card:ℝ)^2≤(X.card:ℝ)*(diffRep B x).card:=by
    intro x hx
    have h1:(T.card:ℝ)≤(X.card:ℝ)*(2*(diffRep B x).card):=by
      rw [hTsum]
      calc
        _≤∑y∈X,2*((diffRep B x).card:ℝ):=by
          apply Finset.sum_le_sum
          intro y hy
          have H:=hClass 0 y hy x hx
          rw [hFiber y hy,hFiber x hx] at H
          have hF:=fiberSet_card_le hTJ f y
          rw [hFiber y hy] at hF
          exact_mod_cast hF.trans H.le
        _=_:=by simp
    have H:=hPop.trans (hCount.trans (mul_le_mul_of_nonneg_left h1 hL.le))
    apply le_of_mul_le_mul_right _ (show 0<2*L by positivity)
    unfold c
    field_simp [hL.ne']
    nlinarith
  have hXlow:c*(B.card:ℝ)≤(X.card:ℝ):=by
    obtain ⟨x,hx⟩:=hX
    have H:=hAll x hx
    have hD:((diffRep B x).card:ℝ)≤(B.card:ℝ):=by exact_mod_cast diffRep_le B x
    apply le_of_mul_le_mul_right _ hBpos
    nlinarith [H.trans (mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg X.card))]
  exact ⟨X,hXD,hX,hXlow,hAll⟩
end
end R339.CSWZ

end

/-! ## R339.CSWZDifferenceTransfer -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4500000

lemma energy_diff_square {G:Type*}[AddCommGroup G](B:Finset G):
    Finset.addEnergy B B=∑x∈B-B,(diffRep B x).card^2:=by
  rw [addEnergy_diff_sum]
  let f:=fun p:G×G=>p.1-p.2
  have h:∀p∈B×ˢB,f p∈B-B:=fun p hp=>Finset.mem_sub.mpr ⟨p.1,(Finset.mem_product.mp hp).1,p.2,(Finset.mem_product.mp hp).2,rfl⟩
  rw [←Finset.sum_fiberwise_of_maps_to h]
  apply Finset.sum_congr rfl
  intro x hx
  rw [show (∑p∈(B×ˢB).filter (fun p=>f p=x),(diffRep B (p.1-p.2)).card)=∑p∈(B×ˢB).filter (fun p=>f p=x),(diffRep B x).card by apply Finset.sum_congr rfl;intro p hp;have H:p.1-p.2=x:=(Finset.mem_filter.mp hp).2;rw [H]]
  rw [Finset.sum_const,show ((B×ˢB).filter fun p=>f p=x).card=(diffRep B x).card from diff_fiber_exact B x,pow_two,nsmul_eq_mul]
  rfl

/-- Large regular difference class with limited growth forces true
symmetric energy. Quantitative exact receiver for Green's
asymmetric BSG iteration. -/
theorem energy_of_regular_growth {G:Type*}[AddCommGroup G](B X:Finset G)(hB:B.Nonempty)(hX:X.Nonempty)
    {c K:ℝ}(hc:0<c)(hK:0<K)(hG:(X.card:ℝ)≤K*(B.card:ℝ))
    (hRep:∀x∈X,c*(B.card:ℝ)^2≤(X.card:ℝ)*(diffRep B x).card):
    c^2/K*(B.card:ℝ)^3≤(Finset.addEnergy B B:ℝ):=by
  have hBN:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hXN:0<(X.card:ℝ):=by exact_mod_cast hX.card_pos
  have hSub:X⊆B-B:=by
    intro x hx
    have H:0<(X.card:ℝ)*(diffRep B x).card:=(mul_pos hc (sq_pos_of_pos hBN)).trans_le (hRep x hx)
    have H':0<((diffRep B x).card:ℝ):=pos_of_mul_pos_right H (Nat.cast_nonneg _)
    exact diffRep_mem_diff (Finset.card_pos.mp (by exact_mod_cast H'))
  have hR:∀x∈X,c*(B.card:ℝ)^2/(X.card:ℝ)≤(diffRep B x).card:=by
    intro x hx
    apply (div_le_iff₀ hXN).mpr
    simpa only [mul_comm ((diffRep B x).card:ℝ) (X.card:ℝ)] using hRep x hx
  rw [energy_diff_square,Nat.cast_sum]
  calc
    _≤(X.card:ℝ)*(c*(B.card:ℝ)^2/(X.card:ℝ))^2:=by
      calc
        _=c^2*(B.card:ℝ)^3/K:=by ring
        _≤c^2*(B.card:ℝ)^4/(X.card:ℝ):=by
          rw [div_le_div_iff₀ hK hXN]
          have H:=mul_le_mul_of_nonneg_left hG (show 0≤c^2*(B.card:ℝ)^3 by positivity)
          nlinarith
        _=_:=by field_simp [hXN.ne'] <;> ring
    _=∑x∈X,(c*(B.card:ℝ)^2/(X.card:ℝ))^2:=by simp
    _≤∑x∈X,(((diffRep B x).card^2:ℕ):ℝ):=by
      apply Finset.sum_le_sum
      intro x hx
      push_cast
      exact pow_le_pow_left₀ (by positivity) (hR x hx) _
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _=>Nat.cast_nonneg _

/-- Backward transfer of concentration in a translate through a
regular difference class. Actual pigeonhole over the second summand. -/
theorem regular_backward_translate {G:Type*}[AddCommGroup G](B X H:Finset G)(hB:B.Nonempty)(hX:X.Nonempty)
    {c q:ℝ}(hc:0≤c)(hq:0≤q)(t:G)
    (hRep:∀x∈X,c*(B.card:ℝ)^2≤(X.card:ℝ)*(diffRep B x).card)
    (hOverlap:q*(X.card:ℝ)≤((X.filter fun x=>x-t∈H).card:ℝ)):
    ∃u:G,c*q*(B.card:ℝ)≤((B.filter fun x=>x-u∈H).card:ℝ):=by
  let Y:=X.filter fun x=>x-t∈H
  have hXN:0<(X.card:ℝ):=by exact_mod_cast hX.card_pos
  have hBN:0<(B.card:ℝ):=by exact_mod_cast hB.card_pos
  have hY:∀y∈Y,c*(B.card:ℝ)^2/(X.card:ℝ)≤(diffRep B y).card:=by
    intro y hy
    apply (div_le_iff₀ hXN).mpr
    simpa only [mul_comm ((diffRep B y).card:ℝ) (X.card:ℝ)] using hRep y (Finset.mem_filter.mp hy).1
  have hCount:c*q*(B.card:ℝ)^2≤(((B×ˢB).filter fun p=>p.1-p.2∈Y).card:ℝ):=by
    rw [diff_subset_sum B Y,Nat.cast_sum]
    calc
      _=(q*(X.card:ℝ))*(c*(B.card:ℝ)^2/(X.card:ℝ)):=by field_simp <;> ring
      _≤(Y.card:ℝ)*(c*(B.card:ℝ)^2/(X.card:ℝ)):=mul_le_mul_of_nonneg_right hOverlap (by positivity)
      _=∑y∈Y,c*(B.card:ℝ)^2/(X.card:ℝ):=by simp
      _≤_:=Finset.sum_le_sum hY
  let E:=fun x y:G=>x-y∈Y
  have hEdge:((edges B E).card:ℝ)=(((B×ˢB).filter fun p=>p.1-p.2∈Y).card:ℝ):=by
    have H:edges B E=(B×ˢB).filter fun p=>p.1-p.2∈Y:=by ext p;simp [edges,E]
    rw [H]
  rw [←hEdge,edge_sum,Nat.cast_sum] at hCount
  obtain ⟨b,hb,hMax⟩:=Finset.exists_max_image B (fun y=>(neighbors B E y).card) hB
  have hBound:c*q*(B.card:ℝ)^2≤(B.card:ℝ)*(neighbors B E b).card:=
    hCount.trans (show (∑v∈B,((neighbors B E v).card:ℝ))≤(B.card:ℝ)*(neighbors B E b).card by
      calc
        _≤∑v∈B,((neighbors B E b).card:ℝ):=Finset.sum_le_sum fun v hv=>by exact_mod_cast hMax v hv
        _=_:=by simp)
  have hSub:neighbors B E b⊆B.filter (fun x=>x-(t+b)∈H):=by
    intro x hx
    have hN:∀E:G→G→Prop,∀x b, x∈neighbors B E b→x∈B∧E x b:=fun E x b h=>Finset.mem_filter.mp h
    obtain ⟨hxB,hxY⟩:=hN E x b hx
    have hM:(x-b)-t∈H:=(Finset.mem_filter.mp hxY).2
    exact Finset.mem_filter.mpr ⟨hxB,by convert hM using 1;abel⟩
  refine ⟨t+b,?_⟩
  apply le_of_mul_le_mul_right _ hBN
  nlinarith [hBound.trans (mul_le_mul_of_nonneg_left (show ((neighbors B E b).card:ℝ)≤((B.filter fun x=>x-(t+b)∈H).card:ℝ) by exact_mod_cast Finset.card_le_card hSub) hBN.le)]
end
end R339.CSWZ

end

/-! ## R339.CSWZBSGChain -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual recursively selected popular difference classes. At
every step, all retained differences have uniformly many actual
representations in the preceding set and belong to the symmetry
set of A. The loss c is constrained only by explicit bin counts. -/
theorem regular_symmetry_chain {G:Type*}[AddCommGroup G](A B:Finset G)(hA:A.Nonempty)(hB:B.Nonempty)
    (n:ℕ)(τ:ℕ → ℝ){τmin M c:ℝ}(hτmin:0<τmin)(hτ:∀i,0<τ i)
    (hτlo:∀i ≤ n+1,τmin ≤ τ i)(hStep:∀i,1 ≤ i → τ (i+1) ≤ (τ i)^2/2)
    (hAcap:(A.card:ℝ) ≤ τmin*M)(hBcap:(B.card:ℝ) ≤ M)
    (hc:0<c)(hcBound:∀X:Finset G,(X.card:ℝ) ≤ M → c ≤ τmin/(2*((Nat.log 2 (X.card^2)+1:ℕ):ℝ)))
    (hE:2*τ 1*(A.card:ℝ)*(B.card:ℝ)^2 ≤ Finset.addEnergy A B):
    ∃S:ℕ → Finset G,S 0=B∧
      (∀i ≤ n+1,(S i).Nonempty∧((S i).card:ℝ) ≤ M)∧
      (∀i,1 ≤ i → i ≤ n+1 → S i ⊆ symmetrySet A (τ i))∧
      ∀i ≤ n,∀x∈S (i+1),c*((S i).card:ℝ)^2 ≤ ((S (i+1)).card:ℝ)*(diffRep (S i) x).card:=by
  have hApos:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  have hM:0<M:=pos_of_mul_pos_right (hApos.trans_le hAcap) hτmin.le
  have hMbound:∀i ≤ n+1,∀X:Finset G,X ⊆ symmetrySet A (τ i) → (X.card:ℝ) ≤ M:=by
    intro i hi X hX
    have H:((X.card:ℝ))*τ i ≤ (A.card:ℝ):=(mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hX) (hτ i).le).trans (symmetry_card_bound A hA (hτ i))
    exact le_of_mul_le_mul_right (H.trans (hAcap.trans (mul_le_mul_of_nonneg_right (hτlo i hi) hM.le |>.trans_eq (by ring)))) (hτ i)
  have hStart:τ 1*(B.card:ℝ)^2 ≤ (((B×ˢB).filter fun p=>p.1-p.2∈symmetrySet A (τ 1)).card:ℝ):=by
    have H:=energy_popular_pairs A B hA (show 0<2*τ 1 by exact mul_pos (by norm_num) (hτ 1)) hE
    simpa [show 2*τ 1/2=τ 1 by ring] using H
  have hInd:∀j ≤ n,∃S:ℕ → Finset G,S 0=B∧
      (∀i ≤ j+1,(S i).Nonempty∧((S i).card:ℝ) ≤ M)∧
      (∀i,1 ≤ i → i ≤ j+1 → S i ⊆ symmetrySet A (τ i))∧
      ∀i ≤ j,∀x∈S (i+1),c*((S i).card:ℝ)^2 ≤ ((S (i+1)).card:ℝ)*(diffRep (S i) x).card:=by
    intro j
    induction j with
    |zero=>
      intro hj
      obtain ⟨X,hXD,hXN,hXlow,hXRep⟩:=regular_difference_class B (symmetrySet A (τ 1)) hB (hτ 1) hStart
      let S:=fun i:ℕ=>if i=0 then B else X
      have hXcap:(X.card:ℝ) ≤ M:=hMbound 1 (by omega) X hXD
      have hc':c ≤ τ 1/(2*((Nat.log 2 (B.card^2)+1:ℕ):ℝ)):=(hcBound B hBcap).trans (div_le_div_of_nonneg_right (hτlo 1 (by omega)) (by positivity))
      refine ⟨S,by simp [S],?_,?_,?_⟩
      · intro i hi
        by_cases h:i=0
        · simpa [h,S] using And.intro hB hBcap
        · simpa [S,h] using And.intro hXN hXcap
      · intro i hi hj'
        have he:i=1:=by omega
        simpa [he,S] using hXD
      · intro i hi x hx
        have he:i=0:=by omega
        have hx':x∈X:=by simpa [S,he] using hx
        simpa [S,he] using (mul_le_mul_of_nonneg_right hc' (sq_nonneg (B.card:ℝ))).trans (hXRep x hx')
    |succ j ih=>
      intro hj
      obtain ⟨S,hS0,hSN,hSS,hSR⟩:=ih (by omega)
      let Q:=S (j+1)
      have hQ:Q.Nonempty:=(hSN (j+1) le_rfl).1
      have hQcap:(Q.card:ℝ) ≤ M:=(hSN (j+1) le_rfl).2
      have hQS:Q ⊆ symmetrySet A (τ (j+1)):=hSS (j+1) (by omega) le_rfl
      have hP:τ (j+2)*(Q.card:ℝ)^2 ≤ (((Q×ˢQ).filter fun p=>p.1-p.2∈symmetrySet A (τ (j+2))).card:ℝ):=by
        have H:=symmetry_popular_differences A Q hA (hτ (j+1)) hQS
        have hB:τ (j+2) ≤ (τ (j+1))^2/2:=hStep (j+1) (by omega)
        have hSub:((Q×ˢQ).filter fun p=>p.1-p.2∈symmetrySet A ((τ (j+1))^2/2)) ⊆ ((Q×ˢQ).filter fun p=>p.1-p.2∈symmetrySet A (τ (j+2))):=by
          intro p hp
          obtain ⟨hpQ,hpS⟩:=Finset.mem_filter.mp hp
          have hP':p.1-p.2∈symmetrySet A (τ (j+2)):=(symm_iff hA (hτ _)).mpr ((mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg _)).trans ((symm_iff hA (by exact div_pos (sq_pos_of_pos (hτ (j+1))) (by norm_num):0<(τ (j+1))^2/2)).mp hpS))
          exact Finset.mem_filter.mpr ⟨hpQ,hP'⟩
        exact ((mul_le_mul_of_nonneg_right hB (sq_nonneg _)).trans H).trans (by exact_mod_cast Finset.card_le_card hSub)
      obtain ⟨X,hXD,hXN,hXlow,hXRep⟩:=regular_difference_class Q (symmetrySet A (τ (j+2))) hQ (hτ _) hP
      have hXcap:(X.card:ℝ) ≤ M:=hMbound (j+2) (by omega) X hXD
      let S':=fun i:ℕ=>if i=j+2 then X else S i
      have hOld:∀i ≤ j+1,S' i=S i:=fun i hi=>if_neg (by omega)
      have hNew:S' (j+2)=X:=if_pos rfl
      have hc':c ≤ τ (j+2)/(2*((Nat.log 2 (Q.card^2)+1:ℕ):ℝ)):=(hcBound Q hQcap).trans (div_le_div_of_nonneg_right (hτlo (j+2) (by omega)) (by positivity))
      refine ⟨S',by rw [hOld 0 (by omega),hS0],?_,?_,?_⟩
      · intro i hi
        by_cases he:i=j+2
        · rw [he,hNew];exact ⟨hXN,hXcap⟩
        · rw [hOld i (by omega)];exact hSN i (by omega)
      · intro i hi hj'
        by_cases he:i=j+2
        · rw [he,hNew];exact hXD
        · rw [hOld i (by omega)];exact hSS i hi (by omega)
      · intro i hi x hx
        by_cases he:i=j+1
        · subst i
          rw [hNew] at hx
          rw [hNew,hOld (j+1) le_rfl]
          exact (mul_le_mul_of_nonneg_right hc' (sq_nonneg _)).trans (hXRep x hx)
        · have h1:i ≤ j:=by omega
          rw [hOld (i+1) (by omega)] at hx
          rw [hOld i (by omega),hOld (i+1) (by omega)]
          exact hSR i h1 x hx
  exact hInd n le_rfl
end
end R339.CSWZ

end

/-! ## R339.CSWZSymmetryCover -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4500000

def goodCenters {G:Type*}[AddCommGroup G](A S:Finset G)(τ:ℝ):Finset G:=
  A.filter fun a=>τ/2*(S.card:ℝ)≤((S.filter fun s=>a+s∈A).card:ℝ)

lemma goodCenters_large {G:Type*}[AddCommGroup G](A S:Finset G)(hA:A.Nonempty)(hS:S.Nonempty)
    {τ:ℝ}(hτ:0<τ)(hSS:S⊆symmetrySet A τ):
    τ/2*(A.card:ℝ)≤(goodCenters A S τ).card:=by
  let C:=goodCenters A S τ
  let F:=fun a:G=>((S.filter fun s=>a+s∈A).card:ℝ)
  have hSpos:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  have hC:C⊆A:=Finset.filter_subset _ _
  have hLow:τ*(A.card:ℝ)*(S.card:ℝ)≤∑a∈A,F a:=by
    rw [neighbor_sum]
    calc
      _=∑s∈S,τ*(A.card:ℝ):=by simp;ring
      _≤_:=Finset.sum_le_sum fun s hs=>(symm_iff hA hτ).mp (hSS hs)
  have hUp:∑a∈A,F a≤(C.card:ℝ)*(S.card:ℝ)+τ/2*(A.card:ℝ)*(S.card:ℝ):=by
    rw [←Finset.sum_sdiff hC, add_comm]
    apply add_le_add
    · calc
        _≤∑a∈C,(S.card:ℝ):=Finset.sum_le_sum fun a ha=>by unfold F;exact_mod_cast Finset.card_filter_le _ _
        _=_:=by simp
    · calc
        _≤∑a∈A\C,τ/2*(S.card:ℝ):=by
          apply Finset.sum_le_sum
          intro a ha
          exact (not_le.mp (fun h=>(Finset.mem_sdiff.mp ha).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1,h⟩))).le
        _≤∑a∈A,τ/2*(S.card:ℝ):=Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun _ _ _=>by positivity
        _=_:=by simp;ring
  apply le_of_mul_le_mul_right _ hSpos
  linarith [hLow.trans hUp]

lemma translate_inter_card {G:Type*}[AddCommGroup G](A S:Finset G)(a:G):
    (((S.filter fun s=>a+s∈A).card:ℝ))≤((A∩(a+ᵥ S)).card:ℝ):=by
  have hSub:(S.filter fun s=>a+s∈A).image (fun s=>a+s)⊆A∩(a+ᵥ S):=by
    intro y hy
    obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hsS,hsA⟩:=Finset.mem_filter.mp hs
    exact Finset.mem_inter.mpr ⟨hsA,Finset.mem_vadd_finset.mpr ⟨s,hsS,rfl⟩⟩
  exact_mod_cast (show (S.filter fun s=>a+s∈A).card≤(A∩(a+ᵥ S)).card from by rw [←Finset.card_image_of_injective _ (add_right_injective a)];exact Finset.card_le_card hSub)

/-- Actual intersection-aware packing argument. A large subset of
A lies in a union of translates of S−S, with a small translation
budget paid solely by the disjoint original S-translates. -/
theorem goodCenters_cover {G:Type*}[AddCommGroup G](A S:Finset G)(hA:A.Nonempty)(hS:S.Nonempty)
    {τ:ℝ}(hτ:0<τ)(hSS:S⊆symmetrySet A τ):
    ∃C⊆A,∃F:Finset G,τ/2*(A.card:ℝ)≤C.card∧
      τ/2*(F.card:ℝ)*(S.card:ℝ)≤A.card∧C⊆F+(S-S):=by
  let C:=goodCenters A S τ
  have hC:C⊆A:=Finset.filter_subset _ _
  have hLow:=goodCenters_large A S hA hS hτ hSS
  let Z:=C.powerset.filter fun (F:Finset G)=> (F:Set G).PairwiseDisjoint (fun a=>a+ᵥ S)
  have hZN:Z.Nonempty:=⟨∅,Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,by simp⟩⟩
  obtain ⟨F,hF⟩:=Z.exists_maximal hZN
  have hFC:F⊆C:=Finset.mem_powerset.mp (Finset.mem_filter.mp hF.1).1
  have hFD:(F:Set G).PairwiseDisjoint (fun a=>a+ᵥ S):=(Finset.mem_filter.mp hF.1).2
  have hDisj:∀a∈F,∀b∈F,a≠b→Disjoint (A∩(a+ᵥ S)) (A∩(b+ᵥ S)):=by
    intro a ha b hb hne
    exact (hFD ha hb hne).mono (Finset.inter_subset_right) (Finset.inter_subset_right)
  have hUnion:F.biUnion (fun a=>A∩(a+ᵥ S))⊆A:=by
    intro a ha
    obtain ⟨f,hf,ha⟩:=Finset.mem_biUnion.mp ha
    exact (Finset.mem_inter.mp ha).1
  have hBudget:τ/2*(F.card:ℝ)*(S.card:ℝ)≤A.card:=by
    calc
      _=∑a∈F,τ/2*(S.card:ℝ):=by simp;ring
      _≤∑a∈F,((A∩(a+ᵥ S)).card:ℝ):=Finset.sum_le_sum fun a ha=>((Finset.mem_filter.mp (hFC ha)).2.trans (translate_inter_card A S a))
      _=(F.biUnion (fun a=>A∩(a+ᵥ S))).card:=by exact_mod_cast (Finset.card_biUnion (fun a ha b hb hne=>hDisj a ha b hb hne)).symm
      _≤_:=by exact_mod_cast Finset.card_le_card hUnion
  have hCov:C⊆F+(S-S):=by
    intro a ha
    by_cases h:a∈F
    · obtain ⟨s,hs⟩:=hS
      exact Finset.mem_add.mpr ⟨a,h,0,Finset.mem_sub.mpr ⟨s,hs,s,hs,sub_self _⟩,add_zero _⟩
    · by_cases hD:∀b∈F,Disjoint (a+ᵥ S) (b+ᵥ S)
      · have H:insert a F∈Z:=by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨ha,hFC⟩),?_⟩
          rw [Finset.coe_insert]
          exact hFD.insert fun b hb _=>hD b hb
        exact (hF.not_gt H (Finset.ssubset_insert h)).elim
      · push_neg at hD
        obtain ⟨b,hb,hND⟩:=hD
        obtain ⟨x,hx1,hx2⟩:=Finset.not_disjoint_iff.mp hND
        obtain ⟨s,hs,he⟩:=Finset.mem_vadd_finset.mp hx1
        obtain ⟨t,ht,he'⟩:=Finset.mem_vadd_finset.mp hx2
        exact Finset.mem_add.mpr ⟨b,hb,t-s,Finset.mem_sub.mpr ⟨t,ht,s,hs,rfl⟩,by
          calc
            b+(t-s)=b+t-s:=by abel
            _=a:=by rw [show b+t=a+s from he'.trans he.symm];abel⟩
  exact ⟨C,hC,F,hLow,hBudget,hCov⟩

end
end R339.CSWZ

end

/-! ## R339.CSWZBSGSumsetReceiver -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 5000000

lemma difference_double_bound {G:Type*}[AddCommGroup G](S:Finset G)(hS:S.Nonempty){K:ℝ}(hK:0≤K)
    (hSmall:((S-S).card:ℝ)≤K*(S.card:ℝ)):
    (((S-S)+(S-S)).card:ℝ)≤K^4*(S.card:ℝ):=by
  have hSpos:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  have h:=Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hS S 2 2
  have he:(S-S)+(S-S)=2•S-2•S:=by
    simp only [two_nsmul]
    ext x
    simp only [Finset.mem_add,Finset.mem_sub]
    constructor
    · rintro ⟨a,⟨a1,h1,a2,h2,rfl⟩,b,⟨b1,h3,b2,h4,rfl⟩,rfl⟩
      exact ⟨a1+b1,⟨a1,h1,b1,h3,rfl⟩,a2+b2,⟨a2,h2,b2,h4,rfl⟩,by abel⟩
    · rintro ⟨a,⟨a1,h1,b1,h3,rfl⟩,b,⟨a2,h2,b2,h4,rfl⟩,rfl⟩
      exact ⟨a1-a2,⟨a1,h1,a2,h2,rfl⟩,b1-b2,⟨b1,h3,b2,h4,rfl⟩,by abel⟩
  rw [he]
  have hR:((2•S-2•S).card:ℝ)≤(((S-S).card:ℝ)/(S.card:ℝ))^4*(S.card:ℝ):=by
    have H:=NNRat.cast_mono (K:=ℝ) h
    push_cast at H
    exact H
  exact hR.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hSpos).mpr hSmall) _) (Nat.cast_nonneg _))

/-- Exact final sum/difference receiver for asymmetric BSG:
intersection with one translate of S−S and actual S within the
symmetry set imply large A', B' and both small sumsets. -/
theorem asym_BSG_from_symmetry {G:Type*}[AddCommGroup G](A B S:Finset G)(hA:A.Nonempty)(hB:B.Nonempty)(hS:S.Nonempty)
    {τ q K:ℝ}(hτ:0<τ)(hq:0<q)(hK:0≤K)
    (hSS:S⊆symmetrySet A τ)(hSmall:((S-S).card:ℝ)≤K*(S.card:ℝ))
    (t:G)(hOverlap:q*(B.card:ℝ)≤((B.filter fun b=>b-t∈S-S).card:ℝ)):
    ∃A'⊆A,∃B'⊆B,τ/2*(A.card:ℝ)≤A'.card∧q*(B.card:ℝ)≤B'.card∧
      ((A'+B').card:ℝ)≤2*K^4/τ*(A.card:ℝ)∧((A'-B').card:ℝ)≤2*K^4/τ*(A.card:ℝ):=by
  obtain ⟨C,hCA,F,hC,hBudget,hCov⟩:=goodCenters_cover A S hA hS hτ hSS
  let H:=S-S
  let B':=B.filter fun b=>b-t∈H
  have hB':B'⊆B:=Finset.filter_subset _ _
  have hH:((H+H).card:ℝ)≤K^4*(S.card:ℝ):=difference_double_bound S hS hK hSmall
  have hSpos:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  have hF:((F.card:ℝ))*(K^4*(S.card:ℝ))≤2*K^4/τ*(A.card:ℝ):=by
    apply le_of_mul_le_mul_right _ hτ
    have HH:=mul_le_mul_of_nonneg_left hBudget (show 0≤2*K^4 by positivity)
    field_simp [hτ.ne']
    nlinarith
  have hCount:((F+(H+H)).card:ℝ)≤2*K^4/τ*(A.card:ℝ):=by
    calc
      _≤(F.card:ℝ)*((H+H).card:ℝ):=by exact_mod_cast (Finset.card_add_le (s:=F) (t:=H+H))
      _≤(F.card:ℝ)*(K^4*(S.card:ℝ)):=mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _)
      _≤_:=hF
  have hPlus:C+B'⊆(F+(H+H)).image (fun x=>x+t):=by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hx
    obtain ⟨f,hf,h,hh,he⟩:=Finset.mem_add.mp (hCov ha)
    have hbH:b-t∈H:=(Finset.mem_filter.mp hb).2
    exact Finset.mem_image.mpr ⟨f+(h+(b-t)),Finset.mem_add.mpr ⟨f,hf,h+(b-t),Finset.mem_add.mpr ⟨h,hh,b-t,hbH,rfl⟩,rfl⟩,by rw [←he];abel⟩
  have hMinus:C-B'⊆(F+(H+H)).image (fun x=>x-t):=by
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_sub.mp hx
    obtain ⟨f,hf,h,hh,he⟩:=Finset.mem_add.mp (hCov ha)
    have hbH:b-t∈H:=(Finset.mem_filter.mp hb).2
    obtain ⟨u,hu,v,hv,huv⟩:=Finset.mem_sub.mp hbH
    have hNeg:-(b-t)∈H:=Finset.mem_sub.mpr ⟨v,hv,u,hu,by rw [←huv];abel⟩
    exact Finset.mem_image.mpr ⟨f+(h + -(b-t)),Finset.mem_add.mpr ⟨f,hf,h+ -(b-t),Finset.mem_add.mpr ⟨h,hh,-(b-t),hNeg,rfl⟩,rfl⟩,by rw [←he];abel⟩
  refine ⟨C,hCA,B',hB',hC,hOverlap,?_,?_⟩
  · exact (show ((C+B').card:ℝ)≤(F+(H+H)).card by exact_mod_cast (Finset.card_le_card hPlus).trans Finset.card_image_le).trans hCount
  · exact (show ((C-B').card:ℝ)≤(F+(H+H)).card by exact_mod_cast (Finset.card_le_card hMinus).trans Finset.card_image_le).trans hCount
end
end R339.CSWZ

end

/-! ## R339.CSWZBSGChainReceiver -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 5000000

lemma chain_small_growth {G:Type*}(S:ℕ → Finset G){n:ℕ}(hn:0<n){K M:ℝ}(hK:1 ≤ K)
    (hN:∀i ≤ n+1,(S i).Nonempty∧((S i).card:ℝ) ≤ M)(hPower:M ≤ K^n):
    ∃j:ℕ,1 ≤ j∧j ≤ n∧((S (j+1)).card:ℝ) ≤ K*(S j).card:=by
  by_contra! h
  have hBase:1 ≤ ((S 1).card:ℝ):=by exact_mod_cast (hN 1 (by omega)).1.card_pos
  have hGrow:∀j:ℕ,j ≤ n → K^j ≤ ((S (j+1)).card:ℝ):=by
    intro j
    induction j with
    |zero=>intro _;simpa using hBase
    |succ j ih=>
      intro hj
      have H:=h (j+1) (by omega) (by omega)
      calc
        _=K*K^j:=by rw [pow_succ,mul_comm]
        _ ≤ K*((S (j+1)).card:ℝ):=mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
        _ ≤ _:=H.le
  have hN' :=h (n) (by omega) le_rfl
  have hL:K^(n-1) ≤ ((S n).card:ℝ):=by simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hGrow (n-1) (by omega)
  have H:K^n<((S (n+1)).card:ℝ):=by
    rw [show n=(n-1)+1 by omega,pow_succ,Nat.sub_add_cancel (show 1 ≤ n by omega)]
    exact (mul_le_mul_of_nonneg_right hL (by linarith)).trans_lt (by simpa [mul_comm] using hN')
  exact not_le_of_gt H ((hN (n+1) le_rfl).2.trans hPower)

lemma chain_backward {G:Type*}[AddCommGroup G](S:ℕ → Finset G)(H:Finset G)(j:ℕ)
    (hN:∀i ≤ j,(S i).Nonempty){c:ℝ}(hc:0 ≤ c)
    (hR:∀i<j,∀x∈S (i+1),c*((S i).card:ℝ)^2 ≤ ((S (i+1)).card:ℝ)*(diffRep (S i) x).card)
    {q:ℝ}(hq:0 ≤ q)(t:G)(hT:q*(S j).card ≤ ((S j).filter fun x=>x-t∈H).card):
    ∃u:G,c^j*q*(S 0).card ≤ ((S 0).filter fun x=>x-u∈H).card:=by
  induction j generalizing q t with
  |zero=>exact ⟨t,by simpa using hT⟩
  |succ j ih=>
    obtain ⟨t',hT'⟩:=regular_backward_translate (S j) (S (j+1)) H (hN j (by omega)) (hN (j+1) le_rfl) hc hq t (hR j (by omega)) hT
    obtain ⟨u,hu⟩:=ih (fun i hi=>hN i (by omega)) (fun i hi=>hR i (by omega)) (mul_nonneg hc hq) t' hT'
    exact ⟨u,by rwa [pow_succ,show c^j*c*q=c^j*(c*q) by ring]⟩

/-- Exact finite asymmetric BSG, once the explicit input parameters
satisfy the chain-length and dyadic class budgets. The proof builds
actual subsets and both sum/difference estimates using the FULL
symmetric BSG theorem and finite backward concentration transfer. -/
theorem asym_BSG_finite {G:Type*}[AddCommGroup G](A B:Finset G)(hA:A.Nonempty)(hB:B.Nonempty)
    (n:ℕ)(hn:0<n)(τ:ℕ → ℝ){τmin M c K:ℝ}(hτmin:0<τmin)(hτ:∀i,0<τ i)
    (hτlo:∀i ≤ n+1,τmin ≤ τ i)(hStep:∀i,1 ≤ i → τ (i+1) ≤ (τ i)^2/2)
    (hAcap:(A.card:ℝ) ≤ τmin*M)(hBcap:(B.card:ℝ) ≤ M)
    (hc:0<c)(hc1:c ≤ 1)(hcBound:∀X:Finset G,(X.card:ℝ) ≤ M → c ≤ τmin/(2*((Nat.log 2 (X.card^2)+1:ℕ):ℝ)))
    (hK:1 ≤ K)(hKM:M ≤ K^n)
    (hE:2*τ 1*(A.card:ℝ)*(B.card:ℝ)^2 ≤ Finset.addEnergy A B):
    let θ:ℝ:=c^2/(2*K)
    let q:ℝ:=c^n*θ/4
    let K':ℝ:=65536*θ^(-10:ℤ)
    ∃A' ⊆ A,∃B' ⊆ B,τmin/2*(A.card:ℝ) ≤ A'.card∧q*(B.card:ℝ) ≤ B'.card∧
      ((A'+B').card:ℝ) ≤ 2*(K')^4/τmin*(A.card:ℝ)∧((A'-B').card:ℝ) ≤ 2*(K')^4/τmin*(A.card:ℝ):=by
  dsimp
  let θ:ℝ:=c^2/(2*K)
  let q:ℝ:=c^n*θ/4
  let K':ℝ:=65536*θ^(-10:ℤ)
  have hKpos:0<K:=by linarith
  have hθ:0<θ:=by unfold θ;positivity
  have hθ1:θ ≤ 1:=by unfold θ;apply (div_le_iff₀ (by positivity:0<2*K)).mpr;nlinarith
  have hq:0<q:=by unfold q;positivity
  have hK':0 ≤ K':=by unfold K';positivity
  obtain ⟨S,hS0,hSN,hSS,hSR⟩:=regular_symmetry_chain A B hA hB n τ hτmin hτ hτlo hStep hAcap hBcap hc hcBound hE
  obtain ⟨j,hj1,hjn,hGrowth⟩:=chain_small_growth S hn hK hSN hKM
  have hSB:(S j).Nonempty:=(hSN j (by omega)).1
  have hSX:(S (j+1)).Nonempty:=(hSN (j+1) (by omega)).1
  have hEnergy:=energy_of_regular_growth (S j) (S (j+1)) hSB hSX hc hKpos hGrowth (hSR j hjn)
  have hE':2*θ*((S j).card:ℝ)^3 ≤ (Finset.addEnergy (S j) (S j):ℝ):=by
    refine le_trans ?_ hEnergy
    unfold θ
    field_simp
    ring_nf <;> rfl
  obtain ⟨T,hTS,hTN,hTlow,hTSmall⟩:=symmetric_BSG (S j) hSB hθ hθ1 hE'
  have hTsym:T ⊆ symmetrySet A τmin:=by
    intro x hx
    exact (symm_iff hA hτmin).mpr ((mul_le_mul_of_nonneg_right (hτlo j (by omega)) (Nat.cast_nonneg _)).trans ((symm_iff hA (hτ _)).mp (hSS j hj1 (by omega) (hTS hx))))
  have hSmall:((T-T).card:ℝ) ≤ K'*(T.card:ℝ):=by
    refine hTSmall.trans ?_
    have H:=mul_le_mul_of_nonneg_left hTlow (show 0 ≤ K' by exact hK')
    have he:K'*(θ*((S j).card:ℝ)/4)=16384*θ^(-9:ℤ)*((S j).card:ℝ):=by
      unfold K'
      rw [zpow_neg,zpow_neg]
      simp only [zpow_ofNat]
      change 65536*(θ^10)⁻¹*(θ*((S j).card:ℝ)/4)=16384*(θ^9)⁻¹*((S j).card:ℝ)
      field_simp [hθ.ne']
      ring
    rwa [he] at H
  obtain ⟨t,ht⟩:=hTN
  let H:=T-T
  have hTsub:T ⊆ (S j).filter (fun x=>x-t∈H):=by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hTS hx,Finset.mem_sub.mpr ⟨x,hx,t,ht,rfl⟩⟩
  have hStart:θ/4*((S j).card:ℝ) ≤ ((S j).filter fun x=>x-t∈H).card:=by
    exact (by simpa [mul_comm,div_eq_mul_inv,mul_assoc,mul_left_comm] using hTlow : θ/4*((S j).card:ℝ) ≤ (T.card:ℝ)).trans (by exact_mod_cast Finset.card_le_card hTsub)
  obtain ⟨u,hu⟩:=chain_backward S H j (fun i hi=>(hSN i (by omega)).1) hc.le (fun i hi=>hSR i (by omega)) (by positivity:0 ≤ θ/4) t hStart
  rw [hS0] at hu
  have hBover:q*(B.card:ℝ) ≤ ((B.filter fun b=>b-u∈H).card:ℝ):=by
    have Hc:c^n ≤ c^j:=pow_le_pow_of_le_one hc.le hc1 hjn
    refine le_trans ?_ hu
    unfold q
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Hc (by positivity:0 ≤ θ/4)) (Nat.cast_nonneg _)
  exact asym_BSG_from_symmetry A B T hA hB ⟨t,ht⟩ hτmin hq hK' hTsym hSmall u hBover
end
end R339.CSWZ

end
