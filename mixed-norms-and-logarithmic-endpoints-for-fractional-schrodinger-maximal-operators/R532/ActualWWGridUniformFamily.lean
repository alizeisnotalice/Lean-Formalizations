module
public import R532.ActualWWPhysicalBucketSelection
public import R532.ActualCFJLZQuadtree

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5500000

def wwMortonLabel (n i:ℕ):GridPoint:=((cfjlzGridX n i:ℤ),(cfjlzGridY n i:ℤ))

theorem wwMortonLabel_inj (n:ℕ):Set.InjOn (wwMortonLabel n) (Set.Iio (4^n)):=by
  intro i hi j hj he
  have hx:=congrArg Prod.fst he
  have hy:=congrArg Prod.snd he
  change (cfjlzGridX n i:ℤ)=(cfjlzGridX n j:ℤ) at hx
  change (cfjlzGridY n i:ℤ)=(cfjlzGridY n j:ℤ) at hy
  exact cfjlzGrid_injective n hi hj (by exact_mod_cast hx) (by exact_mod_cast hy)

theorem wwMortonLabel_box (n i:ℕ):inBox n (wwMortonLabel n i):=by
  obtain ⟨hx,hy⟩:=cfjlzGrid_bounds n i
  unfold inBox wwMortonLabel gridBase
  exact ⟨Int.natCast_nonneg _,by simp only;exact_mod_cast hx,Int.natCast_nonneg _,by simp only;exact_mod_cast hy⟩

theorem wwMortonLabel_surj (n:ℕ){p:GridPoint}(hp:inBox n p):
    ∃i<4^n,wwMortonLabel n i=p:=by
  obtain ⟨h1,h2,h3,h4⟩:=hp
  have hX:p.1.toNat<2^n:=by
    have h:=Int.toNat_of_nonneg h1
    have hF:(p.1.toNat:ℤ)<(2:ℤ)^n:=by rwa[h]
    exact_mod_cast hF
  have hY:p.2.toNat<2^n:=by
    have h:=Int.toNat_of_nonneg h3
    have hF:(p.2.toNat:ℤ)<(2:ℤ)^n:=by rwa[h]
    exact_mod_cast hF
  obtain ⟨i,hi,hx,hy⟩:=cfjlzGrid_surjective n hX hY
  exact ⟨i,hi,Prod.ext (by simp [wwMortonLabel,hx,Int.toNat_of_nonneg h1])
    (by simp [wwMortonLabel,hy,Int.toNat_of_nonneg h3])⟩

theorem wwMortonLabel_parent (n l i:ℕ):
    coarseLabel l (wwMortonLabel (n+l) i)=wwMortonLabel n (i/4^l):=by
  obtain ⟨hx,hy⟩:=cfjlzGrid_ancestor n l i
  unfold coarseLabel wwMortonLabel gridBase
  apply Prod.ext <;> simp only
  · exact_mod_cast hx
  · exact_mod_cast hy

theorem wwMortonLabel_uniform {w N:ℕ}{S:Finset ℕ}{g:wwBranchProfile (4^w) N}
    (hS:∀i∈S,i<4^(w*N))(hReg:wwHasProfile (4^w) N S g):
    ∀j≤N,branchUniformAt (S.image (wwMortonLabel (w*N))) (w*j):=by
  intro j hj
  let d:=w*(N-j)
  let l:=w*j
  have he:w*N=d+l:=by dsimp[d,l];rw[←Nat.mul_add];congr;omega
  let P:=S.image (wwMortonLabel (w*N))
  let f:=fun i:ℕ=>i/(4^w)^j
  let g' := wwMortonLabel d
  have hF:∀i∈S,coarseLabel l (wwMortonLabel (w*N) i)=g' (f i):=by
    intro i hi;rw[he,wwMortonLabel_parent];dsimp[f,g',l];rw[pow_mul]
  have hFun:∀i∈S,f i<4^d:=by
    intro i hi
    have h:=hS i hi
    have hEq:4^(w*N)=4^d*(4^w)^j:=by rw[he,pow_add];congr 1;dsimp[l];rw[pow_mul]
    rw[hEq] at h
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 h
  refine ⟨wwLeafProduct g j,wwLeafProduct_pos g j,?_⟩
  intro q hq
  obtain ⟨p,hp,hpq⟩:=Finset.mem_image.mp hq
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
  have hq':f i∈wwNodeSet (4^w) S j:=Finset.mem_image_of_mem _ hi
  have hEq:pointFiber l P q=(S.filter (fun k=>f k=f i)).image (wwMortonLabel (w*N)):=by
    ext p;constructor
    · intro hp
      obtain ⟨hp,hpQ⟩:=Finset.mem_filter.mp hp
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hp
      rw[hF k hk,←hpq,hF i hi] at hpQ
      have hk':f k=f i:=wwMortonLabel_inj d (hFun k hk) (hFun i hi) hpQ
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hk,hk'⟩)
    · intro hp
      obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨hk,he'⟩:=Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hk,by rw[hF k hk,he',←hF i hi,hpq]⟩
  change (pointFiber l P q).card=wwLeafProduct g j
  rw[hEq,Finset.card_image_of_injOn (fun a ha b hb he=>wwMortonLabel_inj (w*N) (hS a (Finset.mem_filter.mp ha).1)
    (hS b (Finset.mem_filter.mp hb).1) he)]
  exact wwProfileLeafCard hReg j hj (f i) hq'

/-- Common dyadic uniform refinement of an arbitrary family of
actual grid rows: equal exact row cardinality, all parent depths
uniform, and an explicit small-power loss of original mass. -/
theorem ww_actual_grid_uniform_family {I:Type*}[DecidableEq I]{ξ:ℝ}(hξ:0 < ξ):
    ∃w₀:ℕ,∀w≥w₀,∀N:ℕ,∀J:Finset I,∀V:I→Finset GridPoint,
      (∀p∈J,∀z∈V p,inBox (w*N) z) →
      (0 < ∑p∈J,(V p).card) →
      ∃J'⊆J,J'.Nonempty∧∃k:ℕ,0<k∧∃W:I→Finset GridPoint,
        (∀p∈J',W p⊆V p∧(W p).card=k∧∀j≤N,branchUniformAt (W p) (w*j))∧
        (∑p∈J,((V p).card:ℝ))≤(delta (w*N))^(-ξ)*(k:ℝ)*J'.card:=by
  obtain ⟨B,hB,HB⟩:=ww_uniform_family_subpower (I:=I) (show 0 < ξ/2 by positivity)
  obtain ⟨w₀,hw₀⟩:=exists_nat_gt (B:ℝ)
  refine ⟨max w₀ 1,?_⟩
  intro w hw N J V hBox hPos
  have hBw:B ≤ 4^w:=by
    have h1:B ≤ w₀:=by exact_mod_cast hw₀.le
    have h2:w₀ ≤ w:=(le_max_left _ _).trans hw
    have h3:w ≤ 2^w:=(Nat.lt_two_pow_self (n:=w)).le
    exact (h1.trans h2).trans (h3.trans (Nat.pow_le_pow_left (by norm_num) _))
  let S:=fun p=>(Finset.range (4^(w*N))).filter (fun i=>wwMortonLabel (w*N) i∈V p)
  have hS:∀p∈J,(S p).image (wwMortonLabel (w*N))=V p:=by
    intro p hp
    ext z;constructor
    · intro hz;obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp hi).2
    · intro hz
      obtain ⟨i,hi,rfl⟩:=wwMortonLabel_surj _ (hBox p hp z hz)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,hz⟩)
  have hSC:∀p∈J,(S p).card=(V p).card:=by
    intro p hp;rw[←hS p hp,Finset.card_image_of_injOn (fun i hi j hj he=>wwMortonLabel_inj (w*N)
      (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) (Finset.mem_range.mp (Finset.mem_filter.mp hj).1) he)]
  obtain ⟨J₀,hJ₀,T,g,hReg,hMass⟩:=HB (4^w) hBw N J S
  let J':=J₀.filter (fun p=>(T p).Nonempty)
  let W:=fun p=>(T p).image (wwMortonLabel (w*N))
  let k:=wwLeafProduct g N
  have hJ':J'⊆J:=(Finset.filter_subset _ _).trans hJ₀
  have hk:0 < k:=wwLeafProduct_pos g N
  have hTC:∀p∈J',∀i∈T p,i<4^(w*N):=by
    intro p hp i hi
    exact Finset.mem_range.mp (Finset.mem_filter.mp ((hReg p (Finset.mem_filter.mp hp).1).1 hi)).1
  have hW:∀p∈J',W p⊆V p∧(W p).card=k∧∀j≤N,branchUniformAt (W p) (w*j):=by
    intro p hp
    obtain ⟨h1,h2⟩:=hReg p (Finset.mem_filter.mp hp).1
    refine ⟨?_,?_,wwMortonLabel_uniform (hTC p hp) h2⟩
    · rw[←hS p (hJ' hp)];exact Finset.image_subset_image h1
    · change ((T p).image (wwMortonLabel (w*N))).card=k
      rw[Finset.card_image_of_injOn (fun i hi j hj he=>wwMortonLabel_inj (w*N) (hTC p hp i hi) (hTC p hp j hj) he)]
      have hZero:∀i∈T p,i/(4^w)^N=0:=by
        intro i hi;exact Nat.div_eq_of_lt (by rw[←pow_mul];exact hTC p hp i hi)
      obtain ⟨i,hi⟩:=(Finset.mem_filter.mp hp).2
      have hZ:0∈wwNodeSet (4^w) (T p) N:=Finset.mem_image.mpr ⟨i,hi,hZero i hi⟩
      have hF:(T p).filter (fun i=>i/(4^w)^N=0)=T p:=Finset.filter_true_of_mem hZero
      have H:=wwProfileLeafCard h2 N le_rfl 0 hZ
      rwa[hF] at H
  have hMass':(∑p∈J,((V p).card:ℝ))≤(delta (w*N))^(-ξ)*(∑p∈J',((T p).card:ℝ)):=by
    rw[Finset.sum_congr rfl (fun p hp=>show ((V p).card:ℝ)=((S p).card:ℝ) by rw[hSC p hp])]
    have hEq:∑p∈J',((T p).card:ℝ)=∑p∈J₀,((T p).card:ℝ):=by
      rw[Finset.sum_filter];apply Finset.sum_congr rfl
      intro p hp;split
      · rfl
      · rename_i h;rw[Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero]
    rw[hEq]
    have he:((4^w:ℕ):ℝ)^(ξ/2*N)=(delta (w*N))^(-ξ):=by
      rw[Nat.cast_pow,Nat.cast_ofNat,show (4:ℝ)=(2:ℝ)^2 by norm_num,←pow_mul,←Real.rpow_natCast,←Real.rpow_mul (by norm_num),
        delta_rpow]
      congr 1;push_cast;ring
    rwa[he] at hMass
  have hJ'pos:J'.Nonempty:=by
    by_contra! h
    rw[h,Finset.sum_empty,mul_zero] at hMass'
    exact (not_lt_of_ge hMass') (by rw[←Nat.cast_sum];exact_mod_cast hPos)
  have hCount:∀p∈J',(T p).card=k:=by
    intro p hp;rw[←(hW p hp).2.1]
    exact (Finset.card_image_of_injOn (fun i hi j hj he=>wwMortonLabel_inj (w*N) (hTC p hp i hi) (hTC p hp j hj) he)).symm
  refine ⟨J',hJ',hJ'pos,k,hk,W,hW,?_⟩
  rw[Finset.sum_congr rfl (fun p hp=>show ((T p).card:ℝ)=(k:ℝ) by rw[hCount p hp])] at hMass'
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm (J'.card:ℝ),mul_assoc] using hMass'

end
end R532.OS29
