module

public import R411.ArrangementParent
public import R411.MainTheorems
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import R411.ChanDoubleSample
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.InnerProductSpace.Dual

/-! ## R411.ArrangementActual -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2800000
variable {d F : ℕ} (a : Fin F → DVec d) (c : Fin F → ℝ) (C:Set (DVec d))

/-- The rank-indexed vertex list of each actual full-dimensional simplex. -/
def simplexVertices (S:FullChain a c C):Fin (d+1)→DVec d:=
  fun i=>center a c C (atRank a c C S i)

lemma simplexVertices_independent (S:FullChain a c C):
    AffineIndependent ℝ (simplexVertices a c C S):=by
  let J:Fin (d+1)↪S.val:=⟨fun i=>⟨atRank a c C S i,atRank_mem a c C S i⟩,fun i j E=>Fin.ext (by
      have H:=congrArg (fun s:S.val=>normalRank a s.val.val) E
      change normalRank a (atRank a c C S i).val=normalRank a (atRank a c C S j).val at H
      rwa [atRank_rank,atRank_rank] at H)⟩
  exact (chain_independent a c C S.2.1).comp_embedding J

lemma simplexVertices_range (S:FullChain a c C):
    range (simplexVertices a c C S)=center a c C '' (S.val:Set (Face a c C)):=by
  change range (center a c C ∘ atRank a c C S)=_
  rw [Set.range_comp,atRank_all]

lemma simplexVertices_hull (S:FullChain a c C):
    convexHull ℝ (range (simplexVertices a c C S))=chainSimplex a c C S.val:=by
  rw [simplexVertices_range,chainSimplex]

lemma simplexVertices_no_cross (S:FullChain a c C)(j:Fin F):
    ¬∃ x∈convexHull ℝ (range (simplexVertices a c C S)),
       ∃ y∈convexHull ℝ (range (simplexVertices a c C S)),0<value a c j x ∧ value a c j y<0:=by
  have h (x:DVec d)(hx:x∈convexHull ℝ (range (simplexVertices a c C S))):
      x∈closedFace a c (atRank a c C S 0).val:=by
    rw [simplexVertices_hull] at hx
    apply chainSimplex_face a c C _ hx
    intro r hr
    have e: r∈range (atRank a c C S):=by rw [atRank_all];exact hr
    obtain ⟨i,rfl⟩:=e
    exact atRank_below a c C S (Fin.zero_le _)
  rintro ⟨x,hx,y,hy,xp,yp⟩
  have X:=h x hx j;have Y:=h y hy j
  cases sign:(atRank a c C S 0).val j with
  | none=> simp [sign,weakSign] at X;linarith
  | some t=>cases t
            · simp [sign,weakSign] at X;linarith
            · simp [sign,weakSign] at Y;linarith

/-- Actual arrangement simplex family in a bounded polyhedral parent with
W nonzero wall facets and N labeled sample hyperplanes. All cells are
genuine full simplices with disjoint interiors and no sampled-plane
crossing. Local cardinal bound is sensitive to the number of sampled
vertices in the *interior* of the parent rather than N^d. -/
theorem actualArrangement_counted {r N W:ℕ}
    (A:Fin N→DVec (r+1))(b:Fin N→ℝ)(P:Fin W→DVec (r+1))(e:Fin W→ℝ)
    (pNonzero:∀ j,P j≠0)(hi:(interior (geometryPolytope P e)).Nonempty)
    (R:ℝ)(hb:∀ x∈geometryPolytope P e,‖x‖≤R):
    ∃ (M:ℕ)(η:Fin M→Fin ((r+1)+1)→DVec (r+1)),
      (M:ℝ)≤(2:ℝ)^(r+1)*(chanSampleVertexWeight A b (geometryPolytope P e) (id:Fin N→Fin N)
        +((r+1:ℕ):ℝ)*W*((N:ℝ)+W)^r) ∧
      (∀ i,AffineIndependent ℝ (η i)) ∧
      (∀ i,convexHull ℝ (range (η i))⊆geometryPolytope P e) ∧
      ((⋃ i,convexHull ℝ (range (η i)))=geometryPolytope P e) ∧
      (∀ i j,i≠j→Disjoint (interior (convexHull ℝ (range (η i)))) (interior (convexHull ℝ (range (η j))))) ∧
      (∀ i j,¬∃ x∈convexHull ℝ (range (η i)),∃ y∈convexHull ℝ (range (η i)),
         0<b j+inner ℝ (A j) x ∧ b j+inner ℝ (A j) y<0) :=by
  let a:=combinedA A P
  let c:=combinedC b e
  let C:=geometryPolytope P e
  let wall:=wallSet N W
  let M:=Fintype.card (FullChain a c C)
  let E:Fin M≃FullChain a c C:=(Fintype.equivFin _).symm
  let η (i:Fin M):=simplexVertices a c C (E i)
  have bound:=fullChain_count a c C wall (combined_wall_nonzero A P pNonzero) (parent_interior_test A b P e)
  have wallBound:=boundaryTuple_count (F:=N+W) wall (r:=r)
  have sBound:=interiorTuple_sample_count A b P e
  have H:(M:ℝ)≤(((interiorTuples a c C wall).card:ℝ)+(boundaryTuples (d:=r+1) wall).card)*2^(r+1):=by exact_mod_cast bound
  have Wb:((boundaryTuples (d:=r+1) wall).card:ℝ)≤((r+1:ℕ):ℝ)*W*((N:ℝ)+W)^r:=by
    have K:=wallBound
    rw [show wall.card=W from wallSet_card] at K
    exact_mod_cast K
  have total := H.trans (mul_le_mul_of_nonneg_right (add_le_add sBound Wb) (by positivity))
  have Cconv:=geometryPolytope_convex P e
  have cover:=fullCover_eq a c C Cconv (geometryPolytope_closed P e) hi R hb (parent_scope A b P e)
  refine ⟨M,η,by simpa only [mul_comm ((2:ℝ)^(r+1))] using! total,fun i=> simplexVertices_independent a c C _,?_,?_,?_,?_⟩
  · intro i
    rw [show η i=simplexVertices a c C (E i) by rfl,simplexVertices_hull]
    exact chainSimplex_subset a c C Cconv
  · have H: (⋃ i:Fin M,convexHull ℝ (range (η i)))=FullCover a c C:=by
      ext x;constructor
      · rintro hx;obtain ⟨i,hi⟩:=mem_iUnion.mp hx
        change x∈convexHull ℝ (range (simplexVertices a c C (E i))) at hi
        rw [simplexVertices_hull] at hi
        exact mem_iUnion.mpr ⟨E i,hi⟩
      · intro hx
        obtain ⟨S,hS⟩:=mem_iUnion.mp hx
        refine mem_iUnion.mpr ⟨E.symm S,?_⟩
        change x∈convexHull ℝ (range (simplexVertices a c C (E (E.symm S))))
        rwa [E.apply_symm_apply,simplexVertices_hull]
    exact H.trans cover
  · intro i j ne
    change Disjoint (interior (convexHull ℝ (range (simplexVertices a c C (E i)))))
      (interior (convexHull ℝ (range (simplexVertices a c C (E j)))))
    rw [simplexVertices_hull,simplexVertices_hull]
    exact chain_interiors_disjoint a c C (E i).2.1 (E j).2.1 (E i).2.2 (E j).2.2
      (fun eq=>ne (E.injective (Subtype.ext eq)))
  · intro i j
    have Z:=simplexVertices_no_cross a c C (E i) (Fin.castAdd W j)
    dsimp only [a,c,η] at *
    simpa only [value,combinedA_sample,combinedC_sample] using! Z

end
end R411.Arrangement

end

/-! ## R411.ChanLocalCut -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2900000

lemma chanVertexWeight_subtype {d:ℕ} {H:Type} [Fintype H] (S:Finset H)
    (a:H→DVec d) (c:H→ℝ) (C:Set (DVec d)) (w:H→ℝ) (hw:∀ h,0   ≤   w h) :
    chanVertexWeight (a ∘ (Subtype.val : ↥S→H)) (c ∘ Subtype.val) C (w ∘ Subtype.val)  ≤  
    chanVertexWeight a c C w := by
  classical
  unfold chanVertexWeight
  let E:(Fin d→↥S) ↪ (Fin d→H) := ⟨fun g=>Subtype.val ∘ g,by
    intro x y h
    funext j
    exact Subtype.ext (congrFun h j)⟩
  let f (g:Fin d→H):ℝ := if ∃ x∈interior C,chanVertexPoint a c g=some x then ∏ j,w (g j) else 0
  have H : (∑ g∈(Finset.univ.map E),f g) ≤ ∑ g:Fin d→H,f g :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun g _ _=>by
      dsimp[f]; split_ifs
      · exact Finset.prod_nonneg (fun j _=>hw _)
      · exact le_rfl)
  rw [Finset.sum_map] at H
  exact H

/-- Actual strict chart crossings of a child subset of a closed simplex
are among the strict-sign vertex crossings. -/
lemma chanCrossMask_memSignCross {d k:ℕ} {H:Type} [Fintype H]
    (a:H→DVec d) (c:H→ℝ) (p:Fin k→DVec d) (C:Set (DVec d))
    (hC:C⊆convexHull ℝ (range p)) (h:H)
    (hc:actualChartFrequency (c h) (a h)∈actualCrossMask C) :
    h∈chanSimplexSignCross (fun h=>actualChartFrequency (c h) (a h)) (fun j=>actualChartDirection (p j)) := by
  have H := chanCrossMask_simplex_subset p hC hc
  apply Finset.mem_filter.mpr
  simpa only [Finset.mem_univ,true_and,←actualChartEval_eq_inner] using! H

def chanArrangementConstant (d F:ℕ) : ℝ :=
    (2:ℝ)^d*(1+(d:ℝ)*F*(max 1 (F:ℝ))^(d-1))

lemma chanArrangementCount_simple {d N F:ℕ} (X:ℝ) (hX:0  ≤  X) :
    (2:ℝ)^d*(X+(d:ℝ)*F*((N:ℝ)+F)^(d-1))  ≤  
      chanArrangementConstant d F*(X+((N:ℝ)+1)^(d-1)) := by
  let T:ℝ := max 1 (F:ℝ)
  have hT1:1  ≤  T:=le_max_left _ _
  have hTF:(F:ℝ)  ≤  T:=le_max_right _ _
  have hN : (N:ℝ)+F  ≤  T*((N:ℝ)+1) := by
    have H:=mul_le_mul_of_nonneg_right hT1 (Nat.cast_nonneg (α:=ℝ) N)
    nlinarith
  have HP:=pow_le_pow_left₀ (show 0  ≤  (N:ℝ)+F by positivity) hN (d-1)
  rw [mul_pow] at HP
  let D:ℝ:=(d:ℝ)*F*T^(d-1)
  have hD:0  ≤  D:=by dsimp[D];positivity
  unfold chanArrangementConstant
  change (2:ℝ)^d*(X+(d:ℝ)*F*((N:ℝ)+F)^(d-1))  ≤  (2:ℝ)^d*(1+D)*(X+((N:ℝ)+1)^(d-1))
  have H:=mul_le_mul_of_nonneg_left HP (show 0  ≤  (d:ℝ)*F by positivity)
  have HH : X+(d:ℝ)*F*((N:ℝ)+F)^(d-1)  ≤  (1+D)*(X+((N:ℝ)+1)^(d-1)) := by
    have H1 : (d:ℝ)*F*((N:ℝ)+F)^(d-1) ≤ D*((N:ℝ)+1)^(d-1) := by
      convert H using 1 <;> dsimp[D] <;> ring
    nlinarith only [H1,mul_nonneg hD hX,pow_nonneg (show 0  ≤  (N:ℝ)+1 by positivity) (d-1)]
  exact (mul_le_mul_of_nonneg_left HH (by positivity : 0  ≤  (2:ℝ)^d)).trans_eq (by ring)

/-- Relabeling a sample does not change its actual ordered sampled-vertex
moment. -/
lemma chanSampleVertexWeight_relabel {d N:ℕ} {H:Type} (a:H→DVec d) (c:H→ℝ)
    (C:Set (DVec d)) (x:Fin N→H) :
    chanSampleVertexWeight (a ∘ x) (c ∘ x) C (id:Fin N→Fin N)=chanSampleVertexWeight a c C x := by
  unfold chanSampleVertexWeight chanVertexIndicator chanVertexPoint
  rfl

/-- Complete X-sensitive net/arrangement on a bounded full-dimensional
parent. Each actual simplex has bounded total weight of *all* strict
crossing hyperplanes. The parent crossing mass, not global total mass,
occurs in the lower-dimensional term. -/
theorem chanLocalCut_exists {r F b m:ℕ} {H:Type} [Fintype H]
    (hd:2  ≤  r+1) (hb:0 < b) (hm:r+1  ≤  m)
    (hGrowth:∀ N  ≤  b,8*chanPatternCap (r+2) (r+2) N  ≤  2^m)
    (hKb:chanArrangementConstant (r+1) F  ≤  (b:ℝ)/4)
    (a:H→DVec (r+1)) (c:H→ℝ) (w:H→ℝ) (hw:∀ h,0 < w h)
    (P:Fin F→DVec (r+1)) (e:Fin F→ℝ)
    (hP:∀ j,P j≠0) (hInt:(interior (geometryPolytope P e)).Nonempty)
    (R:ℝ) (hBound:∀ x∈geometryPolytope P e,‖x‖  ≤  R) :
    ∃ (M:ℕ) (η:Fin M→Fin (r+2)→DVec (r+1)),
      (M:ℝ)  ≤  (b:ℝ)/4 ∧
      (∀ i,AffineIndependent ℝ (η i)) ∧
      (∀ i,convexHull ℝ (range (η i))⊆geometryPolytope P e) ∧
      ((⋃ i,convexHull ℝ (range (η i)))=geometryPolytope P e) ∧
      (∀ i j,i≠j→Disjoint (interior (convexHull ℝ (range (η i)))) (interior (convexHull ℝ (range (η j))))) ∧
      (∀ i,(∑ h∈Finset.univ.filter (fun h=>actualChartFrequency (c h) (a h)∈actualCrossMask (convexHull ℝ (range (η i)))),w h)  ≤  
        16*(m:ℝ)*(chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) F)*
          (chanVertexWeight a c (geometryPolytope P e) w)^(((r+1:ℕ):ℝ)⁻¹)+
        chanBoundaryCoeff (r+1) b (chanArrangementConstant (r+1) F)*
          (∑ h∈Finset.univ.filter (fun h=>actualChartFrequency (c h) (a h)∈actualCrossMask (geometryPolytope P e)),w h))) := by
  classical
  let C:=geometryPolytope P e
  let S:=Finset.univ.filter (fun h=>actualChartFrequency (c h) (a h)∈actualCrossMask C)
  let K:=chanArrangementConstant (r+1) F
  let A:↥S→DVec (r+1):=a ∘ Subtype.val
  let c':↥S→ℝ:=c ∘ Subtype.val
  let w':↥S→ℝ:=w ∘ Subtype.val
  let X:=chanVertexWeight a c C w
  let V:=chanVertexCoeff (r+1) b K*X^(((r+1:ℕ):ℝ)⁻¹)+
        chanBoundaryCoeff (r+1) b K*(∑ h∈S,w h)
  have hK:0 < K:=by dsimp[K,chanArrangementConstant];positivity
  have hX:0  ≤  X:=chanVertexWeight_nonneg _ _ _ _ (fun h=>(hw h).le)
  have hW : 0  ≤  ∑ h∈S,w h := Finset.sum_nonneg (fun h _=>(hw h).le)
  have hV:0  ≤  V:=by dsimp[V,chanBoundaryCoeff,chanVertexCoeff]; positivity
  by_cases hS:S.Nonempty
  · letI:Nonempty ↥S:=⟨⟨hS.choose,hS.choose_spec⟩⟩
    obtain ⟨N,x,hCost,hNet⟩:=chanLocalWeightedNet (k:=r+2) hd hb hm hGrowth K hK hKb A c' C w' (fun h=>hw h.val)
    obtain ⟨M,η,hM,hAI,hSub,hCover,hDisj,hNo⟩:=
      Arrangement.actualArrangement_counted (A ∘ x) (c' ∘ x) P e hP hInt R hBound
    have hM' : (M:ℝ)  ≤  (b:ℝ)/4 := by
      rw [chanSampleVertexWeight_relabel] at hM
      exact hM.trans ((chanArrangementCount_simple _ (chanSampleVertexWeight_nonneg A c' C x)).trans hCost)
    refine ⟨M,η,hM',hAI,hSub,hCover,hDisj,?_⟩
    intro i
    let z (j:Fin (r+2)):=actualChartDirection (η i j)
    have hNo' : ∀ j,x j∉chanSimplexSignCross (fun h=>actualChartFrequency (c' h) (A h)) z := by
      intro j hj
      obtain ⟨⟨l,hl⟩,⟨t,ht⟩⟩:=(Finset.mem_filter.mp hj).2
      change 0 < inner ℝ (actualChartFrequency (c' (x j)) (A (x j))) (actualChartDirection (η i l)) at hl
      change inner ℝ (actualChartFrequency (c' (x j)) (A (x j))) (actualChartDirection (η i t)) < 0 at ht
      rw [←actualChartEval_eq_inner,actualChartEval_frequency] at hl ht
      exact hNo i j ⟨η i l,subset_convexHull ℝ _ (mem_range_self l),η i t,subset_convexHull ℝ _ (mem_range_self t),hl,ht⟩
    let L:=chanSimplexSignCross (fun h=>actualChartFrequency (c' h) (A h)) z
    let G := Finset.univ.filter (fun h=>actualChartFrequency (c h) (a h)∈actualCrossMask (convexHull ℝ (range (η i))))
    have hG : G⊆S := by
      intro h hh
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,chanCrossMask_mono (hSub i) (Finset.mem_filter.mp hh).2⟩
    have hSum : (∑ h∈G,w h)  ≤  ∑ h∈L,w' h := by
      rw [←Finset.sum_coe_sort G w]
      let E:↥G ↪ ↥S := ⟨fun h=>⟨h.val,hG h.property⟩,by
        intro h g he;exact Subtype.ext (congrArg (fun x:↥S=>x.val) he)⟩
      have hsub : Finset.univ.map E⊆L := by
        intro h hh
        obtain ⟨g,hg,rfl⟩:=Finset.mem_map.mp hh
        exact chanCrossMask_memSignCross A c' (η i) _ (Subset.refl _) (E g) (Finset.mem_filter.mp g.property).2
      have H := Finset.sum_le_sum_of_subset_of_nonneg hsub (f:=w') (fun h _ _=>(hw h.val).le)
      rw [Finset.sum_map] at H
      exact H
    have hV' : chanVertexWeight A c' C w'  ≤  X := chanVertexWeight_subtype S a c C w (fun h=>(hw h).le)
    have hSW : (∑ h:↥S,w' h)=∑ h∈S,w h := by exact Finset.sum_coe_sort S w
    refine hSum.trans ((hNet z hNo').trans ?_)
    rw [hSW]
    exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (chanVertexWeight_nonneg A c' C w' (fun h=>(hw h.val).le)) hV' (by positivity))
      (by unfold chanVertexCoeff;positivity)) _) (by positivity)
  · let A0 : Fin 0→DVec (r+1):=Fin.elim0
    let c0 : Fin 0→ℝ:=Fin.elim0
    obtain ⟨M,η,hM,hAI,hSub,hCover,hDisj,hNo⟩:=
      Arrangement.actualArrangement_counted A0 c0 P e hP hInt R hBound
    have hZ:chanSampleVertexWeight A0 c0 C (id:Fin 0→Fin 0)=0 := by
      unfold chanSampleVertexWeight
      letI:IsEmpty (Fin (r+1) ↪ Fin 0):=⟨fun f=>Fin.elim0 (f 0)⟩
      simp
    have hM' : (M:ℝ)  ≤  (b:ℝ)/4 := by
      refine hM.trans ((chanArrangementCount_simple _ (chanSampleVertexWeight_nonneg A0 c0 C id)).trans ?_)
      simpa [hZ,K] using! hKb
    refine ⟨M,η,hM',hAI,hSub,hCover,hDisj,?_⟩
    intro i
    have hE : (Finset.univ.filter (fun h=>actualChartFrequency (c h) (a h)∈actualCrossMask (convexHull ℝ (range (η i)))):Finset H)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro h hh
      apply hS
      exact ⟨h,Finset.mem_filter.mpr ⟨Finset.mem_univ _,chanCrossMask_mono (hSub i) (Finset.mem_filter.mp hh).2⟩⟩
    rw [hE,Finset.sum_empty]
    exact mul_nonneg (by positivity) hV

end
end R411

end

/-! ## R411.ChanGlobalParameters -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Topology Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

def chanNetExponent (d k:ℕ) := 3+(2*d+3)*(2*k)

lemma chanNetGrowth_pow2 {d k s N:ℕ}
    (hb:3  ≤  2^s) (hd:d+2  ≤  2^s) (hN:N  ≤  2^s) :
    8*chanPatternCap (d+1) k N  ≤  2^(chanNetExponent d k*s) := by
  let b:ℕ:=2^s
  have hb' : 0 < b := by dsimp[b];positivity
  have hP : 2*N+1  ≤  b^2 := by
    change N  ≤  b at hN
    nlinarith [show 3  ≤  b from hb,Nat.mul_le_mul_left 2 hN]
  have hC : (d+2)*(2*N+1)^(d+1)  ≤  b^(2*d+3) := by
    calc
      _  ≤  b*(b^2)^(d+1) := Nat.mul_le_mul hd (Nat.pow_le_pow_left hP _)
      _=b^(2*d+3) := by rw [←pow_mul,←pow_succ'];congr 1
  have H : 8*chanPatternCap (d+1) k N  ≤  b^3*(b^(2*d+3))^(2*k) := by
    unfold chanPatternCap
    apply Nat.mul_le_mul
    · calc
        8=2^3 := rfl
        _  ≤  b^3 := Nat.pow_le_pow_left (by omega) _
    · apply Nat.pow_le_pow_left
      exact hC
  refine H.trans_eq ?_
  calc
    _=b^(chanNetExponent d k) := by
      change b^3*(b^(2*d+3))^(2*k)=b^(chanNetExponent d k)
      rw [←pow_mul b (2*d+3) (2*k),←pow_add b 3 ((2*d+3)*(2*k))]; rfl
    _=2^(chanNetExponent d k*s) := by dsimp[b]; rw [←pow_mul,mul_comm]

lemma chanPow2_rpow (s:ℕ) (t:ℝ) :
    ((2:ℝ)^s)^t=Real.exp (Real.log 2*(s:ℝ)*t) := by
  rw [←Real.rpow_natCast_mul (by norm_num : 0  ≤  (2:ℝ)),Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ))]
  congr 1
  ring

lemma chanPow2_weighted_decay {t:ℝ} (ht:0 < t) :
    Tendsto (fun s:ℕ=>(s:ℝ)*((2:ℝ)^s)^(-t)) atTop (𝓝 0) := by
  have hLog:0 < Real.log 2:=Real.log_pos (by norm_num)
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (Real.log 2*t) (mul_pos hLog ht)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop)
  convert H using 1
  ext s
  simp only [Function.comp_apply,Real.rpow_one,chanPow2_rpow]
  congr 1
  ring

lemma chanPow2_decay {t:ℝ} (ht:0 < t) :
    Tendsto (fun s:ℕ=>((2:ℝ)^s)^(-t)) atTop (𝓝 0) := by
  have hLog:0 < Real.log 2:=Real.log_pos (by norm_num)
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (Real.log 2*t) (mul_pos hLog ht)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop)
  convert H using 1
  ext s
  simp only [Function.comp_apply,Real.rpow_zero,one_mul,chanPow2_rpow]
  congr 1
  ring

lemma chanBoundaryCoeff_closed {d b:ℕ} (hd:2  ≤  d) (hb:0 < b) {K:ℝ} (hK:0 < K) :
    (b:ℝ)*chanBoundaryCoeff d b K/(b:ℝ)^(β d)=
      2*(8*K)^(((d-1:ℕ):ℝ)⁻¹)*(b:ℝ)^(-(β d-α0 d))+(b:ℝ)^(-β d) := by
  have hbR:0 < (b:ℝ) := by exact_mod_cast hb
  have hdEq:((d-1:ℕ):ℝ)=(d:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1  ≤  d),Nat.cast_one]
  have hExp : 1-((d-1:ℕ):ℝ)⁻¹-β d=-(β d-α0 d) := by rw [α0,hdEq,one_div];ring
  unfold chanBoundaryCoeff
  rw [Real.div_rpow (by positivity) hbR.le,mul_add,mul_inv_cancel₀ hbR.ne',add_div]
  have H : (b:ℝ)*(2*((8*K)^(((d-1:ℕ):ℝ)⁻¹)/(b:ℝ)^(((d-1:ℕ):ℝ)⁻¹)))/(b:ℝ)^(β d) =
      2*(8*K)^(((d-1:ℕ):ℝ)⁻¹)*((b:ℝ)^(1-((d-1:ℕ):ℝ)⁻¹-β d)) := by
    rw [Real.rpow_sub hbR,Real.rpow_sub hbR,Real.rpow_one]
    ring
  rw [H,hExp,Real.rpow_neg hbR.le (β d),one_div]

/-- Fixed b can absorb the lower-dimensional boundary penalty without
loss in the leading exponent. Choose b=2^s, while sample size exponent
m grows only linearly in s. All constants depend only on d and the
bounded-facet arrangement constant, and not on the points or weights. -/
theorem chanRefinement_parameters {d:ℕ} (hd:2  ≤  d) (k:ℕ) {K B:ℝ}
    (hK:0 < K) (hB:0 < B) :
    ∃ b m p:ℕ, 4  ≤  b ∧ d  ≤  m ∧ K  ≤  (b:ℝ)/4 ∧
      (∀ N  ≤  b,8*chanPatternCap (d+1) k N  ≤  2^m) ∧
      Real.exp B*(16*(m:ℝ)*B*chanBoundaryCoeff d b K)  ≤  (p:ℝ)/(b:ℝ) ∧
      (p:ℝ)  ≤  (b:ℝ)^(β d)/2 := by
  let M:=chanNetExponent d k
  have hM:0 < M:=by dsimp[M,chanNetExponent];omega
  have hβ:0 < β d := (tree_exponents_order hd).1.trans (tree_exponents_order hd).2.1
  have hGap:0 < β d-α0 d := sub_pos.mpr ((α0_lt_γ hd).trans (tree_exponents_order hd).2.1)
  let b (s:ℕ):ℕ:=2^s
  let m (s:ℕ):ℕ:=M*s
  let T (s:ℕ):ℝ:=(b s:ℝ)*Real.exp B*(16*(m s:ℝ)*B*chanBoundaryCoeff d (b s) K)
  let p (s:ℕ):ℕ:=⌈T s⌉₊
  have hbn : Tendsto b atTop atTop := by
    apply tendsto_atTop_mono (f:=id) _ tendsto_id
    intro s
    change s ≤ 2^s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ]
      have H:0 < (2:ℕ)^s := by positivity
      omega
  have hmn : Tendsto m atTop atTop := by
    apply tendsto_atTop_mono (f:=id) _ tendsto_id
    intro s
    change s ≤ M*s
    simpa using! (Nat.mul_le_mul_right s (show 1 ≤ M by omega))
  have hT0 : Tendsto (fun s:ℕ=>(T s+1)/(b s:ℝ)^(β d)) atTop (𝓝 0) := by
    let C:ℝ:=Real.exp B*16*(M:ℝ)*B
    let D:ℝ:=2*(8*K)^(((d-1:ℕ):ℝ)⁻¹)
    have h1 := (chanPow2_weighted_decay hGap).const_mul (C*D)
    have h2 := (chanPow2_weighted_decay hβ).const_mul C
    have h3 := chanPow2_decay hβ
    convert ((h1.add h2).add h3) using 1
    · ext s
      let Q:ℝ := b s
      have hQ:0 < Q := by dsimp[Q,b];positivity
      have HE:=chanBoundaryCoeff_closed hd (show 0 < b s by dsimp[b];positivity) hK
      dsimp only [T]
      rw [add_div]
      change Q*Real.exp B*(16*(m s:ℝ)*B*chanBoundaryCoeff d (b s) K)/Q^(β d)+1/Q^(β d)=_
      rw [show Q*Real.exp B*(16*(m s:ℝ)*B*chanBoundaryCoeff d (b s) K)/Q^(β d) =
          Real.exp B*16*(m s:ℝ)*B*(Q*chanBoundaryCoeff d (b s) K/Q^(β d)) by ring]
      rw [HE,one_div,←Real.rpow_neg hQ.le]
      dsimp[m,b,Q,C,D]
      push_cast
      ring
    · ring_nf
  have hTarget : ∀ᶠ s in atTop,(T s+1)/(b s:ℝ)^(β d) < 1/2 :=
    hT0.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  have hBreal : Tendsto (fun s=>(b s:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hbn
  obtain ⟨s,hs,hmd,hKb,hTp⟩ := (hbn.eventually (eventually_ge_atTop (max 4 (d+2))) |>.and
    ((hmn.eventually (eventually_ge_atTop d)).and ((hBreal.eventually (eventually_ge_atTop (4*K))).and hTarget))).exists
  have hbs:4  ≤  b s := (le_max_left _ _).trans hs
  have hbs0:0 < (b s:ℝ) := by exact_mod_cast (show 0 < b s by omega)
  have hTs:0  ≤  T s := by dsimp[T,chanBoundaryCoeff];positivity
  refine ⟨b s,m s,p s,hbs,hmd,by linarith,?_,?_,?_⟩
  · intro N hN
    exact chanNetGrowth_pow2 (show 3 ≤ 2^s from (show 3 ≤ b s by omega)) ((le_max_right _ _).trans hs) hN
  · apply (le_div_iff₀ hbs0).mpr
    have H: T s  ≤  p s := Nat.le_ceil _
    dsimp[T] at H
    convert H using 1 <;> ring
  · have H : (p s:ℝ) < T s+1 := Nat.ceil_lt_add_one hTs
    have HH := (div_lt_iff₀ (Real.rpow_pos_of_pos hbs0 _)).mp hTp
    linarith
end
end R411

end

/-! ## R411.ChanPartitionData -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

/-- Actual finite partition of labelled points into nonempty assigned
cells, with fixed-complexity closed bounded full-dimensional polyhedra
and pairwise disjoint interiors. Cells may meet at boundary points. -/
structure ChanPartitionCells (d F:ℕ) (Q:Type) [Fintype Q] (y:Q→DVec d) where
  I:Type
  instI:Fintype I
  a:I→Fin F→DVec d
  c:I→Fin F→ℝ
  hA:∀ i j,a i j≠0
  hInt:∀ i,(interior (geometryPolytope (a i) (c i))).Nonempty
  hBound:∀ i,∃ R:ℝ,∀ x∈geometryPolytope (a i) (c i),‖x‖ ≤ R
  path:Q→I
  hSurj:Function.Surjective path
  hMem:∀ q,y q∈geometryPolytope (a (path q)) (c (path q))
  hDisj:∀ i j,i≠j→Disjoint (interior (geometryPolytope (a i) (c i))) (interior (geometryPolytope (a j) (c j)))

attribute [instance] ChanPartitionCells.instI

def ChanPartitionCells.cell {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (i:P.I) : Set (DVec d) := geometryPolytope (P.a i) (P.c i)

def ChanPartitionCells.fiber {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (i:P.I) := {q:Q // P.path q=i}

instance ChanPartitionCells.fiberFintype {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (i:P.I) : Fintype (P.fiber i) :=
  by unfold ChanPartitionCells.fiber; exact Fintype.ofFinite _

lemma ChanPartitionCells.fiber_card_sum {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) : (∑ i:P.I,Fintype.card (P.fiber i))=Fintype.card Q := by
  let E : (Σ i:P.I,P.fiber i) ≃ Q :=
    { toFun:=fun p=>p.2.val
      invFun:=fun q=>⟨P.path q,⟨q,rfl⟩⟩
      left_inv:=by rintro ⟨i,q,hq⟩; subst i; rfl
      right_inv:=fun _=>rfl }
  rw [←Fintype.card_sigma]
  exact Fintype.card_congr E

/-- A genuine refinement inside one parent, including total child count
and every assigned-point capacity. -/
structure ChanChildCells {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (i:P.I) (b cap:ℕ) where
  D:ChanPartitionCells d F (P.fiber i) (fun q=>y q.val)
  sub:∀ j,D.cell j⊆P.cell i
  hCount:(Fintype.card D.I:ℝ) ≤ (b:ℝ)/4+(Fintype.card (P.fiber i):ℝ)/cap
  hCap:∀ j,Fintype.card (D.fiber j) ≤ cap

def ChanPartitionCells.combine {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) {b cap:ℕ} (D:∀ i:P.I,ChanChildCells P i b cap) :
    ChanPartitionCells d F Q y where
  I:=Σ i:P.I,(D i).D.I
  instI:=inferInstance
  a:=fun p=>(D p.1).D.a p.2
  c:=fun p=>(D p.1).D.c p.2
  hA:=fun p j=>(D p.1).D.hA p.2 j
  hInt:=fun p=>(D p.1).D.hInt p.2
  hBound:=fun p=>(D p.1).D.hBound p.2
  path:=fun q=>⟨P.path q,(D (P.path q)).D.path ⟨q,rfl⟩⟩
  hSurj:=by
    rintro ⟨i,j⟩
    obtain ⟨q,hq⟩:=(D i).D.hSurj j
    refine ⟨q.val,?_⟩
    obtain ⟨q,h⟩:=q
    change P.path q=i at h
    subst i
    exact Sigma.ext rfl (heq_of_eq hq)
  hMem:=fun q=>(D (P.path q)).D.hMem ⟨q,rfl⟩
  hDisj:=by
    rintro ⟨i,u⟩ ⟨j,v⟩ hne
    by_cases he:i=j
    · subst j
      exact (D i).D.hDisj u v (fun h=>hne (by subst v;rfl))
    · exact (P.hDisj i j he).mono (interior_mono ((D i).sub u)) (interior_mono ((D j).sub v))

lemma ChanPartitionCells.combine_card {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) {b cap:ℕ} (D:∀ i:P.I,ChanChildCells P i b cap) :
    (Fintype.card (P.combine D).I:ℝ) ≤ (Fintype.card P.I:ℝ)*(b:ℝ)/4+(Fintype.card Q:ℝ)/cap := by
  change (Fintype.card (Σ i:P.I,(D i).D.I):ℝ) ≤ _
  rw [Fintype.card_sigma,Nat.cast_sum]
  refine (Finset.sum_le_sum (fun i _=>(D i).hCount)).trans_eq ?_
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.sum_div,←Nat.cast_sum,
    P.fiber_card_sum]
  ring

lemma ChanPartitionCells.combine_parent_card {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) {b cap:ℕ} (D:∀ i:P.I,ChanChildCells P i b cap) (i:P.I) :
    (Finset.univ.filter (fun j:(P.combine D).I=>j.1=i)).card=Fintype.card (D i).D.I := by
  classical
  symm
  rw [←Finset.card_univ]
  apply Finset.card_bij (fun j _=>⟨i,j⟩)
  · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  · intro j k hj hk h
    exact eq_of_heq ((Sigma.mk.inj_iff.mp h).2)
  · rintro ⟨j,k⟩ h
    have he:j=i := (Finset.mem_filter.mp h).2
    subst j
    exact ⟨k,Finset.mem_univ _,rfl⟩

lemma ChanPartitionCells.combine_fiber_card {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) {b cap:ℕ} (D:∀ i:P.I,ChanChildCells P i b cap)
    (j:(P.combine D).I) :
    Fintype.card ((P.combine D).fiber j)=Fintype.card ((D j.1).D.fiber j.2) := by
  classical
  rcases j with ⟨i,j⟩
  let f (q:(P.combine D).fiber ⟨i,j⟩) : (D i).D.fiber j := by
    obtain ⟨a,ha⟩:=q
    have h:P.path a=i:=congrArg Sigma.fst ha
    refine ⟨⟨a,h⟩,?_⟩
    change (⟨P.path a,(D (P.path a)).D.path ⟨a,rfl⟩⟩ : Σ i:P.I,(D i).D.I)=⟨i,j⟩ at ha
    revert j
    subst i
    intro j ha
    exact eq_of_heq (Sigma.mk.inj_iff.mp ha).2
  let g (q:(D i).D.fiber j) : (P.combine D).fiber ⟨i,j⟩ := by
    obtain ⟨⟨a,ha⟩,hq⟩:=q
    refine ⟨a,?_⟩
    change P.path a=i at ha
    subst i
    exact Sigma.ext rfl (heq_of_eq hq)
  letI : Fintype ((P.combine D).fiber ⟨i,j⟩) := ChanPartitionCells.fiberFintype (P.combine D) ⟨i,j⟩
  exact Fintype.card_congr ⟨f,g,fun a=>Subtype.ext rfl,fun a=>Subtype.ext (Subtype.ext rfl)⟩

end
end R411

end

/-! ## R411.ChanPartitionRefinement -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000

/-- Capacity-only geometric interface. It demands actual assigned
subcells, independent of all hyperplane weights; the caller constructs
the triangulation and weighted crossing proof. -/
def ChanCapacityReceiver {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (b cap:ℕ) : Prop :=
    ∀ i:P.I,∀ {M:ℕ} (η:Fin M→Fin (d+1)→DVec d),
      (M:ℝ)  ≤  (b:ℝ)/4 →
      (∀ j,AffineIndependent ℝ (η j)) →
      (∀ j,convexHull ℝ (range (η j))⊆P.cell i) →
      (⋃ j,convexHull ℝ (range (η j)))=P.cell i →
      (∀ j k,j≠k→Disjoint (interior (convexHull ℝ (range (η j)))) (interior (convexHull ℝ (range (η k))))) →
      ∃ D:ChanChildCells P i b cap,∀ j:D.D.I,∃ l,D.D.cell j⊆convexHull ℝ (range (η l))

def chanCrossCount {d:ℕ} {I:Type} [Fintype I] (C:I→Set (DVec d)) (ξ:DVec (d+1)) : ℕ :=
    (Finset.univ.filter (fun j=>ξ∈actualCrossMask (C j))).card

lemma chanWeighted_crossCount_sum {d:ℕ} {H I:Type} [Fintype H] [Fintype I]
    (C:I→Set (DVec d)) (ξ:H→DVec (d+1)) (w:H→ℝ) (b:ℕ) :
    (∑ h,w h*((chanCrossCount C (ξ h):ℝ)/(b:ℝ))) =
      (∑ j:I,∑ h∈Finset.univ.filter (fun h=>ξ h∈actualCrossMask (C j)),w h)/(b:ℝ) := by
  classical
  unfold chanCrossCount
  simp_rw [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,←mul_div_assoc,Finset.mul_sum]
  rw [←Finset.sum_div,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro h hh
  split_ifs <;> ring

lemma chanLocal_weight_sum_subcell {d:ℕ} {H:Type} [Fintype H] (ξ:H→DVec (d+1))
    (w:H→ℝ) (hw:∀ h,0  ≤  w h) {C B:Set (DVec d)} (hCB:C⊆B) :
    (∑ h∈Finset.univ.filter (fun h=>ξ h∈actualCrossMask C),w h)  ≤  
      ∑ h∈Finset.univ.filter (fun h=>ξ h∈actualCrossMask B),w h := by
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun h _ _=>hw h)
  intro h hh
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,chanCrossMask_mono hCB (Finset.mem_filter.mp hh).2⟩

def chanPartitionCross {d F:ℕ} {Q H:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (ξ:H→DVec (d+1)) (i:P.I) (h:H) : Bool :=
    decide (ξ h∈actualCrossMask (P.cell i))



/-- Geometric construction of the deterministic weighted receiver from
the now-proved sample net and arrangement, plus the independent
capacity-splitting result. No crossing bound is assumed. -/
def chanPartitionReceiver {r F b m p cap:ℕ} {Q H:Type}
    [Fintype Q] [Fintype H] {y:Q→DVec (r+1)}
    (P:ChanPartitionCells (r+1) F Q y)
    (a:H→DVec (r+1)) (c:H→ℝ)
    (hd:2  ≤  r+1) (hb:0 < b) (hm:r+1  ≤  m)
    (hGrowth:∀ N  ≤  b,8*chanPatternCap (r+2) (r+2) N  ≤  2^m)
    (hKb:chanArrangementConstant (r+1) F  ≤  (b:ℝ)/4)
    (hPenalty:Real.exp 2*(16*(m:ℝ)*2*chanBoundaryCoeff (r+1) b (chanArrangementConstant (r+1) F)) ≤ (p:ℝ)/(b:ℝ))
    (hCap:ChanCapacityReceiver P b cap)
    (hMax:∀ i:P.I,(Fintype.card (P.fiber i):ℝ)/cap ≤ 3*(b:ℝ)/2) :
    ChanLocalWeightedReceiver H P.I b p (chanPartitionCross P (fun h=>actualChartFrequency (c h) (a h))) (r+1)
      (Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) F))) where
  Result i:=ChanChildCells P i b cap
  crossings i D h:=chanCrossCount D.D.cell (actualChartFrequency (c h) (a h))
  X i w:=chanVertexWeight a c (P.cell i) (fun h=>max 0 (w h))
  hX i w:=chanVertexWeight_nonneg _ _ _ _ (fun h=>le_max_left _ _)
  hXsum:=by
    intro s w hw
    have hClamp:(fun h=>max 0 (w h))=w:=funext fun h=>max_eq_right (hw h).le
    rw [hClamp]
    exact chanVertexWeight_sum_le a c P.cell s (fun i _ j _ h=>P.hDisj i j h) w (fun h=>(hw h).le)
  hResult := by
    intro i w hw
    let ξ (h:H):=actualChartFrequency (c h) (a h)
    let K:=chanArrangementConstant (r+1) F
    let X:=chanVertexWeight a c (P.cell i) w
    let W:=∑ h,w h*(if chanPartitionCross P ξ i h then 1 else 0)
    let AV:=16*(m:ℝ)*2*chanVertexCoeff (r+1) b K
    let BD:=16*(m:ℝ)*2*chanBoundaryCoeff (r+1) b K
    have hX:0 ≤ X:=chanVertexWeight_nonneg a c (P.cell i) w (fun h=>(hw h).le)
    have hK:0 < K:=by dsimp[K,chanArrangementConstant];positivity
    have hAV:0 ≤ AV:=by dsimp[AV,chanVertexCoeff];positivity
    have hBD:0 ≤ BD:=by dsimp[BD,chanBoundaryCoeff];positivity
    have hW:0 ≤ W:=Finset.sum_nonneg (fun h _=>mul_nonneg (hw h).le (by split_ifs <;> norm_num))
    obtain ⟨R,hBound⟩:=P.hBound i
    obtain ⟨M,η,hM,hAI,hSub,hCover,hDisj,hMass⟩:=chanLocalCut_exists hd hb hm hGrowth hKb a c w hw
      (P.a i) (P.c i) (P.hA i) (P.hInt i) R hBound
    obtain ⟨D,hD⟩:=hCap i η hM hAI hSub hCover hDisj
    let ell (h:H):=chanCrossCount D.D.cell (ξ h)
    have hB : (Fintype.card D.D.I:ℝ) ≤ 2*(b:ℝ) := by linarith [D.hCount,hMax i]
    have hEll (h:H) : (ell h:ℝ) ≤ 2*(b:ℝ) := (Nat.cast_le.mpr (Finset.card_le_univ _)).trans hB
    have hZero (h:H) (hh:chanPartitionCross P ξ i h=false) : ell h=0 := by
      unfold ell chanCrossCount
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have H := chanCrossMask_mono (D.sub j) (Finset.mem_filter.mp hj).2
      have hH : chanPartitionCross P ξ i h=true := by simp [chanPartitionCross,H]
      rw [hh] at hH
      contradiction
    have hW' : (∑ h∈Finset.univ.filter (fun h=>ξ h∈actualCrossMask (P.cell i)),w h)=W := by
      rw [Finset.sum_filter]
      unfold W chanPartitionCross
      apply Finset.sum_congr rfl
      intro h hh
      by_cases Hh:ξ h∈actualCrossMask (P.cell i) <;> simp [Hh]
    have hSingle (j:D.D.I) : (∑ h∈Finset.univ.filter (fun h=>ξ h∈actualCrossMask (D.D.cell j)),w h) ≤ 
        16*(m:ℝ)*(chanVertexCoeff (r+1) b K*X^(((r+1:ℕ):ℝ)⁻¹)+chanBoundaryCoeff (r+1) b K*W) := by
      obtain ⟨l,hl⟩:=hD j
      apply (chanLocal_weight_sum_subcell ξ w (fun h=>(hw h).le) hl).trans
      have H:=hMass l
      change _ ≤ 16*(m:ℝ)*(chanVertexCoeff (r+1) b K*X^(((r+1:ℕ):ℝ)⁻¹)+
        chanBoundaryCoeff (r+1) b K*(∑ h∈Finset.univ.filter (fun h=>ξ h∈actualCrossMask (P.cell i)),w h)) at H
      rwa [hW'] at H
    have hConflict : (∑ h,w h*((ell h:ℝ)/(b:ℝ))) ≤ AV*X^(((r+1:ℕ):ℝ)⁻¹)+BD*W := by
      rw [chanWeighted_crossCount_sum]
      let U:=16*(m:ℝ)*(chanVertexCoeff (r+1) b K*X^(((r+1:ℕ):ℝ)⁻¹)+chanBoundaryCoeff (r+1) b K*W)
      have hU:0 ≤ U:=by dsimp[U,chanBoundaryCoeff,chanVertexCoeff];positivity
      have hS : (∑ j:D.D.I,∑ h∈Finset.univ.filter (fun h=>ξ h∈actualCrossMask (D.D.cell j)),w h) ≤ 
          (Fintype.card D.D.I:ℝ)*U := by
        calc
          _ ≤ ∑ j:D.D.I,U := Finset.sum_le_sum (fun j _=>hSingle j)
          _=_ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      have hB0:0 < (b:ℝ):=by exact_mod_cast hb
      calc
        _ ≤ ((Fintype.card D.D.I:ℝ)*U)/(b:ℝ) := div_le_div_of_nonneg_right hS hB0.le
        _ ≤ (2*(b:ℝ)*U)/(b:ℝ) := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hB hU) hB0.le
        _=AV*X^(((r+1:ℕ):ℝ)⁻¹)+BD*W := by dsimp[AV,BD,U];field_simp <;> ring
    refine ⟨D,hZero,?_⟩
    have hClamp:(fun h=>max 0 (w h))=w:=funext fun h=>max_eq_right (hw h).le
    rw [hClamp]
    exact chanConflict_to_penalty b p hb w (fun h=>(hw h).le) (chanPartitionCross P ξ i) ell
      2 AV BD (X^(((r+1:ℕ):ℝ)⁻¹)) hAV hBD (Real.rpow_nonneg hX _) hEll hPenalty hConflict

end
end R411

end

/-! ## R411.ChanGlobalRefine -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

lemma chanCrossCount_combine {d F:ℕ} {Q:Type} [Fintype Q] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) {b cap:ℕ} (D:∀ i:P.I,ChanChildCells P i b cap)
    (ξ:DVec (d+1)) :
    chanCrossCount (P.combine D).cell ξ=∑ i:P.I,chanCrossCount (D i).D.cell ξ := by
  classical
  unfold chanCrossCount
  simp_rw [Finset.card_filter]
  change (∑ j:Σ i:P.I,(D i).D.I,if ξ∈actualCrossMask ((D j.1).D.cell j.2) then 1 else 0)=_
  rw [Fintype.sum_sigma]

def chanMaxCross {d F:ℕ} {Q H:Type} [Fintype Q] [Fintype H] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (ξ:H→DVec (d+1)) : ℕ :=
    Finset.univ.sup (fun h=>chanCrossCount P.cell (ξ h))

lemma chanMaxCross_le_card {d F:ℕ} {Q H:Type} [Fintype Q] [Fintype H] {y:Q→DVec d}
    (P:ChanPartitionCells d F Q y) (ξ:H→DVec (d+1)) :
    chanMaxCross P ξ ≤ Fintype.card P.I := by
  apply Finset.sup_le
  intro h hh
  exact Finset.card_le_univ _

/-- Refine one complete synchronous finite level, retaining the global
weighted crossing count. The only independent nonanalytic input is
the capacity splitting of the actual triangulations. -/
theorem chanGlobalRefine_exists {r F b m p cap:ℕ} {Q H:Type}
    [Fintype Q] [Fintype H] [Nonempty H] {y:Q→DVec (r+1)}
    (P:ChanPartitionCells (r+1) F Q y) (a:H→DVec (r+1)) (c:H→ℝ)
    (hd:2 ≤ r+1) (hb:0 < b) (hm:r+1 ≤ m)
    (hGrowth:∀ N ≤ b,8*chanPatternCap (r+2) (r+2) N ≤ 2^m)
    (hKb:chanArrangementConstant (r+1) F ≤ (b:ℝ)/4)
    (hPenalty:Real.exp 2*(16*(m:ℝ)*2*chanBoundaryCoeff (r+1) b (chanArrangementConstant (r+1) F)) ≤ (p:ℝ)/(b:ℝ))
    (hCap:ChanCapacityReceiver P b cap)
    (hMax:∀ i:P.I,(Fintype.card (P.fiber i):ℝ)/cap ≤ 3*(b:ℝ)/2) :
    ∃ D:∀ i:P.I,ChanChildCells P i b cap,
        (chanMaxCross (P.combine D) (fun h=>actualChartFrequency (c h) (a h)):ℝ) ≤ 
          (p:ℝ)*(chanMaxCross P (fun h=>actualChartFrequency (c h) (a h)):ℝ)+
          2*(b:ℝ)*Real.log (Fintype.card H:ℝ)+
          4*(b:ℝ)*(Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) F)))*
             (Fintype.card P.I:ℝ)^(α (r+1)) := by
  classical
  let ξ(h:H):=actualChartFrequency (c h) (a h)
  let A:=Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) F))
  have hA:0 ≤ A := by dsimp[A,chanVertexCoeff,chanArrangementConstant];positivity
  let R:=chanPartitionReceiver P a c hd hb hm hGrowth hKb hPenalty hCap hMax
  obtain ⟨t,ht,hT⟩:=chanDeterministicCrossings (chanPartitionCross P ξ) R hb (by omega : 0 < r+1) hA Finset.univ
  let D(i:P.I):ChanChildCells P i b cap:=t ⟨i,Finset.mem_univ _⟩
  refine ⟨D,?_⟩
  have hSum (h:H) : (∑ i:P.I,(chanCrossCount (D i).D.cell (ξ h):ℝ)) ≤ 
      (∑ i:P.I,if chanPartitionCross P ξ i h then (p:ℝ) else 0)+
      2*(b:ℝ)*(Real.log (Fintype.card H:ℝ)+
        ∑ j∈Finset.range (Fintype.card P.I),A/((j+1:ℕ):ℝ)^(((r+1:ℕ):ℝ)⁻¹)) := by
    have H:=hT h
    change (∑ i:↥(Finset.univ:Finset P.I),(R.crossings i.val (t i) h:ℝ)) ≤ _ at H
    simp only [Finset.card_univ] at H
    -- identify subtype-univ sum with ambient sum.
    let E : ↥(Finset.univ:Finset P.I)≃P.I:=⟨Subtype.val,fun i=>⟨i,Finset.mem_univ i⟩,fun i=>Subtype.ext rfl,fun _=>rfl⟩
    have H1:=E.sum_comp (fun i:P.I=>(chanCrossCount (D i).D.cell (ξ h):ℝ))
    have H2:=E.sum_comp (fun i:P.I=>if chanPartitionCross P ξ i h then (p:ℝ) else 0)
    rw [←H1,←H2]
    exact H
  have hAcount : (∑ j∈Finset.range (Fintype.card P.I),A/((j+1:ℕ):ℝ)^(((r+1:ℕ):ℝ)⁻¹)) ≤ 
      2*A*(Fintype.card P.I:ℝ)^(α (r+1)) := by
    simp_rw [div_eq_mul_inv,←Real.rpow_neg (Nat.cast_nonneg _),←Finset.mul_sum]
    have H:=mul_le_mul_of_nonneg_left (chanReciprocalPower_sum (r+1) (Fintype.card P.I) hd) hA
    simpa [α,one_div,mul_assoc,mul_comm,mul_left_comm] using! H
  have hC (h:H) : (∑ i:P.I,if chanPartitionCross P ξ i h then (p:ℝ) else 0) =
      (p:ℝ)*(chanCrossCount P.cell (ξ h):ℝ) := by
    unfold chanPartitionCross chanCrossCount
    simp_rw [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs <;> simp_all
  have hU (h:H):(chanCrossCount (P.combine D).cell (ξ h):ℝ) ≤ 
      (p:ℝ)*(chanMaxCross P ξ:ℝ)+2*(b:ℝ)*Real.log (Fintype.card H:ℝ)+4*(b:ℝ)*A*(Fintype.card P.I:ℝ)^(α (r+1)) := by
    rw [chanCrossCount_combine,Nat.cast_sum]
    have H:=hSum h
    rw [hC] at H
    have H1: (chanCrossCount P.cell (ξ h):ℝ) ≤ (chanMaxCross P ξ:ℝ) :=
      Nat.cast_le.mpr (Finset.le_sup (f:=fun h=>chanCrossCount P.cell (ξ h)) (Finset.mem_univ h))
    nlinarith only [H,mul_le_mul_of_nonneg_left H1 (Nat.cast_nonneg p),
      mul_le_mul_of_nonneg_left hAcount (show 0 ≤ 2*(b:ℝ) by positivity)]
  obtain ⟨h,hh,hMax'⟩:=(Finset.univ:Finset H).exists_max_image (fun h=>chanCrossCount (P.combine D).cell (ξ h)) Finset.univ_nonempty
  have hEq:chanMaxCross (P.combine D) ξ=chanCrossCount (P.combine D).cell (ξ h) := by
    unfold chanMaxCross
    exact le_antisymm (Finset.sup_le hMax') (Finset.le_sup (f:=fun h=>chanCrossCount (P.combine D).cell (ξ h)) hh)
  simpa [hEq,ξ,A] using! hU h

/-- Exact uniform capacity arithmetic when t'=b*t ≤ q. The integer floor
cost is at least 4/3 times the ideal mean, leaving one quarter of the
new-level cell budget for triangulation. -/
lemma chanCapacity_floor {q T:ℝ} (hT:0 < T) (hq:T ≤ q) :
    (4/3:ℝ)*(q/T) ≤ (⌊2*q/T⌋₊:ℝ) := by
  let x:=q/T
  have hx:1 ≤ x:=(le_div_iff₀ hT).mpr (by linarith)
  have hEq:2*q/T=2*x:=by dsimp[x];ring
  rw [hEq]
  by_cases H:x ≤ 3/2
  · have hC:2 ≤ ⌊2*x⌋₊ := Nat.le_floor (by norm_num;linarith)
    have hCr:(2:ℝ) ≤ (⌊2*x⌋₊:ℝ) := by exact_mod_cast hC
    linarith
  · have hC := Nat.lt_floor_add_one (2*x)
    linarith

end
end R411

end

/-! ## R411.ChanRootPartition -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def chanRootA (d:ℕ) (i:Fin (d+3)) : DVec d :=
  if h:i.val < d then EuclideanSpace.single ⟨i.val,h⟩ 1 else
    (WithLp.equiv 2 _).symm (fun _=> -1)
def chanRootC (d:ℕ) (i:Fin (d+3)) : ℝ :=
  if i.val < d then 3 else 3*d

lemma chanRoot_mem_iff (d:ℕ) (x:DVec d) :
    x∈geometryPolytope (chanRootA d) (chanRootC d) ↔
      (∀ j:Fin d,-3 ≤ x j) ∧ (∑ j,x j) ≤ 3*(d:ℝ) := by
  constructor
  · intro h
    constructor
    · intro j
      have H:=h (⟨j.val,by omega⟩ : Fin (d+3))
      simp [chanRootA,chanRootC,j.isLt,EuclideanSpace.inner_single_left] at H
      linarith
    · have H:=h (⟨d,by omega⟩ : Fin (d+3))
      simp [chanRootA,chanRootC,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Finset.sum_neg_distrib] at H
      linarith
  · rintro ⟨hC,hS⟩ i
    by_cases hi:i.val < d
    · simp [chanRootA,chanRootC,hi,EuclideanSpace.inner_single_left]
      linarith [hC ⟨i.val,hi⟩]
    · simp [chanRootA,chanRootC,hi,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Finset.sum_neg_distrib]
      linarith

lemma chanRootA_nonzero {d:ℕ} (hd:0 < d) (j:Fin (d+3)) : chanRootA d j≠0 := by
  unfold chanRootA
  split_ifs with h
  · intro H
    have E := congrArg (fun x:DVec d=>x ⟨j.val,h⟩) H
    simp [PiLp.single_apply] at E
  · intro H
    have E := congrArg (fun x:DVec d=>x ⟨0,hd⟩) H
    norm_num at E

lemma chanRoot_contains_bounded {d:ℕ} (x:DVec d) (hx:∀ j,|x j| ≤ 2) :
    x∈geometryPolytope (chanRootA d) (chanRootC d) := by
  apply (chanRoot_mem_iff d x).mpr
  constructor
  · intro j
    linarith [(abs_le.mp (hx j)).1]
  · have H : (∑ j:Fin d,x j) ≤ ∑ j:Fin d,(2:ℝ) :=
      Finset.sum_le_sum (fun j _=>(abs_le.mp (hx j)).2)
    simp [nsmul_eq_mul] at H
    linarith [Nat.cast_nonneg (α:=ℝ) d]

lemma chanRoot_interior (d:ℕ) :
    (interior (geometryPolytope (chanRootA d) (chanRootC d))).Nonempty := by
  have hSub : Metric.ball (0:DVec d) 1⊆geometryPolytope (chanRootA d) (chanRootC d) := by
    intro x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    exact chanRoot_contains_bounded x (fun j=>(honzikCoordinate_norm_le x j).trans (by linarith))
  exact ⟨0,interior_maximal hSub Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))⟩

lemma chanRoot_bounded {d:ℕ} (hd:0 < d) :
    ∃ R:ℝ,∀ x∈geometryPolytope (chanRootA d) (chanRootC d),‖x‖ ≤ R := by
  refine ⟨Real.sqrt ((d:ℝ)*(6*(d:ℝ))^2),?_⟩
  intro x hx
  obtain ⟨hL,hU⟩:=(chanRoot_mem_iff d x).mp hx
  have hdR:1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hAbs (j:Fin d):|x j| ≤ 6*(d:ℝ) := by
    apply abs_le.mpr
    constructor
    · linarith [hL j]
    · have H:(∑ k∈(Finset.univ:Finset (Fin d)).erase j,(-3:ℝ)) ≤ 
          ∑ k∈(Finset.univ:Finset (Fin d)).erase j,x k :=
        Finset.sum_le_sum (fun k _=>hL k)
      have hE:=Finset.sum_erase_add (Finset.univ:Finset (Fin d)) (fun k=>x k) (Finset.mem_univ j)
      rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ j),Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_sub hd,Nat.cast_one] at H
      linarith
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ j:Fin d,(6*(d:ℝ))^2 := Finset.sum_le_sum (fun j _=>by
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hAbs j) 2)
    _=_ := by simp [nsmul_eq_mul]

def chanRootPartition {d:ℕ} (hd:0 < d) {Q:Type} [Fintype Q] [Nonempty Q]
    (y:Q→DVec d) (hy:∀ a j,|y a j| ≤ 2) : ChanPartitionCells d (d+3) Q y where
  I:=Unit
  instI:=inferInstance
  a:=fun _=>chanRootA d
  c:=fun _=>chanRootC d
  hA:=fun _=>chanRootA_nonzero hd
  hInt:=fun _=>chanRoot_interior d
  hBound:=fun _=>chanRoot_bounded hd
  path:=fun _=>()
  hSurj:=fun i=>⟨Classical.choice inferInstance,Subsingleton.elim _ _⟩
  hMem:=fun a=>chanRoot_contains_bounded _ (hy a)
  hDisj:=fun i j h=>False.elim (h (Subsingleton.elim _ _))

end
end R411

end

/-! ## R411.ChanBalanced -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

structure ChanBalancedPartition (d F:ℕ) (Q:Type) [Fintype Q] (y:Q→DVec d) (q t:ℝ) where
  P:ChanPartitionCells d F Q y
  hSize:(Fintype.card P.I:ℝ) ≤ t
  hCap:∀ i:P.I,(Fintype.card (P.fiber i):ℝ) ≤ 2*q/t

/-- Cap arithmetic for actual finite refinement at all t' ≤ q. -/
lemma chanBalance_capacity {q t:ℝ} {b:ℕ} (ht:0 < t) (hb:0 < b) (hq:(b:ℝ)*t ≤ q) :
    let cap:=⌊2*q/((b:ℝ)*t)⌋₊
    0 < cap ∧ (cap:ℝ) ≤ 2*q/((b:ℝ)*t) ∧
      q/(cap:ℝ) ≤ 3*((b:ℝ)*t)/4 ∧
      (2*q/t)/(cap:ℝ) ≤ 3*(b:ℝ)/2 := by
  let T:ℝ:=(b:ℝ)*t
  let cap:=⌊2*q/T⌋₊
  have hT:0 < T:=by dsimp[T];positivity
  have hQ:0 < q:=hT.trans_le hq
  have hC0 : (4/3:ℝ)*(q/T) ≤ (cap:ℝ) := chanCapacity_floor hT hq
  have hC:0 < (cap:ℝ):=(by positivity : 0 < (4/3:ℝ)*(q/T)).trans_le hC0
  have hCap:0 < cap:=by exact_mod_cast hC
  refine ⟨hCap,Nat.floor_le (by positivity),?_,?_⟩
  · apply (div_le_iff₀ hC).mpr
    have H:=mul_le_mul_of_nonneg_left hC0 (show 0 ≤ 3*T/4 by positivity)
    have hE:3*T/4*((4/3:ℝ)*(q/T))=q:=by field_simp <;> ring
    rw [hE] at H
    exact H
  · apply (div_le_iff₀ hC).mpr
    have H:=mul_le_mul_of_nonneg_left hC0 (show 0 ≤ 3*(b:ℝ)/2 by positivity)
    have hE:3*(b:ℝ)/2*((4/3:ℝ)*(q/T))=2*q/t:=by
      dsimp[T];field_simp <;> ring
    rwa [hE] at H

def chanBalancedRoot {d:ℕ} (hd:0 < d) {Q:Type} [Fintype Q] [Nonempty Q]
    (y:Q→DVec d) (hy:∀ a j,|y a j| ≤ 2) {q:ℝ} (hq:1 ≤ q)
    (hcard:(Fintype.card Q:ℝ) ≤ q) : ChanBalancedPartition d (d+3) Q y q 1 where
  P:=chanRootPartition hd y hy
  hSize:=by change (Fintype.card Unit:ℝ) ≤ 1;simp
  hCap:=by
    intro i
    have H:Fintype.card ((chanRootPartition hd y hy).fiber i) ≤ Fintype.card Q :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    have hH: (Fintype.card ((chanRootPartition hd y hy).fiber i):ℝ) ≤ q := (Nat.cast_le.mpr H).trans hcard
    linarith

/-- Actual balanced step data. Parent relation is retained explicitly, so
the final path theorem is not a reconstruction from independently
chosen synchronous partitions. -/
structure ChanAdvance {d F:ℕ} {Q H:Type} [Fintype Q] [Fintype H] {y:Q→DVec d}
    {q t:ℝ} (P:ChanBalancedPartition d F Q y q t) (t':ℝ) (ξ:H→DVec (d+1)) (b:ℕ) (B:ℝ) where
  next:ChanBalancedPartition d F Q y q t'
  parent:next.P.I→P.P.I
  hPath:∀ a,parent (next.P.path a)=P.P.path a
  hBranch:∀ i,(Finset.univ.filter (fun j:next.P.I=>parent j=i)).card ≤ 2*b
  hCross:(chanMaxCross next.P ξ:ℝ) ≤ B

theorem chanBalancedAdvance_exists {r F b m p:ℕ} {Q H:Type}
    [Fintype Q] [Fintype H] [Nonempty H] {y:Q→DVec (r+1)}
    {q t:ℝ} (P:ChanBalancedPartition (r+1) F Q y q t)
    (a:H→DVec (r+1)) (c:H→ℝ)
    (hd:2 ≤ r+1) (hb:0 < b) (hm:r+1 ≤ m)
    (hGrowth:∀ N ≤ b,8*chanPatternCap (r+2) (r+2) N ≤ 2^m)
    (hKb:chanArrangementConstant (r+1) F ≤ (b:ℝ)/4)
    (hPenalty:Real.exp 2*(16*(m:ℝ)*2*chanBoundaryCoeff (r+1) b (chanArrangementConstant (r+1) F)) ≤ (p:ℝ)/(b:ℝ))
    (ht:0 < t) (hqt:(b:ℝ)*t ≤ q) (hCardQ:(Fintype.card Q:ℝ) ≤ q)
    (hCap:ChanCapacityReceiver P.P b ⌊2*q/((b:ℝ)*t)⌋₊) :
    Nonempty (ChanAdvance P ((b:ℝ)*t) (fun h=>actualChartFrequency (c h) (a h)) b
      ((p:ℝ)*(chanMaxCross P.P (fun h=>actualChartFrequency (c h) (a h)):ℝ)+
          2*(b:ℝ)*Real.log (Fintype.card H:ℝ)+
          4*(b:ℝ)*(Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) F)))*t^(α (r+1)))) := by
  let cap:=⌊2*q/((b:ℝ)*t)⌋₊
  let ξ(h:H):=actualChartFrequency (c h) (a h)
  let A:=Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) F))
  have hA:0 ≤ A:=by dsimp[A,chanVertexCoeff,chanArrangementConstant];positivity
  obtain ⟨hcap,hcapU,hqdiv,hPdiv⟩:=chanBalance_capacity ht hb hqt
  have hcapR:0 < (cap:ℝ):=by exact_mod_cast hcap
  have hMax (i:P.P.I):(Fintype.card (P.P.fiber i):ℝ)/cap ≤ 3*(b:ℝ)/2:=
    (div_le_div_of_nonneg_right (P.hCap i) hcapR.le).trans hPdiv
  obtain ⟨D,hD⟩:=chanGlobalRefine_exists P.P a c hd hb hm hGrowth hKb hPenalty hCap hMax
  let P':ChanBalancedPartition (r+1) F Q y q ((b:ℝ)*t) := {
    P:=P.P.combine D
    hSize:=by
      refine (P.P.combine_card D).trans ?_
      have h1:=mul_le_mul_of_nonneg_right P.hSize (show 0 ≤ (b:ℝ)/4 by positivity)
      have h2: (Fintype.card Q:ℝ)/cap ≤ 3*((b:ℝ)*t)/4 :=
        (div_le_div_of_nonneg_right hCardQ hcapR.le).trans hqdiv
      linarith
    hCap:=by
      intro i
      have H:=P.P.combine_fiber_card D i
      rw [H]
      exact (Nat.cast_le.mpr ((D i.1).hCap i.2)).trans hcapU
  }
  refine ⟨{next:=P',parent:=Sigma.fst,hPath:=fun _=>rfl,hBranch:=?_,hCross:=?_}⟩
  · intro i
    rw [P.P.combine_parent_card D i]
    have H : (Fintype.card (D i).D.I:ℝ) ≤ 2*(b:ℝ) := by linarith [(D i).hCount,hMax i,Nat.cast_nonneg (α:=ℝ) b]
    exact_mod_cast H
  · have hα:0 ≤ α (r+1):=(tree_exponents_order hd).1.le.trans
        (tree_exponents_order hd).2.1.le |>.trans (tree_exponents_order hd).2.2.le
    have H := Real.rpow_le_rpow (Nat.cast_nonneg (α:=ℝ) (Fintype.card P.P.I)) P.hSize hα
    have H' := mul_le_mul_of_nonneg_left H (show 0 ≤ 4*(b:ℝ)*A by positivity)
    change (chanMaxCross (P.P.combine D) ξ:ℝ) ≤ _
    exact hD.trans (by dsimp[ξ,A] at *; linarith)

end
end R411

end

/-! ## R411.ChanHierarchyLevels -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

def chanLevelSize (b J j:ℕ):ℝ := (b:ℝ)^(min j J)

lemma chanLevelIndex_exists {q:ℝ} {b:ℕ} (hq:1 ≤ q) (hb:2 ≤ b) :
    ∃ J:ℕ,(b:ℝ)^J ≤ q ∧ q < (b:ℝ)^(J+1) := by
  let n:=⌊q⌋₊
  have hn:0 < n:=Nat.floor_pos.mpr hq
  let J:=Nat.log b n
  have H1:b^J ≤ n:=Nat.pow_log_le_self b hn.ne'
  have H2:n < b^(J+1):=Nat.lt_pow_succ_log_self (by omega) n
  have hnq:(n:ℝ) ≤ q:=Nat.floor_le (by linarith)
  have hqN:q < (n:ℝ)+1:=Nat.lt_floor_add_one q
  have hH:b^J ≤ n:=H1
  have hr1:(b:ℝ)^J ≤ (n:ℝ):=by exact_mod_cast H1
  have hr2:(n:ℝ)+1 ≤ (b:ℝ)^(J+1):=by exact_mod_cast (Nat.succ_le_iff.mpr H2)
  exact ⟨J,hr1.trans hnq,hqN.trans_le hr2⟩

structure ChanSynchronousEdge {d F:ℕ} {Q H:Type} [Fintype Q] [Fintype H]
    {y:Q→DVec d} {q:ℝ} {b J:ℕ} (j:ℕ)
    (P:ChanBalancedPartition d F Q y q (chanLevelSize b J j))
    (ξ:H→DVec (d+1)) (p:ℕ) (A:ℝ) where
  next:ChanBalancedPartition d F Q y q (chanLevelSize b J (j+1))
  parent:next.P.I→P.P.I
  hPath:∀ a,parent (next.P.path a)=P.P.path a
  hBranch:∀ i,(Finset.univ.filter (fun j:next.P.I=>parent j=i)).card ≤ 2*b
  hRec:j < J→(chanMaxCross next.P ξ:ℝ) ≤ (p:ℝ)*(chanMaxCross P.P ξ:ℝ)+
      2*(b:ℝ)*Real.log (Fintype.card H:ℝ)+4*(b:ℝ)*A*((b:ℝ)^j)^(α d)

theorem chanSyncEdge_exists {r F b m p:ℕ} {Q H:Type} [Fintype Q] [Fintype H] [Nonempty H]
    {y:Q→DVec (r+1)} {q:ℝ} {J:ℕ}
    (a:H→DVec (r+1)) (c:H→ℝ)
    (hd:2 ≤ r+1) (hb:2 ≤ b) (hm:r+1 ≤ m)
    (hGrowth:∀ N ≤ b,8*chanPatternCap (r+2) (r+2) N ≤ 2^m)
    (hKb:chanArrangementConstant (r+1) F ≤ (b:ℝ)/4)
    (hPenalty:Real.exp 2*(16*(m:ℝ)*2*chanBoundaryCoeff (r+1) b (chanArrangementConstant (r+1) F)) ≤ (p:ℝ)/(b:ℝ))
    (hCardQ:(Fintype.card Q:ℝ) ≤ q) (hJ:(b:ℝ)^J ≤ q)
    (hCapacity:∀ (P:ChanPartitionCells (r+1) F Q y) (cap:ℕ),0 < cap→ChanCapacityReceiver P b cap)
    (j:ℕ) (P:ChanBalancedPartition (r+1) F Q y q (chanLevelSize b J j)) :
    Nonempty (ChanSynchronousEdge j P (fun h=>actualChartFrequency (c h) (a h)) p
      (Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) F)))) := by
  classical
  have hbR:0 < (b:ℝ):=by exact_mod_cast (show 0 < b by omega)
  have hb1:1 ≤ (b:ℝ):=by exact_mod_cast (show 1 ≤ b by omega)
  by_cases hj:j < J
  · have hT:chanLevelSize b J j=(b:ℝ)^j:=by simp [chanLevelSize,min_eq_left hj.le]
    have hT':chanLevelSize b J (j+1)=(b:ℝ)*chanLevelSize b J j := by
      unfold chanLevelSize
      rw [min_eq_left (by omega : j+1 ≤ J),min_eq_left hj.le,pow_succ']
    have ht:0 < chanLevelSize b J j:=by unfold chanLevelSize;positivity
    have hqt:(b:ℝ)*chanLevelSize b J j ≤ q := by
      rw [←hT']
      unfold chanLevelSize
      exact (pow_le_pow_right₀ hb1 (min_le_right _ _)).trans hJ
    have hcap:0 < ⌊2*q/((b:ℝ)*chanLevelSize b J j)⌋₊ := (chanBalance_capacity ht (by omega : 0 < b) hqt).1
    obtain ⟨S⟩:=chanBalancedAdvance_exists P a c hd (by omega : 0 < b) hm hGrowth hKb hPenalty ht hqt hCardQ
      (hCapacity P.P _ hcap)
    let P' : ChanBalancedPartition (r+1) F Q y q (chanLevelSize b J (j+1)) := {
      P:=S.next.P
      hSize:=by rw [hT'];exact S.next.hSize
      hCap:=by rw [hT'];exact S.next.hCap
    }
    refine ⟨{next:=P',parent:=S.parent,hPath:=S.hPath,hBranch:=S.hBranch,hRec:=?_}⟩
    intro H
    simpa only [hT] using! S.hCross
  · have hT':chanLevelSize b J (j+1)=chanLevelSize b J j := by
      unfold chanLevelSize
      have Hj:J ≤ j:=Nat.le_of_not_gt hj
      rw [min_eq_right (by omega : J ≤ j+1),min_eq_right Hj]
    let P' : ChanBalancedPartition (r+1) F Q y q (chanLevelSize b J (j+1)) := {
      P:=P.P
      hSize:=by rw [hT'];exact P.hSize
      hCap:=by rw [hT'];exact P.hCap
    }
    refine ⟨{next:=P',parent:=id,hPath:=fun _=>rfl,hBranch:=?_,hRec:=fun H=>False.elim (hj H)}⟩
    intro i
    have H:(Finset.univ.filter (fun j:P.P.I=>id j=i))={i} := by ext j;simp
    rw [show (Finset.univ.filter (fun j:P'.P.I=>id j=i))=(Finset.univ.filter (fun j:P.P.I=>id j=i)) from rfl,H,Finset.card_singleton]
    omega

/-- Complete path-compatible system of actual balanced levels. The
levels beyond terminal J are stationary. -/
structure ChanHierarchyLevels (d F:ℕ) (Q H:Type) [Fintype Q] [Fintype H]
    (y:Q→DVec d) (ξ:H→DVec (d+1)) (q:ℝ) (b J p:ℕ) (A:ℝ) where
  level:∀ j,ChanBalancedPartition d F Q y q (chanLevelSize b J j)
  hRoot:Fintype.card (level 0).P.I=1
  parent:∀ j,(level (j+1)).P.I→(level j).P.I
  hPath:∀ j a,parent j ((level (j+1)).P.path a)=(level j).P.path a
  hBranch:∀ j i,(Finset.univ.filter (fun k:(level (j+1)).P.I=>parent j k=i)).card ≤ 2*b
  hRec:∀ j < J,(chanMaxCross (level (j+1)).P ξ:ℝ) ≤ (p:ℝ)*(chanMaxCross (level j).P ξ:ℝ)+
      2*(b:ℝ)*Real.log (Fintype.card H:ℝ)+4*(b:ℝ)*A*((b:ℝ)^j)^(α d)

theorem chanHierarchyLevels_exists {r b m p:ℕ} {Q H:Type}
    [Fintype Q] [Fintype H] [Nonempty Q] [Nonempty H]
    (y:Q→DVec (r+1)) (a:H→DVec (r+1)) (c:H→ℝ)
    (hd:2 ≤ r+1) (hb:2 ≤ b) (hm:r+1 ≤ m)
    (hy:∀ a j,|y a j| ≤ 2)
    {q:ℝ} {J:ℕ} (hq:1 ≤ q)
    (hGrowth:∀ N ≤ b,8*chanPatternCap (r+2) (r+2) N ≤ 2^m)
    (hKb:chanArrangementConstant (r+1) ((r+1)+3) ≤ (b:ℝ)/4)
    (hPenalty:Real.exp 2*(16*(m:ℝ)*2*chanBoundaryCoeff (r+1) b (chanArrangementConstant (r+1) ((r+1)+3))) ≤ (p:ℝ)/(b:ℝ))
    (hCardQ:(Fintype.card Q:ℝ) ≤ q) (hJ:(b:ℝ)^J ≤ q)
    (hCapacity:∀ (P:ChanPartitionCells (r+1) ((r+1)+3) Q y) (cap:ℕ),0 < cap→ChanCapacityReceiver P b cap) :
    Nonempty (ChanHierarchyLevels (r+1) ((r+1)+3) Q H y (fun h=>actualChartFrequency (c h) (a h)) q b J p
      (Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) ((r+1)+3))))) := by
  let ξ(h:H):=actualChartFrequency (c h) (a h)
  let A:=Real.exp 2*(16*(m:ℝ)*2*chanVertexCoeff (r+1) b (chanArrangementConstant (r+1) ((r+1)+3)))
  let root:=chanBalancedRoot (by omega : 0 < r+1) y hy hq hCardQ
  let root' : ChanBalancedPartition (r+1) ((r+1)+3) Q y q (chanLevelSize b J 0) := {
    P:=root.P
    hSize:=by simpa [chanLevelSize] using! root.hSize
    hCap:=by simpa [chanLevelSize] using! root.hCap
  }
  let step (j:ℕ) (P:ChanBalancedPartition (r+1) ((r+1)+3) Q y q (chanLevelSize b J j)) :
      ChanSynchronousEdge j P ξ p A :=
      Classical.choice (chanSyncEdge_exists a c hd hb hm hGrowth hKb hPenalty hCardQ hJ hCapacity j P)
  let L : ∀ j,ChanBalancedPartition (r+1) ((r+1)+3) Q y q (chanLevelSize b J j) :=
    Nat.rec root' (fun j P=>(step j P).next)
  let E (j:ℕ):ChanSynchronousEdge j (L j) ξ p A := step j (L j)
  have hRoot : Fintype.card (L 0).P.I=1 := by
    change Fintype.card Unit=1
    simp
  exact ⟨{
    level := L
    hRoot := hRoot
    parent := fun j=>(E j).parent
    hPath := fun j=>(E j).hPath
    hBranch := fun j=>(E j).hBranch
    hRec := fun j=>(E j).hRec
  }⟩

end
end R411

end

/-! ## R411.ChanHierarchyBudget -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

def chanHierarchyConst (d b:ℕ) (A:ℝ) : ℝ :=
  2*(4*(b:ℝ)*A+2*(b:ℝ)*(d:ℝ)+1)

/-- The leading t-exponent remains exactly α. A fixed b-dependent
coefficient is harmless because the parent term has coefficient
p ≤ b^β/2. -/
theorem chanCross_recurrence_bound {d b p J:ℕ} {A q M:ℝ}
    (hd:2 ≤ d) (hb:2 ≤ b) (hA:0 ≤ A) (hq:1 ≤ q)
    (hM:M ≤ (d:ℝ)*Real.log (2+q))
    (hp:(p:ℝ) ≤ (b:ℝ)^(β d)/2)
    (L:ℕ→ℝ) (hL:L 0 ≤ 1)
    (hRec:∀ j < J,L (j+1) ≤ (p:ℝ)*L j + 2*(b:ℝ)*M+4*(b:ℝ)*A*((b:ℝ)^j)^(α d)) :
    ∀ j ≤ J,L j ≤ chanHierarchyConst d b A*(((b:ℝ)^j)^(α d)+((b:ℝ)^j)^(β d)*Real.log (2+q)) := by
  have hb0:0 < (b:ℝ):=by exact_mod_cast (show 0 < b by omega)
  have hb1:1 ≤ (b:ℝ):=by exact_mod_cast (show 1 ≤ b by omega)
  have hβ:0 < β d:=(tree_exponents_order hd).1.trans (tree_exponents_order hd).2.1
  have hβα:β d<α d:=(tree_exponents_order hd).2.2
  have hα:0 < α d:=hβ.trans hβα
  have hLog:0 ≤ Real.log (2+q):=Real.log_nonneg (by linarith)
  let K:=chanHierarchyConst d b A
  have hK:0 < K:=by dsimp[K,chanHierarchyConst];positivity
  have hK1:4*(b:ℝ)*A ≤ K/2:=by dsimp[K,chanHierarchyConst];nlinarith
  have hK2:2*(b:ℝ)*(d:ℝ) ≤ K/2:=by dsimp[K,chanHierarchyConst];nlinarith
  intro j hj
  induction j with
  | zero =>
    simp only [pow_zero,Real.one_rpow,one_mul]
    exact hL.trans (show 1 ≤ K*(1+Real.log (2+q)) by
      dsimp[K,chanHierarchyConst];nlinarith [mul_nonneg hb0.le hA,mul_nonneg (show 0 ≤ (b:ℝ)*(d:ℝ) by positivity) hLog,mul_nonneg (show 0 ≤ (b:ℝ)*A by positivity) hLog])
  | succ j ih =>
    have hj':j < J:=by omega
    have IH:=ih (by omega)
    let U:ℝ:=(b:ℝ)^j
    let V:ℝ:=(b:ℝ)^(j+1)
    have hU:0 < U:=by dsimp[U];positivity
    have hV:0 < V:=by dsimp[V];positivity
    have hV1:1 ≤ V:=one_le_pow₀ hb1
    have hUV:U ≤ V:=by dsimp[U,V];exact pow_le_pow_right₀ hb1 (by omega)
    have hUVα:=Real.rpow_le_rpow hU.le hUV hα.le
    have hEqα:U^(α d)*(b:ℝ)^(α d)=V^(α d):=by dsimp[U,V];rw [pow_succ,Real.mul_rpow (by positivity) hb0.le]
    have hEqβ:U^(β d)*(b:ℝ)^(β d)=V^(β d):=by dsimp[U,V];rw [pow_succ,Real.mul_rpow (by positivity) hb0.le]
    have hpα:(p:ℝ) ≤ (b:ℝ)^(α d)/2 := hp.trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hb1 hβα.le) (by norm_num))
    have Hα : (p:ℝ)*(K*U^(α d)) ≤ K*V^(α d)/2 := by
      calc
        _ ≤ ((b:ℝ)^(α d)/2)*(K*U^(α d)):=mul_le_mul_of_nonneg_right hpα (by positivity)
        _=_:=by rw [←hEqα];ring
    have Hβ : (p:ℝ)*(K*U^(β d)*Real.log (2+q)) ≤ K*V^(β d)*Real.log (2+q)/2 := by
      calc
        _ ≤ ((b:ℝ)^(β d)/2)*(K*U^(β d)*Real.log (2+q)):=mul_le_mul_of_nonneg_right hp (by positivity)
        _=_:=by rw [←hEqβ];ring
    have H1 : 4*(b:ℝ)*A*U^(α d) ≤ K*V^(α d)/2 := by
      calc
        _ ≤ (K/2)*U^(α d):=mul_le_mul_of_nonneg_right hK1 (by positivity)
        _ ≤ (K/2)*V^(α d):=mul_le_mul_of_nonneg_left hUVα (by positivity)
        _=_:=by ring
    have H2 : 2*(b:ℝ)*M ≤ K*V^(β d)*Real.log (2+q)/2 := by
      have H3:=mul_le_mul_of_nonneg_right hK2 hLog
      have H4:=mul_le_mul_of_nonneg_left hM (show 0 ≤ 2*(b:ℝ) by positivity)
      have H5:=mul_le_mul_of_nonneg_right (Real.one_le_rpow hV1 hβ.le) (show 0 ≤ K*Real.log (2+q)/2 by positivity)
      nlinarith only [H3,H4,H5]
    have HP := mul_le_mul_of_nonneg_left IH (Nat.cast_nonneg p)
    change L (j+1) ≤ K*(V^(α d)+V^(β d)*Real.log (2+q))
    change (p:ℝ)*L j ≤ (p:ℝ)*(K*(U^(α d)+U^(β d)*Real.log (2+q))) at HP
    have HR:=hRec j hj'
    change L (j+1) ≤ (p:ℝ)*L j +2*(b:ℝ)*M+4*(b:ℝ)*A*U^(α d) at HR
    linarith [HP,HR,Hα,Hβ,H1,H2]

/-- Polynomial cardinality of the finite test families gives this
dimension-only logarithmic budget. -/
lemma chanTest_log_bound {d:ℕ} {Q:Type} [Fintype Q]
    {q:ℝ} (hq:1 ≤ q) (hCard:(Fintype.card Q:ℝ) ≤ q)
    [Nonempty (Fin d ↪ Q)] :
    Real.log (Fintype.card (Fin d ↪ Q):ℝ) ≤ (d:ℝ)*Real.log (2+q) := by
  have H:=geometryTestFamily_card d Q
  have hpos:0 < (Fintype.card (Fin d ↪ Q):ℝ):=by positivity
  have hB : (Fintype.card (Fin d ↪ Q):ℝ) ≤ (2+q)^d := by
    exact (by exact_mod_cast H : (Fintype.card (Fin d ↪ Q):ℝ) ≤ (Fintype.card Q:ℝ)^d).trans
      (pow_le_pow_left₀ (by positivity) (hCard.trans (by linarith)) _)
  exact (Real.log_le_log hpos hB).trans_eq (Real.log_pow _ _)

end
end R411

end

/-! ## R411.ArrangementBound -/

@[expose] public section
namespace R411.Arrangement
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1500000

def vertexCoeff (d:ℕ):ℝ := 2^d
def wallCoeff (d W:ℕ):ℝ := (2:ℝ)^d*d*W*(max (W:ℝ) 1)^(d-1)

lemma wall_power {N W r:ℕ}:
    ((N:ℝ)+W)^r ≤ (max (W:ℝ) 1)^r*((N:ℝ)+1)^r:=by
  rw [←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have Z:(N:ℝ) ≤ max (W:ℝ) 1*N:=(le_mul_of_one_le_left (Nat.cast_nonneg _) (le_max_right _ _))
  rw [mul_add,mul_one]
  linarith [le_max_left (W:ℝ) 1]

lemma vertexCoeff_pos (d:ℕ):0<vertexCoeff d:=by unfold vertexCoeff;positivity
lemma wallCoeff_nonneg (d W:ℕ):0≤wallCoeff d W:=by unfold wallCoeff;positivity

theorem actualArrangement_bound {d N W:ℕ}(hd:0<d)
    (A:Fin N→DVec d)(b:Fin N→ℝ)(P:Fin W→DVec d)(e:Fin W→ℝ)
    (pNonzero:∀ j,P j≠0)(hi:(interior (geometryPolytope P e)).Nonempty)
    (R:ℝ)(hb:∀ x∈geometryPolytope P e,‖x‖≤R):
    ∃ (M:ℕ)(η:Fin M→Fin (d+1)→DVec d),
      (M:ℝ)≤vertexCoeff d*chanSampleVertexWeight A b (geometryPolytope P e) (id:Fin N→Fin N)
        +wallCoeff d W*((N:ℝ)+1)^(d-1) ∧
      (∀ i,AffineIndependent ℝ (η i)) ∧
      (∀ i,convexHull ℝ (range (η i))⊆geometryPolytope P e) ∧
      ((⋃ i,convexHull ℝ (range (η i)))=geometryPolytope P e) ∧
      (∀ i j,i≠j→Disjoint (interior (convexHull ℝ (range (η i)))) (interior (convexHull ℝ (range (η j))))) ∧
      (∀ i j,¬∃ x∈convexHull ℝ (range (η i)),∃ y∈convexHull ℝ (range (η i)),
         0<b j+inner ℝ (A j) x ∧ b j+inner ℝ (A j) y<0) :=by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨M,η,bound,rest⟩:=actualArrangement_counted A b P e pNonzero hi R hb
  refine ⟨M,η,bound.trans ?_,rest⟩
  unfold vertexCoeff wallCoeff
  have eq:r+1-1=r:=by omega
  rw [eq,mul_add]
  apply add_le_add_right
  have H:=mul_le_mul_of_nonneg_left (wall_power (N:=N) (W:=W) (r:=r)) (show 0≤(2:ℝ)^(r+1)*((r+1:ℕ):ℝ)*W by positivity)
  push_cast at *
  simpa only [mul_assoc] using! H

end
end R411.Arrangement

end

/-! ## R411.CapacityGeometry -/

@[expose] public section
namespace R411.Capacity
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1700000

/-- Full-dimensional simplex is exactly d+1 closed half spaces with
nonzero normals, represented by its actual affine barycentric coordinates. -/
theorem simplex_halfspaces {d:ℕ}(hd:0<d)(z:Fin (d+1)→DVec d)(hz:AffineIndependent ℝ z):
    ∃ (P:Fin (d+1)→DVec d)(e:Fin (d+1)→ℝ),
      (∀ j,P j≠0) ∧ geometryPolytope P e=convexHull ℝ (range z) :=by
  let B:AffineBasis (Fin (d+1)) ℝ (DVec d):=
    ⟨z,hz,hz.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [finrank_euclideanSpace_fin])⟩
  let P (j:Fin (d+1)):=(InnerProductSpace.toDual ℝ (DVec d)).symm ((B.coord j).linear.toContinuousLinearMap)
  let e (j:Fin (d+1)):ℝ:=B.coord j 0
  have E (j:Fin (d+1))(x:DVec d):e j+inner ℝ (P j) x=B.coord j x:=by
    rw [show inner ℝ (P j) x=(B.coord j).linear x from InnerProductSpace.toDual_symm_apply]
    have H:=(B.coord j).map_vadd (0:DVec d) x
    simpa [e,add_comm] using! H.symm
  refine ⟨P,e,?_,?_⟩
  · intro j H
    obtain ⟨k,hk⟩:∃ k:Fin (d+1),k≠j:=by
      letI:Nontrivial (Fin (d+1)):=Fin.nontrivial_iff_two_le.mpr (by omega)
      exact exists_ne j
    have X:=E j (B j)
    have Y:=E j (B k)
    rw [H,inner_zero_left,add_zero,B.coord_apply,if_pos rfl] at X
    rw [H,inner_zero_left,add_zero,B.coord_apply,if_neg hk.symm] at Y
    linarith
  · change geometryPolytope P e=convexHull ℝ (range B)
    rw [B.convexHull_eq_nonneg_coord]
    ext x
    change (∀ j,0≤e j+inner ℝ (P j) x)↔(∀ j,0≤B.coord j x)
    simp only [E]

/-- Appending two nonzero parallel half-space cuts represents an actual
closed slab intersection, and preserves the original facet budget. -/
def slabNormals {d W:ℕ}(P:Fin W→DVec d)(v:DVec d):Fin (W+2)→DVec d :=
  Fin.addCases P (fun j=>if j.val=0 then v else -v)

def slabOffsets {W:ℕ}(e:Fin W→ℝ)(l u:ℝ):Fin (W+2)→ℝ :=
  Fin.addCases e (fun j=>if j.val=0 then -l else u)

lemma slabNormals_ne_zero {d W:ℕ}(P:Fin W→DVec d)(p0:∀ i,P i≠0){v:DVec d}(v0:v≠0):
    ∀ i,slabNormals P v i≠0:=by
  intro i
  refine Fin.addCases (fun j=>?_) (fun j=>?_) i
  · simpa [slabNormals] using! p0 j
  · simp only [slabNormals,Fin.addCases_right]
    split_ifs <;> simpa using! v0

lemma slabPolytope_eq {d W:ℕ}(P:Fin W→DVec d)(e:Fin W→ℝ)(v:DVec d)(l u:ℝ):
    geometryPolytope (slabNormals P v) (slabOffsets e l u)=
      geometryPolytope P e ∩ {x|l ≤ inner ℝ v x ∧ inner ℝ v x ≤ u}:=by
  ext x
  change (∀ j,0≤ slabOffsets e l u j+inner ℝ (slabNormals P v j) x)↔_
  constructor
  · intro H
    refine ⟨fun i=>?_,?_,?_⟩
    · simpa [slabNormals,slabOffsets] using! H (Fin.castAdd 2 i)
    · have L:=H (Fin.natAdd W (0:Fin 2));simp only [slabOffsets,slabNormals,Fin.addCases_right,show (0:Fin 2).val=0 by decide,if_true] at L;linarith
    · have U:=H (Fin.natAdd W (1:Fin 2));simp only [slabOffsets,slabNormals,Fin.addCases_right,show (1:Fin 2).val≠0 by decide,if_false] at U;rw [inner_neg_left] at U;linarith
  · rintro ⟨H,L,U⟩ j
    refine Fin.addCases (fun i=>?_) (fun i=>?_) j
    · simpa [slabNormals,slabOffsets] using! H i
    · simp only [slabNormals,slabOffsets,Fin.addCases_right]
      split_ifs with h
      · linarith
      · rw [inner_neg_left];linarith

/-- A strict slab containing even a boundary point of a full-dimensional
polytope has nonempty full interior. -/
theorem slab_interior_nonempty {d W:ℕ}(P:Fin W→DVec d)(e:Fin W→ℝ)(v:DVec d)(l u:ℝ)
    (hi:(interior (geometryPolytope P e)).Nonempty)
    (x:DVec d)(hx:x∈geometryPolytope P e)(hl:l < inner ℝ v x)(hu:inner ℝ v x < u):
    (interior (geometryPolytope (slabNormals P v) (slabOffsets e l u))).Nonempty:=by
  let C:=geometryPolytope P e
  let U : Set (DVec d):={x|l < inner ℝ v x ∧ inner ℝ v x < u}
  have hU:IsOpen U:=by
    change IsOpen ({x:DVec d|l < inner ℝ v x}∩{x:DVec d|inner ℝ v x < u})
    exact (isOpen_lt continuous_const (continuous_const.inner continuous_id)).inter
      (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
  have xu:x∈U:=⟨hl,hu⟩
  have close:x∈closure (interior C):=by rw [(geometryPolytope_convex P e).closure_interior_eq_closure_of_nonempty_interior hi,(geometryPolytope_closed P e).closure_eq];exact hx
  obtain ⟨y,hy,hU'⟩:=mem_closure_iff.1 close U hU xu
  rw [slabPolytope_eq]
  refine ⟨y,interior_maximal (show interior C∩U⊆C∩{x|l ≤ inner ℝ v x ∧ inner ℝ v x ≤ u} from
    fun z hz=>⟨interior_subset hz.1,hz.2.1.le,hz.2.2.le⟩) (isOpen_interior.inter hU) ⟨hU',hy⟩⟩

end
end R411.Capacity

end

/-! ## R411.CapacityProjection -/

@[expose] public section
namespace R411.Capacity
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2100000

lemma hyperplane_empty_interior {d:ℕ}{z:DVec d}(hz:z≠0):
    interior {v:DVec d|inner ℝ z v=0}=∅:=by
  let S:Submodule ℝ (DVec d):=(ℝ∙z)ᗮ
  have eq:(S:Set (DVec d))={v:DVec d|inner ℝ z v=0}:=by
    ext v;exact Submodule.mem_orthogonal_singleton_iff_inner_right
  by_contra! H
  have hs:(interior (S:Set (DVec d))).Nonempty:=by rwa [eq]
  have top:=S.eq_top_of_nonempty_interior' hs
  have m:z∈S:=top ▸ Submodule.mem_top
  change z∈(S:Set (DVec d)) at m
  rw [eq] at m
  change inner ℝ z z=0 at m
  rw [real_inner_self_eq_norm_sq,sq_eq_zero_iff,norm_eq_zero] at m
  exact hz m

/-- Every finite family of nonzero vectors admits one common direction
with all inner products nonzero, by actual closed hyperplane avoidance. -/
theorem finite_avoid_hyperplanes {d:ℕ}{I:Type}[Fintype I](a:I→DVec d)(h:∀ i,a i≠0):
    ∃ v:DVec d,∀ i,inner ℝ (a i) v≠0:=by
  let H (i:I):Set (DVec d):={v|inner ℝ (a i) v=0}
  have C:∀ i,IsClosed (H i):=fun i=>isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have E:∀ i,interior (H i)=∅:=fun i=>hyperplane_empty_interior (h i)
  have U:=Arrangement.finite_union_empty_interior H C E
  by_contra! neg
  have all:(⋃ i,H i)=univ:=eq_univ_of_forall fun v=>mem_iUnion.mpr (neg v)
  rw [all,interior_univ] at U
  exact Set.univ_nonempty.ne_empty U

theorem separating_direction {d:ℕ}(hd:0<d){Q:Type}[Fintype Q](y:Q→DVec d)(inj:Function.Injective y):
    ∃ v:DVec d,v≠0 ∧ Function.Injective (fun i=>inner ℝ v (y i)):=by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let u:DVec d:=(WithLp.equiv 2 _).symm (fun _=>1)
  have u0:u≠0:=by intro eq;have H:=congrArg (fun x:DVec d=>x ⟨0,hd⟩) eq;change (1:ℝ)=0 at H;norm_num at H
  let I := Option {p:Q×Q // p.1≠p.2}
  let a:I→DVec d:=fun i=>match i with
    | none=>u
    | some p=>y p.val.1-y p.val.2
  have A:∀ i,a i≠0:=by
    intro i;cases i with
    | none=>exact u0
    | some p=>exact sub_ne_zero.mpr (fun he=>p.property (inj he))
  obtain ⟨v,hv⟩:=finite_avoid_hyperplanes a A
  refine ⟨v,?_,?_⟩
  · intro E;have H:=hv none;rw [E,inner_zero_right] at H;exact H rfl
  · intro r s E
    by_contra ne
    have H:=hv (some ⟨(r,s),ne⟩)
    change inner ℝ (y r-y s) v≠0 at H
    beta_reduce at E
    rw [real_inner_comm,inner_sub_right,E,sub_self] at H
    exact H rfl
end
end R411.Capacity

end

/-! ## R411.CapacityRanks -/

@[expose] public section
namespace R411.Capacity
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2000000

/-- Exact ordered projection ranks; no assumption that the label type
itself has a geometric ordering. -/
theorem sorted_ranks {Q:Type}[Fintype Q](f:Q→ℝ)(inj:Function.Injective f):
    ∃ E:Fin (Fintype.card Q)≃Q,StrictMono (f ∘ E):=by
  let S:=Finset.univ.image f
  have card:S.card=Fintype.card Q:=by rw [Finset.card_image_of_injective _ inj,Finset.card_univ]
  let t:Q≃S:=Equiv.ofBijective (fun q=>⟨f q,Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun r s eq=>inj (congrArg Subtype.val eq),by
      intro z;obtain ⟨q,_,eq⟩:=Finset.mem_image.mp z.property
      exact ⟨q,Subtype.ext eq⟩⟩
  let E:Fin (Fintype.card Q)≃Q:=(S.orderIsoOfFin card).toEquiv.trans t.symm
  refine ⟨E,?_⟩
  have he (i:Fin (Fintype.card Q)):f (E i)=S.orderEmbOfFin card i:=by
    have H:=t.apply_symm_apply (S.orderIsoOfFin card i)
    exact congrArg Subtype.val H
  intro i j hij
  simp only [Function.comp_apply,he]
  exact (S.orderEmbOfFin card).strictMono hij

/-- Integer group index of rank, using nonempty consecutive chunks.
The number of groups has no compulsory empty final group. -/
def groupCount (n K:ℕ):ℕ:=if n=0 then 0 else (n-1)/K+1
def groupIndex {n K:ℕ}(Kp:0<K)(i:Fin n):Fin (groupCount n K):=
  ⟨i.val/K,by
    have hi:=i.isLt
    have hn: n≠0:=by omega
    rw [groupCount,if_neg hn]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (show i.val≤n-1 by omega))⟩

lemma groupCount_le (n K:ℕ)(Kp:0<K):
    groupCount n K≤1+n/K:=by
  unfold groupCount
  split_ifs
  · exact Nat.zero_le _
  · have H:(n-1)/K≤n/K:=Nat.div_le_div_right (show n-1≤n by omega)
    omega

lemma groupCount_real_le (n K:ℕ)(Kp:0<K):
    (groupCount n K:ℝ)≤1+(n:ℝ)/K:=by
  have hp:(0:ℝ)<K:=by exact_mod_cast Kp
  have div:(n/K:ℕ) * K ≤ n:=Nat.div_mul_le_self n K
  have A:((n/K:ℕ):ℝ)≤(n:ℝ)/K:=(le_div_iff₀ hp).mpr (by exact_mod_cast div)
  have B: (groupCount n K:ℝ)≤1+((n/K:ℕ):ℝ):=by exact_mod_cast groupCount_le n K Kp
  linarith

lemma groupIndex_surjective {n K:ℕ}(Kp:0<K):Function.Surjective (@groupIndex n K Kp):=by
  intro j
  have jpos:0<groupCount n K:=Nat.zero_lt_of_lt j.isLt
  have hn:n≠0:=by intro hn;simp [groupCount,hn] at jpos
  have J:j.val≤(n-1)/K:=by
    have H:=j.isLt
    have gc:groupCount n K=(n-1)/K+1:=if_neg hn
    omega
  have Jn:j.val*K≤n-1:=(Nat.le_div_iff_mul_le Kp).mp J
  let i:Fin n:=⟨j.val*K,by omega⟩
  refine ⟨i,Fin.ext ?_⟩
  change (j.val*K)/K=j.val
  exact Nat.mul_div_cancel _ Kp

lemma groupIndex_lower {n K:ℕ}(Kp:0<K)(i:Fin n):
    K*(groupIndex Kp i).val ≤ i.val:=by
  change K*(i.val/K) ≤ i.val
  rw [mul_comm];exact Nat.div_mul_le_self _ _

lemma groupIndex_upper {n K:ℕ}(Kp:0<K)(i:Fin n):
    i.val<K*((groupIndex Kp i).val+1):=by
  change i.val<K*(i.val/K+1)
  have H:=Nat.mod_lt i.val Kp
  have E:=Nat.mod_add_div i.val K
  rw [mul_add,mul_one]
  omega

lemma groupIndex_card {n K:ℕ}(Kp:0<K)(j:Fin (groupCount n K)):
    Fintype.card {i:Fin n // groupIndex Kp i=j}≤K:=by
  let E:{i:Fin n // groupIndex Kp i=j}→Fin K:=fun i=>⟨i.val.val-K*j.val,by
    have H:=groupIndex_upper Kp i.val
    rw [i.property,mul_add,mul_one] at H
    omega⟩
  have inj:Function.Injective E:=by
    intro i h eq
    have ei:=groupIndex_lower Kp i.val;rw [i.property] at ei
    have eh:=groupIndex_lower Kp h.val;rw [h.property] at eh
    have V:=congrArg (fun x:Fin K=>x.val) eq
    change i.val.val-K*j.val=h.val.val-K*j.val at V
    exact Subtype.ext (Fin.ext (by omega))
  simpa using! Fintype.card_le_of_injective E inj

end
end R411.Capacity

end

/-! ## R411.CapacityCuts -/

@[expose] public section
namespace R411.Capacity
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2400000

/-- Rank-cut threshold, at the midpoint between consecutive sorted labels
unless it is an exterior sentinel. -/
def cutValue {n:ℕ}(f:Fin n→ℝ)(L:ℝ)(k:ℕ):ℝ :=
  if h0:k=0 then -L
  else if hn:k<n then (f ⟨k-1,by omega⟩+f ⟨k,hn⟩)/2 else L

lemma cut_below_rank {n:ℕ}{f:Fin n→ℝ}{L:ℝ}(mono:StrictMono f)
    (bound:∀ i,-L<f i ∧ f i<L)(k:ℕ)(i:Fin n)(h:k ≤ i.val):cutValue f L k<f i:=by
  have I:=i.isLt
  unfold cutValue
  split_ifs with h0 hn
  · exact (bound i).1
  · let m:Fin n:=⟨k-1,by omega⟩;let j:Fin n:=⟨k,hn⟩
    have e₁:f m<f j:=mono (by change k-1<k;omega)
    have e₂:f j≤f i:=mono.monotone h
    change (f m+f j)/2<f i
    linarith
  · omega

lemma cut_above_rank {n:ℕ}{f:Fin n→ℝ}{L:ℝ}(mono:StrictMono f)
    (bound:∀ i,-L<f i ∧ f i<L)(k:ℕ)(i:Fin n)(h:i.val<k):f i<cutValue f L k:=by
  unfold cutValue
  split_ifs with h0 hn
  · omega
  · let m:Fin n:=⟨k-1,by omega⟩;let j:Fin n:=⟨k,hn⟩
    have e₁:f m<f j:=mono (by change k-1<k;omega)
    have e₂:f i≤f m:=mono.monotone (by change i.val≤k-1;omega)
    change f i<(f m+f j)/2
    linarith
  · exact (bound i).2

lemma cutValue_bound {n:ℕ}{f:Fin n→ℝ}{L:ℝ}(Lp:0≤L)
    (bound:∀ i,-L<f i ∧ f i<L)(k:ℕ): -L≤cutValue f L k ∧ cutValue f L k≤L :=by
  unfold cutValue
  split_ifs with h0 hn
  · constructor <;> linarith
  · have X:=bound ⟨k-1,by omega⟩;have Y:=bound ⟨k,hn⟩
    exact ⟨by linarith [X.1,Y.1],by linarith [X.2,Y.2]⟩
  · constructor <;> linarith

theorem cutValue_monotone {n:ℕ}{f:Fin n→ℝ}{L:ℝ}(Lp:0≤L)
    (mono:StrictMono f)(bound:∀ i,-L<f i ∧ f i<L):Monotone (cutValue f L) :=by
  intro k l h
  by_cases hk:k=0
  · rw [hk]
    simpa [cutValue] using! (cutValue_bound Lp bound l).1
  by_cases hl:l<n
  · have hkn:k<n:=h.trans_lt hl
    have zl:l≠0:=by omega
    unfold cutValue
    rw [dif_neg hk,dif_pos hkn,dif_neg zl,dif_pos hl]
    have H:f ⟨k-1,by omega⟩≤f ⟨l-1,by omega⟩:=mono.monotone (Nat.sub_le_sub_right h 1)
    have K:f ⟨k,hkn⟩≤f ⟨l,hl⟩:=mono.monotone h
    linarith
  · have lo:l≠0:=by omega
    rw [show cutValue f L l=L by simp [cutValue,lo,hl]]
    exact (cutValue_bound Lp bound k).2

lemma group_cut_bracket {n K:ℕ}{f:Fin n→ℝ}{L:ℝ}(Kp:0<K)(mono:StrictMono f)
    (bound:∀ i,-L<f i ∧ f i<L)(i:Fin n):
    cutValue f L (K*(groupIndex Kp i).val)<f i ∧
      f i<cutValue f L (K*((groupIndex Kp i).val+1)):=
  ⟨cut_below_rank mono bound _ i (groupIndex_lower Kp i),cut_above_rank mono bound _ i (groupIndex_upper Kp i)⟩

lemma group_cut_separated {n K:ℕ}{f:Fin n→ℝ}{L:ℝ}(Lp:0≤L)(mono:StrictMono f)
    (bound:∀ i,-L<f i ∧ f i<L){i j:Fin (groupCount n K)}(lt:i<j):
    cutValue f L (K*(i.val+1))≤cutValue f L (K*j.val):=
  cutValue_monotone Lp mono bound (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt lt))

end
end R411.Capacity

end

/-! ## R411.CapacityActual -/

@[expose] public section
namespace R411.Capacity
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2400000

lemma interior_upper_strict {d:ℕ}{v:DVec d}(v0:v≠0){L:ℝ}{C:Set (DVec d)}
    (h:∀ x∈C,inner ℝ v x≤ L){x:DVec d}(hx:x∈interior C):
    inner ℝ v x< L:=by
  have xl:=h x (interior_subset hx)
  by_contra! bad
  have eq:inner ℝ v x=L:=le_antisymm xl bad
  obtain ⟨ε,ep,sub⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let t:ℝ:=ε/(2*‖v‖)
  have normp:0<‖v‖:=norm_pos_iff.mpr v0
  have tp:0<t:=div_pos ep (by positivity)
  have prod:t*‖v‖=ε/2:=by dsimp [t];field_simp <;> ring
  have bm:x+t•v∈Metric.ball x ε:=by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos tp,prod]
    linarith
  have H:=h _ (sub bm)
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,eq] at H
  linarith [mul_pos tp (sq_pos_of_pos normp)]

lemma slab_interiors_disjoint {d W:ℕ}{P:Fin W→DVec d}{e:Fin W→ℝ}{v:DVec d}(v0:v≠0)
    {l u l' u':ℝ}(gap:u≤l'):
    Disjoint (interior (geometryPolytope (slabNormals P v) (slabOffsets e l u)))
      (interior (geometryPolytope (slabNormals P v) (slabOffsets e l' u'))):=by
  rw [slabPolytope_eq,slabPolytope_eq]
  apply Set.disjoint_left.mpr
  intro x hx hy
  have H:=interior_upper_strict v0 (fun x hx=>hx.2.2 : ∀ x∈geometryPolytope P e∩{x|l≤ inner ℝ v x ∧ inner ℝ v x≤u},inner ℝ v x≤u) hx
  have Y: l'≤ inner ℝ v x:=(interior_subset hy).2.1
  linarith

/-- Actual capacity split for one polyhedral parent. The assigned
label-based capacity bound, surjectivity, true affine half-space geometry,
boundedness and disjoint interiors are all included. For empty assigned
label sets the family is empty; for every generated child the assigned
labels lie strictly inside its two parallel slab cuts. -/
theorem polytope_capacity_split {d W K:ℕ}(hd:0<d)(Kp:0<K)
    (P:Fin W→DVec d)(e:Fin W→ℝ)(p0:∀ i,P i≠0)
    (hi:(interior (geometryPolytope P e)).Nonempty)
    (R:ℝ)(hb:∀ x∈geometryPolytope P e,‖x‖≤R)
    {Q:Type}[Fintype Q](y:Q→DVec d)(inj:Function.Injective y)(mem:∀ i,y i∈geometryPolytope P e):
    ∃ M:ℕ,∃ (assign:Q→Fin M)(A:Fin M→Fin (W+2)→DVec d)(b:Fin M→Fin (W+2)→ℝ),
      (M:ℝ)≤1+(Fintype.card Q:ℝ)/K ∧ Function.Surjective assign ∧
      (∀ i,Fintype.card {q:Q // assign q=i}≤K) ∧
      (∀ i j,A i j≠0) ∧
      (∀ i,geometryPolytope (A i) (b i)⊆geometryPolytope P e) ∧
      (∀ i,(interior (geometryPolytope (A i) (b i))).Nonempty) ∧
      (∀ q,y q∈geometryPolytope (A (assign q)) (b (assign q))) ∧
      (∀ i j,i≠j→Disjoint (interior (geometryPolytope (A i) (b i))) (interior (geometryPolytope (A j) (b j)))) :=by
  let C:=geometryPolytope P e
  obtain ⟨v,v0,vinj⟩:=separating_direction hd y inj
  let n:=Fintype.card Q
  obtain ⟨E,mono⟩:=sorted_ranks (fun q=>inner ℝ v (y q)) vinj
  let f:Fin n→ℝ:=fun i=>inner ℝ v (y (E i))
  let L:ℝ:=‖v‖*R+1
  have R0:0≤R:=by
    obtain ⟨x,hx⟩:=hi
    exact (norm_nonneg _).trans (hb x (interior_subset hx))
  have Lp:0≤ L:=by dsimp[L];positivity
  have bound (i:Fin n):-L<f i ∧ f i< L:=by
    have X:=abs_real_inner_le_norm v (y (E i))
    have Y:=mul_le_mul_of_nonneg_left (hb _ (mem (E i))) (norm_nonneg v)
    change |f i|≤_ at X
    have HH:=abs_le.mp (X.trans Y)
    dsimp[L];constructor <;> linarith only [HH.1,HH.2]
  let M:=groupCount n K
  let assign (q:Q):Fin M:=groupIndex Kp (E.symm q)
  let l (i:Fin M):ℝ:=cutValue f L (K*i.val)
  let u (i:Fin M):ℝ:=cutValue f L (K*(i.val+1))
  let A (_i:Fin M):Fin (W+2)→DVec d:=slabNormals P v
  let b (i:Fin M):Fin (W+2)→ℝ:=slabOffsets e (l i) (u i)
  have surj:Function.Surjective assign:=(groupIndex_surjective Kp).comp E.symm.surjective
  have groupMem (q:Q): l (assign q)< inner ℝ v (y q) ∧ inner ℝ v (y q)<u (assign q):=by
    have H:=group_cut_bracket Kp mono bound (E.symm q)
    simpa [l,u,assign,f] using! H
  refine ⟨M,assign,A,b,groupCount_real_le n K Kp,surj,?_,fun i=> slabNormals_ne_zero P p0 v0,?_,?_,?_,?_⟩
  · intro i
    let F:{q:Q //assign q=i} ↪ {k:Fin n//groupIndex Kp k=i}:=
      ⟨fun q=>⟨E.symm q.val,q.property⟩,fun q r eq=>Subtype.ext (E.symm.injective (congrArg Subtype.val eq))⟩
    exact (Fintype.card_le_of_injective F F.injective).trans (groupIndex_card Kp i)
  · intro i
    change geometryPolytope (slabNormals P v) (slabOffsets e (l i) (u i))⊆C
    rw [slabPolytope_eq]
    exact inter_subset_left
  · intro i
    obtain ⟨q,rfl⟩:=surj i
    exact slab_interior_nonempty P e v _ _ hi (y q) (mem q) (groupMem q).1 (groupMem q).2
  · intro q
    change y q∈geometryPolytope (slabNormals P v) (slabOffsets e (l (assign q)) (u (assign q)))
    rw [slabPolytope_eq]
    exact ⟨mem q,(groupMem q).1.le,(groupMem q).2.le⟩
  · intro i j ne
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact slab_interiors_disjoint v0 (group_cut_separated Lp mono bound lt)
    · exact (slab_interiors_disjoint v0 (group_cut_separated Lp mono bound lt)).symm

end
end R411.Capacity

end

/-! ## R411.CapacityArrangement -/

@[expose] public section
namespace R411.Capacity
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2600000

/-- Independently split each assigned simplex into true capacity-controlled
slab intersections. Nonempty child fibers, fixed d+3 nonzero facets,
disjoint interiors and the exact additive count M+|Q|/K are preserved. -/
theorem simplex_family_capacity {d M K:ℕ}(hd:0<d)(Kp:0<K)
    (z:Fin M→Fin (d+1)→DVec d)(ind:∀ i,AffineIndependent ℝ (z i))
    (disj:∀ i j,i≠j→Disjoint (interior (convexHull ℝ (range (z i)))) (interior (convexHull ℝ (range (z j)))))
    (R:ℝ)(hb:∀ i x,x∈convexHull ℝ (range (z i))→‖x‖≤R)
    {Q:Type}[Fintype Q](y:Q→DVec d)(inj:Function.Injective y)
    (cover:∀ q,∃ i,y q∈convexHull ℝ (range (z i))):
    ∃ (I:Type)(_ : Fintype I)(assign:Q→I)(parent:I→Fin M)
      (A:I→Fin (d+3)→DVec d)(b:I→Fin (d+3)→ℝ),
      (Fintype.card I:ℝ)≤(M:ℝ)+(Fintype.card Q:ℝ)/K ∧
      Function.Surjective assign ∧ (∀ i,Fintype.card {q:Q // assign q=i}≤K) ∧
      (∀ i j,A i j≠0) ∧
      (∀ i,geometryPolytope (A i) (b i)⊆convexHull ℝ (range (z (parent i)))) ∧
      (∀ i,(interior (geometryPolytope (A i) (b i))).Nonempty) ∧
      (∀ q,y q∈geometryPolytope (A (assign q)) (b (assign q))) ∧
      (∀ i j,i≠j→Disjoint (interior (geometryPolytope (A i) (b i))) (interior (geometryPolytope (A j) (b j)))) :=by
  choose pick picked using cover
  let U (i:Fin M):Type := {q:Q // pick q=i}
  letI (i:Fin M):Fintype (U i):=Fintype.ofFinite _
  have step (i:Fin M):
    ∃ m:ℕ,∃ (assign:U i→Fin m)(A:Fin m→Fin (d+3)→DVec d)(b:Fin m→Fin (d+3)→ℝ),
      (m:ℝ)≤1+(Fintype.card (U i):ℝ)/K ∧ Function.Surjective assign ∧
      (∀ j,Fintype.card {q:U i // assign q=j}≤K) ∧ (∀ j k,A j k≠0) ∧
      (∀ j,geometryPolytope (A j) (b j)⊆convexHull ℝ (range (z i))) ∧
      (∀ j,(interior (geometryPolytope (A j) (b j))).Nonempty) ∧
      (∀ q,y q.val∈geometryPolytope (A (assign q)) (b (assign q))) ∧
      (∀ j k,j≠k→Disjoint (interior (geometryPolytope (A j) (b j))) (interior (geometryPolytope (A k) (b k)))) :=by
    obtain ⟨P,e,p0,eq⟩:=simplex_halfspaces hd (z i) (ind i)
    have hi:(interior (geometryPolytope P e)).Nonempty:=by
      rw [eq,interior_convexHull_nonempty_iff_affineSpan_eq_top]
      exact (ind i).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [finrank_euclideanSpace_fin])
    obtain ⟨m,as,A,b,ct,sj,cap,nn,sub,int,mem,dj⟩:=polytope_capacity_split hd Kp P e p0 hi R
      (fun x hx=>hb i x (eq ▸ hx)) (fun q:U i=>y q.val)
      (fun q r he=>Subtype.ext (inj he)) (fun q=>by rw [eq];change y q.val∈convexHull ℝ (range (z i));have H:=picked q.val;rw [q.property] at H;exact H)
    exact ⟨m,as,A,b,ct,sj,cap,nn,fun j=>eq ▸ sub j,int,mem,dj⟩
  choose m as A b count surj cap nonz sub int mem dj using step
  let I:=Σ i:Fin M,Fin (m i)
  let assign (q:Q):I:=⟨pick q,as (pick q) ⟨q,rfl⟩⟩
  let normal (j:I):Fin (d+3)→DVec d:=A j.1 j.2
  let offset (j:I):Fin (d+3)→ℝ:=b j.1 j.2
  refine ⟨I,inferInstance,assign,Sigma.fst,normal,offset,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change (Fintype.card (Σ i:Fin M,Fin (m i)):ℝ)≤_
    rw [Fintype.card_sigma,Nat.cast_sum]
    simp only [Fintype.card_fin]
    apply (Finset.sum_le_sum (fun i _=>count i)).trans_eq
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,Fintype.card_fin,←Finset.sum_div,←Nat.cast_sum]
    have h:∑ i:Fin M,Fintype.card (U i)=Fintype.card Q:=by
      rw [←Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv pick)
    rw [h]
  · rintro ⟨i,j⟩
    obtain ⟨⟨q,hq⟩,h⟩:=surj i j
    refine ⟨q,?_⟩
    change pick q=i at hq
    subst i
    exact Sigma.ext rfl (heq_of_eq h)
  · rintro ⟨i,j⟩
    let E:{q:Q //assign q=⟨i,j⟩}→{q:U i //as i q=j}:=fun q=>by
      obtain ⟨q,hq⟩:=q
      have h:pick q=i:=congrArg Sigma.fst hq
      refine ⟨⟨q,h⟩,?_⟩
      change (⟨pick q,as (pick q) ⟨q,rfl⟩⟩ : I)=⟨i,j⟩ at hq
      revert j
      subst i
      intro j hq
      exact eq_of_heq (Sigma.mk.inj_iff.mp hq).2
    have Einj:Function.Injective E:=by
      intro q r eq
      exact Subtype.ext (congrArg (fun p=>p.val.val) eq)
    have H:=(Fintype.card_le_of_injective E Einj).trans (cap i j)
    convert H using 1
    congr 1
    exact Subsingleton.elim _ _
  · rintro ⟨i,j⟩ k;exact nonz i j k
  · rintro ⟨i,j⟩;exact sub i j
  · rintro ⟨i,j⟩;exact int i j
  · intro q;exact mem (pick q) ⟨q,rfl⟩
  · rintro ⟨i,j⟩ ⟨i',j'⟩ ne
    by_cases h:i=i'
    · subst i'
      exact dj i j j' (fun eq=>ne (by subst j';rfl))
    · exact (disj i i' h).mono (interior_mono (sub i j)) (interior_mono (sub i' j'))

end
end R411.Capacity

end

/-! ## R411.CapacityPadding -/

@[expose] public section
namespace R411.Capacity
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 1200000

/-- Padding a finite nonempty list of constraints by repeating its first
facet keeps the actual polyhedron, and all normals stay nonzero. -/
def padIndex {W F:ℕ}(hW:0<W)(i:Fin F):Fin W:=
  if h:i.val<W then i.castLT h else ⟨0,hW⟩

lemma padIndex_surjective {W F:ℕ}(hW:0<W)(hWF:W≤F):Function.Surjective (@padIndex W F hW):=by
  intro j
  refine ⟨Fin.castLE hWF j,?_⟩
  unfold padIndex
  have H:(Fin.castLE hWF j).val<W:=j.isLt
  rw [dif_pos H]
  rfl

theorem pad_polytope {d W F:ℕ}(hW:0<W)(hWF:W≤F)
    (a:Fin W→DVec d)(c:Fin W→ℝ):
    geometryPolytope (a∘padIndex (F:=F) hW) (c∘padIndex (F:=F) hW)=geometryPolytope a c:=by
  ext x
  change (∀ i:Fin F,0≤c (padIndex hW i)+inner ℝ (a (padIndex hW i)) x)↔_
  constructor
  · intro H j
    obtain ⟨i,rfl⟩:=padIndex_surjective hW hWF j
    exact H i
  · intro H i
    exact H (padIndex hW i)

end
end R411.Capacity

end

/-! ## R411.CapacityReceiver -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2400000

/-- The actual capacity-receiver required by the global Chan recursion,
with a common padded facet count F≥d+3. -/
theorem chanCapacityReceiver_actual {d F b cap:ℕ} (hd:0<d)(hF:d+3≤F)(cap0:0<cap)
    {Q:Type}[Fintype Q]{y:Q→DVec d}(inj:Function.Injective y)
    (P:ChanPartitionCells d F Q y):ChanCapacityReceiver P b cap:=by
  intro i M η hM hAI hSub hCover hDisj
  obtain ⟨R,hR⟩:=P.hBound i
  have bound (l:Fin M)(x:DVec d)(hx:x∈convexHull ℝ (range (η l))):‖x‖≤R :=
    hR x (hSub l hx)
  have cover (q:P.fiber i): ∃ l,y q.val∈convexHull ℝ (range (η l)):=by
    have H:=P.hMem q.val
    have eq:P.path q.val=i:=q.property
    rw [eq] at H
    change y q.val∈P.cell i at H
    rw [←hCover] at H
    exact mem_iUnion.mp H
  obtain ⟨I,instI,assign,parent,A,e,count,surj,capBound,nonzero,sub,int,mem,disjoint⟩:=
    Capacity.simplex_family_capacity hd cap0 η hAI hDisj R bound (fun q:P.fiber i=>y q.val)
      (fun q r he=>Subtype.ext (inj he)) cover
  letI : Fintype I := instI
  let pad:Fin F→Fin (d+3):=Capacity.padIndex (by omega)
  let child (j:I):Set (DVec d):=geometryPolytope (A j ∘ pad) (e j ∘ pad)
  have eq (j:I):child j=geometryPolytope (A j) (e j):=Capacity.pad_polytope (by omega) hF (A j) (e j)
  let D:ChanPartitionCells d F (P.fiber i) (fun q=>y q.val):={
    I:=I
    instI:=instI
    a:=fun j=>A j ∘ pad
    c:=fun j=>e j ∘ pad
    hA:=fun j l=>nonzero j _
    hInt:=fun j=>by change (interior (child j)).Nonempty;rw [eq];exact int j
    hBound:=fun j=>⟨R,fun x hx=>hR x (hSub (parent j) (sub j (eq j ▸ hx)))⟩
    path:=assign
    hSurj:=surj
    hMem:=fun q=>by change y q.val∈child (assign q);rw [eq];exact mem q
    hDisj:=fun j k ne=>by change Disjoint (interior (child j)) (interior (child k));rw [eq,eq];exact disjoint j k ne
  }
  have same (j:D.I):D.cell j=geometryPolytope (A j) (e j):=eq j
  have Dsub (j:D.I):D.cell j⊆P.cell i:=by rw [same];exact (sub j).trans (hSub (parent j))
  let C:ChanChildCells P i b cap:={
    D:=D
    sub:=Dsub
    hCount:=count.trans (by linarith)
    hCap:=fun j=>by
      have H:=capBound j
      unfold ChanPartitionCells.fiber
      convert H using 1
      congr 1
      exact Subsingleton.elim _ _
  }
  exact ⟨C,fun j=>⟨parent j,(same j).symm ▸ sub j⟩⟩
-- Audit in scripts/auxiliary.json
end
end R411

end

/-! ## R411.ChanTestTransfer -/

@[expose] public section
namespace R411
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2000000

lemma geometryGeneralPosition_injective {d:ℕ}(hd:0<d){Q:Type}(y:Q→DVec d)
    (hy:geometryGeneralPosition y):Function.Injective y:=by
  intro a b e
  by_contra ne
  let f:Fin 2↪Q:=⟨![a,b],by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [Matrix.cons_val_zero,Matrix.cons_val_one]⟩
  have H:AffineIndependent ℝ (y∘f):=hy 2 (by omega) f
  have D:(y∘f) 0=(y∘f) 1:=e
  have E:=H.injective D
  contradiction

/-- Conversion from every finite general-position test-plane bound to
the actual arbitrary affine hyperplane crossing bound on a full level,
including the case of very small label sets. Every occupied cell has a
distinct representative selected by its surjective assignment. -/
theorem chanMaxCross_actual {d F:ℕ}{Q:Type}[Fintype Q]{y:Q→DVec d}
    (P:ChanPartitionCells d F Q y)(hy:geometryGeneralPosition y)(ξ:DVec (d+1)):
    chanCrossCount P.cell ξ≤(d+2)*(chanMaxCross P (geometryTestFamily y hy)+d):=by
  by_cases hc:d+1≤Fintype.card Q
  · have eC:Fintype.card (Fin (d+1))≤Fintype.card Q:=by simpa using! hc
    obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le eC
    choose p hp using P.hSurj
    let g:P.I↪Q:=⟨p,fun i j he=>(hp i).symm.trans ((congrArg P.path he).trans (hp j))⟩
    have mem(i:P.I): y (g i)∈closure (interior (P.cell i)):=by
      have H:=P.hMem (g i)
      have Hp:P.path (g i)=i:=hp i
      rw [Hp] at H
      change y (g i)∈closure (interior (geometryPolytope (P.a i) (P.c i)))
      rw [(geometryPolytope_convex _ _).closure_interior_eq_closure_of_nonempty_interior (P.hInt i),
        (geometryPolytope_closed _ _).closure_eq]
      exact H
    exact geometryTestFamily_bound y hy e P.cell g mem (chanMaxCross P (geometryTestFamily y hy))
      (fun h=>Finset.le_sup (f:=fun h=>chanCrossCount P.cell (geometryTestFamily y hy h)) (Finset.mem_univ h)) ξ
  · have cP:Fintype.card P.I≤Fintype.card Q:=Fintype.card_le_of_surjective P.path P.hSurj
    have c:= (Finset.card_le_univ (Finset.univ.filter (fun i:P.I=>ξ∈actualCrossMask (P.cell i)))).trans cP
    change chanCrossCount P.cell ξ≤Fintype.card Q at c
    have dQ:Fintype.card Q≤d:=by omega
    have E:d≤(d+2)*(chanMaxCross P (geometryTestFamily y hy)+d):=by
      calc
        d≤(1:ℕ)*(chanMaxCross P (geometryTestFamily y hy)+d):=by omega
        _≤_ :=Nat.mul_le_mul_right _ (by omega)
    exact c.trans (dQ.trans E)

def chanTestTail {d:ℕ}(ξ:DVec (d+1)):DVec d:=
  (WithLp.equiv 2 _).symm (fun i=>ξ i.succ)

@[simp] lemma chanTestFreq_tail {d:ℕ}(ξ:DVec (d+1)):
    actualChartFrequency (ξ 0) (chanTestTail ξ)=ξ :=by
  ext i
  refine Fin.cases ?_ (fun j=>?_) i <;> rfl

/-- Every test direction is supplied as an actual affine hyperplane in
the coordinates required by the weighted cutting receiver. -/
theorem chanMaxCross_actual_frequency {d F:ℕ}{Q:Type}[Fintype Q]{y:Q→DVec d}
    (P:ChanPartitionCells d F Q y)(hy:geometryGeneralPosition y)(ξ:DVec (d+1)):
    chanCrossCount P.cell ξ≤(d+2)*(chanMaxCross P (fun h=>actualChartFrequency (geometryTestFamily y hy h 0)
      (chanTestTail (geometryTestFamily y hy h)))+d):=by
  simpa only [chanTestFreq_tail] using! chanMaxCross_actual P hy ξ
-- Audit in scripts/auxiliary.json
-- Audit in scripts/auxiliary.json
end
end R411

end
