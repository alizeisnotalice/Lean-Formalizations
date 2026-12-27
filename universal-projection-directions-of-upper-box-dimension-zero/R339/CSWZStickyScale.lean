module

public import R339.CSWZABCCollision
public import R339.CSWZGaussianQuadratic
public import R339.CSWZAffineSpread

/-! ## R339.CSWZIndexedABCCollision -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma indexed_collision_snap_difference {I:Type*}{k m j:ℕ}(center:I→Param (k*m))(g:I)(a a':Param k)(b b':Param m)
    (H:gridIndex (dyScale j) (a+slopeApply (center g) b)=
      gridIndex (dyScale j) (a'+slopeApply (center g) b')):
    dist (a+indexedOutput (dyScale j) center (b-b') g) a' ≤ 3*dyScale j := by
  let θ := center g
  let δ := dyScale j
  have hD := same_gridIndex_dist (dyScale_pos j) H
  have hD':dist (a+slopeApply θ (b-b')) a' ≤ 2*δ := by
    change dist (a+slopeApply θ b) (a'+slopeApply θ b') ≤ 2*δ at hD
    rw [dist_eq_norm, slopeApply_sub_vec, show a+(slopeApply θ b-slopeApply θ b')-a'=
      (a+slopeApply θ b)-(a'+slopeApply θ b') by abel,←dist_eq_norm]
    exact hD
  have hSnap:dist (a+indexedOutput (dyScale j) center (b-b') g) (a+slopeApply θ (b-b')) ≤ δ := by
    rw [dist_add_left]
    unfold indexedOutput θ
    rw [dist_comm]
    exact snap_dist (dyScale_pos j) _
  have H2 := dist_triangle (a+indexedOutput (dyScale j) center (b-b') g) (a+slopeApply θ (b-b')) a'
  linarith only [H2,hSnap,hD']

def indexedDirectionSumCode {I:Type*}{k m:ℕ}(j:ℕ)(center:I→Param (k*m))(g:I)(p:Param k×Param m):Lattice k := 
  gridIndex (dyScale j) (p.1+slopeApply (center g) p.2)

def indexedFullDirectionCollisions {I:Type*}{k m:ℕ}(j:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(T:Finset (Param m))(g:I):ℝ := 
  collisionSum (A×ˢT) (indexedDirectionSumCode j center g)

/-- Exact finite reordering and pointwise actual rounding
bound, linking every equal-cell original sum collision
with a one-difference first-moment collision. -/
theorem indexed_ABC_total_collision_upper {I:Type*}{k m j:ℕ}(center:I→Param (k*m))(A:Finset (Param k))(T:Finset (Param m))(F:Finset I):
    ∑g∈F,indexedFullDirectionCollisions j center A T g ≤ 
      ∑b∈T,∑b'∈T,indexedFirstMomentCollision j 3 center A F (b-b') := by
  unfold indexedFullDirectionCollisions
  let h := fun (g:I)(a:Param k)(b:Param m)(a':Param k)(b':Param m)=>
    if indexedDirectionSumCode j center g (a,b)=indexedDirectionSumCode j center g (a',b') then (1:ℝ) else 0
  have hEq:(∑g∈F,∑p∈A×ˢT,∑p'∈A×ˢT,h g p.1 p.2 p'.1 p'.2)=
    ∑g∈F,collisionSum (A×ˢT) (indexedDirectionSumCode j center g):=by
    unfold collisionSum
    apply Finset.sum_congr rfl
    intro g hg
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro p' hp'
    by_cases H:indexedDirectionSumCode j center g p=indexedDirectionSumCode j center g p'
    · simp [h,H]
    · simp [h,H]
  rw [←hEq]
  rw [ABC_sum_reorder A T F h]
  apply Finset.sum_le_sum
  intro b hb
  apply Finset.sum_le_sum
  intro b' hb'
  unfold indexedFirstMomentCollision
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro a' ha'
  unfold h
  by_cases H:indexedDirectionSumCode j center p.2 (p.1,b)=indexedDirectionSumCode j center p.2 (a',b')
  · rw [if_pos H,if_pos]
    exact_mod_cast indexed_collision_snap_difference center p.2 p.1 a' b b' H
  · rw [if_neg H]
    split <;> norm_num

lemma bad_indexed_direction_collision {I:Type*}{k m j:ℕ}(center:I→Param (k*m))(g:I)(A:Finset (Param k))(T:Finset (Param m))
    (hA:A.Nonempty)(hT:T.Nonempty)(χ:ℝ)
    (G:Finset (Param k×Param m))(hG:G⊆A×ˢT)
    (hLarge:(dyScale j)^χ*(A.card:ℝ)*T.card ≤ G.card)
    (hSmall:(G.image (indexedDirectionSumCode j center g)).card  <  (dyScale j)^(-χ)*(A.card:ℝ)):
    (dyScale j)^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 ≤ indexedFullDirectionCollisions j center A T g := by
  let δ := dyScale j
  have hδ:0 < δ := dyScale_pos _
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hT':0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have hCol:0 ≤ collisionSum G (indexedDirectionSumCode j center g) := by unfold collisionSum;positivity
  have hCS := collisionSum_card_bound G (indexedDirectionSumCode j center g)
  have hDE:(fun x y:Lattice k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Lattice k)):=Subsingleton.elim _ _
  rw [hDE] at hCS
  have hC:collisionSum G (indexedDirectionSumCode j center g) ≤ indexedFullDirectionCollisions j center A T g := collisionSum_mono hG _
  have hF:0 ≤ indexedFullDirectionCollisions j center A T g := hCol.trans hC
  have H: (δ^χ*(A.card:ℝ)*T.card)^2 ≤ δ^(-χ)*(A.card:ℝ)*indexedFullDirectionCollisions j center A T g := by
    calc
      _ ≤ (G.card:ℝ)^2 := pow_le_pow_left₀ (by positivity) hLarge 2
      _ ≤ _ := hCS
      _ ≤ δ^(-χ)*(A.card:ℝ)*collisionSum G (indexedDirectionSumCode j center g) := mul_le_mul_of_nonneg_right hSmall.le hCol
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (by positivity)
  apply (mul_le_mul_iff_right₀ (mul_pos (Real.rpow_pos_of_pos hδ (-χ)) hA')).mp
  refine le_trans ?_ H
  rw [show δ^(-χ)*(A.card:ℝ)*(δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2)=
    (δ^(-χ)*δ^(3*χ))*((A.card:ℝ)^2*(T.card:ℝ)^2) by ring,←Real.rpow_add hδ]
  rw [show -χ+3*χ=2*χ by ring,←show (δ^χ)^2=δ^(2*χ) by rw [←Real.rpow_mul_natCast hδ.le];congr 1;push_cast;ring]
  ring_nf <;> exact le_rfl
end
end R339.CSWZ

end

/-! ## R339.CSWZWeightedIndexedCollision -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

theorem weighted_indexed_ABC_total_collision_upper {I:Type*}{k m j:ℕ}(center:I→Param (k*m))(A:Finset (Param k))(T:Finset (Param m))(F:Finset I)(ω:I→ℝ)(hω:∀i∈F,0≤ω i):
    ∑g∈F,ω g*indexedFullDirectionCollisions j center A T g ≤ 
      ∑b∈T,∑b'∈T,weightedIndexedFirstMomentCollision j 3 center A F ω (b-b') := by
  unfold indexedFullDirectionCollisions
  let h := fun (g:I)(a:Param k)(b:Param m)(a':Param k)(b':Param m)=>
    if indexedDirectionSumCode j center g (a,b)=indexedDirectionSumCode j center g (a',b') then ω g else 0
  have hEq:(∑g∈F,∑p∈A×ˢT,∑p'∈A×ˢT,h g p.1 p.2 p'.1 p'.2)=
    ∑g∈F,ω g*collisionSum (A×ˢT) (indexedDirectionSumCode j center g):=by
    unfold collisionSum
    apply Finset.sum_congr rfl
    intro g hg
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro p' hp'
    by_cases H:indexedDirectionSumCode j center g p=indexedDirectionSumCode j center g p'
    · simp [h,H]
    · simp [h,H]
  rw [←hEq]
  rw [ABC_sum_reorder A T F h]
  apply Finset.sum_le_sum
  intro b hb
  apply Finset.sum_le_sum
  intro b' hb'
  unfold weightedIndexedFirstMomentCollision
  apply Finset.sum_le_sum
  intro p hp
  apply Finset.sum_le_sum
  intro a' ha'
  unfold h
  by_cases H:indexedDirectionSumCode j center p.2 (p.1,b)=indexedDirectionSumCode j center p.2 (a',b')
  · rw [if_pos H,if_pos]
    exact_mod_cast indexed_collision_snap_difference center p.2 p.1 a' b b' H
  · rw [if_neg H]
    split
    · exact hω p.2 (Finset.mem_product.mp hp).2
    · exact le_rfl

end
end R339.CSWZ

end

/-! ## R339.CSWZActualABC -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma literalSpread_mono_constant {k m B N:ℕ}{F:Finset (Fin (k*m)→ℕ)}{γ C D:ℝ}
    (h:C ≤ D)(H:LiteralSpread B N F γ C):LiteralSpread B N F γ D := by
  intro T hT ℓ hS
  refine (H T hT ℓ hS).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _)

lemma nearDiff_frostman_count {m:ℕ}(T:Finset (Param m)){δ r β C:ℝ}(hr:δ ≤ r)
    (hT:DiscreteFrostman T δ β C):
    (∑b∈T,∑b'∈T,if euclideanDist (b-b') 0 < r then (1:ℝ) else 0) ≤ C*r^β*(T.card:ℝ)^2 := by
  have hNear:∀b:Param m,T.filter (fun b'=>euclideanDist (b-b') 0 < r)⊆T.filter (fun b'=>b'∈ball b r) := by
    intro b b' hb'
    obtain ⟨hb',hD⟩ := Finset.mem_filter.mp hb'
    refine Finset.mem_filter.mpr ⟨hb',?_⟩
    have H := dist_le_euclideanDist (b-b') 0
    rw [dist_zero_right,←dist_eq_norm,dist_comm] at H
    exact H.trans_lt hD
  calc
    _ ≤ ∑b∈T,C*r^β*T.card := by
      apply Finset.sum_le_sum
      intro b hb
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
      exact (by exact_mod_cast Finset.card_le_card (hNear b) : ((T.filter fun b'=>euclideanDist (b-b') 0 < r).card:ℝ) ≤ 
        (T.filter fun b'=>b'∈ball b r).card).trans (hT b r hr)
    _=_ := by simp;ring

lemma direction_code_cover {k m B N:ℕ}(g:Fin (k*m)→ℕ)(G:Finset (Param k×Param m)):
    (G.image (directionSumCode B N g)).card=
      projectionCoverCount (baseScale B N) (G.image (fun p=>p.1+slopeApply (directionCenter B N g) p.2)) := by
  unfold projectionCoverCount directionSumCode
  rw [Finset.image_image]
  rfl

/-- Actual all-subsets ABC sum-product statement on the
positive slope chart required for R339. Proof directly uses
the L² flattening established from the true inverse theorem
and the exact finite first-moment collision identity. In
particular the chosen arbitrary G may depend on direction;
no simultaneous selection or regularity of G is assumed. -/
theorem actual_ABC {k m:ℕ}(hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)
    (frame:OrthonormalBasis (Fin k) ℝ E)(α β γ:ℝ)(hα:0 ≤ α)(hαk:α < k)(hβ:0 < β)(hβm:β ≤ m)(hγ:0 < γ)(hγ1:γ ≤ 1):
    ∃χ:ℝ,0 < χ∧∃J:ℕ,∀B N:ℕ,J ≤ B*N→
      ∀A:Finset (Param k),A.Nonempty→GridPoints (baseScale B N) A→
      (∀x∈A,∀i,|x i| ≤ 1)→(A.card:ℝ) ≤ (baseScale B N)^(-α)→
      ∀T:Finset (Param m),T.Nonempty→GridPoints (baseScale B N) T→
      (∀x∈T,∀i,|x i| ≤ 1)→DiscreteFrostman T (baseScale B N) β ((baseScale B N)^(-χ))→
      ∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
      LiteralSpread B N F γ ((baseScale B N)^(-χ))→
      ∃g∈F,∀G⊆A×ˢT,(baseScale B N)^χ*(A.card:ℝ)*T.card ≤ G.card→
       (baseScale B N)^(-χ)*(A.card:ℝ) ≤ 
         (projectionCoverCount (baseScale B N) (G.image (fun p=>p.1+slopeApply (directionCenter B N g) p.2)):ℝ) := by
  obtain ⟨ε0,hε0,J0,H⟩ := actual_matrix_flattening hd hk hm frame α γ hα hαk hγ hγ1
  let e := min ε0 (1/2)
  have he:0 < e := lt_min hε0 (by norm_num)
  have he0:e ≤ ε0 := min_le_left _ _
  have he1:e ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let χ := min (e/10) (e*β/10)
  have hχ:0 < χ := lt_min (by positivity) (by positivity)
  have hχe:χ ≤ e/10 := min_le_left _ _
  have hχβ:χ ≤ e*β/10 := min_le_right _ _
  have hχε:χ ≤ ε0 := by linarith only [hχe,he0,he]
  let D:ℝ := ((9:ℕ):ℝ)^k
  have hD:0 < D := by unfold D;positivity
  have hTail:∀ᶠ j:ℕ in atTop,(2*D)*(dyScale j)^χ < 1 := 
    ((dyScale_pos_power_zero hχ).const_mul (2*D)).eventually (gt_mem_nhds (by simp:(2*D)*0 < 1))
  obtain ⟨J1,hJ1⟩ := eventually_atTop.mp hTail
  refine ⟨χ,hχ,max J0 J1+1,?_⟩
  intro B N hj A hA hAg hAb hAc T hT hTg hTb hFrost F hF hFC hSpread
  let j := B*N
  let δ := baseScale B N
  have hδ:0 < δ := baseScale_pos _ _
  have hδ1:δ ≤ 1 := dyScale_le_one _
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hT':0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have hF':0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  by_contra! hBad
  have hEvery:∀g∈F,δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 ≤ fullDirectionCollisions B N A T g := by
    intro g hg
    obtain ⟨G,hG,hGL,hGS⟩ := hBad g hg
    rw [←direction_code_cover] at hGS
    exact bad_restricted_direction_collision g A T hA hT χ G hG hGL hGS
  have hLower:δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card ≤ ∑g∈F,fullDirectionCollisions B N A T g := by
    calc
      _=∑g∈F,δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 := by simp;ring
      _ ≤ _ := Finset.sum_le_sum hEvery
  have hSpread0:LiteralSpread B N F γ (δ^(-ε0)) := 
    literalSpread_mono_constant (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχε])) hSpread
  let near := fun b b':Param m=>euclideanDist (b-b') 0 < δ^e
  have hN:∀b∈T,∀b'∈T,firstMomentCollision B N 3 A F (b-b') ≤ 
      D*(A.card:ℝ)*F.card*(if near b b' then (1:ℝ) else 0)+D*δ^e*(A.card:ℝ)*F.card := by
    intro b hb b' hb'
    by_cases hNear:near b b'
    · rw [if_pos hNear,mul_one]
      have H1 := firstMoment_trivial 3 A F (b-b') hAg
      have H2:0 ≤ D*δ^e*(A.card:ℝ)*F.card := by positivity
      change firstMomentCollision B N 3 A F (b-b') ≤ D*(A.card:ℝ)*F.card at H1
      linarith only [H1,H2]
    · rw [if_neg hNear,mul_zero,zero_add]
      have hFar:δ^e ≤ euclideanDist (b-b') 0 := le_of_not_gt hNear
      have hbbox:∀i,|(b-b') i| ≤ 2 := by
        intro i
        change |b i-b' i| ≤ 2
        exact (abs_sub _ _).trans (by linarith only [hTb b hb i,hTb b' hb' i])
      have hFar0:δ^ε0 ≤ euclideanDist (b-b') 0 := 
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he0).trans hFar
      have hFlat := H B N (by omega) A hA hAg hAb hAc F hF hFC hSpread0 (b-b') hbbox hFar0
      have H1 := firstMoment_l2_bound 3 A F (b-b') hA hF hAg ε0 hFlat.le
      change firstMomentCollision B N 3 A F (b-b') ≤ D*δ^ε0*A.card*F.card at H1
      exact H1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he0) hD.le)
          hA'.le) hF'.le)
  have hr:δ ≤ δ^e:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he1
  have hNearCount := nearDiff_frostman_count T hr hFrost
  change (∑b∈T,∑b'∈T,if near b b' then (1:ℝ) else 0) ≤ δ^(-χ)*(δ^e)^β*(T.card:ℝ)^2 at hNearCount
  rw [←Real.rpow_mul hδ.le,←Real.rpow_add hδ,show -χ+e*β=e*β-χ by ring] at hNearCount
  have hNearExp:δ^(e*β-χ) ≤ δ^(4*χ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχβ,hχ])
  have hFarExp:δ^e ≤ δ^(4*χ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχe,hχ])
  have H1:(∑b∈T,∑b'∈T,firstMomentCollision B N 3 A F (b-b')) ≤ 
      2*D*δ^(4*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card := by
    calc
      _ ≤ ∑b∈T,∑b'∈T,(D*(A.card:ℝ)*F.card*(if near b b' then (1:ℝ) else 0)+D*δ^e*(A.card:ℝ)*F.card) := 
        Finset.sum_le_sum fun b hb=>Finset.sum_le_sum fun b' hb'=>hN b hb b' hb'
      _=D*(A.card:ℝ)*F.card*(∑b∈T,∑b'∈T,if near b b' then (1:ℝ) else 0)+
          D*δ^e*(A.card:ℝ)*F.card*(T.card:ℝ)^2 := by
        simp_rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
        ring
      _ ≤ D*(A.card:ℝ)*F.card*(δ^(4*χ)*(T.card:ℝ)^2)+
          D*δ^(4*χ)*(A.card:ℝ)*F.card*(T.card:ℝ)^2 := add_le_add
        (mul_le_mul_of_nonneg_left (hNearCount.trans (mul_le_mul_of_nonneg_right hNearExp (sq_nonneg _))) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hFarExp hD.le) hA'.le) hF'.le) (sq_nonneg _))
      _=_ := by ring
  have hU := hLower.trans ((ABC_total_collision_upper A T F).trans H1)
  have hPos:0 < (δ^(3*χ))*(A.card:ℝ)*(T.card:ℝ)^2*F.card := by positivity
  have hSmall:(2*D)*δ^χ < 1 := hJ1 j (by unfold j;omega)
  have hStrict:2*D*δ^(4*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card < 
      δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card := by
    have H2 := mul_lt_mul_of_pos_right hSmall hPos
    have hE:δ^(4*χ)=δ^χ*δ^(3*χ) := by rw [←Real.rpow_add hδ];congr 1;ring
    rw [hE]
    calc
      _=(2*D*δ^χ)*(δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card):=by ring
      _<_:=by simpa using H2
  exact not_le_of_gt hStrict hU
end
end R339.CSWZ

end

/-! ## R339.CSWZActualIndexedABC -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma indexedLiteralSpread_mono_constant {I:Type*}{k m j:ℕ}{cells:I→Set (Param (k*m))}{F:Finset I}{γ C D:ℝ}
    (h:C≤D)(H:IndexedLiteralSpread j cells F γ C):IndexedLiteralSpread j cells F γ D:=by
  intro T hT ℓ hS
  refine (H T hT ℓ hS).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _)

lemma indexed_direction_code_cover {I:Type*}{k m j:ℕ}(center:I→Param (k*m))(g:I)(G:Finset (Param k×Param m)):
    (G.image (indexedDirectionSumCode j center g)).card=
      projectionCoverCount (dyScale j) (G.image (fun p=>p.1+slopeApply (center g) p.2)):=by
  unfold projectionCoverCount indexedDirectionSumCode
  rw [Finset.image_image]
  rfl

theorem actual_indexed_ABC {k m:ℕ}(hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)
    (frame:OrthonormalBasis (Fin k) ℝ E)(α β γ:ℝ)(hα:0 ≤ α)(hαk:α < k)(hβ:0 < β)(hβm:β ≤ m)(hγ:0 < γ)(hγ1:γ ≤ 1):
    ∃χ:ℝ,0 < χ∧∃J:ℕ,∀j ≥ J,
      ∀A:Finset (Param k),A.Nonempty→GridPoints (dyScale j) A→
      (∀x∈A,∀i,|x i| ≤ 1)→(A.card:ℝ) ≤ (dyScale j)^(-α)→
      ∀T:Finset (Param m),T.Nonempty→GridPoints (dyScale j) T→
      (∀x∈T,∀i,|x i| ≤ 1)→DiscreteFrostman T (dyScale j) β ((dyScale j)^(-χ))→
      ∀{I:Type}[DecidableEq I](center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I),
      F.Nonempty→(∀i∈F,∀a,|center i a| ≤ 1)→(∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j)→
      IndexedLiteralSpread j cells F γ ((dyScale j)^(-χ))→
      ∃g∈F,∀G⊆A×ˢT,(dyScale j)^χ*(A.card:ℝ)*T.card ≤ G.card→
       (dyScale j)^(-χ)*(A.card:ℝ) ≤ 
         (projectionCoverCount (dyScale j) (G.image (fun p=>p.1+slopeApply (center g) p.2)):ℝ) := by
  obtain ⟨ε0,hε0,J0,H⟩ := actual_indexed_matrix_flattening hd hk hm frame α γ hα hαk hγ hγ1
  let e := min ε0 (1/2)
  have he:0 < e := lt_min hε0 (by norm_num)
  have he0:e ≤ ε0 := min_le_left _ _
  have he1:e ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let χ := min (e/10) (e*β/10)
  have hχ:0 < χ := lt_min (by positivity) (by positivity)
  have hχe:χ ≤ e/10 := min_le_left _ _
  have hχβ:χ ≤ e*β/10 := min_le_right _ _
  have hχε:χ ≤ ε0 := by linarith only [hχe,he0,he]
  let D:ℝ := ((9:ℕ):ℝ)^k
  have hD:0 < D := by unfold D;positivity
  have hTail:∀ᶠ j:ℕ in atTop,(2*D)*(dyScale j)^χ < 1 := 
    ((dyScale_pos_power_zero hχ).const_mul (2*D)).eventually (gt_mem_nhds (by simp:(2*D)*0 < 1))
  obtain ⟨J1,hJ1⟩ := eventually_atTop.mp hTail
  refine ⟨χ,hχ,max J0 J1+1,?_⟩
  intro j hj A hA hAg hAb hAc T hT hTg hTb hFrost I _ center cells F hF hFC hCell hSpread
  let δ := dyScale j
  have hδ:0 < δ := dyScale_pos _
  have hδ1:δ ≤ 1 := dyScale_le_one _
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hT':0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have hF':0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  classical
  by_contra! hBad
  have hEvery:∀g∈F,δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 ≤ indexedFullDirectionCollisions j center A T g := by
    intro g hg
    obtain ⟨G,hG,hGL,hGS⟩ := hBad g hg
    rw [←indexed_direction_code_cover] at hGS
    exact bad_indexed_direction_collision center g A T hA hT χ G hG hGL hGS
  have hLower:δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card ≤ ∑g∈F,indexedFullDirectionCollisions j center A T g := by
    calc
      _=∑g∈F,δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 := by simp;ring
      _ ≤ _ := Finset.sum_le_sum hEvery
  have hSpread0:IndexedLiteralSpread j cells F γ (δ^(-ε0)) := 
    indexedLiteralSpread_mono_constant (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχε])) hSpread
  let near := fun b b':Param m=>euclideanDist (b-b') 0 < δ^e
  have hN:∀b∈T,∀b'∈T,indexedFirstMomentCollision j 3 center A F (b-b') ≤ 
      D*(A.card:ℝ)*F.card*(if near b b' then (1:ℝ) else 0)+D*δ^e*(A.card:ℝ)*F.card := by
    intro b hb b' hb'
    by_cases hNear:near b b'
    · rw [if_pos hNear,mul_one]
      have H1 := indexed_firstMoment_trivial 3 center A F (b-b') hAg
      have H2:0 ≤ D*δ^e*(A.card:ℝ)*F.card := by positivity
      change indexedFirstMomentCollision j 3 center A F (b-b') ≤ D*(A.card:ℝ)*F.card at H1
      linarith only [H1,H2]
    · rw [if_neg hNear,mul_zero,zero_add]
      have hFar:δ^e ≤ euclideanDist (b-b') 0 := le_of_not_gt hNear
      have hbbox:∀i,|(b-b') i| ≤ 2 := by
        intro i
        change |b i-b' i| ≤ 2
        exact (abs_sub _ _).trans (by linarith only [hTb b hb i,hTb b' hb' i])
      have hFar0:δ^ε0 ≤ euclideanDist (b-b') 0 := 
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he0).trans hFar
      have hFlat := H j (by omega) A hA hAg hAb hAc center cells F hF hFC hCell hSpread0 (b-b') hbbox hFar0
      have H1 := indexed_firstMoment_l2_bound 3 center A F (b-b') hA hF hAg ε0 hFlat.le
      change indexedFirstMomentCollision j 3 center A F (b-b') ≤ D*δ^ε0*A.card*F.card at H1
      exact H1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he0) hD.le)
          hA'.le) hF'.le)
  have hr:δ ≤ δ^e:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he1
  have hNearCount := nearDiff_frostman_count T hr hFrost
  change (∑b∈T,∑b'∈T,if near b b' then (1:ℝ) else 0) ≤ δ^(-χ)*(δ^e)^β*(T.card:ℝ)^2 at hNearCount
  rw [←Real.rpow_mul hδ.le,←Real.rpow_add hδ,show -χ+e*β=e*β-χ by ring] at hNearCount
  have hNearExp:δ^(e*β-χ) ≤ δ^(4*χ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχβ,hχ])
  have hFarExp:δ^e ≤ δ^(4*χ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχe,hχ])
  have H1:(∑b∈T,∑b'∈T,indexedFirstMomentCollision j 3 center A F (b-b')) ≤ 
      2*D*δ^(4*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card := by
    calc
      _ ≤ ∑b∈T,∑b'∈T,(D*(A.card:ℝ)*F.card*(if near b b' then (1:ℝ) else 0)+D*δ^e*(A.card:ℝ)*F.card) := 
        Finset.sum_le_sum fun b hb=>Finset.sum_le_sum fun b' hb'=>hN b hb b' hb'
      _=D*(A.card:ℝ)*F.card*(∑b∈T,∑b'∈T,if near b b' then (1:ℝ) else 0)+
          D*δ^e*(A.card:ℝ)*F.card*(T.card:ℝ)^2 := by
        simp_rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
        ring
      _ ≤ D*(A.card:ℝ)*F.card*(δ^(4*χ)*(T.card:ℝ)^2)+
          D*δ^(4*χ)*(A.card:ℝ)*F.card*(T.card:ℝ)^2 := add_le_add
        (mul_le_mul_of_nonneg_left (hNearCount.trans (mul_le_mul_of_nonneg_right hNearExp (sq_nonneg _))) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hFarExp hD.le) hA'.le) hF'.le) (sq_nonneg _))
      _=_ := by ring
  have hU := hLower.trans ((indexed_ABC_total_collision_upper center A T F).trans H1)
  have hPos:0 < (δ^(3*χ))*(A.card:ℝ)*(T.card:ℝ)^2*F.card := by positivity
  have hSmall:(2*D)*δ^χ < 1 := hJ1 j (by omega)
  have hStrict:2*D*δ^(4*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card < 
      δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card := by
    have H2 := mul_lt_mul_of_pos_right hSmall hPos
    have hE:δ^(4*χ)=δ^χ*δ^(3*χ) := by rw [←Real.rpow_add hδ];congr 1;ring
    rw [hE]
    calc
      _=(2*D*δ^χ)*(δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2*F.card):=by ring
      _<_:=by simpa using H2
  exact not_le_of_gt hStrict hU
end
end R339.CSWZ

end

/-! ## R339.CSWZActualWeightedABC -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma weightedIndexedSpread_mono_constant {I:Type*}{k m j:ℕ}{cells:I→Set (Param (k*m))}{F:Finset I}{ω:I→ℝ}{γ C D:ℝ}
    (h:C ≤ D)(H:WeightedIndexedLiteralSpread j cells F ω γ C):WeightedIndexedLiteralSpread j cells F ω γ D:=by
  intro T hT ℓ hS
  exact (H T hT ℓ hS).trans (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (by norm_num) _))

theorem actual_weighted_indexed_ABC {k m:ℕ}(hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)
    (frame:OrthonormalBasis (Fin k) ℝ E)(α β γ:ℝ)(hα:0 ≤ α)(hαk:α < k)(hβ:0 < β)(hβm:β ≤ m)(hγ:0 < γ)(hγ1:γ ≤ 1):
    ∃χ:ℝ,0 < χ∧∃J:ℕ,∀j ≥ J,
      ∀A:Finset (Param k),A.Nonempty→GridPoints (dyScale j) A→
      (∀x∈A,∀i,|x i| ≤ 1)→(A.card:ℝ) ≤ (dyScale j)^(-α)→
      ∀T:Finset (Param m),T.Nonempty→GridPoints (dyScale j) T→
      (∀x∈T,∀i,|x i| ≤ 1)→DiscreteFrostman T (dyScale j) β ((dyScale j)^(-χ))→
      ∀{I:Type}[DecidableEq I](center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I),
      F.Nonempty→∀ω:I→ℝ,(∀i∈F,0 ≤ ω i)→(∑i∈F,ω i=1)→(∀i∈F,∀a,|center i a| ≤ 1)→(∀i∈F,∀θ∈cells i,dist θ (center i) ≤ dyScale j)→
      WeightedIndexedLiteralSpread j cells F ω γ ((dyScale j)^(-χ))→
      ∃g∈F,∀G⊆A×ˢT,(dyScale j)^χ*(A.card:ℝ)*T.card ≤ G.card→
       (dyScale j)^(-χ)*(A.card:ℝ) ≤ 
         (projectionCoverCount (dyScale j) (G.image (fun p=>p.1+slopeApply (center g) p.2)):ℝ) := by
  obtain ⟨ε0,hε0,J0,H⟩ := actual_weighted_indexed_matrix_flattening hd hk hm frame α γ hα hαk hγ hγ1
  let e := min ε0 (1/2)
  have he:0 < e := lt_min hε0 (by norm_num)
  have he0:e ≤ ε0 := min_le_left _ _
  have he1:e ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let χ := min (e/10) (e*β/10)
  have hχ:0 < χ := lt_min (by positivity) (by positivity)
  have hχe:χ ≤ e/10 := min_le_left _ _
  have hχβ:χ ≤ e*β/10 := min_le_right _ _
  have hχε:χ ≤ ε0 := by linarith only [hχe,he0,he]
  let D:ℝ := ((9:ℕ):ℝ)^k
  have hD:0 < D := by unfold D;positivity
  have hTail:∀ᶠ j:ℕ in atTop,(2*D)*(dyScale j)^χ < 1 := 
    ((dyScale_pos_power_zero hχ).const_mul (2*D)).eventually (gt_mem_nhds (by simp:(2*D)*0 < 1))
  obtain ⟨J1,hJ1⟩ := eventually_atTop.mp hTail
  refine ⟨χ,hχ,max J0 J1+1,?_⟩
  intro j hj A hA hAg hAb hAc T hT hTg hTb hFrost I _ center cells F hF ω hω hMass hFC hCell hSpread
  let δ := dyScale j
  have hδ:0 < δ := dyScale_pos _
  have hδ1:δ ≤ 1 := dyScale_le_one _
  have hA':0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hT':0 < (T.card:ℝ) := by exact_mod_cast hT.card_pos
  have hF':0 < (F.card:ℝ) := by exact_mod_cast hF.card_pos
  classical
  by_contra! hBad
  have hEvery:∀g∈F,δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 ≤ indexedFullDirectionCollisions j center A T g := by
    intro g hg
    obtain ⟨G,hG,hGL,hGS⟩ := hBad g hg
    rw [←indexed_direction_code_cover] at hGS
    exact bad_indexed_direction_collision center g A T hA hT χ G hG hGL hGS
  have hLower:δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 ≤ ∑g∈F,ω g*indexedFullDirectionCollisions j center A T g := by
    calc
      _=(∑g∈F,ω g)*(δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2):=by rw [hMass,one_mul]
      _=∑g∈F,ω g*(δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2):=Finset.sum_mul _ _ _
      _≤_:=Finset.sum_le_sum fun g hg=>mul_le_mul_of_nonneg_left (hEvery g hg) (hω g hg)
  have hSpread0:WeightedIndexedLiteralSpread j cells F ω γ (δ^(-ε0)) := 
    weightedIndexedSpread_mono_constant (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχε])) hSpread
  let near := fun b b':Param m=>euclideanDist (b-b') 0 < δ^e
  have hN:∀b∈T,∀b'∈T,weightedIndexedFirstMomentCollision j 3 center A F ω (b-b') ≤ 
      D*(A.card:ℝ)*(if near b b' then (1:ℝ) else 0)+D*δ^e*(A.card:ℝ) := by
    intro b hb b' hb'
    by_cases hNear:near b b'
    · rw [if_pos hNear,mul_one]
      have H1 := weighted_indexed_firstMoment_trivial 3 center A F ω (b-b') hω hMass hAg
      have H2:0 ≤ D*δ^e*(A.card:ℝ) := by positivity
      change weightedIndexedFirstMomentCollision j 3 center A F ω (b-b') ≤ D*(A.card:ℝ) at H1
      linarith only [H1,H2]
    · rw [if_neg hNear,mul_zero,zero_add]
      have hFar:δ^e ≤ euclideanDist (b-b') 0 := le_of_not_gt hNear
      have hbbox:∀i,|(b-b') i| ≤ 2 := by
        intro i
        change |b i-b' i| ≤ 2
        exact (abs_sub _ _).trans (by linarith only [hTb b hb i,hTb b' hb' i])
      have hFar0:δ^ε0 ≤ euclideanDist (b-b') 0 := 
        (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he0).trans hFar
      have hFlat := H j (by omega) A hA hAg hAb hAc center cells F hF ω hω hMass hFC hCell hSpread0 (b-b') hbbox hFar0
      have H1 := weighted_indexed_firstMoment_l2_bound 3 center A F ω (b-b') hA hF hω hMass hAg ε0 hFlat.le
      change weightedIndexedFirstMomentCollision j 3 center A F ω (b-b') ≤ D*δ^ε0*A.card at H1
      exact H1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he0) hD.le) hA'.le)
  have hr:δ ≤ δ^e:=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 he1
  have hNearCount := nearDiff_frostman_count T hr hFrost
  change (∑b∈T,∑b'∈T,if near b b' then (1:ℝ) else 0) ≤ δ^(-χ)*(δ^e)^β*(T.card:ℝ)^2 at hNearCount
  rw [←Real.rpow_mul hδ.le,←Real.rpow_add hδ,show -χ+e*β=e*β-χ by ring] at hNearCount
  have hNearExp:δ^(e*β-χ) ≤ δ^(4*χ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχβ,hχ])
  have hFarExp:δ^e ≤ δ^(4*χ) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχe,hχ])
  have H1:(∑b∈T,∑b'∈T,weightedIndexedFirstMomentCollision j 3 center A F ω (b-b')) ≤ 
      2*D*δ^(4*χ)*(A.card:ℝ)*(T.card:ℝ)^2 := by
    calc
      _ ≤ ∑b∈T,∑b'∈T,(D*(A.card:ℝ)*(if near b b' then (1:ℝ) else 0)+D*δ^e*(A.card:ℝ)) := 
        Finset.sum_le_sum fun b hb=>Finset.sum_le_sum fun b' hb'=>hN b hb b' hb'
      _=D*(A.card:ℝ)*(∑b∈T,∑b'∈T,if near b b' then (1:ℝ) else 0)+
          D*δ^e*(A.card:ℝ)*(T.card:ℝ)^2 := by
        simp_rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
        ring
      _ ≤ D*(A.card:ℝ)*(δ^(4*χ)*(T.card:ℝ)^2)+
          D*δ^(4*χ)*(A.card:ℝ)*(T.card:ℝ)^2 := add_le_add
        (mul_le_mul_of_nonneg_left (hNearCount.trans (mul_le_mul_of_nonneg_right hNearExp (sq_nonneg _))) (by positivity))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hFarExp hD.le) hA'.le) (sq_nonneg _))
      _=_ := by ring
  have hU := hLower.trans ((weighted_indexed_ABC_total_collision_upper center A T F ω hω).trans H1)
  have hPos:0 < (δ^(3*χ))*(A.card:ℝ)*(T.card:ℝ)^2 := by positivity
  have hSmall:(2*D)*δ^χ < 1 := hJ1 j (by omega)
  have hStrict:2*D*δ^(4*χ)*(A.card:ℝ)*(T.card:ℝ)^2 < 
      δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2 := by
    have H2 := mul_lt_mul_of_pos_right hSmall hPos
    have hE:δ^(4*χ)=δ^χ*δ^(3*χ) := by rw [←Real.rpow_add hδ];congr 1;ring
    rw [hE]
    calc
      _=(2*D*δ^χ)*(δ^(3*χ)*(A.card:ℝ)*(T.card:ℝ)^2):=by ring
      _<_:=by simpa using H2
  exact not_le_of_gt hStrict hU
end
end R339.CSWZ

end

/-! ## R339.CSWZIndexedMatrixEnergy -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def indexedMatrixDirectionEnergy {I:Type*}{k m:ℕ}(j C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)(b:Param m):ℕ := 
  (((A×ˢF)×ˢ(A×ˢF)).filter fun p=>
    dist (p.1.1+slopeApply (center p.1.2) b)
      (p.2.1+slopeApply (center p.2.2) b) ≤ (C:ℝ)*dyScale j).card

theorem indexed_matrix_energy_by_convolution {I:Type*}{k m j:ℕ}(C:ℕ)(center:I→Param (k*m))(A:Finset (Param k))(F:Finset I)
    (b:Param m)(hA:A.Nonempty)(hF:F.Nonempty)(hAg:GridPoints (dyScale j) A):
    (indexedMatrixDirectionEnergy j C center A F b:ℝ) ≤ 
      ((2*C+7:ℕ):ℝ)^k * ((A.card:ℝ)*(F.card:ℝ))^2 *
        (finiteL2 (A+F.image (indexedOutput (dyScale j) center b))
          (finiteConv A (F.image (indexedOutput (dyScale j) center b)) (uniformFiniteWeight A)
            (pushWeight F (uniformFiniteWeight F) (indexedOutput (dyScale j) center b))))^2 := by
  let δ := dyScale j
  let S := A×ˢF
  let f := fun p:Param k×I=>p.1+indexedOutput (dyScale j) center b p.2
  let Z := A+F.image (indexedOutput (dyScale j) center b)
  let R := fun x y:Param k=>dist x y ≤ ((C+2:ℕ):ℝ)*δ
  let Raw := fun p:Param k×I=>p.1+slopeApply (center p.2) b
  have hRaw:∀p,dist (f p) (Raw p) ≤ δ := by
    intro p
    unfold f Raw indexedOutput
    rw [dist_add_left,dist_comm]
    exact snap_dist (dyScale_pos _) _
  have hSub:(S×ˢS).filter (fun p=>dist (Raw p.1) (Raw p.2) ≤ (C:ℝ)*δ)⊆
      (S×ˢS).filter (fun p=>R (f p.1) (f p.2)) := by
    intro p hp
    obtain ⟨hp,hD⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨hp,?_⟩
    unfold R
    have H1 := dist_triangle (f p.1) (Raw p.1) (f p.2)
    have H2 := dist_triangle (Raw p.1) (Raw p.2) (f p.2)
    rw [dist_comm (Raw p.2)] at H2
    push_cast
    linarith only [H1,H2,hRaw p.1,hRaw p.2,hD]
  have hSym:∀x y,R x y↔R y x := fun x y=>by unfold R;rw [dist_comm]
  have hZ:GridPoints δ Z := grid_sum_closed hAg (indexedOutput_grid (dyScale j) center b F)
  have hDeg:∀z∈Z,((Z.filter fun y=>R z y).card:ℝ) ≤ ((2*C+7:ℕ):ℝ)^k := by
    intro z hz
    have H := finite_grid_neighbor_degree (dyScale_pos j) Z hZ (C+2) z
    rw [show 2*(C+2)+3=2*C+7 by ring] at H
    unfold R
    simp_rw [dist_comm z]
    exact_mod_cast H
  have hCard := Finset.card_le_card hSub
  change indexedMatrixDirectionEnergy j C center A F b ≤ _ at hCard
  have HC: (indexedMatrixDirectionEnergy j C center A F b:ℝ) ≤ (((S×ˢS).filter fun p=>R (f p.1) (f p.2)).card:ℝ) := by exact_mod_cast hCard
  rw [show (((S×ˢS).filter fun p=>R (f p.1) (f p.2)).card:ℝ)=
    ∑_∈(S×ˢS).filter (fun p=>R (f p.1) (f p.2)),(1:ℝ) by simp,Finset.sum_filter,Finset.sum_product] at HC
  have H := finite_relation_transport S (fun _=>1) f R
  simp only [mul_one] at H
  have hDE:(fun x y:Param k=>Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Param k)):=Subsingleton.elim _ _
  rw [hDE] at H
  rw [H] at HC
  have hfEq:S.image f=Z := sumMap_image_eq A F (indexedOutput (dyScale j) center b)
  rw [hfEq] at HC
  have HBound := weighted_relation_degree_bound Z (pushWeight S (fun _=>1) f) R _ hSym hDeg
  have hEq:(∑z∈Z,(pushWeight S (fun _=>1) f z)^2)=
    ((A.card:ℝ)*(F.card:ℝ))^2*(finiteL2 (A+F.image (indexedOutput (dyScale j) center b))
      (finiteConv A (F.image (indexedOutput (dyScale j) center b)) (uniformFiniteWeight A)
        (pushWeight F (uniformFiniteWeight F) (indexedOutput (dyScale j) center b))))^2 := 
      sumMap_count_energy A F hA hF (indexedOutput (dyScale j) center b)
  rw [hEq] at HBound
  exact HC.trans (HBound.trans_eq (by ring))

end
end R339.CSWZ

end

/-! ## R339.CSWZSignedSourceTheorems -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def signedCells {D:ℕ}(j:ℕ)(θ:Param D):Set (Param D):=gridCell (dyScale j) (gridIndex (dyScale j) θ)
def SignedGridSpread {k m:ℕ}(j:ℕ)(Θ:Finset (Param (k*m)))(γ C:ℝ):Prop:=
  IndexedLiteralSpread j (signedCells j) Θ γ C

lemma signed_cell_near {D j:ℕ}{Θ:Finset (Param D)}(hΘ:GridPoints (dyScale j) Θ)
    (θ:Param D)(hθ:θ∈Θ)(x:Param D)(hx:x∈signedCells j θ):dist x θ ≤ dyScale j:=by
  have h := grid_dist_center (dyScale_pos j) hx
  change dist x (snap (dyScale j) θ) ≤ dyScale j at h
  rwa [snap_id_grid (dyScale_pos j) θ (hΘ θ hθ)] at h

lemma literalSingularScales_mono {k m j:ℕ}(Θ:Set (Param (k*m)))(x:Param (k*m)){γ γ':ℝ}(hγ:γ≤γ'):
    literalSingularScales Θ x j γ ⊆ literalSingularScales Θ x j γ' := by
  intro i hi
  obtain ⟨hi,ha,hb,u,hna,hnb,h⟩ := Finset.mem_filter.mp hi
  refine Finset.mem_filter.mpr ⟨hi,ha,hb,u,hna,hnb,?_⟩
  intro y hy hr
  obtain ⟨p,hp,ht⟩:=h y hy hr
  exact ⟨p,hp,ht.trans_le (mul_le_mul_of_nonneg_right hγ (dyScale_pos i).le)⟩

lemma indexedLiteralSpread_mono_gamma {I:Type*}{k m j:ℕ}{cells:I→Set (Param (k*m))}{F:Finset I}{γ γ' C:ℝ}
    (hγ:γ≤γ')(hC:0≤C)(h:IndexedLiteralSpread j cells F γ' C):IndexedLiteralSpread j cells F γ C:=by
  intro T hT ℓ hS
  have H := h T hT ℓ (fun θ hθ=>(hS θ hθ).trans (Finset.card_le_card (literalSingularScales_mono _ _ hγ)))
  refine H.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hC) (Nat.cast_nonneg _))
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hγ) (Nat.cast_nonneg (α:=ℝ) ℓ)]

lemma discreteFrostman_mono_exp {m:ℕ}{T:Finset (Param m)}{δ β β' C:ℝ}
    (hδ:0<δ)(hβ:0≤β)(hββ':β≤β')(hC:1≤C)(h:DiscreteFrostman T δ β' C):DiscreteFrostman T δ β C:=by
  intro x r hr
  by_cases hr1:r≤1
  · exact (h x r hr).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (hδ.trans_le hr) hr1 hββ') (by linarith)) (Nat.cast_nonneg _))
  · have hP:1≤r^β:=Real.one_le_rpow (le_of_not_ge hr1) hβ
    have hFT:((T.filter fun y=>y∈ball x r).card:ℝ)≤T.card:=by exact_mod_cast Finset.card_filter_le _ _
    calc
      _≤(T.card:ℝ):=hFT
      _≤(C*r^β)*(T.card:ℝ):=by
        have HH:1≤C*r^β:=by nlinarith only [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hP),hC,hP]
        simpa using mul_le_mul_of_nonneg_right HH (Nat.cast_nonneg (α:=ℝ) T.card)

/-- Exact uniform signed-grid form of Theorem 3.2 (3.2).
The exponent and threshold work uniformly in the indicated parameter rectangle. -/
theorem actual_signed_matrix_flattening_uniform {k m:ℕ}
    (hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)(frame:OrthonormalBasis (Fin k) ℝ E)
    (αmax γmin:ℝ)(hαmax:0≤αmax)(hαk:αmax<k)(hγ:0<γmin)(hγ1:γmin≤1):
    ∃ε:ℝ,0<ε∧∃J:ℕ,∀j≥J,∀α γ:ℝ,0≤α→α≤αmax→γmin≤γ→γ≤1→
      ∀A:Finset (Param k),A.Nonempty→GridPoints (dyScale j) A→
      (∀x∈A,∀i,|x i|≤1)→(A.card:ℝ)≤(dyScale j)^(-α)→
      ∀Θ:Finset (Param (k*m)),Θ.Nonempty→GridPoints (dyScale j) Θ→(∀θ∈Θ,∀a,|θ a|≤1)→
      SignedGridSpread j Θ γ ((dyScale j)^(-ε))→
      ∀b:Param m,(∀i,|b i|≤2)→(dyScale j)^ε≤euclideanDist b 0→
      let P := Θ.image (indexedOutput (dyScale j) id b)
      let v := pushWeight Θ (uniformFiniteWeight Θ) (indexedOutput (dyScale j) id b)
      finiteL2 (A+P) (finiteConv A P (uniformFiniteWeight A) v) ≤
        (dyScale j)^ε*finiteL2 A (uniformFiniteWeight A):=by
  obtain ⟨ε,hε,J,H⟩:=actual_indexed_matrix_flattening hd hk hm frame αmax γmin hαmax hαk hγ hγ1
  refine ⟨ε,hε,J,?_⟩
  intro j hj α γ hα hαm hγm hγ' A hA hAg hAb hAc Θ hΘ hΘg hΘb hS b hb hbn
  have hAmax:(A.card:ℝ)≤(dyScale j)^(-αmax):=hAc.trans (Real.rpow_le_rpow_of_exponent_ge (dyScale_pos j) (dyScale_le_one j) (by linarith only [hαm]))
  exact (H j hj A hA hAg hAb hAmax id (signedCells j) Θ hΘ hΘb (signed_cell_near hΘg)
    (indexedLiteralSpread_mono_gamma hγm (Real.rpow_nonneg (dyScale_pos j).le _) hS) b hb hbn).le

theorem actual_signed_matrix_flattening_energy_uniform {k m:ℕ}
    (hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)(frame:OrthonormalBasis (Fin k) ℝ E)
    (αmax γmin:ℝ)(hαmax:0≤αmax)(hαk:αmax<k)(hγ:0<γmin)(hγ1:γmin≤1):
    ∃ε:ℝ,0<ε∧∃J:ℕ,∀j≥J,∀α γ:ℝ,0≤α→α≤αmax→γmin≤γ→γ≤1→
      ∀A:Finset (Param k),A.Nonempty→GridPoints (dyScale j) A→
      (∀x∈A,∀i,|x i|≤1)→(A.card:ℝ)≤(dyScale j)^(-α)→
      ∀Θ:Finset (Param (k*m)),Θ.Nonempty→GridPoints (dyScale j) Θ→(∀θ∈Θ,∀a,|θ a|≤1)→
      SignedGridSpread j Θ γ ((dyScale j)^(-ε))→
      ∀b:Param m,(∀i,|b i|≤2)→(dyScale j)^ε≤euclideanDist b 0→∀C:ℕ,
      (indexedMatrixDirectionEnergy j C id A Θ b:ℝ)≤
        ((2*C+7:ℕ):ℝ)^k*(dyScale j)^(2*ε)*(A.card:ℝ)*(Θ.card:ℝ)^2:=by
  obtain ⟨ε,hε,J,H⟩:=actual_signed_matrix_flattening_uniform hd hk hm frame αmax γmin hαmax hαk hγ hγ1
  refine ⟨ε,hε,J,?_⟩
  intro j hj α γ hα hαm hγm hγ' A hA hAg hAb hAc Θ hF hFg hFb hS b hb hbn C
  let δ:=dyScale j
  let P:=Θ.image (indexedOutput δ id b)
  let u:=uniformFiniteWeight A
  let v:=pushWeight Θ (uniformFiniteWeight Θ) (indexedOutput δ id b)
  have hFlat:=H j hj α γ hα hαm hγm hγ' A hA hAg hAb hAc Θ hF hFg hFb hS b hb hbn
  change finiteL2 (A+P) (finiteConv A P u v) ≤ δ^ε*finiteL2 A u at hFlat
  have hSq:(finiteL2 (A+P) (finiteConv A P u v))^2≤δ^(2*ε)*(A.card:ℝ)⁻¹:=by
    have H':=(pow_le_pow_left₀ (finiteL2_nonneg _ _) hFlat 2)
    rw [mul_pow,←Real.rpow_mul_natCast (dyScale_pos j).le] at H'
    norm_num only [Nat.cast_ofNat] at H'
    rwa [show ε*(2:ℝ)=2*ε by ring,uniform_l2_square A hA] at H'
  have Hbound:=indexed_matrix_energy_by_convolution C id A Θ b hA hF hAg
  change (indexedMatrixDirectionEnergy j C id A Θ b:ℝ)≤((2*C+7:ℕ):ℝ)^k*((A.card:ℝ)*(Θ.card:ℝ))^2*
    (finiteL2 (A+P) (finiteConv A P u v))^2 at Hbound
  refine Hbound.trans ((mul_le_mul_of_nonneg_left hSq (by positivity)).trans_eq ?_)
  have hA':0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
  field_simp [hA'.ne'] <;> ring

end
end R339.CSWZ

end

/-! ## R339.CSWZSignedABCUniform -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma choose_coarse_dyadic {j:ℕ}{r:ℝ}(hr:dyScale j ≤ r)(hr1:r ≤ 1):
    ∃i ≤ j,r ≤ dyScale i∧dyScale i ≤ 2*r:=by
  have H:=choose_coarse_block (B:=1) (n:=j) (by omega) (by simpa [baseScale] using hr) hr1
  simpa [baseScale] using H

lemma gridFrostman_to_discrete {m j:ℕ}{T:Finset (Param m)}{β C:ℝ}(hβ:0 ≤ β)(hβm:β ≤ m)(hC:1 ≤ C)
    (hTg:GridPoints (dyScale j) T)(hT:LiteralGridFrostman (dyScale j) β C j T):
    DiscreteFrostman T (dyScale j) β ((10:ℝ)^m*C):=by
  intro x r hr
  have hr0:0 < r:=(dyScale_pos j).trans_le hr
  have hCm:0 ≤ C:=by linarith
  by_cases hr1:r ≤ 1
  · obtain ⟨i,hi,hri,hir⟩:=choose_coarse_dyadic hr hr1
    let s:=dyScale i
    let U:=gridNeighbors 2 (gridIndex s x)
    let P:=T.filter fun y=> y∈ball x r
    let F:=fun u:Lattice m=> T.filter fun y=> y∈gridCell s u
    have hSub:P⊆U.biUnion F:=by
      intro p hp
      obtain ⟨hp,hD⟩:=Finset.mem_filter.mp hp
      have hD':dist p x ≤ (1:ℕ)*s:=by simpa using (Metric.mem_ball.mp hD).le.trans hri
      exact Finset.mem_biUnion.mpr ⟨gridIndex s p,gridNeighbors_mem (fun a=> by simpa using gridIndex_near (dyScale_pos i) p x 1 hD' a),Finset.mem_filter.mpr ⟨hp,(gridCell_iff (dyScale_pos i) _ _).mpr rfl⟩⟩
    have hCard:∀u∈U,((F u).card:ℝ) ≤ C*s^β*T.card:=by
      intro u hu
      have h := hT i hi u
      rw [gridPoint_card (dyScale_pos j) hTg,gridPoint_card (dyScale_pos j) (gridPoint_subset hTg (Finset.filter_subset _ _))] at h
      exact h
    have hSum:(P.card:ℝ) ≤ (U.card:ℝ)*(C*s^β*T.card):=by
      calc
        _ ≤ ((U.biUnion F).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
        _ ≤ ∑u∈U,((F u).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑_u∈U,C*s^β*T.card:=Finset.sum_le_sum hCard
        _=_:=by simp
    have hU:(U.card:ℝ)=(5:ℝ)^m:=by
      have H:=gridNeighbors_card (by norm_num:0 ≤ (2:ℤ)) (gridIndex s x)
      convert congrArg (fun n:ℕ=> (n:ℝ)) H using 1  <;>  simp [U]
    have hpow:s^β ≤ (2:ℝ)^m*r^β:=by
      calc
        _ ≤ (2*r)^β:=Real.rpow_le_rpow (dyScale_pos i).le hir hβ
        _=(2:ℝ)^β*r^β:=Real.mul_rpow (by norm_num) hr0.le
        _ ≤ (2:ℝ)^m*r^β:=by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0.le _)
          rw [←Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hβm
    change (P.card:ℝ) ≤ _
    rw [hU] at hSum
    exact hSum.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hCm) (Nat.cast_nonneg _)) (by positivity)).trans_eq (by
      have hP10:(10:ℝ)^m=5^m*2^m:=by rw [←mul_pow];norm_num
      rw [hP10]
      ring))
  · have hP:1 ≤ r^β:=Real.one_le_rpow (le_of_not_ge hr1) hβ
    have hS:1 ≤ (10:ℝ)^m:=one_le_pow₀ (by norm_num)
    have h1:1 ≤ (10:ℝ)^m*C:=by nlinarith only [hS,hC,mul_nonneg (sub_nonneg.mpr hS) (sub_nonneg.mpr hC)]
    have HH:1 ≤ ((10:ℝ)^m*C)*r^β:=by nlinarith only [h1,hP,mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hP)]
    exact (by exact_mod_cast Finset.card_filter_le _ _ : ((T.filter fun y=> y∈ball x r).card:ℝ) ≤ T.card).trans (by
      simpa using mul_le_mul_of_nonneg_right HH (Nat.cast_nonneg (α:=ℝ) T.card))

/-- Source regularity of uniform probability on finite grid points
using its literal Euclidean balls. -/
def EuclideanGridFrostman {m:ℕ}(T:Finset (Param m))(δ β C:ℝ):Prop:=
  ∀x:Param m,∀r ≥ δ,((T.filter fun y=> euclideanDist y x < r).card:ℝ) ≤ C*r^β*T.card

lemma euclideanFrostman_to_discrete {m:ℕ}{T:Finset (Param m)}{δ β C:ℝ}(hδ:0 < δ)(hβ:0 ≤ β)(hβm:β ≤ m)(hC:0 ≤ C)
    (hT:EuclideanGridFrostman T δ β C):
    DiscreteFrostman T δ β (((m:ℝ)+1)^m*C):=by
  intro x r hr
  have hr0:=hδ.trans_le hr
  let M:ℝ:=(m:ℝ)+1
  have hM:1 ≤ M:=by unfold M;linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have hMr:r ≤ M*r:=by simpa using mul_le_mul_of_nonneg_right hM hr0.le
  have hSub:T.filter (fun y=> y∈ball x r)⊆T.filter (fun y=> euclideanDist y x < M*r):=by
    intro p hp
    obtain ⟨hp,hD⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hp,(euclideanDist_le_mul_dist p x).trans_lt (mul_lt_mul_of_pos_left (Metric.mem_ball.mp hD) (by linarith))⟩
  calc
    _ ≤ ((T.filter fun y=> euclideanDist y x < M*r).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    _ ≤ C*(M*r)^β*T.card:=hT x _ (hr.trans hMr)
    _ ≤ ((M^m)*C)*r^β*T.card:=by
      rw [Real.mul_rpow (by linarith :0 ≤ M) hr0.le]
      have hP:M^β ≤ M^m:=by rw [←Real.rpow_natCast];exact Real.rpow_le_rpow_of_exponent_le hM hβm
      calc
        _ ≤ C*(M^m*r^β)*T.card:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hP (Real.rpow_nonneg hr0.le _)) hC) (Nat.cast_nonneg _)
        _=_:=by ring

/-- The actual signed-grid arbitrary-G ABC estimate. Either literal
dyadic cube Frostman or true Euclidean uniform probability Frostman
is accepted. Uniform over compact-contained parameter rectangles. -/
theorem actual_signed_ABC_uniform {k m:ℕ}
    (hd:Module.finrank ℝ E=k)(hk:0 < k)(hm:0 < m)(frame:OrthonormalBasis (Fin k) ℝ E)
    (αmax βmin γmin:ℝ)(hαmax:0 ≤ αmax)(hαk:αmax < k)(hβ:0 < βmin)(hβm:βmin ≤ m)(hγ:0 < γmin)(hγ1:γmin ≤ 1):
    ∃χ:ℝ,0 < χ∧∃J:ℕ,∀j ≥ J,∀α β γ:ℝ,0 ≤ α→α ≤ αmax→βmin ≤ β→β ≤ m→γmin ≤ γ→γ ≤ 1→
      ∀A:Finset (Param k),GridPoints (dyScale j) A→(∀x∈A,∀i,|x i| ≤ 1)→(A.card:ℝ) ≤ (dyScale j)^(-α)→
      ∀T:Finset (Param m),T.Nonempty→GridPoints (dyScale j) T→(∀x∈T,∀i,|x i| ≤ 1)→
      (LiteralGridFrostman (dyScale j) β ((dyScale j)^(-χ)) j T ∨ EuclideanGridFrostman T (dyScale j) β ((dyScale j)^(-χ)))→
      ∀Θ:Finset (Param (k*m)),Θ.Nonempty→GridPoints (dyScale j) Θ→(∀θ∈Θ,∀a,|θ a| ≤ 1)→
      SignedGridSpread j Θ γ ((dyScale j)^(-χ))→
      ∃θ∈Θ,∀G⊆A×ˢT,(dyScale j)^χ*(A.card:ℝ)*T.card ≤ G.card→
        (dyScale j)^(-χ)*(A.card:ℝ) ≤ (projectionCoverCount (dyScale j) (G.image fun p=> p.1+slopeApply θ p.2):ℝ):=by
  obtain ⟨χ0,hχ0,J0,H⟩:=actual_indexed_ABC hd hk hm frame αmax βmin γmin hαmax hαk hβ hβm hγ hγ1
  let χ:=χ0/2
  have hχ:0 < χ:=by unfold χ;positivity
  have hχχ:χ ≤ χ0:=by unfold χ;linarith
  let D:ℝ:=max ((10:ℝ)^m) (((m:ℝ)+1)^m)
  have hD:0 ≤ D:=le_max_of_le_left (by positivity)
  have hTail:∀ᶠ j:ℕ in atTop,D*(dyScale j)^χ < 1:=
    ((dyScale_pos_power_zero hχ).const_mul D).eventually (gt_mem_nhds (by simp:D*0 < 1))
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨χ,hχ,max J0 J1,?_⟩
  intro j hj α β γ hα hαm hβmin hβ' hγmin hγ' A hAg hAb hAc T hT hTg hTb hTF Θ hΘ hΘg hΘb hS
  let δ:=dyScale j
  have hδ:=dyScale_pos j
  have hδ1:=dyScale_le_one j
  by_cases hA:A.Nonempty
  · have hAmax:(A.card:ℝ) ≤ δ^(-αmax):=hAc.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hαm]))
    have hC:1 ≤ δ^(-χ):=by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -χ ≤ 0 by linarith)
    have hF:DiscreteFrostman T δ β (D*δ^(-χ)):=by
      rcases hTF with hF|hF
      · intro x r hr
        exact (gridFrostman_to_discrete (hβ.trans_le hβmin).le hβ' hC hTg hF x r hr).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg (hδ.trans_le hr).le _)) (Nat.cast_nonneg _))
      · intro x r hr
        exact (euclideanFrostman_to_discrete hδ (hβ.trans_le hβmin).le hβ' (by linarith) hF x r hr).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg (hδ.trans_le hr).le _)) (Nat.cast_nonneg _))
    have hTail':D*δ^χ ≤ 1:=(hJ1 j (le_trans (le_max_right _ _) hj)).le
    have hScale:D*δ^(-χ) ≤ δ^(-χ0):=by
      have hE:δ^(-χ)=δ^χ*δ^(-χ0):=by rw [←Real.rpow_add hδ];congr 1;unfold χ;ring
      rw [hE,←mul_assoc]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hTail' (Real.rpow_nonneg hδ.le (-χ0))
    have hF0:DiscreteFrostman T δ β (δ^(-χ0)):=fun x r hr=> (hF x r hr).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hScale (Real.rpow_nonneg (hδ.trans_le hr).le _)) (Nat.cast_nonneg _))
    have hC0:1 ≤ δ^(-χ0):=by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -χ0 ≤ 0 by linarith)
    have hFmin:=discreteFrostman_mono_exp hδ hβ.le hβmin hC0 hF0
    have hS0:IndexedLiteralSpread j (signedCells j) Θ γmin (δ^(-χ0)):=
      indexedLiteralSpread_mono_constant (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχχ]))
        (indexedLiteralSpread_mono_gamma hγmin (Real.rpow_nonneg hδ.le _) hS)
    obtain ⟨θ,hθ,h⟩:=H j (le_trans (le_max_left _ _) hj) A hA hAg hAb hAmax T hT hTg hTb hFmin id (signedCells j) Θ hΘ hΘb (signed_cell_near hΘg) hS0
    refine ⟨θ,hθ,?_⟩
    intro G hG hGL
    have hGL0:δ^χ0*(A.card:ℝ)*T.card ≤ G.card:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hχχ) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans hGL
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hχχ])) (Nat.cast_nonneg _)).trans (h G hG hGL0)
  · obtain ⟨θ,hθ⟩:=hΘ
    exact ⟨θ,hθ,fun G hG _=> by simp [Finset.not_nonempty_iff_eq_empty.mp hA]⟩
end
end R339.CSWZ

end

/-! ## R339.CSWZWeightedSpreadZoom -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma euclideanDist_affineGridMap {d:ℕ}{a:ℝ}(ha:0  <  a)(c x y:Param d):
    euclideanDist (affineGridMap a c x) (affineGridMap a c y)=a*euclideanDist x y:=by
  unfold euclideanDist affineGridMap
  have H:(∑i:Fin d,((a • x+c) i-(a • y+c) i)^2)=a^2*(∑i:Fin d,(x i-y i)^2):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [H,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ha.le]

lemma indexedCellUnion_image {I:Type*}{d:ℕ}(cells:I→Set (Param d))(T:Finset I)(f:Param d→Param d):
    indexedCellUnion (fun i=> f '' cells i) T=f '' indexedCellUnion cells T:=by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hx⟩:=Set.mem_iUnion.mp hx
    obtain ⟨hi,y,hy,rfl⟩:=Set.mem_iUnion.mp hx
    exact ⟨y,Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hy⟩⟩,rfl⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩:=hx
    obtain ⟨i,hy⟩:=Set.mem_iUnion.mp hy
    obtain ⟨hi,hy⟩:=Set.mem_iUnion.mp hy
    exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,⟨y,hy,rfl⟩⟩⟩

/-- Rank-one model hyperplanes, not arbitrary hyperplanes, are exactly
preserved by actual dilation and translation. -/
theorem literal_affine_pullback {k m:ℕ}{a:ℝ}(ha:0  <  a)(S:Set (Param (k*m)))(c x:Param (k*m))(r γ:ℝ)(hr:0  <  r)
    (H:LiteralSingular (affineGridMap a c '' S) (affineGridMap a c x) (a*r) γ):
    LiteralSingular S x r γ:=by
  obtain ⟨u,v,w,hu,hv,hH⟩:=H
  let n:=modelNormal u v
  refine ⟨u,v,(w-scalarDot n c)/a,hu,hv,?_⟩
  intro y hy hD
  have hD':euclideanDist (affineGridMap a c y) (affineGridMap a c x) < a*r:=by
    rw [euclideanDist_affineGridMap ha]
    exact mul_lt_mul_of_pos_left hD ha
  obtain ⟨p,hp,hP⟩:=hH _ ⟨y,hy,rfl⟩ hD'
  let z:Param (k*m):=a⁻¹ • (p-c)
  have hZ:affineGridMap a c z=p:=by
    unfold affineGridMap z
    ext i
    simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    field_simp [ha.ne']  <;>  ring
  refine ⟨z,?_,?_⟩
  · rw [←hZ,affineGridMap,scalarDot_translate,scalarDot_smul] at hp
    change a*scalarDot n z+scalarDot n c=w at hp
    change scalarDot n z=_
    apply (eq_div_iff ha.ne').mpr
    linarith only [hp]
  · rw [←hZ,euclideanDist_affineGridMap ha] at hP
    apply (mul_lt_mul_iff_right₀ ha).mp
    exact hP.trans_eq (by ring)

/-- Expansion by a positive dyadic inverse preserves every retained
singular scale, shifted to the original finer grid. -/
lemma literal_zoom_count {k m j n:ℕ}(S:Set (Param (k*m)))(c x:Param (k*m))(γ:ℝ)(hn:n ≤ j):
    (literalSingularScales (affineGridMap (dyScale n)⁻¹ c '' S) (affineGridMap (dyScale n)⁻¹ c x) (j-n) γ).card ≤ 
      (literalSingularScales S x j γ).card:=by
  let f:=affineGridMap (dyScale n)⁻¹ c
  let U:=literalSingularScales (f '' S) (f x) (j-n) γ
  have hInj:Function.Injective (fun i:ℕ=> n+i):=fun _ _ h=> Nat.add_left_cancel h
  have hSub:U.image (fun i=> n+i)⊆literalSingularScales S x j γ:=by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hi,hS⟩:=Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have H:=Finset.mem_range.mp hi;omega),?_⟩
    have hR:(dyScale n)⁻¹ *dyScale (n+i)=dyScale i:=by
      rw [dyScale_mul]
      field_simp [(dyScale_pos n).ne']
    rw [←hR] at hS
    exact literal_affine_pullback (inv_pos.mpr (dyScale_pos n)) S c x (dyScale (n+i)) γ (dyScale_pos _) hS
  exact (Finset.card_image_of_injective U hInj).symm.le.trans (Finset.card_le_card hSub)

theorem weighted_indexed_zoom {I:Type*}{k m j n:ℕ}(cells:I→Set (Param (k*m)))(F:Finset I)(ω:I→ℝ)(γ C:ℝ)
    (c:Param (k*m))(hn:n ≤ j)(H:WeightedIndexedLiteralSpread j cells F ω γ C):
    WeightedIndexedLiteralSpread (j-n) (fun i=> affineGridMap (dyScale n)⁻¹ c '' cells i) F ω γ C:=by
  intro T hT ℓ hSing
  apply H T hT ℓ
  intro x hx
  have hM:=hSing (affineGridMap (dyScale n)⁻¹ c x)
    (by rw [indexedCellUnion_image];exact ⟨x,hx,rfl⟩)
  rw [indexedCellUnion_image] at hM
  exact hM.trans (literal_zoom_count _ c x γ hn)

lemma weighted_indexed_coarsen {I:Type*}{k m j n:ℕ}(cells:I→Set (Param (k*m)))(F:Finset I)(ω:I→ℝ)(γ C:ℝ)
    (hn:n ≤ j)(H:WeightedIndexedLiteralSpread j cells F ω γ C):
    WeightedIndexedLiteralSpread n cells F ω γ C:=by
  intro T hT ℓ hSing
  apply H T hT ℓ
  intro x hx
  refine (hSing x hx).trans (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨hi,hS⟩:=Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have H:=Finset.mem_range.mp hi;omega),hS⟩

theorem weighted_indexed_restrict {I:Type*}{k m j:ℕ}(cells:I→Set (Param (k*m)))(F T:Finset I)(ω:I→ℝ)(γ C:ℝ)
    (hT:T⊆F)(hM:0 < ∑i∈T,ω i)(H:WeightedIndexedLiteralSpread j cells F ω γ C):
    WeightedIndexedLiteralSpread j cells T (fun i=> ω i/(∑g∈T,ω g)) γ (C/(∑g∈T,ω g)):=by
  intro U hU ℓ hS
  rw [←Finset.sum_div]
  calc
    _ ≤ (C*(2:ℝ)^(-γ*(ℓ:ℝ)))/(∑g∈T,ω g):=div_le_div_of_nonneg_right (H U (hU.trans hT) ℓ hS) hM.le
    _=_:=by ring

lemma weighted_indexed_gamma_mono {I:Type*}{k m j:ℕ}{cells:I→Set (Param (k*m))}{F:Finset I}{ω:I→ℝ}{γ γ' C:ℝ}
    (hγ:γ ≤ γ')(hC:0 ≤ C)(H:WeightedIndexedLiteralSpread j cells F ω γ' C):WeightedIndexedLiteralSpread j cells F ω γ C:=by
  intro T hT ℓ hS
  refine (H T hT ℓ (fun x hx=> (hS x hx).trans (Finset.card_le_card (literalSingularScales_mono _ _ hγ)))).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [mul_nonneg (sub_nonneg.mpr hγ) (Nat.cast_nonneg (α:=ℝ) ℓ)]

end
end R339.CSWZ

end

/-! ## R339.CSWZWeightedCluster -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def clusterFiber {I J:Type*}(F:Finset I)(f:I→J)(v:J):Finset I:=F.filter fun i=> f i=v

def clusterMass {I J:Type*}(F:Finset I)(f:I→J)(w:I→ℝ)(v:J):ℝ:=∑i∈clusterFiber F f v,w i

def RestrictedSpreadAt {I J:Type*}{k m:ℕ}(j n:ℕ)(cells:I→Set (Param (k*m)))(F:Finset I)(label:I→J)
    (w:I→ℝ)(v:J)(γ C:ℝ):Prop:=
  ∀T⊆clusterFiber F label v,∀l:ℕ,
    (∀x∈indexedCellUnion cells T,l ≤ ((literalSingularScales (indexedCellUnion cells T) x j γ).filter fun i=> n ≤ i).card)→
      (∑i∈T,w i) ≤ C*(2:ℝ)^(-γ*(l:ℝ))*clusterMass F label w v

lemma literal_zoom_count_ge_filtered {k m j n:ℕ}(S:Set (Param (k*m)))(c x:Param (k*m))(γ:ℝ)(hn:n ≤ j):
    (literalSingularScales (affineGridMap (dyScale n)⁻¹ c '' S) (affineGridMap (dyScale n)⁻¹ c x) (j-n) γ).card ≤ 
      ((literalSingularScales S x j γ).filter fun i=> n ≤ i).card:=by
  let f:=affineGridMap (dyScale n)⁻¹ c
  let U:=literalSingularScales (f '' S) (f x) (j-n) γ
  have hInj:Function.Injective (fun i:ℕ=> n+i):=fun _ _ h=> Nat.add_left_cancel h
  have hSub:U.image (fun i=> n+i)⊆(literalSingularScales S x j γ).filter (fun i=> n ≤ i):=by
    intro v hv
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hi,hS⟩:=Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have H:=Finset.mem_range.mp hi;omega),?_⟩,by omega⟩
    have hR:(dyScale n)⁻¹*dyScale (n+i)=dyScale i:=by
      rw [dyScale_mul]
      field_simp [(dyScale_pos n).ne']
    rw [←hR] at hS
    exact literal_affine_pullback (inv_pos.mpr (dyScale_pos n)) S c x (dyScale (n+i)) γ (dyScale_pos _) hS
  exact (Finset.card_image_of_injective U hInj).symm.le.trans (Finset.card_le_card hSub)

theorem restrictedSpread_zoom {I J:Type*}{k m j n:ℕ}(cells:I→Set (Param (k*m)))(F:Finset I)(label:I→J)
    (w:I→ℝ)(v:J)(γ C:ℝ)(c:Param (k*m))(hn:n ≤ j)(hM:0 < clusterMass F label w v)
    (H:RestrictedSpreadAt j n cells F label w v γ C):
    WeightedIndexedLiteralSpread (j-n) (fun i=> affineGridMap (dyScale n)⁻¹ c '' cells i) (clusterFiber F label v)
      (fun i=> w i/clusterMass F label w v) γ C:=by
  intro U hU l hS
  rw [←Finset.sum_div]
  apply (div_le_iff₀ hM).mpr
  apply H U hU l
  intro x hx
  have H1:=hS (affineGridMap (dyScale n)⁻¹ c x) (by rw [indexedCellUnion_image];exact ⟨x,hx,rfl⟩)
  rw [indexedCellUnion_image] at H1
  exact H1.trans (literal_zoom_count_ge_filtered _ c x γ hn)

lemma indexedCellUnion_mono {I:Type*}{d:ℕ}{cells:I→Set (Param d)}{U T:Finset I}(h:U⊆T):
    indexedCellUnion cells U⊆indexedCellUnion cells T:=by
  intro x hx
  obtain ⟨i,hx⟩:=Set.mem_iUnion.mp hx
  obtain ⟨hi,hx⟩:=Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨h hi,hx⟩⟩

lemma literal_singular_locality {k m:ℕ}{S T:Set (Param (k*m))}{x:Param (k*m)}{r γ:ℝ}
    (h:∀y∈T,euclideanDist y x < r→y∈S)(hS:LiteralSingular S x r γ):LiteralSingular T x r γ:=by
  obtain ⟨a,b,u,ha,hb,H⟩:=hS
  exact ⟨a,b,u,ha,hb,fun y hy hyR=> H y (h y hy hyR) hyR⟩

lemma clusters_disjoint {I J:Type*}(F:Finset I)(label:I→J){v v':J}(h:v≠v'):
    Disjoint (clusterFiber F label v) (clusterFiber F label v'):=by
  rw [Finset.disjoint_left]
  intro i hi hi'
  exact h (((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hi').2)

lemma cluster_mass_nonneg {I J:Type*}(F:Finset I)(label:I→J)(w:I→ℝ)(hw:∀i∈F,0 ≤ w i)(v:J):
    0 ≤ clusterMass F label w v:=Finset.sum_nonneg fun i hi=> hw i (Finset.mem_filter.mp hi).1

/-- Exact bad-cluster mass bound for each fixed singular-scale count
and mutually separated coarse-label family. Finite source measure and
the actual local-to-union singular witnesses are retained. -/
theorem bad_cluster_fixed_count {I J:Type*}{k m j n l:ℕ}
    (cells:I→Set (Param (k*m)))(F:Finset I)(label:I→J)(w:I→ℝ)(V:Finset J)(σ:J→Finset I)(γ C C':ℝ)
    (hC':0 < C')(hV:∀v∈V,σ v⊆clusterFiber F label v)
    (hSep:∀v∈V,∀v'∈V,v≠v'→∀i∈σ v,∀i'∈σ v',∀x∈cells i,∀y∈cells i',dyScale n ≤ dist x y)
    (hSing:∀v∈V,∀x∈indexedCellUnion cells (σ v),l ≤ ((literalSingularScales (indexedCellUnion cells (σ v)) x j γ).filter fun i=> n ≤ i).card)
    (hBig:∀v∈V,C'*(2:ℝ)^(-γ*(l:ℝ))*clusterMass F label w v ≤ ∑i∈σ v,w i)
    (hSpread:WeightedIndexedLiteralSpread j cells F w γ C):
    ∑v∈V,clusterMass F label w v ≤ C/C':=by
  let U:=V.biUnion σ
  have hU:U⊆F:=by
    intro i hi
    obtain ⟨v,hv,hi⟩:=Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp (hV v hv hi)).1
  have hSingU:∀x∈indexedCellUnion cells U,l ≤ (literalSingularScales (indexedCellUnion cells U) x j γ).card:=by
    intro x hx
    obtain ⟨i,hx⟩:=Set.mem_iUnion.mp hx
    obtain ⟨hi,hxi⟩:=Set.mem_iUnion.mp hx
    obtain ⟨v,hv,hiv⟩:=Finset.mem_biUnion.mp hi
    have hxv:x∈indexedCellUnion cells (σ v):=Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hiv,hxi⟩⟩
    refine (hSing v hv x hxv).trans (Finset.card_le_card ?_)
    intro r hr
    obtain ⟨hr,hnr⟩:=Finset.mem_filter.mp hr
    obtain ⟨hR,hS⟩:=Finset.mem_filter.mp hr
    refine Finset.mem_filter.mpr ⟨hR,literal_singular_locality ?_ hS⟩
    intro y hy hyR
    obtain ⟨p,hy⟩:=Set.mem_iUnion.mp hy
    obtain ⟨hp,hyp⟩:=Set.mem_iUnion.mp hy
    obtain ⟨v',hv',hpv⟩:=Finset.mem_biUnion.mp hp
    have he:v=v':=by
      by_contra! hne
      have hFar:dyScale n ≤ euclideanDist y x:=(hSep v hv v' hv' hne i hiv p hpv x hxi y hyp).trans (by rw [dist_comm];exact dist_le_euclideanDist _ _)
      exact not_le_of_gt (hyR.trans_le (dyScale_le _ _ hnr)) hFar
    subst v'
    exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hpv,hyp⟩⟩
  have hDisj:∀v∈V,∀v'∈V,v≠v'→Disjoint (σ v) (σ v'):=fun v hv v' hv' hne=> 
    (clusters_disjoint F label hne).mono (hV v hv) (hV v' hv')
  have hSum:∑i∈U,w i=∑v∈V,∑i∈σ v,w i:=Finset.sum_biUnion (by intro a ha b hb hne;exact hDisj a ha b hb hne)
  have hBound:=hSpread U hU l hSingU
  rw [hSum] at hBound
  have hL:(C'*(2:ℝ)^(-γ*(l:ℝ)))*(∑v∈V,clusterMass F label w v) ≤ C*(2:ℝ)^(-γ*(l:ℝ)):=by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hBig).trans hBound
  apply (le_div_iff₀ hC').mpr
  apply (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos (by norm_num:0 < (2:ℝ)) _)).mp
  calc
    _=(C'*(2:ℝ)^(-γ*(l:ℝ)))*(∑v∈V,clusterMass F label w v):=by ring
    _ ≤ _:=hL

end
end R339.CSWZ

end

/-! ## R339.CSWZWeightedClusterActual -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def latticeColor8 {d:ℕ}(u:Lattice d):Fin d→Fin 8:=fun i=> ⟨(u i%8).toNat,by
  have hLo:0 ≤ u i%8:=Int.emod_nonneg _ (by norm_num)
  have hHi:u i%8 < 8:=Int.emod_lt_of_pos _ (by norm_num)
  omega⟩

lemma mem_clusterFiber {I J:Type*}{F:Finset I}{label:I→J}{v:J}{i:I}:i∈clusterFiber F label v↔i∈F∧label i=v:=Finset.mem_filter

lemma latticeColor8_eq_of_near {d:ℕ}{u v:Lattice d}(hColor:latticeColor8 u=latticeColor8 v)
    (hNear:∀i,|u i-v i| ≤ 4):u=v:=by
  ext i
  have hM:=congrArg (fun f:Fin d→Fin 8=> (f i).val) hColor
  change (u i%8).toNat=(v i%8).toNat at hM
  have H1:0 ≤ u i%8:=Int.emod_nonneg _ (by norm_num)
  have H2:0 ≤ v i%8:=Int.emod_nonneg _ (by norm_num)
  have hE:u i%8=v i%8:=by omega
  have hD:=abs_le.mp (hNear i)
  omega

lemma coarse_cluster_separated {I:Type*}{d j n:ℕ}(hn:n ≤ j)(center:I→Param d)(cells:I→Set (Param d))
    (i i':I)(x:Param d)(hxCell:x∈cells i)(y:Param d)(hyCell:y∈cells i')
    (hx:dist x (center i) ≤ dyScale j)(hy:dist y (center i') ≤ dyScale j)
    (hC:latticeColor8 (gridIndex (dyScale n) (center i))=latticeColor8 (gridIndex (dyScale n) (center i')))
    (hNE:gridIndex (dyScale n) (center i)≠gridIndex (dyScale n) (center i')):
    dyScale n ≤ dist x y:=by
  by_contra! hD
  have H1:=dist_triangle (center i) x (center i')
  have H2:=dist_triangle x y (center i')
  rw [dist_comm (center i) x] at H1
  have hScale:=dyScale_le _ _ hn
  have H:dist (center i) (center i') ≤ (3:ℕ)*dyScale n:=by
    push_cast
    linarith only [H1,H2,hx,hy,hD,hScale]
  exact hNE (latticeColor8_eq_of_near hC (fun a=> by simpa using gridIndex_near (dyScale_pos n) (center i) (center i') 3 H a))

/-- Actual coarse direction-cell localization. The exceptional mass
is at most a fixed dimensional coloring count times the number of
dyadic-scale count bins, not the inverse coarse-cell frequency. -/
theorem weighted_bad_coarse_mass {I:Type*}{k m j n:ℕ}(hn:n ≤ j)
    (center:I→Param (k*m))(cells:I→Set (Param (k*m)))(F:Finset I)(w:I→ℝ)
    (hW:∀i∈F,0 ≤ w i)(hCells:∀i∈F,(cells i).Nonempty)
    (hCell:∀i∈F,∀x∈cells i,dist x (center i) ≤ dyScale j)
    (γ C C':ℝ)(hC:0 ≤ C)(hC':0 < C')
    (hSpread:WeightedIndexedLiteralSpread j cells F w γ C):
    let label:=fun i=> gridIndex (dyScale n) (center i)
    let bad:=(F.image label).filter fun v=> ¬RestrictedSpreadAt j n cells F label w v γ C'
    ∑v∈bad,clusterMass F label w v ≤ (8:ℝ)^(k*m)*(j+2)*(C/C'):=by
  classical
  let label:=fun i=> gridIndex (dyScale n) (center i)
  let bad:=(F.image label).filter fun v=> ¬RestrictedSpreadAt j n cells F label w v γ C'
  let J:ℕ:=j+2
  have hB:∀v∈bad,∃T:Finset I,∃l:ℕ,T⊆clusterFiber F label v∧
      (∀x∈indexedCellUnion cells T,l ≤ ((literalSingularScales (indexedCellUnion cells T) x j γ).filter fun i=> n ≤ i).card)∧
      C'*(2:ℝ)^(-γ*(l:ℝ))*clusterMass F label w v < ∑i∈T,w i:=by
    intro v hv
    have h:= (Finset.mem_filter.mp hv).2
    unfold RestrictedSpreadAt at h
    push_neg at h
    obtain ⟨T,hT,l,h⟩:=h
    exact ⟨T,l,hT,h⟩
  have hAll:∀v:Lattice (k*m),∃T:Finset I,∃l:ℕ,v∈bad→
      T⊆clusterFiber F label v∧
      (∀x∈indexedCellUnion cells T,l ≤ ((literalSingularScales (indexedCellUnion cells T) x j γ).filter fun i=> n ≤ i).card)∧
      C'*(2:ℝ)^(-γ*(l:ℝ))*clusterMass F label w v < ∑i∈T,w i:=by
    intro v
    by_cases hv:v∈bad
    · obtain ⟨T,l,h⟩:=hB v hv
      exact ⟨T,l,fun _=> h⟩
    · exact ⟨∅,0,fun h=> (hv h).elim⟩
  choose σ l hσ using hAll
  have hL:∀v∈bad,l v < J:=by
    intro v hv
    have hT:(σ v).Nonempty:=by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro He
      have HB:=(hσ v hv).2.2
      rw [He,Finset.sum_empty] at HB
      exact (not_lt_of_ge (mul_nonneg (mul_nonneg hC'.le (Real.rpow_nonneg (by norm_num) _)) (cluster_mass_nonneg F label w hW v))) HB
    obtain ⟨i,hi⟩:=hT
    obtain ⟨x,hx⟩:=hCells i (mem_clusterFiber.mp ((hσ v hv).1 hi)).1
    have hxV:x∈indexedCellUnion cells (σ v):=Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hx⟩⟩
    have hCount:(l v) ≤ ((literalSingularScales (indexedCellUnion cells (σ v)) x j γ).filter fun i=> n ≤ i).card:=(hσ v hv).2.1 x hxV
    have hU:((literalSingularScales (indexedCellUnion cells (σ v)) x j γ).filter fun i=> n ≤ i).card ≤ j+1:=
      (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans_eq (Finset.card_range _))
    unfold J
    omega
  let code:=fun v:Lattice (k*m)=> (latticeColor8 v,l v)
  let B:Finset ((Fin (k*m)→Fin 8)×ℕ):=Finset.univ×ˢFinset.range J
  have hMap:∀v∈bad,code v∈B:=fun v hv=> Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (hL v hv)⟩
  have hBound:∀z∈B,∑v∈bad.filter (fun v=> code v=z),clusterMass F label w v ≤ C/C':=by
    intro z hz
    let V:=bad.filter fun v=> code v=z
    have hVB:V⊆bad:=Finset.filter_subset _ _
    have hCod:∀v∈V,latticeColor8 v=z.1∧l v=z.2:=by
      intro v hv
      have H:code v=z:=(Finset.mem_filter.mp hv).2
      exact ⟨congrArg Prod.fst H,congrArg Prod.snd H⟩
    refine bad_cluster_fixed_count (j:=j) (n:=n) (l:=z.2) cells F label w V σ γ C C' hC' ?_ ?_ ?_ ?_ hSpread
    · exact fun v hv=> (hσ v (hVB hv)).1
    · intro v hv v' hv' hne i hi i' hi' x hx y hy
      have hiF:=mem_clusterFiber.mp ((hσ v (hVB hv)).1 hi)
      have hiF':=mem_clusterFiber.mp ((hσ v' (hVB hv')).1 hi')
      apply coarse_cluster_separated hn center cells i i' x hx y hy (hCell i hiF.1 x hx) (hCell i' hiF'.1 y hy)
      · change latticeColor8 (label i)=latticeColor8 (label i')
        rw [hiF.2,hiF'.2,(hCod v hv).1,(hCod v' hv').1]
      · change label i≠label i'
        rw [hiF.2,hiF'.2]
        exact hne
    · intro v hv x hx
      rw [←(hCod v hv).2]
      exact (hσ v (hVB hv)).2.1 x hx
    · intro v hv
      rw [←(hCod v hv).2]
      exact (hσ v (hVB hv)).2.2.le
  change ∑v∈bad,clusterMass F label w v ≤ _
  rw [←Finset.sum_fiberwise_of_maps_to hMap]
  calc
    _ ≤ ∑_z∈B,C/C':=Finset.sum_le_sum hBound
    _=_:=by simp [B,J,Finset.card_product,Fintype.card_pi]

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyIntersections -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def finiteMass {I:Type*}(F:Finset I)(w:I→ℝ):ℝ:=∑i∈F,w i

lemma finiteMass_nonneg {I:Type*}(F:Finset I)(w:I→ℝ)(h:∀i∈F,0 ≤ w i):0 ≤ finiteMass F w:=Finset.sum_nonneg h
lemma finiteMass_mono {I:Type*}{F G:Finset I}{w:I→ℝ}(h:F⊆G)(hW:∀i∈G,0 ≤ w i):finiteMass F w ≤ finiteMass G w:=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i hi _=> hW i hi

lemma finiteMass_inter_indicator {I:Type*}(P A B:Finset I)(w:I→ℝ)(hA:A⊆P)(hB:B⊆P):
    finiteMass (A∩B) w=∑p∈P,(if p∈A then (1:ℝ) else 0)*(if p∈B then (1:ℝ) else 0)*w p:=by
  unfold finiteMass
  have H:P.filter (fun p=> p∈A∧p∈B)=A∩B:=by
    ext p
    simp only [Finset.mem_filter,Finset.mem_inter]
    exact ⟨fun h=> h.2,fun h=> ⟨hA h.1,h⟩⟩
  rw [←H,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases h:p∈A  <;>  by_cases h':p∈B  <;>  simp [h,h']

lemma finiteMass_indicator {I:Type*}(P A:Finset I)(w:I→ℝ)(hA:A⊆P):
    finiteMass A w=∑p∈P,(if p∈A then (1:ℝ) else 0)*w p:=by
  have H:=finiteMass_inter_indicator P A A w hA hA
  rw [Finset.inter_self] at H
  refine H.trans (Finset.sum_congr rfl ?_)
  intro p _
  split  <;>  simp_all

lemma weighted_average_exists {I:Type*}(F:Finset I)(hF:F.Nonempty)(w f:I→ℝ)(hw:∀i∈F,0 ≤ w i)
    (hM:∑i∈F,w i=1)(a:ℝ)(h: a ≤ ∑i∈F,w i*f i):∃i∈F,a ≤ f i:=by
  obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image F f hF
  refine ⟨i,hi,?_⟩
  calc
    _ ≤ ∑j∈F,w j*f j:=h
    _ ≤ ∑j∈F,w j*f i:=Finset.sum_le_sum fun j hj=> mul_le_mul_of_nonneg_left (hmax j hj) (hw j hj)
    _=f i:=by rw [←Finset.sum_mul,hM,one_mul]

lemma weighted_popular_threshold {I:Type*}(F:Finset I)(w f:I→ℝ)(hw:∀i∈F,0 ≤ w i)
    (hM:∑i∈F,w i=1)(a B:ℝ)(ha:0 < a)(hB:0 < B)
    (h: a ≤ ∑i∈F,w i*f i)(hf:∀i∈F,f i ≤ B):
    a/(2*B) ≤ finiteMass (F.filter fun i=> a/2 ≤ f i) w:=by
  let T:=F.filter fun i=> a/2 ≤ f i
  have hSub:T⊆F:=Finset.filter_subset _ _
  have H:∑i∈F,w i*f i ≤ B*finiteMass T w+a/2:=by
    calc
      _ = ∑i∈F,((if a/2 ≤ f i then w i*f i else 0)+(if a/2 ≤ f i then 0 else w i*f i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        split  <;>  simp
      _ ≤ ∑i∈F,(if a/2 ≤ f i then w i*B else 0)+∑i∈F,w i*(a/2):=by
        rw [Finset.sum_add_distrib]
        apply add_le_add
        · apply Finset.sum_le_sum
          intro i hi
          by_cases H:a/2 ≤ f i
          · simp only [if_pos H];exact mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)
          · simp [H]
        · apply Finset.sum_le_sum
          intro i hi
          split
          · exact mul_nonneg (hw i hi) (by linarith)
          · exact mul_le_mul_of_nonneg_left (by linarith) (hw i hi)
      _=_:=by
        rw [←Finset.sum_filter,←Finset.sum_mul,←Finset.sum_mul,hM,one_mul]
        change finiteMass T w*B+a/2=_
        ring
  apply (div_le_iff₀ (by positivity:0 < 2*B)).mpr
  nlinarith only [h,H]

/-- Weighted common-reference intersection selection in the actual
finite point measure, using only Cauchy-Schwarz and finite sums. -/
theorem sticky_reference_intersections {I X:Type*}(F:Finset I)(hF:F.Nonempty)(w:I→ℝ)(hw:∀i∈F,0 ≤ w i)
    (hM:∑i∈F,w i=1)(P:Finset X)(μ:X→ℝ)(hμ:∀p∈P,0 ≤ μ p)
    (Q:I→Finset X)(hQ:∀i∈F,Q i⊆P)(a B:ℝ)(ha:0 < a)(hB:0 < B)
    (hP:finiteMass P μ ≤ B)(hLower:∀i∈F,a ≤ finiteMass (Q i) μ):
    ∃i∈F,∃T⊆F, a^2/(2*B^2) ≤ finiteMass T w∧∀i'∈T,a^2/(2*B) ≤ finiteMass (Q i∩Q i') μ:=by
  let b:=fun i p=> if p∈Q i then (1:ℝ) else 0
  let d:=fun p=> ∑i∈F,w i*b i p
  have hMean:a ≤ ∑p∈P,μ p*d p:=by
    calc
      _=(∑i∈F,w i)*a:=by rw [hM,one_mul]
      _=∑i∈F,w i*a:=Finset.sum_mul _ _ _
      _ ≤ ∑i∈F,w i*finiteMass (Q i) μ:=Finset.sum_le_sum fun i hi=> mul_le_mul_of_nonneg_left (hLower i hi) (hw i hi)
      _=∑p∈P,μ p*d p:=by
        calc
          _=∑i∈F,∑p∈P,w i*(b i p*μ p):=by
            apply Finset.sum_congr rfl
            intro i hi
            rw [finiteMass_indicator P (Q i) μ (hQ i hi),Finset.mul_sum]
          _=∑p∈P,∑i∈F,w i*(b i p*μ p):=Finset.sum_comm
          _=_:=by
            apply Finset.sum_congr rfl
            intro p hp
            unfold d
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i hi
            ring
  have hMass:0 ≤ finiteMass P μ:=finiteMass_nonneg P μ hμ
  have hSq: a^2 ≤ B*(∑p∈P,μ p*(d p)^2):=by
    have H:=Finset.sum_mul_sq_le_sq_mul_sq P (fun p=> Real.sqrt (μ p)) (fun p=> Real.sqrt (μ p)*d p)
    have H1:∀p∈P,Real.sqrt (μ p)*((Real.sqrt (μ p))*d p)=μ p*d p:=by
      intro p hp
      rw [←mul_assoc,←sq,Real.sq_sqrt (hμ p hp)]
    have H2:∀p∈P,(Real.sqrt (μ p))^2=μ p:=fun p hp=> Real.sq_sqrt (hμ p hp)
    have H3:∀p∈P,(Real.sqrt (μ p)*d p)^2=μ p*(d p)^2:=by intro p hp;rw [mul_pow,Real.sq_sqrt (hμ p hp)]
    rw [Finset.sum_congr rfl H1,Finset.sum_congr rfl H2,Finset.sum_congr rfl H3] at H
    exact (pow_le_pow_left₀ ha.le hMean 2).trans (H.trans (mul_le_mul_of_nonneg_right hP (Finset.sum_nonneg fun p hp=> mul_nonneg (hμ p hp) (sq_nonneg _))))
  have hDouble:(∑i∈F,w i*(∑j∈F,w j*finiteMass (Q i∩Q j) μ))=∑p∈P,μ p*(d p)^2:=by
    calc
      _=∑i∈F,∑j∈F,∑p∈P,w i*(w j*(b i p*b j p*μ p)):=by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [finiteMass_inter_indicator P (Q i) (Q j) μ (hQ i hi) (hQ j hj),Finset.mul_sum,Finset.mul_sum]
      _=∑p∈P,∑i∈F,∑j∈F,w i*(w j*(b i p*b j p*μ p)):=by
        calc
          _=∑i∈F,∑p∈P,∑j∈F,w i*(w j*(b i p*b j p*μ p)):=by
            apply Finset.sum_congr rfl
            intro i hi
            exact Finset.sum_comm
          _=_:=Finset.sum_comm
      _=_:=by
        apply Finset.sum_congr rfl
        intro p hp
        unfold d
        rw [pow_two,Finset.sum_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mul_sum,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hAB: a^2/B ≤ ∑i∈F,w i*(∑j∈F,w j*finiteMass (Q i∩Q j) μ):=by
    rw [hDouble]
    exact (div_le_iff₀ hB).mpr (by linarith only [hSq])
  obtain ⟨i,hi,hI⟩:=weighted_average_exists F hF w (fun i=> ∑j∈F,w j*finiteMass (Q i∩Q j) μ) hw hM _ hAB
  have hPop:=weighted_popular_threshold F w (fun j=> finiteMass (Q i∩Q j) μ) hw hM (a^2/B) B (by positivity) hB hI
    (fun j hj=> (finiteMass_mono ((Finset.inter_subset_left).trans (hQ i hi)) hμ).trans hP)
  let T:=F.filter fun j=> a^2/B/2 ≤ finiteMass (Q i∩Q j) μ
  refine ⟨i,hi,T,Finset.filter_subset _ _,?_,?_⟩
  · convert hPop using 1
    field_simp [hB.ne']  <;>  ring
  · intro j hj
    have hJ:=(Finset.mem_filter.mp hj).2
    rw [show a^2/(2*B)=a^2/B/2 by ring]
    exact hJ

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyFiberGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def rightCoord {k m:ℕ}(p:Param (k+m)):Param m:=fun i=> p (Fin.natAdd k i)
def leftCoord {k m:ℕ}(p:Param (k+m)):Param k:=fun i=> p (Fin.castAdd m i)
lemma projection_parts {k m:ℕ}(θ:Param (k*m))(p:Param (k+m)):
    coordinateProjection θ p=leftCoord p+slopeApply θ (rightCoord p):=rfl

lemma rightCoord_dist {k m:ℕ}(x y:Param (k+m)):dist (rightCoord x:Param m) (rightCoord y) ≤ dist x y:=by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact dist_le_pi_dist x y (Fin.natAdd k i)
lemma leftCoord_dist {k m:ℕ}(x y:Param (k+m)):dist (leftCoord x:Param k) (leftCoord y) ≤ dist x y:=by
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro i
  exact dist_le_pi_dist x y (Fin.castAdd m i)

lemma signed_slope_dist {k m:ℕ}(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)(x y:Param m):
    dist (slopeApply θ x:Param k) (slopeApply θ y) ≤ (m:ℝ)*dist x y:=by
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  rw [Real.dist_eq]
  change |(∑j:Fin m,θ (finProdFinEquiv (i,j))*x j)-(∑j:Fin m,θ (finProdFinEquiv (i,j))*y j)| ≤ _
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  calc
    _ ≤ ∑j:Fin m,|θ (finProdFinEquiv (i,j))*(x j-y j)|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑j:Fin m,dist x y:=Finset.sum_le_sum fun j _=> by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hθ _) (abs_nonneg _)).trans
        (by rw [one_mul];simpa [Real.dist_eq] using dist_le_pi_dist x y j)
    _=_:=by simp

lemma signed_projection_dist {k m:ℕ}(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)(x y:Param (k+m)):
    dist (coordinateProjection θ x) (coordinateProjection θ y) ≤ ((m:ℝ)+1)*dist x y:=by
  simp_rw [projection_parts]
  have H:=dist_add_add_le (leftCoord x) (slopeApply θ (rightCoord x)) (leftCoord y) (slopeApply θ (rightCoord y))
  exact H.trans ((add_le_add (leftCoord_dist x y) ((signed_slope_dist θ hθ (rightCoord x) (rightCoord y)).trans (mul_le_mul_of_nonneg_left (rightCoord_dist x y) (by positivity)))).trans_eq (by ring))

lemma sticky_shear_inverse_dist {k m:ℕ}(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)(x y:Param (k+m))
    {r R:ℝ}(hr:0 ≤ r)(hR:0 ≤ R)(h1:dist (coordinateProjection θ x) (coordinateProjection θ y) ≤ r)
    (h2:dist (rightCoord x:Param m) (rightCoord y) ≤ R):
    dist x y ≤ r+((m:ℝ)+1)*R:=by
  have hL:dist (leftCoord x:Param k) (leftCoord y) ≤ r+(m:ℝ)*R:=by
    have H:dist (leftCoord x:Param k) (leftCoord y)  ≤ 
      dist (coordinateProjection θ x) (coordinateProjection θ y)+dist (slopeApply θ (rightCoord x)) (slopeApply θ (rightCoord y)):=by
      rw [projection_parts,projection_parts]
      have H:=dist_add_add_le (leftCoord x+slopeApply θ (rightCoord x)) (-slopeApply θ (rightCoord x))
          (leftCoord y+slopeApply θ (rightCoord y)) (-slopeApply θ (rightCoord y))
      simpa only [add_neg_cancel_right,dist_neg_neg] using H
    exact H.trans (add_le_add h1 ((signed_slope_dist θ hθ (rightCoord x) (rightCoord y)).trans (mul_le_mul_of_nonneg_left h2 (by positivity))))
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  refine Fin.addCases (fun j:Fin k=> ?_) (fun j:Fin m=> ?_) i
  · exact (dist_le_pi_dist (leftCoord x:Param k) (leftCoord y) j).trans (hL.trans (by nlinarith only [hR]))
  · exact (dist_le_pi_dist (rightCoord x:Param m) (rightCoord y) j).trans (h2.trans (by nlinarith only [hr,hR,Nat.cast_nonneg (α:=ℝ) m,mul_nonneg hR (Nat.cast_nonneg (α:=ℝ) m)]))

def fiberCandidate {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(p:Param (k+m))(r R:ℝ):Finset (Param (k+m)):=
  P.filter fun q=> dist (coordinateProjection θ q) (coordinateProjection θ p) ≤ r∧dist (rightCoord q:Param m) (rightCoord p) ≤ R
def fiberCode {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(p:Param (k+m))(r R:ℝ):Finset (Lattice m):=
  (fiberCandidate P θ p r R).image (fun q=> gridIndex r (rightCoord q:Param m))
def fiberCount {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(p:Param (k+m))(r R:ℝ):ℕ:=(fiberCode P θ p r R).card

lemma fiberCandidate_subset {k m:ℕ}{P:Finset (Param (k+m))}{θ:Param (k*m)}{p:Param (k+m)}{r R:ℝ}:
    fiberCandidate P θ p r R⊆P:=Finset.filter_subset _ _
lemma fiberCandidate_mem {k m:ℕ}{P:Finset (Param (k+m))}{θ:Param (k*m)}{p q:Param (k+m)}{r R:ℝ}:
    q∈fiberCandidate P θ p r R↔q∈P∧dist (coordinateProjection θ q) (coordinateProjection θ p) ≤ r∧dist (rightCoord q:Param m) (rightCoord p) ≤ R:=Finset.mem_filter
lemma fiberCandidate_located {k m:ℕ}{P:Finset (Param (k+m))}{θ:Param (k*m)}{p q:Param (k+m)}{r R:ℝ}
    (hθ:∀i,|θ i| ≤ 1)(hr:0 ≤ r)(hR:r ≤ R)(hq:q∈fiberCandidate P θ p r R):
    dist q p ≤ ((m:ℝ)+2)*R:=by
  have H:=fiberCandidate_mem.mp hq
  exact (sticky_shear_inverse_dist θ hθ q p hr (hr.trans hR) H.2.1 H.2.2).trans (by nlinarith only [hR])

/-- Exact geometric cap for vertical r-codes of a local approximate
fiber: independent of any projection regularity theorem. -/
lemma fiberCount_geometric {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(p:Param (k+m)){r:ℝ}(hr:0 < r)(N:ℕ):
    fiberCount P θ p r ((N:ℝ)*r) ≤ (2*N+3)^m:=by
  let U:=gridNeighbors ((N:ℤ)+1) (gridIndex r (rightCoord p:Param m))
  have hSub:fiberCode P θ p r ((N:ℝ)*r)⊆U:=by
    intro y hy
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    exact gridNeighbors_mem (gridIndex_near hr _ _ N (fiberCandidate_mem.mp hq).2.2)
  unfold fiberCount
  refine (Finset.card_le_card hSub).trans_eq ?_
  unfold U
  rw [gridNeighbors_card (by positivity:0 ≤ (N:ℤ)+1)]
  congr 1

lemma right_gridIndex {k m:ℕ}(r:ℝ)(p:Param (k+m))(i:Fin m):
    gridIndex r (rightCoord p:Param m) i=gridIndex r p (Fin.natAdd k i):=rfl
lemma right_cover_le_ambient {k m:ℕ}(r:ℝ)(P:Finset (Param (k+m))):
    projectionCoverCount r (P.image (rightCoord (k:=k) (m:=m))) ≤ projectionCoverCount r P:=by
  unfold projectionCoverCount
  rw [Finset.image_image]
  have H:P.image (fun p=> gridIndex r (rightCoord p:Param m))=
    (P.image (gridIndex r)).image (fun u:Actual.Lattice (k+m)=> fun i:Fin m=> u (Fin.natAdd k i)):=by
    rw [Finset.image_image]
    rfl
  change (P.image (fun p=>gridIndex r (rightCoord p:Param m))).card≤(P.image (gridIndex r)).card
  rw [H]
  exact Finset.card_image_le

/-- Code fibers of bounded diameter yield an actual cover count,
not an assumption that arbitrary image cardinal is its ambient size. -/
theorem finite_cover_from_code {d:ℕ}{I:Type*}(r:ℝ)(hr:0 < r)(P:Finset (Param d))(f:Param d→I)(J:ℕ)
    (hD:∀p∈P,∀q∈P,f p=f q→dist p q ≤ (J:ℝ)*r):
    projectionCoverCount r P ≤ (P.image f).card*(2*J+3)^d:=by
  have hA:∀z:I,∃p:Param d,z∈P.image f→p∈P∧f p=z:=by
    intro z
    by_cases hz:z∈P.image f
    · obtain ⟨p,hp,hEq⟩:=Finset.mem_image.mp hz
      exact ⟨p,fun _=> ⟨hp,hEq⟩⟩
    · exact ⟨0,fun h=> (hz h).elim⟩
  choose c hc using hA
  let U:=(P.image f).image (fun z=> gridIndex r (c z))
  have hSub:P.image (gridIndex r)⊆gridExpand ((J:ℤ)+1) U:=by
    intro y hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hy
    have hZ:f p∈P.image f:=Finset.mem_image_of_mem f hp
    have H:=hD p hp (c (f p)) (hc _ hZ).1 (hc _ hZ).2.symm
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image.mpr ⟨f p,hZ,rfl⟩,gridNeighbors_mem (gridIndex_near hr _ _ J H)⟩
  unfold projectionCoverCount
  have H:((2*((J:ℤ)+1)+1).toNat)=2*J+3:=by omega
  calc
    _ ≤ (gridExpand ((J:ℤ)+1) U).card:=Finset.card_le_card hSub
    _ ≤ U.card*(2*J+3)^d:=by simpa only [H] using gridExpand_card (by positivity:0 ≤ (J:ℤ)+1) U
    _ ≤ _:=Nat.mul_le_mul_right _ Finset.card_image_le

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyFiberCount -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma projection_cover_code {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(r:ℝ):
    projectionCoverCount r (P.image (coordinateProjection θ))=
      (P.image (fun p=> gridIndex r (coordinateProjection θ p))).card:=by
  unfold projectionCoverCount
  rw [Finset.image_image]
  rfl

/-- Every high approximate projection fiber supplies M distinct
vertical cells. Distinct projected cells are charged to actual
fine ambient cells with bounded overlap, including signed θ. -/
theorem high_fiber_projection_count {k m:ℕ}(P Q W:Finset (Param (k+m)))(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)
    {δ:ℝ}(hδ:0 < δ)(M:ℝ)(hHigh:∀p∈Q,M ≤ fiberCount P θ p δ 1)
    (hW:∀p∈Q,fiberCandidate P θ p δ 1⊆W):
    M*(projectionCoverCount δ (Q.image (coordinateProjection θ)):ℝ) ≤ 
      ((2*m+7:ℕ):ℝ)^k*(projectionCoverCount δ W:ℝ):=by
  let U:=Q.image (fun p=> gridIndex δ (coordinateProjection θ p))
  have hA:∀u:Actual.Lattice k,∃p:Param (k+m),u∈U→p∈Q∧gridIndex δ (coordinateProjection θ p)=u:=by
    intro u
    by_cases hu:u∈U
    · obtain ⟨p,hp,hEq⟩:=Finset.mem_image.mp hu
      exact ⟨p,fun _=> ⟨hp,hEq⟩⟩
    · exact ⟨0,fun h=> (hu h).elim⟩
  choose p0 hp0 using hA
  let F:=fun u:Actual.Lattice k=> (fiberCode P θ (p0 u) δ 1).image (fun v=> (u,v))
  let S:=U.biUnion F
  let T:=W.image (gridIndex δ)
  let K:ℤ:=(m:ℤ)+3
  let G:=fun t:Actual.Lattice (k+m)=> 
    (gridNeighbors K (gridIndex δ (coordinateProjection θ (gridCenter δ t)))).image
      (fun u=> (u,fun i:Fin m=> t (Fin.natAdd k i)))
  have hSub:S⊆T.biUnion G:=by
    intro z hz
    obtain ⟨u,hu,hz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hv
    let t:=gridIndex δ q
    have ht:t∈T:=Finset.mem_image_of_mem _ (hW _ (hp0 u hu).1 hq)
    have hQ:=fiberCandidate_mem.mp hq
    have hNear:dist (coordinateProjection θ (p0 u)) (coordinateProjection θ (gridCenter δ t)) ≤ ((m+2:ℕ):ℝ)*δ:=by
      have H1:=dist_triangle (coordinateProjection θ (p0 u)) (coordinateProjection θ q) (coordinateProjection θ (gridCenter δ t))
      have H2:=signed_projection_dist θ hθ q (gridCenter δ t)
      have hD:dist q (gridCenter δ t) ≤ δ:=grid_dist_center hδ ((gridCell_iff hδ _ _).mpr rfl)
      have H3:=H2.trans (mul_le_mul_of_nonneg_left hD (by positivity))
      have H4:dist (coordinateProjection θ (p0 u)) (coordinateProjection θ q)≤δ:=by rw [dist_comm];exact hQ.2.1
      push_cast
      linarith only [H1,H3,H4]
    have hCode:=gridIndex_near hδ _ _ (m+2) hNear
    rw [(hp0 u hu).2] at hCode
    have hU:u∈gridNeighbors K (gridIndex δ (coordinateProjection θ (gridCenter δ t))):=by
      apply gridNeighbors_mem
      intro i
      dsimp [K]
      have HH:=hCode i
      omega
    exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_image.mpr ⟨u,hU,rfl⟩⟩
  have hS: S.card=∑u∈U,fiberCount P θ (p0 u) δ 1:=by
    unfold S
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro u hu
      unfold F fiberCount
      exact Finset.card_image_of_injective _ (fun a b h=> congrArg Prod.snd h)
    · intro u hu u' hu' hne
      change Disjoint (F u) (F u')
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨v',hv',h⟩:=Finset.mem_image.mp hz'
      exact hne (congrArg Prod.fst h).symm
  have hCount:∀t∈T,(G t).card ≤ (2*m+7)^k:=by
    intro t ht
    refine Finset.card_image_le.trans_eq ?_
    rw [gridNeighbors_card (by unfold K;positivity)]
    congr 1
  have hUpper:S.card ≤ T.card*(2*m+7)^k:=by
    calc
      _ ≤ (T.biUnion G).card:=Finset.card_le_card hSub
      _ ≤ ∑t∈T,(G t).card:=Finset.card_biUnion_le
      _ ≤ ∑_t∈T,(2*m+7)^k:=Finset.sum_le_sum hCount
      _=_:=by simp
  have hL:M*(U.card:ℝ) ≤ S.card:=by
    rw [hS,Nat.cast_sum]
    calc
      _=∑u∈U,M:=by simp;ring
      _ ≤ _:=Finset.sum_le_sum fun u hu=> hHigh _ (hp0 u hu).1
  rw [projection_cover_code]
  exact hL.trans ((by exact_mod_cast hUpper : (S.card:ℝ) ≤ (T.card:ℝ)*((2*m+7:ℕ):ℝ)^k).trans_eq (by unfold T projectionCoverCount;ring))

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyRegular -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def closedPart {d:ℕ}(P:Finset (Param d))(x:Param d)(r:ℝ):Finset (Param d):=P.filter fun p=> dist p x ≤ r

/-- Finite weighted regular support, using actual closed sup-balls
and dyadic grid cover counts. Uniform constant for every radius. -/
def FiniteStickyRegular {d : ℕ} (P : Finset (Param d)) (μ : Param d → ℝ) (δ t C : ℝ) : Prop :=
  (∀ p ∈ P, 0 ≤ μ p) ∧
  (∀ (x : Param d) (r : ℝ), δ ≤ r → finiteMass (closedPart P x r) μ ≤ C * r ^ t) ∧
  (∀ (x : Param d) (r R : ℝ), δ ≤ r → r ≤ R → (projectionCoverCount r (closedPart P x R) : ℝ) ≤ C * (R/r) ^ t)

lemma closedPart_mem {d:ℕ}{P:Finset (Param d)}{p x:Param d}{r:ℝ}:
    p∈closedPart P x r↔p∈P∧dist p x ≤ r:=Finset.mem_filter

lemma coverCount_mono {d:ℕ}{P Q:Finset (Param d)}(r:ℝ)(h:P⊆Q):
    projectionCoverCount r P ≤ projectionCoverCount r Q:=Finset.card_le_card (Finset.image_subset_image h)

lemma finite_regular_cell_mass {d:ℕ}{P:Finset (Param d)}{μ:Param d→ℝ}{δ t C:ℝ}(hδ:0 < δ)
    (hR:FiniteStickyRegular P μ δ t C)(Q:Finset (Param d))(hQ:Q⊆P)(u:Actual.Lattice d):
    finiteMass (Q.filter fun p=> gridIndex δ p=u) μ ≤ C*δ^t:=by
  have H:Q.filter (fun p=> gridIndex δ p=u)⊆closedPart P (gridCenter δ u) δ:=by
    intro p hp
    obtain ⟨hp,H⟩:=Finset.mem_filter.mp hp
    exact closedPart_mem.mpr ⟨hQ hp,grid_dist_center hδ ((gridCell_iff hδ _ _).mpr H)⟩
  exact (finiteMass_mono H (fun p hp=> hR.1 p (closedPart_mem.mp hp).1)).trans (hR.2.1 _ _ le_rfl)

lemma finite_regular_mass_cover {d:ℕ}{P:Finset (Param d)}{μ:Param d→ℝ}{δ t C:ℝ}(hδ:0 < δ)
    (hR:FiniteStickyRegular P μ δ t C)(Q:Finset (Param d))(hQ:Q⊆P):
    finiteMass Q μ ≤ C*δ^t*(projectionCoverCount δ Q:ℝ):=by
  unfold finiteMass
  rw [←Finset.sum_fiberwise_of_maps_to (s:=Q) (t:=Q.image (gridIndex δ)) (fun p hp=> Finset.mem_image_of_mem _ hp)]
  calc
    _ ≤ ∑_u∈Q.image (gridIndex δ),C*δ^t:=Finset.sum_le_sum fun u hu=> finite_regular_cell_mass hδ hR Q hQ u
    _=_:=by simp [projectionCoverCount];ring

lemma fine_cover_from_coarse_cells {d:ℕ}{P:Finset (Param d)}{μ:Param d→ℝ}{δ t C:ℝ}(hδ:0 < δ)
    (hR:FiniteStickyRegular P μ δ t C)(Q:Finset (Param d))(hQ:Q⊆P){r s:ℝ}(hr:δ ≤ r)(hrs:r ≤ s):
    (projectionCoverCount r Q:ℝ) ≤ (projectionCoverCount s Q:ℝ)*C*(s/r)^t:=by
  let U:=Q.image (gridIndex s)
  let Q_u:=fun u:Actual.Lattice d=> Q.filter fun p=> gridIndex s p=u
  have hs:0 < s:=(hδ.trans_le hr).trans_le hrs
  have hSub:Q.image (gridIndex r)⊆U.biUnion (fun u=> (Q_u u).image (gridIndex r)):=by
    intro y hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hy
    exact Finset.mem_biUnion.mpr ⟨gridIndex s p,Finset.mem_image_of_mem _ hp,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩,rfl⟩⟩
  have hL:∀u∈U,(((Q_u u).image (gridIndex r)).card:ℝ) ≤ C*(s/r)^t:=by
    intro u hu
    have H:Q_u u⊆closedPart P (gridCenter s u) s:=by
      intro p hp
      obtain ⟨hp,hcode⟩:=Finset.mem_filter.mp hp
      exact closedPart_mem.mpr ⟨hQ hp,grid_dist_center hs ((gridCell_iff hs _ _).mpr hcode)⟩
    exact (by exact_mod_cast coverCount_mono r H : (projectionCoverCount r (Q_u u):ℝ) ≤ projectionCoverCount r (closedPart P (gridCenter s u) s)).trans
      (hR.2.2 _ _ _ hr hrs)
  calc
    _ ≤ ((U.biUnion (fun u=> (Q_u u).image (gridIndex r))).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    _ ≤ ∑u∈U,(((Q_u u).image (gridIndex r)).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑_u∈U,C*(s/r)^t:=Finset.sum_le_sum hL
    _=_:=by simp [U,projectionCoverCount];ring

lemma cover_pair_code_bound {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1){r:ℝ}(hr:0 < r):
    projectionCoverCount r P ≤ (4*m+11)^(k+m)*(projectionCoverCount r (P.image (coordinateProjection θ)))*(projectionCoverCount r (P.image (rightCoord (k:=k) (m:=m)))):=by
  let f:=fun p:Param (k+m)=> (gridIndex r (coordinateProjection θ p),gridIndex r (rightCoord p:Param m))
  have hD:∀p∈P,∀q∈P,f p=f q→dist p q ≤ ((2*m+4:ℕ):ℝ)*r:=by
    intro p hp q hq h
    have H1:=same_gridIndex_dist hr (congrArg Prod.fst h)
    have H2:=same_gridIndex_dist hr (congrArg Prod.snd h)
    have H:=sticky_shear_inverse_dist θ hθ p q (show 0 ≤ 2*r by positivity) (show 0 ≤ 2*r by positivity) H1 H2
    push_cast
    exact H.trans_eq (by ring)
  have hC:=finite_cover_from_code r hr P f (2*m+4) hD
  have hDE:(fun a b:Actual.Lattice k×Actual.Lattice m=>Classical.propDecidable (a=b))=(inferInstance:DecidableEq (Actual.Lattice k×Actual.Lattice m)):=Subsingleton.elim _ _
  rw [hDE] at hC
  have hSub:P.image f⊆(P.image (fun p=> gridIndex r (coordinateProjection θ p)))×ˢ(P.image (fun p=> gridIndex r (rightCoord p:Param m))):=by
    intro u hu
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hu
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
  have HH:=Finset.card_le_card hSub
  rw [Finset.card_product] at HH
  rw [projection_cover_code]
  have Hright:projectionCoverCount r (P.image (rightCoord (k:=k) (m:=m)))=
      (P.image (fun p=> gridIndex r (rightCoord p:Param m))).card:=by unfold projectionCoverCount;rw [Finset.image_image];rfl
  rw [Hright]
  calc
    _ ≤ (P.image f).card*(2*(2*m+4)+3)^(k+m):=hC
    _ ≤ ((P.image (fun p=>gridIndex r (coordinateProjection θ p))).card*
        (P.image (fun p=>gridIndex r (rightCoord p:Param m))).card)*(2*(2*m+4)+3)^(k+m):=
      Nat.mul_le_mul_right _ HH
    _ = _ := by ring

/-- True coarse covering from a narrow projection slab and a
low-multiplicity reference p. The count comes from actual y-codes;
no Euclidean tube wrapping is assumed. -/
lemma low_fiber_slab_cover {k m:ℕ}(P W:Finset (Param (k+m)))(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)(p:Param (k+m))
    {r R:ℝ}(hr:0 < r)(hW:W⊆fiberCandidate P θ p r R):
    projectionCoverCount r W ≤ (4*m+11)^(k+m)*5^k*fiberCount P θ p r R:=by
  have hπ:projectionCoverCount r (W.image (coordinateProjection θ)) ≤ 5^k:=by
    rw [projection_cover_code]
    let U:=gridNeighbors 2 (gridIndex r (coordinateProjection θ p))
    have hSub:W.image (fun q=> gridIndex r (coordinateProjection θ q))⊆U:=by
      intro u hu
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hu
      apply gridNeighbors_mem
      intro i
      have H:=gridIndex_near hr (coordinateProjection θ q) (coordinateProjection θ p) 1 (by simpa using (fiberCandidate_mem.mp (hW hq)).2.1) i
      simpa using H
    refine (Finset.card_le_card hSub).trans_eq ?_
    exact gridNeighbors_card (by norm_num) _
  have hY:projectionCoverCount r (W.image (rightCoord (k:=k) (m:=m))) ≤ fiberCount P θ p r R:=by
    unfold projectionCoverCount fiberCount fiberCode
    rw [Finset.image_image]
    exact Finset.card_le_card (Finset.image_subset_image hW)
  exact (cover_pair_code_bound W θ hθ hr).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hπ) hY)

end
end R339.CSWZ

end

/-! ## R339.CSWZStickySparseSlices -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def projectionSlab {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(z:Param k)(r:ℝ):Finset (Param (k+m)):=
  P.filter fun p=> dist (coordinateProjection θ p) z ≤ r

lemma projectionSlab_mem {k m:ℕ}{P:Finset (Param (k+m))}{θ:Param (k*m)}{z:Param k}{r:ℝ}{p:Param (k+m)}:
    p∈projectionSlab P θ z r↔p∈P∧dist (coordinateProjection θ p) z ≤ r:=Finset.mem_filter

lemma unit_right_dist {k m:ℕ}{P:Finset (Param (k+m))}(hBox:∀p∈P,p∈unitCube (k+m)){p q:Param (k+m)}(hp:p∈P)(hq:q∈P):
    dist (rightCoord p:Param m) (rightCoord q) ≤ 1:=by
  apply (dist_pi_le_iff (by norm_num:0 ≤ (1:ℝ))).mpr
  intro i
  change dist (p (Fin.natAdd k i)) (q (Fin.natAdd k i)) ≤ 1
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith [(hBox p hp (Fin.natAdd k i)).1,(hBox q hq (Fin.natAdd k i)).2],
    by linarith [(hBox p hp (Fin.natAdd k i)).2,(hBox q hq (Fin.natAdd k i)).1]⟩

lemma unit_closedPart_eq {d:ℕ}{P:Finset (Param d)}(hBox:∀p∈P,p∈unitCube d):
    closedPart P 0 1=P:=by
  ext p
  constructor
  · exact fun hp=> (closedPart_mem.mp hp).1
  · intro hp
    refine closedPart_mem.mpr ⟨hp,?_⟩
    apply (dist_pi_le_iff (by norm_num:0 ≤ (1:ℝ))).mpr
    intro i
    rw [Pi.zero_apply,Real.dist_eq,sub_zero,abs_of_nonneg (hBox p hp i).1]
    exact (hBox p hp i).2

theorem global_high_sparse_projection {k m:ℕ}(P Q:Finset (Param (k+m)))(μ:Param (k+m)→ℝ)
    (θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1){δ t C M:ℝ}(hδ:0 < δ)(hδ1:δ ≤ 1)
    (hReg:FiniteStickyRegular P μ δ t C)(hBox:∀p∈P,p∈unitCube (k+m))
    (hHigh:∀p∈Q,M ≤ fiberCount P θ p δ 1):
    M*(projectionCoverCount δ (Q.image (coordinateProjection θ)):ℝ) ≤ 
      ((2*m+7:ℕ):ℝ)^k*C*(δ⁻¹)^t:=by
  have H:=high_fiber_projection_count P Q P θ hθ hδ M hHigh (fun _ _=> fiberCandidate_subset)
  have hC:=hReg.2.2 0 δ 1 le_rfl hδ1
  rw [unit_closedPart_eq hBox,one_div] at hC
  exact H.trans ((mul_le_mul_of_nonneg_left hC (by positivity)).trans_eq (by ring))

/-- Actual narrow-slab estimate (source (4.8)), stated with an
explicit coarse reference and geometric constants. Width r/4, r ≥ 2δ
ensures all high fibers lie in the chosen reference's coarse tube. -/
theorem high_low_sparse_slab {k m:ℕ}(P Q:Finset (Param (k+m)))(μ:Param (k+m)→ℝ)(θ:Param (k*m))
    (hθ:∀i,|θ i| ≤ 1){δ t C M r L:ℝ}(hδ:0 < δ)(hr:2*δ ≤ r)(hC:0 ≤ C)(hL:0 ≤ L)
    (hReg:FiniteStickyRegular P μ δ t C)(hBox:∀p∈P,p∈unitCube (k+m))(hQ:Q⊆P)(z:Param k)
    (hSlab:∀p∈Q,dist (coordinateProjection θ p) z ≤ r/4)
    (hHigh:∀p∈Q,M ≤ fiberCount P θ p δ 1)(hLow:∀p∈Q,(fiberCount P θ p r 1:ℝ) ≤ L):
    M*(projectionCoverCount δ (Q.image (coordinateProjection θ)):ℝ) ≤ 
      ((2*m+7:ℕ):ℝ)^k*((4*m+11:ℕ):ℝ)^(k+m)*5^k*L*C*(r/δ)^t:=by
  have hr0:0<r:=by linarith
  by_cases hQN:Q.Nonempty
  · obtain ⟨p0,hp0⟩:=hQN
    let W:=fiberCandidate P θ p0 r 1
    have hW:∀p∈Q,fiberCandidate P θ p δ 1⊆W:=by
      intro p hp q hq
      obtain ⟨hqP,hq1,hq2⟩:=fiberCandidate_mem.mp hq
      have H1:=dist_triangle (coordinateProjection θ q) (coordinateProjection θ p) (coordinateProjection θ p0)
      have H2:=dist_triangle (coordinateProjection θ p) z (coordinateProjection θ p0)
      have H3:dist z (coordinateProjection θ p0) ≤ r/4:=by rw [dist_comm];exact hSlab p0 hp0
      exact fiberCandidate_mem.mpr ⟨hqP,by linarith only [H1,H2,H3,hq1,hSlab p hp,hr],unit_right_dist hBox hqP (hQ hp0)⟩
    have hHighCount:=high_fiber_projection_count P Q W θ hθ hδ M hHigh hW
    have hWcoarse:projectionCoverCount r W ≤ (4*m+11)^(k+m)*5^k*fiberCount P θ p0 r 1:=
      low_fiber_slab_cover P W θ hθ p0 (by linarith) (fun _ h=> h)
    have hWcoarse':(projectionCoverCount r W:ℝ) ≤ ((4*m+11:ℕ):ℝ)^(k+m)*5^k*L:=
      (by exact_mod_cast hWcoarse : (projectionCoverCount r W:ℝ) ≤ ((4*m+11:ℕ):ℝ)^(k+m)*5^k*(fiberCount P θ p0 r 1:ℝ)).trans
        (mul_le_mul_of_nonneg_left (hLow p0 hp0) (by positivity))
    have hFine:=fine_cover_from_coarse_cells hδ hReg W fiberCandidate_subset le_rfl (show δ ≤ r by linarith)
    exact hHighCount.trans ((mul_le_mul_of_nonneg_left
      (hFine.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWcoarse' hC) (Real.rpow_nonneg (by positivity) _)))
      (by positivity)).trans_eq (by ring))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hQN]
    simp [projectionCoverCount]
    positivity

/-- Actual local mass upper bound (source (4.23) mechanism),
from a witnessed low local vertical count. Keeps both coarse
cover and fine Frostman mass factors explicitly. -/
theorem low_fiber_local_mass {k m:ℕ}(P W:Finset (Param (k+m)))(μ:Param (k+m)→ℝ)(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)
    (p:Param (k+m)){δ t C r R L:ℝ}(hδ:0 < δ)(hr:δ ≤ r)(hC:0 ≤ C)(hL:0 ≤ L)
    (hReg:FiniteStickyRegular P μ δ t C)(hW:W⊆fiberCandidate P θ p r R)
    (hLow:(fiberCount P θ p r R:ℝ) ≤ L):
    finiteMass W μ ≤ ((4*m+11:ℕ):ℝ)^(k+m)*5^k*L*C^2*δ^t*(r/δ)^t:=by
  have hr0:=hδ.trans_le hr
  have hP:W⊆P:=hW.trans fiberCandidate_subset
  have hM:=finite_regular_mass_cover hδ hReg W hP
  have hFine:=fine_cover_from_coarse_cells hδ hReg W hP le_rfl hr
  have hCoarse:=low_fiber_slab_cover P W θ hθ p (hδ.trans_le hr) hW
  have hCoarse':(projectionCoverCount r W:ℝ) ≤ ((4*m+11:ℕ):ℝ)^(k+m)*5^k*L:=
    (by exact_mod_cast hCoarse : (projectionCoverCount r W:ℝ) ≤ ((4*m+11:ℕ):ℝ)^(k+m)*5^k*(fiberCount P θ p r R:ℝ)).trans
      (mul_le_mul_of_nonneg_left hLow (by positivity))
  exact hM.trans ((mul_le_mul_of_nonneg_left (hFine.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCoarse' hC) (Real.rpow_nonneg (by positivity) _))) (by positivity)).trans_eq (by ring))

end
end R339.CSWZ

end

/-! ## R339.CSWZStickyScale -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma affine_cover_scale_bound {d:ℕ}{a r:ℝ}(ha:0 < a)(hr:0 < r)(c:Param d)(P:Finset (Param d)):
    projectionCoverCount (a*r) (P.image (affineGridMap a c)) ≤ (projectionCoverCount r P)*7^d:=by
  let g:=fun y:Param d=> gridIndex r (a⁻¹ • (y-c))
  have hG:∀x∈P,g (affineGridMap a c x)=gridIndex r x:=by
    intro x hx
    unfold g affineGridMap
    rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  have hEq:(P.image (affineGridMap a c)).image g=P.image (gridIndex r):=by
    ext u
    constructor
    · intro hu
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hu
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
      rw [hG x hx]
      exact Finset.mem_image_of_mem _ hx
    · intro hu
      obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hu
      exact Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hx,hG x hx⟩
  have hD:∀x∈P.image (affineGridMap a c),∀y∈P.image (affineGridMap a c),g x=g y→dist x y ≤ (2:ℕ)*(a*r):=by
    intro x hx y hy he
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    rw [hG p hp,hG q hq] at he
    have H:=same_gridIndex_dist hr he
    rw [affineGridMap_dist ha]
    push_cast
    exact (mul_le_mul_of_nonneg_left H ha.le).trans_eq (by ring)
  have H:=finite_cover_from_code (a*r) (mul_pos ha hr) (P.image (affineGridMap a c)) g 2 hD
  have hDE:(fun x y:Actual.Lattice d=> Classical.propDecidable (x=y))=(inferInstance:DecidableEq (Actual.Lattice d)):=Subsingleton.elim _ _
  rw [hDE,hEq] at H
  exact H

lemma affine_cover_scale_lower {d:ℕ}{a r:ℝ}(ha:0 < a)(hr:0 < r)(c:Param d)(P:Finset (Param d)):
    projectionCoverCount r P ≤ (projectionCoverCount (a*r) (P.image (affineGridMap a c)))*7^d:=by
  let c':Param d:=-a⁻¹ • c
  have H:=affine_cover_scale_bound (inv_pos.mpr ha) (mul_pos ha hr) c' (P.image (affineGridMap a c))
  have hInv:∀x:Param d,affineGridMap a⁻¹ c' (affineGridMap a c x)=x:=by
    intro x
    unfold affineGridMap c'
    rw [smul_add,smul_smul,inv_mul_cancel₀ ha.ne',one_smul,neg_smul,add_neg_cancel_right]
  rw [Finset.image_image] at H
  have hComp:affineGridMap a⁻¹ c' ∘ affineGridMap a c=id:=funext hInv
  rw [hComp,Finset.image_id,←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at H
  exact H

lemma finiteMass_affine_scale {d:ℕ}{a:ℝ}(ha:0 < a)(c:Param d)(P:Finset (Param d))(μ:Param d→ℝ)(t:ℝ):
    finiteMass (P.image (affineGridMap a c)) (fun x=> a^t*affineWeight a c μ x)=a^t*finiteMass P μ:=by
  unfold finiteMass
  rw [Finset.sum_image (affineGridMap_inj ha c).injOn,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [affineWeight_map ha]

lemma affine_closedPart_image {d:ℕ}{a R:ℝ}(ha:0 < a)(c x:Param d)(P:Finset (Param d)):
    closedPart (P.image (affineGridMap a c)) (affineGridMap a c x) (a*R)=(closedPart P x R).image (affineGridMap a c):=by
  ext y
  constructor
  · intro hy
    obtain ⟨hy,hD⟩:=closedPart_mem.mp hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hy
    rw [affineGridMap_dist ha] at hD
    exact Finset.mem_image.mpr ⟨p,closedPart_mem.mpr ⟨hp,le_of_mul_le_mul_left hD ha⟩,rfl⟩
  · intro hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hp,hD⟩:=closedPart_mem.mp hp
    exact closedPart_mem.mpr ⟨Finset.mem_image_of_mem _ hp,by rw [affineGridMap_dist ha];exact mul_le_mul_of_nonneg_left hD ha.le⟩

lemma finite_regular_restrict {d:ℕ}{P Q:Finset (Param d)}{μ:Param d→ℝ}{δ t C:ℝ}
    (hQ:Q⊆P)(H:FiniteStickyRegular P μ δ t C):FiniteStickyRegular Q μ δ t C:=by
  refine ⟨fun p hp=> H.1 p (hQ hp),?_,?_⟩
  · intro x r hr
    have hSub:closedPart Q x r⊆closedPart P x r:=fun p hp=> closedPart_mem.mpr ⟨hQ (closedPart_mem.mp hp).1,(closedPart_mem.mp hp).2⟩
    exact (finiteMass_mono hSub (fun p hp=> H.1 p (closedPart_mem.mp hp).1)).trans (H.2.1 x r hr)
  · intro x r R hr hR
    have hSub:closedPart Q x R⊆closedPart P x R:=fun p hp=> closedPart_mem.mpr ⟨hQ (closedPart_mem.mp hp).1,(closedPart_mem.mp hp).2⟩
    exact (by exact_mod_cast coverCount_mono r hSub : (projectionCoverCount r (closedPart Q x R):ℝ) ≤ projectionCoverCount r (closedPart P x R)).trans (H.2.2 x r R hr hR)

lemma finite_regular_coarsen {d:ℕ}{P:Finset (Param d)}{μ:Param d→ℝ}{δ δ' t C:ℝ}
    (h:δ ≤ δ')(H:FiniteStickyRegular P μ δ t C):FiniteStickyRegular P μ δ' t C:=
  ⟨H.1,fun x r hr=> H.2.1 x r (h.trans hr),fun x r R hr hR=> H.2.2 x r R (h.trans hr) hR⟩

theorem finite_regular_affine {d:ℕ}{P:Finset (Param d)}{μ:Param d→ℝ}{δ t C a:ℝ}(hδ:0 < δ)(ha:0 < a)(hC:0 ≤ C)
    (H:FiniteStickyRegular P μ δ t C)(c:Param d):
    FiniteStickyRegular (P.image (affineGridMap a c)) (fun x=> a^t*affineWeight a c μ x) (a*δ) t ((7:ℝ)^d*C):=by
  have hD:1 ≤ (7:ℝ)^d:=one_le_pow₀ (by norm_num)
  have hRep:∀x:Param d,∃q:Param d,affineGridMap a c q=x:=by
    intro x
    refine ⟨a⁻¹ • (x-c),?_⟩
    unfold affineGridMap
    rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul,sub_add_cancel]
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    change 0≤a^t*affineWeight a c μ (affineGridMap a c q)
    rw [affineWeight_map ha]
    exact mul_nonneg (Real.rpow_nonneg ha.le _) (H.1 q hq)
  · intro x r hr
    obtain ⟨q,rfl⟩:=hRep x
    let R:=r/a
    have hR:δ ≤ R:=(le_div_iff₀ ha).mpr (by simpa [mul_comm] using hr)
    have hE:a*R=r:=by unfold R;field_simp
    rw [←hE,affine_closedPart_image ha,finiteMass_affine_scale ha]
    calc
      _ ≤ a^t*(C*R^t):=mul_le_mul_of_nonneg_left (H.2.1 q R hR) (Real.rpow_nonneg ha.le _)
      _=C*(a*R)^t:=by rw [Real.mul_rpow ha.le (hδ.trans_le hR).le];ring
      _ ≤ ((7:ℝ)^d*C)*(a*R)^t:=mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hD hC) (Real.rpow_nonneg (mul_nonneg ha.le (hδ.trans_le hR).le) _)
  · intro x r R hr hR
    obtain ⟨q,rfl⟩:=hRep x
    let s:=r/a
    let S:=R/a
    have hs:δ ≤ s:=(le_div_iff₀ ha).mpr (by simpa [mul_comm] using hr)
    have hS:s ≤ S:=div_le_div_of_nonneg_right hR ha.le
    have hsE:a*s=r:=by unfold s;field_simp
    have hSE:a*S=R:=by unfold S;field_simp
    have Hc:=affine_cover_scale_bound ha (hδ.trans_le hs) c (closedPart P q S)
    rw [←hsE,←hSE,affine_closedPart_image ha]
    calc
      _ ≤ (projectionCoverCount s (closedPart P q S):ℝ)*(7:ℝ)^d:=by exact_mod_cast Hc
      _ ≤ C*(S/s)^t*(7:ℝ)^d:=mul_le_mul_of_nonneg_right (H.2.2 q s S hs hS) (by positivity)
      _=((7:ℝ)^d*C)*(a*S/(a*s))^t:=by rw [mul_div_mul_left _ _ ha.ne'];ring

lemma right_affine_map {k m:ℕ}(a:ℝ)(c x:Param (k+m)):
    (rightCoord (affineGridMap a c x):Param m)=affineGridMap a (rightCoord c) (rightCoord x):=rfl

lemma projection_affine_map {k m:ℕ}(a:ℝ)(c x:Param (k+m))(θ:Param (k*m)):
    coordinateProjection θ (affineGridMap a c x)=affineGridMap a (coordinateProjection θ c) (coordinateProjection θ x):=by
  unfold affineGridMap
  rw [coordinateProjection_add,coordinateProjection_smul]

lemma affine_fiberCandidate_image {k m:ℕ}{a:ℝ}(ha:0 < a)(P:Finset (Param (k+m)))(θ:Param (k*m))(c p:Param (k+m))(r R:ℝ):
    fiberCandidate (P.image (affineGridMap a c)) θ (affineGridMap a c p) (a*r) (a*R)=
    (fiberCandidate P θ p r R).image (affineGridMap a c):=by
  ext y
  constructor
  · intro hy
    obtain ⟨hy,h1,h2⟩:=fiberCandidate_mem.mp hy
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    simp_rw [projection_affine_map,affineGridMap_dist ha] at h1
    simp_rw [right_affine_map,affineGridMap_dist ha] at h2
    exact Finset.mem_image.mpr ⟨q,fiberCandidate_mem.mpr ⟨hq,le_of_mul_le_mul_left h1 ha,le_of_mul_le_mul_left h2 ha⟩,rfl⟩
  · intro hy
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hq,h1,h2⟩:=fiberCandidate_mem.mp hq
    refine fiberCandidate_mem.mpr ⟨Finset.mem_image_of_mem _ hq,?_,?_⟩
    · simp_rw [projection_affine_map,affineGridMap_dist ha]
      exact mul_le_mul_of_nonneg_left h1 ha.le
    · simp_rw [right_affine_map,affineGridMap_dist ha]
      exact mul_le_mul_of_nonneg_left h2 ha.le

lemma affine_fiberCount_lower {k m:ℕ}{a r:ℝ}(ha:0 < a)(hr:0 < r)(P:Finset (Param (k+m)))(θ:Param (k*m))(c p:Param (k+m))(R:ℝ):
    fiberCount P θ p r R ≤ fiberCount (P.image (affineGridMap a c)) θ (affineGridMap a c p) (a*r) (a*R)*7^m:=by
  let Q:=(fiberCandidate P θ p r R).image (rightCoord (k:=k) (m:=m))
  have H:=affine_cover_scale_lower ha hr (rightCoord c:Param m) Q
  unfold fiberCount fiberCode
  rw [affine_fiberCandidate_image ha,Finset.image_image]
  unfold Q projectionCoverCount at H
  simp_rw [Finset.image_image] at H
  simpa only [Function.comp_def,right_affine_map] using H

end
end R339.CSWZ

end
