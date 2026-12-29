module
public import R532.ActualRWTubeletMultiplicity

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def rwUnlocalPoint (W:ℕ)(Q p:ℤ×ℤ):ℤ×ℤ:=
  (p.1+(W:ℤ)*Q.1,p.2+(W:ℤ)*Q.2)

theorem rwLocalPoint_leftInv (W:ℕ)(Q p:ℤ×ℤ):
    rwUnlocalPoint W Q (rwLocalPoint W Q p)=p:=by
  apply Prod.ext <;> dsimp[rwUnlocalPoint,rwLocalPoint] <;> omega

theorem rwLocalPoint_rightInv (W:ℕ)(Q p:ℤ×ℤ):
    rwLocalPoint W Q (rwUnlocalPoint W Q p)=p:=by
  apply Prod.ext <;> dsimp[rwUnlocalPoint,rwLocalPoint] <;> omega

theorem rwLocalPoint_parent {V:ℕ}(hV:0<V)(K:ℕ)(Q p:ℤ×ℤ):
    rwParent V (rwLocalPoint (V*K) Q p)=rwLocalPoint K Q (rwParent V p):=by
  have hV':(V:ℤ)≠0:=by exact_mod_cast hV.ne'
  have H(a q:ℤ):(a-((V*K:ℕ):ℤ)*q)/(V:ℤ)=a/(V:ℤ)-(K:ℤ)*q:=by
    push_cast
    rw [show (V:ℤ)*(K:ℤ)*q=((K:ℤ)*q)*(V:ℤ) by ring]
    exact Int.sub_mul_ediv_right _ _ hV'
  exact Prod.ext (H p.1 Q.1) (H p.2 Q.2)

def rwLocalCellMap (c:ℝ)(Q:ℤ×ℤ)(x:ℝ×ℝ):ℝ×ℝ:=
  (c*x.1-Q.1,c*x.2-Q.2)

theorem rwLocalCell_transform {δ c:ℝ}(hδ:0<δ)(hc:0<c){W:ℕ}(hW:(W:ℝ)*(c*δ)=1)
    (Q p:ℤ×ℤ):
    rwLocalCellMap c Q '' rwCell δ p=rwCell (c*δ) (rwLocalPoint W Q p):=by
  have H(a q:ℤ):(c*δ)*((a-(W:ℤ)*q:ℤ):ℝ)=c*(δ*a)-q:=by
    push_cast
    nlinarith only [congrArg (fun x:ℝ=>(q:ℝ)*x) hW]
  have H'(a q:ℤ):(c*δ)*(((a-(W:ℤ)*q:ℤ):ℝ)+1)=c*(δ*((a:ℝ)+1))-q:=by
    rw [mul_add,mul_one,H]
    ring
  have hI(a q:ℤ)(x:ℝ):
      x∈Ico (δ*a) (δ*((a:ℝ)+1))↔c*x-q∈Ico ((c*δ)*((a-(W:ℤ)*q:ℤ):ℝ)) ((c*δ)*(((a-(W:ℤ)*q:ℤ):ℝ)+1)):=by
    rw [H,H']
    constructor
    · intro h
      exact ⟨by linarith only [mul_le_mul_of_nonneg_left h.1 hc.le],
        by linarith only [mul_lt_mul_of_pos_left h.2 hc]⟩
    · intro h
      exact ⟨le_of_mul_le_mul_left (by linarith only [h.1]) hc,
        lt_of_mul_lt_mul_left (by linarith only [h.2]) hc.le⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨(hI p.1 Q.1 y.1).1 hy.1,(hI p.2 Q.2 y.2).1 hy.2⟩
  · intro hx
    let y:ℝ×ℝ:=((x.1+Q.1)/c,(x.2+Q.2)/c)
    have he:rwLocalCellMap c Q y=x:=by
      apply Prod.ext <;> dsimp[rwLocalCellMap,y] <;> field_simp [hc.ne'] <;> ring
    refine ⟨y,?_,he⟩
    rw [←he] at hx
    exact ⟨(hI p.1 Q.1 y.1).2 hx.1,(hI p.2 Q.2 y.2).2 hx.2⟩

theorem rwLocalCell_dist {c:ℝ}(hc:0<c)(Q:ℤ×ℤ)(x y:ℝ×ℝ):
    dist (rwComplexPoint (rwLocalCellMap c Q x)) (rwComplexPoint (rwLocalCellMap c Q y))=
      c*dist (rwComplexPoint x) (rwComplexPoint y):=by
  have he:rwComplexPoint (rwLocalCellMap c Q x)-rwComplexPoint (rwLocalCellMap c Q y)=
    (c:ℂ)*(rwComplexPoint x-rwComplexPoint y):=by
    apply Complex.ext <;> simp [rwComplexPoint,rwLocalCellMap,Complex.mul_re,Complex.mul_im] <;> ring
  rw [dist_eq_norm,dist_eq_norm,he,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le]

def rwLocalPointSet (W:ℕ)(P:Finset (ℤ×ℤ))(Q:ℤ×ℤ):Finset (ℤ×ℤ):=
  (P.filter (fun p=>rwParent W p=Q)).image (rwLocalPoint W Q)

def rwLocalWeight (W:ℕ)(Q:ℤ×ℤ)(v:ℤ×ℤ→ℝ)(p:ℤ×ℤ):ℝ:=
  v (rwUnlocalPoint W Q p)

theorem rwLocalPointSet_total (W:ℕ)(P:Finset (ℤ×ℤ))(Q:ℤ×ℤ)(v:ℤ×ℤ→ℝ):
    rwWeightTotal (rwLocalPointSet W P Q) (rwLocalWeight W Q v)=rwWeightedParentMass P v W Q:=by
  unfold rwWeightTotal rwLocalPointSet rwWeightedParentMass
  rw [Finset.sum_image (rwLocalPoint_injective W Q).injOn]
  simp only [rwLocalWeight,rwLocalPoint_leftInv]

theorem rwLocalPointSet_parent_mass {V:ℕ}(hV:0<V)(K:ℕ)(P:Finset (ℤ×ℤ))(Q r:ℤ×ℤ)
    (v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p):
    rwWeightedParentMass (rwLocalPointSet (V*K) P Q) (rwLocalWeight (V*K) Q v) V r ≤
      rwWeightedParentMass P v V (rwUnlocalPoint K Q r):=by
  unfold rwWeightedParentMass rwLocalPointSet
  rw [Finset.filter_image]
  rw [Finset.sum_image (rwLocalPoint_injective (V*K) Q).injOn]
  simp only [rwLocalWeight,rwLocalPoint_leftInv,rwLocalPoint_parent hV]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hpQ,hpR⟩:=Finset.mem_filter.mp hp
    have he:=congrArg (rwUnlocalPoint K Q) hpR
    rw [rwLocalPoint_leftInv] at he
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpQ).1,he⟩
  · intro p hp _;exact hv p (Finset.mem_filter.mp hp).1

theorem rwLocalPointSet_separated {δ Δ c:ℝ}(hδ:0<δ)(hΔ:0<Δ)(hc:0<c)
    {V K:ℕ}(hV:0<V)(hK:(K:ℝ)*(c*Δ)=1)(P:Finset (ℤ×ℤ))(Q:ℤ×ℤ)
    (hSep:rwCoarseSeparated P Δ V):
    rwCoarseSeparated (rwLocalPointSet (V*K) P Q) (c*Δ) V:=by
  intro p hp q hq hpq x hx y hy
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hq
  obtain ⟨a₀,ha₀,rfl⟩:=Finset.mem_image.mp ha
  obtain ⟨b₀,hb₀,rfl⟩:=Finset.mem_image.mp hb
  simp only [rwLocalPoint_parent hV K Q] at hpq hx hy
  rw [←rwLocalCell_transform hΔ hc hK Q (rwParent V a₀)] at hx
  rw [←rwLocalCell_transform hΔ hc hK Q (rwParent V b₀)] at hy
  obtain ⟨x₀,hx₀,rfl⟩:=hx
  obtain ⟨y₀,hy₀,rfl⟩:=hy
  rw [rwLocalCell_dist hc]
  exact mul_le_mul_of_nonneg_left (hSep _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha₀).1)
    _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hb₀).1) (fun h=>hpq (congrArg (rwLocalPoint K Q) h))
    _ hx₀ _ hy₀) hc.le

end
end R532
