module

public import R17.ActualGridMeshReverse
public import R17.GridPacketWitness
public import R17.MarkovGradient
public import R17.PrefixGlobalReceiver
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import R17.PotentialKernelBounds

/-! ## R17.ActualLocalCosts -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

def coordinateLocalCharge {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):ℝ:=
  ∑i:Fin d,directionalLocalCharge hg hgc (EuclideanSpace.single i 1) hs M k S

lemma coordinateLocalCharge_nonneg {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):
    0 ≤ coordinateLocalCharge hg hgc hs M k S:=
  sum_nonneg fun i _=>directionalLocalCharge_nonneg hg hgc _ hs M k S

theorem coordinatePacketCost_bound {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ)):
    coordinatePacketCost hg hgc hs M k S ≤
      (d:ℝ)*(∑q∈S,gridMass (physicalScale s₀ k) q.1 (gradient g))+
        coordinateLocalCharge hg hgc hs M k S:=by
  unfold coordinatePacketCost coordinateLocalCharge
  let A:=∑q∈S,gridMass (physicalScale s₀ k) q.1 (gradient g)
  let C:=fun i:Fin d=>directionalLocalCharge hg hgc (EuclideanSpace.single i 1) hs M k S
  change _≤(d:ℝ)*A+∑i,C i
  have H:∀i:Fin d,(∑j:GridPacketIndex d M k,errorCost (localErrorWitness
      (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable :
      Measurable (fun y=>fderiv ℝ g y (EuclideanSpace.single i 1)))
      (scalar_directional_integrable hg hgc (EuclideanSpace.single i 1)) hs M k S (fun _=>false) j))≤ A+C i:=by
    intro i
    refine (localPacketCost_sum (((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable)
      (scalar_directional_integrable hg hgc (EuclideanSpace.single i 1)) hs M k S (fun _=>false)).trans ?_
    have he:S.filter (fun q=>(fun _:LatticeIndex d M=>false) q=false)=S:=by ext q;simp
    rw [he]
    apply add_le_add_left
    unfold A
    apply sum_le_sum
    intro q _
    have H:=directionalResidual_norm_bound hg hgc (EuclideanSpace.single i 1) hs M k q hbox
    simpa [EuclideanSpace.single, PiLp.norm_single] using H
  refine (sum_le_sum fun i _=>H i).trans_eq ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

lemma coordinate_gradient_eq (g:X d→ℝ) (x:X d) (i:Fin d):
    gradient g x i=fderiv ℝ g x (EuclideanSpace.single i 1):=by
  rw [←gradient_directional_inner,InnerProductSpace.toDual_apply_apply,EuclideanSpace.inner_single_left]
  simp

/-- Actual full gradient L1 convolution estimate in the true local
receiver, after summing its coordinate directional cancellation. -/
theorem grid_bump_gradient_L1 {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ))
    {Q U:Set (X d)} (hQ:MeasurableSet Q)
    (hpart:∀y∈U,∑q∈S,tensorHat (physicalScale s₀ k) q.1 y=1)
    (hball:∀x∈Q,ball x (physicalScale s₀ k)⊆U):
    (∫⁻x in Q,ENNReal.ofReal ‖gradient (bumpAverage (physicalScale s₀ k) g) x‖ ∂volume)≤
      ENNReal.ofReal (actualBumpCostConstant d*
      ((d:ℝ)*(∑q∈S,gridMass (physicalScale s₀ k) q.1 (gradient g))+coordinateLocalCharge hg hgc hs M k S)):=by
  let F:=bumpAverage (physicalScale s₀ k) g
  let a:=∑q∈S,gridMass (physicalScale s₀ k) q.1 (gradient g)
  let D:=fun i:Fin d=>directionalLocalCharge hg hgc (EuclideanSpace.single i 1) hs M k S
  have ha:0 ≤ a:=sum_nonneg fun q _=>gridMass_nonneg _ _ _
  have hD:∀i,0 ≤ D i:=fun i=>directionalLocalCharge_nonneg hg hgc _ hs M k S
  have H:∀x,ENNReal.ofReal ‖gradient F x‖≤∑i:Fin d,ENNReal.ofReal |fderiv ℝ F x (EuclideanSpace.single i 1)|:=by
    intro x
    rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    refine (euclidean_norm_le_coord_sum _).trans_eq ?_
    simp_rw [coordinate_gradient_eq]
  refine (lintegral_mono H).trans ?_
  rw [lintegral_finsetSum univ (fun i _=>(measurable_fderiv_apply_const ℝ F (EuclideanSpace.single i 1)).abs.ennreal_ofReal)]
  have H1:∀i:Fin d,(∫⁻x in Q,ENNReal.ofReal |fderiv ℝ F x (EuclideanSpace.single i 1)| ∂volume)≤
      ENNReal.ofReal (actualBumpCostConstant d*(a+D i)):=by
    intro i
    simpa [F,a,D,directionalLocalCharge,EuclideanSpace.single, PiLp.norm_single] using
      grid_bump_directional_L1 hg hgc (EuclideanSpace.single i 1) hs M k S hbox hQ hpart hball
  refine (sum_le_sum fun i _=>H1 i).trans_eq ?_
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (actualBumpCostConstant_nonneg d) (add_nonneg ha (hD i))),←mul_sum]
  congr 2
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

end
end R17

end

/-! ## R17.ActualSpatialWeights -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma spatialMarginals_measurable (P:ℕ→I→I→X d→ℝ) (u:I→ℝ)
    (hm:∀l i j,Measurable (P l i j)):∀k i,Measurable (fun x=>marginals (fun l a b=>P l a b x) u k i):=by
  intro k
  induction k with
  | zero=>intro i;exact measurable_const
  | succ k ih=>
    intro i
    change Measurable (fun x=>∑j,marginals (fun l a b=>P l a b x) u k j*P k j i x)
    exact Finset.measurable_sum _ (fun j _=>(ih j).mul (hm k j i))

lemma gridLabelMarginal_measurable (s:ℕ→ℝ) (hs:∀k,0< s k) (τ:ℝ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (k:ℕ) (n:I):Measurable (gridLabelMarginal s τ z₀ lab Θ ν u k n):=by
  apply spatialMarginals_measurable
  intro l i j
  obtain ⟨K,hK⟩:=gridMixedRow_lipschitz (hs l) τ z₀ lab (Θ l) (ν l) l i j
  exact hK.continuous.measurable

lemma gridMixedRate_measurable (s:ℝ) (hs:0< s) (τ:ℝ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:LatticeIndex d M→X d) (k:ℕ) (i:I):
    Measurable (fun x=>gridMixedRate s τ z₀ lab Θ k x i):=by
  unfold gridMixedRate
  split_ifs
  · exact measurable_const
  · unfold gridReplacementRate replacementRate
    apply Finset.measurable_sum
    intro q _
    obtain ⟨K,hK⟩:=paddedHat_lipschitz hs z₀ q
    exact hK.continuous.measurable.mul measurable_const

lemma gridExpectedCost_measurable (s:ℕ→ℝ) (hs:∀k,0< s k) (τ:ℝ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (k:ℕ):
    Measurable (gridExpectedCost s τ z₀ lab Θ ν u k):=by
  unfold gridExpectedCost gridMixedCost
  apply Finset.measurable_sum
  intro i _
  apply Measurable.mul
  · apply spatialMarginals_measurable
    intro l i j
    obtain ⟨K,hK⟩:=gridMixedRow_lipschitz (hs l) τ z₀ lab (Θ l) (ν l) l i j
    exact hK.continuous.measurable
  · apply (gridMixedRate_measurable (s k) (hs k) τ z₀ lab (Θ k) k i).add
    apply measurable_const.mul
    exact Finset.measurable_sum _ (fun j _=>(measurable_fderiv ℝ _).norm)

def gridSpatialWeight (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (k:ℕ) (x:X d):ℝ:=
  pastDecay (fun l=>gridExpectedCost s τ z₀ lab Θ ν u l x) (k+1)

lemma gridSpatialWeight_measurable (s:ℕ→ℝ) (hs:∀k,0< s k) (τ:ℝ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (k:ℕ):
    Measurable (gridSpatialWeight s τ z₀ lab Θ ν u k):=by
  unfold gridSpatialWeight
  simp_rw [pastDecay_sum_formula]
  exact Finset.measurable_sum _ (fun l _=>measurable_const.mul (gridExpectedCost_measurable s hs τ z₀ lab Θ ν u l))

lemma gridSpatialWeight_nonneg (s:ℕ→ℝ) (hs:∀k,0< s k) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:I→ℝ) (hu:∀i,0≤ u i) (k:ℕ) (x:X d):
    0 ≤ gridSpatialWeight s τ z₀ lab Θ ν u k x:=
  pastDecay_nonneg _ (fun l=>gridExpectedCost_nonneg s hs hτ z₀ lab Θ ν u hu l x) _

lemma gridReceiverSup_nonneg (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M) (j:ℕ):
    0 ≤ gridReceiverSup s τ z₀ lab Θ ν u N k q j:=by
  unfold gridReceiverSup
  apply le_csSup
  · refine ⟨rowCap d,?_⟩
    intro v hv
    rcases Set.mem_insert_iff.mp hv with rfl|⟨y,hy,rfl⟩
    · unfold rowCap;positivity
    · exact min_le_left _ _
  · exact Set.mem_insert _ _

lemma spatialReceiverCharge_nonneg (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (N k:ℕ) (q:LatticeIndex d M):
    0 ≤ spatialReceiverCharge s τ z₀ lab Θ ν u N k q:=
  pastDecay_nonneg _ (gridReceiverSup_nonneg s τ z₀ lab Θ ν u N k q) _

/-- The actual geometric derivative/start weight is controlled on each
valid mesh receiver simultaneously by the uniform cap and by each true
neighboring receiver sup, with the correct a.e. differentiability guard. -/
theorem gridSpatialWeight_local (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (N k:ℕ) (hk:k≤ N) {B:ℝ} (hd:0< d) (hpad:B+4*s k< s k*(M:ℝ))
    {p:LatticeIndex d M} (hp:p∈validMeshCells (s k) B) (j:Subcell d):
    ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter (s k) p j) (s k)),
      gridSpatialWeight s τ z₀ lab Θ ν u k x≤2*rowCap d ∧
        ∀q∈gridNeighborhood 5 p,gridSpatialWeight s τ z₀ lab Θ ν u k x ≤ spatialReceiverCharge s τ z₀ lab Θ ν u N k q:=by
  have Hgood:=gridGoodPoint_ae s hs z₀ N
  filter_upwards [ae_restrict_of_ae Hgood,ae_restrict_mem measurableSet_closedBall] with x hdiff hx
  have hxin:∀l≤ k,∀i,|x i| < s l*(M:ℝ):=by
    intro l hl i
    have h1:=meshBall_coordinate_near (hs k) hd p j hx i
    have hp':gridCenter (s k) p.1∈coordinateBox d (B+2*s k):=(mem_filter.mp hp).2
    have h2:=abs_sub_le (x i) (gridCenter (s k) p.1 i) 0
    rw [sub_zero,sub_zero] at h2
    have H:|x i|< s k*(M:ℝ):=by linarith only [h1,h2,hp' i,hpad]
    exact H.trans_le (mul_le_mul_of_nonneg_right (halvingScale_mono s hs hhalf hl) (Nat.cast_nonneg _))
  have hcap:∀l≤ k,gridExpectedCost s τ z₀ lab Θ ν u l x ≤ rowCap d:=fun l hl=>
    gridExpectedCost_cap s hs hτ z₀ lab Θ ν u hu hum l x (hxin l hl) (hdiff l (hl.trans hk))
  constructor
  · let c:=fun l=>if l≤ k then gridExpectedCost s τ z₀ lab Θ ν u l x else 0
    have hc:∀l,c l ≤ rowCap d:=by
      intro l
      unfold c
      split_ifs with h
      · exact hcap l h
      · unfold rowCap;positivity
    have H:=pastDecay_le c (by unfold rowCap;positivity) hc (k+1)
    unfold gridSpatialWeight
    rw [pastDecay_sum_formula] at H ⊢
    refine H.trans' (le_of_eq ?_)
    apply sum_congr rfl
    intro l hl
    have h:l≤ k:=by have H:=mem_range.mp hl;omega
    simp [c,h]
  · intro q hq
    unfold gridSpatialWeight spatialReceiverCharge
    rw [pastDecay_sum_formula,pastDecay_sum_formula]
    apply sum_le_sum
    intro l hl
    have hh:l≤ k:=by have H:=mem_range.mp hl;omega
    exact mul_le_mul_of_nonneg_left
      (gridReceiverSup_ge s τ z₀ lab Θ ν u N k q l (validMesh_receiverCube (hs k) hd hq j hx) hdiff (hcap l hh))
      (by positivity)

end
end R17

end

/-! ## R17.ActualDyadicLocalOscillation -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d M:ℕ} [Nonempty (Fin d)]

lemma finerSample_measurable (G H W:ℕ→X d→ℝ) (N k:ℕ)
    (hG:∀l,Measurable (G l)) (hH:∀l,Measurable (H l)) (hW:∀l,Measurable (W l)):
    ∀i,Measurable (finerSample G H W N k i):=by
  intro i
  unfold finerSample
  split_ifs <;> first | exact hG _ | exact hH _ | exact hW _

lemma finerSample_integrable (G H W:ℕ→X d→ℝ) (N k:ℕ)
    (hG:∀l,Integrable (G l) volume) (hH:∀l,Integrable (H l) volume) (hW:∀l,Integrable (W l) volume):
    ∀i,Integrable (finerSample G H W N k i) volume:=by
  intro i
  unfold finerSample
  split_ifs <;> first | exact hG _ | exact hH _ | exact hW _

lemma finerDiameter_empty (G H W:ℕ→X d→ℝ) {N k:ℕ} (hk:N< k):
    finerDiameter G H W N k=0:=by
  have he:N+1-k=0:=by omega
  unfold finerDiameter finiteSampleDiameter
  funext x
  letI:IsEmpty (Fin (N+1-k)):=⟨fun i=>by have H:=i.isLt;omega⟩
  rw [Set.range_eq_empty]
  simp

lemma finerDiameter_measurable (G H W:ℕ→X d→ℝ) (N k:ℕ)
    (hG:∀l,Measurable (G l)) (hH:∀l,Measurable (H l)) (hW:∀l,Measurable (W l)):
    Measurable (finerDiameter G H W N k):=by
  by_cases hk:k≤ N
  · letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
    exact sampleDiameter_measurable (finerSample_measurable G H W N k hG hH hW)
  · rw [finerDiameter_empty G H W (by omega)]
    exact measurable_const

lemma finerDiameter_nonneg (G H W:ℕ→X d→ℝ) (N k:ℕ) (x:X d):
    0 ≤ finerDiameter G H W N k x:=by
  by_cases hk:k≤ N
  · letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
    exact finiteSampleDiameter_nonneg _ x
  · rw [finerDiameter_empty G H W (by omega)]
    rfl

lemma finerDiameter_integrable (G H W:ℕ→X d→ℝ) (N k:ℕ)
    (hG:∀l,Measurable (G l)) (hH:∀l,Measurable (H l)) (hW:∀l,Measurable (W l))
    (hGi:∀l,Integrable (G l) volume) (hHi:∀l,Integrable (H l) volume) (hWi:∀l,Integrable (W l) volume):
    Integrable (finerDiameter G H W N k) volume:=by
  by_cases hk:k≤ N
  · letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
    exact finiteSampleDiameter_integrable (finerSample_measurable G H W N k hG hH hW)
      (finerSample_integrable G H W N k hGi hHi hWi)
  · rw [finerDiameter_empty G H W (by omega)]
    exact integrable_zero _ _ _

/-- If every actual finer sample is zero at x the diameter is exactly
zero, not merely an upper bound involving the number of samples. -/
lemma finerDiameter_eq_zero (G H W:ℕ→X d→ℝ) (N k:ℕ) (x:X d)
    (h:∀l,k≤ l→l≤ N→G l x=0∧H l x=0∧W l x=0):
    finerDiameter G H W N k x=0:=by
  by_cases hk:k≤ N
  · letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
    apply le_antisymm _ (finerDiameter_nonneg _ _ _ _ _ _)
    refine (finiteSampleDiameter_le (c:=0) (M:=0) (x:=x) ?_).trans_eq (by norm_num)
    intro i
    have hi:k+i.1.val≤ N:=by have H:=i.1.isLt;omega
    have H:=h (k+i.1.val) (by omega) hi
    unfold finerSample
    split_ifs <;> simp_all
  · rw [finerDiameter_empty G H W (by omega)]
    rfl

def dyadicOscillationDensity (s₀:ℝ) (N:ℕ) (L α:ℝ) (g:X d→ℝ) (k:ℕ) (x:X d):ℝ:=
  ‖gradient (dyadicH s₀ N g k) x‖+
    finerDiameter (dyadicG s₀ N L α g) (dyadicH s₀ N g) (dyadicW s₀ N L α g) N k x/(forwardScale s₀ N k)

lemma dyadicOscillationDensity_nonneg {s₀:ℝ} (hs:0< s₀) (N:ℕ) (L α:ℝ) (g:X d→ℝ) (k:ℕ) (x:X d):
    0 ≤ dyadicOscillationDensity s₀ N L α g k x:=
  add_nonneg (norm_nonneg _) (div_nonneg (finerDiameter_nonneg _ _ _ _ _ _) (forwardScale_pos hs N k).le)

lemma dyadicOscillationDensity_measurable {s₀ L α:ℝ} (hs:0< s₀) (hLp:0< L) (hα:0≤α)
    (N:ℕ) {g:X d→ℝ} {K:ℝ≥0} (hG:LipschitzWith K g) (hgc:HasCompactSupport g) (k:ℕ):
    Measurable (dyadicOscillationDensity s₀ N L α g k):=by
  unfold dyadicOscillationDensity
  apply Measurable.add
  · exact ((InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)).norm
  · apply Measurable.div_const
    exact finerDiameter_measurable _ _ _ _ _
      (fun l=>(signedBand_lipschitz hG isCompact_Icc (dyadicBand_nonempty hs hLp N l) hα).continuous.measurable)
      (fun l=>(bumpAverage_lipschitz _ hG hgc).continuous.measurable)
      (fun l=>(signedBand_lipschitz hG isCompact_singleton (singleton_nonempty _) hα).continuous.measurable)

/-- All finer actual sampled balls and bump supports stay inside the
same physical padded receiver envelope. -/
lemma dyadicOscillationDensity_support {s₀ L A α:ℝ} (hs:0< s₀) (hLp:0< L)
    (hL:2*A+4≤ L) (hα:0≤α) (ha:α≤ A)
    (N:ℕ) {g:X d→ℝ} (hg:Continuous g) {B:ℝ} (hS:Function.support g⊆coordinateBox d B)
    (k:ℕ):
    Function.support (dyadicOscillationDensity s₀ N L α g k)⊆coordinateBox d (B+forwardScale s₀ N k):=by
  intro x hx
  by_contra hbad
  have hH:gradient (dyadicH s₀ N g k) x=0:=by
    by_contra hn
    exact hbad (coordinateBox_bound_gradient (bumpAverage_coordinate_support
      (r:=forwardScale s₀ N k) (s:=forwardScale s₀ N k) hS (forwardScale_pos hs N k).le le_rfl) hn)
  have hD:finerDiameter (dyadicG s₀ N L α g) (dyadicH s₀ N g) (dyadicW s₀ N L α g) N k x=0:=by
    apply finerDiameter_eq_zero
    intro l hkl hlN
    have hm:=halvingScale_mono (forwardScale s₀ N) (forwardScale_pos hs N) (forwardScale_half s₀ N) hkl
    have H:∀r∈dyadicBand s₀ N L l,0< r∧r≤2*forwardScale s₀ N k/L:=by
      intro r hr
      refine ⟨(dyadicRadius_pos hs hLp N l).trans_le hr.1,hr.2.trans ?_⟩
      change 2*(forwardScale s₀ N l/L)≤2*forwardScale s₀ N k/L
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hLp.le) (by norm_num:(0:ℝ)≤2)).trans_eq (by ring)
    have H':∀r∈({2*dyadicRadius s₀ N L l}:Set ℝ),0< r∧r≤2*forwardScale s₀ N k/L:=by
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      apply H
      exact ⟨by linarith [dyadicRadius_pos hs hLp N l],le_rfl⟩
    refine ⟨?_,?_,?_⟩
    · apply not_not.mp
      intro hn
      exact hbad (signedBand_coordinate_support hg hS hα ha hLp hL (forwardScale_pos hs N k) isCompact_Icc
        (dyadicBand_nonempty hs hLp N l) H hn)
    · apply not_not.mp
      intro hn
      exact hbad (bumpAverage_coordinate_support hS (forwardScale_pos hs N l).le hm hn)
    · apply not_not.mp
      intro hn
      exact hbad (signedBand_coordinate_support hg hS hα ha hLp hL (forwardScale_pos hs N k) isCompact_singleton
        (singleton_nonempty _) H' hn)
  exact hx (by simp [dyadicOscillationDensity,hH,hD])

def localOscillationRealConstant (d:ℕ) (A:ℝ):ℝ:=
  actualBumpCostConstant d+(gridOscillationConstant d A 6).toReal

lemma localOscillationRealConstant_nonneg (d:ℕ) (A:ℝ):
    0 ≤ localOscillationRealConstant d A:=add_nonneg (actualBumpCostConstant_nonneg d) ENNReal.toReal_nonneg

/-- Complete actual source (5.5), both gradient H and oscillation v,
on every valid physical mesh subcell, uniformly over the aperture. -/
theorem dyadicOscillation_local_cost {s₀ L A α:ℝ} (hs:0< s₀) (hLp:0< L)
    (hL:2*A+4≤ L) (hα:0≤α) (ha:α≤ A) (hd:0< d) (N k:ℕ) (hk:k≤ N)
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (hLip:LipschitzWith K g)
    (hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ)) {B:ℝ}
    (hpad:B+8*forwardScale s₀ N k< forwardScale s₀ N k*(M:ℝ))
    {p:LatticeIndex d M} (hp:p∈validMeshCells (forwardScale s₀ N k) B) (j:Subcell d):
    let s:=forwardScale s₀ N k
    let l:=N-k
    let S:=gridNeighborhood 5 p
    (∫⁻x in closedBall (subcellCenter s p j) s,ENNReal.ofReal (dyadicOscillationDensity s₀ N L α g k x) ∂volume)≤
       ENNReal.ofReal (localOscillationRealConstant d A*
         (coordinateLocalCharge hg hgc hs M l S+(d:ℝ)*∑q∈S,forwardMass s₀ N (gradient g) k q)):=by
  let s:=forwardScale s₀ N k
  let l:=N-k
  let S:=gridNeighborhood 5 p
  let c:=subcellCenter s p j
  let Q:=closedBall c s
  let U:=closedBall c (3*s)
  have hscale:s=physicalScale s₀ l:=forwardScale_physical s₀ hk
  have hs':0< s:=forwardScale_pos hs N k
  have hpart:∀x∈U,∑q∈S,tensorHat s q.1 x=1:=validMesh_local_partition hs' hd hpad hp j
  have hball:∀x∈Q,ball x s⊆U:=by
    intro x hx z hz
    have H:=dist_triangle z x c
    change dist x c≤ s at hx
    change dist z x< s at hz
    change dist z c≤3*s
    linarith
  have hcenter:∀q∈S,∀i,|gridCenter s q.1 i-c i|≤6*s:=fun q hq=>validMesh_neighborhood_center hs' hd hq j
  let D:=coordinateLocalCharge hg hgc hs M l S
  let m:=∑q∈S,forwardMass s₀ N (gradient g) k q
  have hD:0≤ D:=coordinateLocalCharge_nonneg hg hgc hs M l S
  have hm:0 ≤ m:=sum_nonneg fun q _=>gridMass_nonneg _ _ _
  have H1:=grid_bump_gradient_L1 hg hgc hs M l S hbox (Q:=Q) (U:=U)
      measurableSet_closedBall (by simpa only [←hscale] using hpart) (by simpa only [←hscale] using hball)
  have H1':(∫⁻x in Q,ENNReal.ofReal ‖gradient (dyadicH s₀ N g k) x‖ ∂volume)≤
      ENNReal.ofReal (actualBumpCostConstant d*(D+(d:ℝ)*m)):=by
    rw [dyadicH,forwardScale_physical s₀ hk]
    simpa [D,m,forwardMass,l,add_comm] using H1
  letI:Nonempty (Fin (N+1-k)):=⟨⟨0,by omega⟩⟩
  let F:=finerSample (dyadicG s₀ N L α g) (dyadicH s₀ N g) (dyadicW s₀ N L α g) N k
  have hFm:∀i,Measurable (F i):=finerSample_measurable _ _ _ _ _
      (fun l=>(signedBand_lipschitz hLip isCompact_Icc (dyadicBand_nonempty hs hLp N l) hα).continuous.measurable)
      (fun l=>(bumpAverage_lipschitz _ hLip hgc).continuous.measurable)
      (fun l=>(signedBand_lipschitz hLip isCompact_singleton (singleton_nonempty _) hα).continuous.measurable)
  have hFam:∀i,(∃ J:Set ℝ,IsCompact J ∧ J.Nonempty ∧
      (∀r∈J,0< r ∧ r≤2*physicalScale s₀ l/L) ∧ F i=signedBand J α g) ∨
      (∃r:ℝ,0< r ∧ r≤ physicalScale s₀ l ∧ F i=bumpAverage r g):=by
    intro i
    let t:=k+i.1.val
    have ht:k≤ t:=by dsimp [t];omega
    have hm:=halvingScale_mono (forwardScale s₀ N) (forwardScale_pos hs N) (forwardScale_half s₀ N) ht
    have H:∀r∈dyadicBand s₀ N L t,0< r∧r≤2*physicalScale s₀ l/L:=by
      intro r hr
      refine ⟨(dyadicRadius_pos hs hLp N t).trans_le hr.1,hr.2.trans ?_⟩
      change 2*(forwardScale s₀ N t/L)≤2*physicalScale s₀ l/L
      rw [←hscale]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hLp.le) (by norm_num:(0:ℝ)≤2)).trans_eq (by ring)
    unfold F finerSample
    split_ifs with h0 h1
    · left
      exact ⟨_,isCompact_Icc,dyadicBand_nonempty hs hLp N t,H,rfl⟩
    · right
      exact ⟨_,forwardScale_pos hs N t,hm.trans_eq hscale,rfl⟩
    · left
      refine ⟨_,isCompact_singleton,singleton_nonempty _,?_,rfl⟩
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      exact H _ ⟨by linarith [dyadicRadius_pos hs hLp N t],le_rfl⟩
  have HO:=actualGrid_localOscillation hg hgc hs M l S hbox c (H:=6) (by norm_num) hd hα ha hLp hL
    (by simpa only [←hscale] using hcenter) (by simpa only [←hscale] using hpart) F hFm hFam
  have hd1:1≤ d:=hd
  have hCfinite:=gridOscillationConstant_finite d hd1 A 6
  have hcost:=coordinatePacketCost_bound hg hgc hs M l S hbox
  have H2:(∫⁻x in Q,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume)≤
      ENNReal.ofReal ((gridOscillationConstant d A 6).toReal*(D+(d:ℝ)*m)):=by
    refine (by simpa only [←hscale] using HO :
      (∫⁻x in Q,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume)≤
        gridOscillationConstant d A 6*ENNReal.ofReal (coordinatePacketCost hg hgc hs M l S)).trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hCfinite.ne]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by simpa [D,m,forwardMass,add_comm] using hcost)) _
  change (∫⁻x in Q,ENNReal.ofReal (dyadicOscillationDensity s₀ N L α g k x) ∂volume)≤_
  have he:∀x,ENNReal.ofReal (dyadicOscillationDensity s₀ N L α g k x)=
      ENNReal.ofReal ‖gradient (dyadicH s₀ N g k) x‖+ENNReal.ofReal (finiteSampleDiameter F x/s):=by
    intro x
    unfold dyadicOscillationDensity
    exact ENNReal.ofReal_add (norm_nonneg _) (div_nonneg (finiteSampleDiameter_nonneg F x) hs'.le)
  simp_rw [he]
  have hA:Measurable (fun x=>ENNReal.ofReal ‖gradient (dyadicH s₀ N g k) x‖):=
    ((InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ (dyadicH s₀ N g k))).norm.ennreal_ofReal
  rw [lintegral_add_left hA]
  refine (add_le_add H1' H2).trans_eq ?_
  rw [←ENNReal.ofReal_add (mul_nonneg (actualBumpCostConstant_nonneg d) (add_nonneg hD (mul_nonneg (Nat.cast_nonneg _) hm)))
    (mul_nonneg ENNReal.toReal_nonneg (add_nonneg hD (mul_nonneg (Nat.cast_nonneg _) hm))),←add_mul]
  rfl

end
end R17

end

/-! ## R17.HistoryAssemblyPointwise -/

@[expose] public section

namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def spatialRunMass (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (k:ℕ) (i:Fin (N+1)) (n:I) (x:X d):ℝ:=
  runMass N (fun l a b=>P l a b x) u k i n

lemma spatialRunMass_bounds (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0 ≤ u a) (hum:∑a,u a=1) (hP:∀l x,RowStochastic (fun i j=>P l i j x))
    (k:ℕ) (i:Fin (N+1)) (n:I) (x:X d):0 ≤ spatialRunMass N P u k i n x ∧ spatialRunMass N P u k i n x ≤ 1:=by
  exact actualMarginal_bounds _ u hu hum (fun l=>runStartRow_stochastic (timeTag N l) (hP l x)) (k+1) (i,n)

lemma spatialRunMass_future_zero (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu0:∀a,0 < a.1.val→u a=0) {k:ℕ} (hk:k ≤ N) {i:Fin (N+1)} (hi:k < i.val) (n:I):
    spatialRunMass N P u k i n=0:=by
  funext x
  exact runMass_future_zero N _ u hu0 k hk i hi n

lemma spatialRunMass_lipschitz (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0 ≤ u a) (hum:∑a,u a=1) (hP:∀l x,RowStochastic (fun i j=>P l i j x))
    (hLip:∀l i j,∃K:ℝ≥0,LipschitzWith K (P l i j)) (k:ℕ) (i:Fin (N+1)) (n:I):
    ∃K:ℝ≥0,LipschitzWith K (spatialRunMass N P u k i n):=runMass_lipschitz N P u hu hum hP hLip k i n

def runStartRate (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (k:ℕ) (x:X d):ℝ:=∑n,spatialRunMass N P u k (timeTag N k) n x

def runLabelRate (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (k:ℕ) (n:I) (x:X d):ℝ:=∑i:Fin (N+1),spatialRunMass N P u k i n x

def runDerivativeRate (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (k:ℕ) (x:X d):ℝ:=
  ∑i:Fin (N+1),∑n:I,‖fderiv ℝ (spatialRunMass N P u k i n) x‖

/-- Rearrange the actual running-increment sums from start-major to
time-major order, using the exact future-zero property of the true
Markov law. This equality applies to arbitrary signed rewards. -/
lemma runMass_reward_reorder (N:ℕ) (P:ℕ→I→I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu0:∀a,0 < a.1.val→u a=0) (reward:ℕ→Fin (N+1)→I→ℝ):
    (∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,runMass N P u k i n*reward k i n)=
      ∑k∈range (N+1),∑i:Fin (N+1),∑n:I,runMass N P u k i n*reward k i n:=by
  have H:∀i:Fin (N+1),∀n:I,
      (∑k∈Finset.Icc i.val N,runMass N P u k i n*reward k i n)=
      ∑k∈range (N+1),runMass N P u k i n*reward k i n:=by
    intro i n
    apply sum_subset (by intro k hk;exact mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
    intro k hk hnot
    have hi:k < i.val:=by
      have H1:=mem_range.mp hk
      rw [Finset.mem_Icc,not_and_or] at hnot
      omega
    rw [runMass_future_zero N P u hu0 k (by have H:=mem_range.mp hk;omega) i hi n,zero_mul]
  simp_rw [H]
  rw [sum_comm]
  calc
    _=∑n:I,∑k∈range (N+1),∑i:Fin (N+1),runMass N P u k i n*reward k i n:=by
      apply sum_congr rfl;intro n _;rw [sum_comm]
    _=∑k∈range (N+1),∑n:I,∑i:Fin (N+1),runMass N P u k i n*reward k i n:=by rw [sum_comm]
    _=_:=by apply sum_congr rfl;intro k _;rw [sum_comm]

/-- Literal finite signed-history inequality, in time-major order.
The baseline has the true start rate, and the cone error has the true
post-transition label marginal. -/
theorem fullMaximum_history_timeMajor (N:ℕ) (P:ℕ→I→I→X d→ℝ)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0 ≤ u a) (hu0:∀a,0 < a.1.val→u a=0)
    (hum:∑a,u a=1) (hP:∀k x,RowStochastic (fun i j=>P k i j x))
    (G H:ℕ→X d→ℝ) (lab:I→X d) (hlab:∀n,‖lab n‖=1) {x:X d}
    (hg:∀k,DifferentiableAt ℝ (G k) x) (hh:∀k,DifferentiableAt ℝ (H k) x)
    (hq:∀i k,DifferentiableAt ℝ (blockMaximum G i k) x)
    {γ:ℝ} (hγ:0 ≤ γ):
    γ*‖gradient (blockMaximum G 0 N) x‖ ≤ (∑k∈range (N+1),runStartRate N P u k x*‖gradient (H k) x‖)+
      (∑k∈range (N+1),∑i:Fin (N+1),∑n:I,spatialRunMass N P u k i n x*fderiv ℝ (blockIncrement G H i.val k) x (lab n))+
      (1+γ)*(∑k∈range (N+1),∑n:I,runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ):=by
  let b:=fun k i n=>spatialRunMass N P u k i n x
  let p:=fun k=>gradient (G k) x
  let h:=fun k=>gradient (H k) x
  let q:=fun i k=>gradient (blockMaximum G i k) x
  have hSource:=fullMaximum_signed_history N (fun l a b=>P l a b x) u hu hu0 hum (fun l=>hP l x)
    G lab hlab p q h (fun k _=>(hg k).hasGradientAt) (fun i k _ _=>(hq i k).hasGradientAt) hγ
  have HB:∀i:Fin (N+1),∀n,0 ≤ b i.val i n:=fun i n=> (spatialRunMass_bounds N P u hu hum hP i.val i n x).1
  have hbase:(∑i:Fin (N+1),∑n:I,b i.val i n*@inner ℝ _ _ (lab n) (h i.val)) ≤ ∑k∈range (N+1),runStartRate N P u k x*‖h k‖:=by
    calc
      _≤∑i:Fin (N+1),∑n:I,b i.val i n*‖h i.val‖:=by
        apply sum_le_sum;intro i _
        apply sum_le_sum;intro n _
        apply mul_le_mul_of_nonneg_left _ (HB i n)
        have HH:=real_inner_le_norm (lab n) (h i.val)
        simpa [hlab n] using HH
      _=∑k∈range (N+1),runStartRate N P u k x*‖h k‖:=by
        rw [←Fin.sum_univ_eq_sum_range]
        apply sum_congr rfl;intro i _
        have he:timeTag N i.val=i:=Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
        unfold runStartRate
        rw [he,sum_mul]
  have hinc:∀(i:Fin (N+1)) (k:ℕ) (n:I),i.val ≤ k→
      @inner ℝ _ _ (lab n) (blockIncrementGradient h q i.val k)=fderiv ℝ (blockIncrement G H i.val k) x (lab n):=by
    intro i k n hik
    have HH:=blockIncrement_hasGradient G H q h (fun i k _=>(hq i k).hasGradientAt) (fun k=>(hh k).hasGradientAt) hik
    rw [←HH.gradient,←gradient_directional_inner]
    rfl
  have hincsum:(∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,b k i n*@inner ℝ _ _ (lab n) (blockIncrementGradient h q i.val k))=
      ∑k∈range (N+1),∑i:Fin (N+1),∑n:I,b k i n*fderiv ℝ (blockIncrement G H i.val k) x (lab n):=by
    calc
      _=∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,b k i n*fderiv ℝ (blockIncrement G H i.val k) x (lab n):=by
        apply sum_congr rfl;intro i _
        apply sum_congr rfl;intro n _
        apply sum_congr rfl;intro k hk
        rw [hinc i k n (Finset.mem_Icc.mp hk).1]
      _=_:=runMass_reward_reorder N (fun l a b=>P l a b x) u hu0 _
  have herr:(∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,b k i n*reverseConeError (lab n) (p k) γ)=
      ∑k∈range (N+1),∑n:I,runLabelRate N P u k n x*reverseConeError (lab n) (p k) γ:=by
    change (∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,runMass N (fun l a b=>P l a b x) u k i n*reverseConeError (lab n) (p k) γ)=_
    rw [runMass_reward_reorder N (fun l a b=>P l a b x) u hu0 (fun k _ n=>reverseConeError (lab n) (p k) γ)]
    apply sum_congr rfl;intro k _
    rw [sum_comm]
    simp_rw [←sum_mul]
    rfl
  change γ*‖q 0 N‖ ≤ ∑i:Fin (N+1),∑n:I,(b i.val i n*@inner ℝ _ _ (lab n) (h i.val)+
    (∑l∈Finset.Icc i.val N,b l i n*@inner ℝ _ _ (lab n) (blockIncrementGradient h q i.val l))+
    (1+γ)*∑l∈Finset.Icc i.val N,b l i n*reverseConeError (lab n) (p l) γ) at hSource
  simp_rw [sum_add_distrib,←mul_sum] at hSource
  rw [hincsum,herr] at hSource
  exact hSource.trans (add_le_add_left (add_le_add_left hbase _) _)

end
end R17

end

/-! ## R17.HistoryIBPReceiver -/

@[expose] public section

namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)]

lemma lipschitz_compact_derivative_norm_integrable {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f):
    Integrable (fun x=>‖fderiv ℝ f x‖) volume:=by
  exact integrable_of_compact_support_bounded
    (measurable_fderiv ℝ f).norm.aestronglyMeasurable
    (hS.fderiv (𝕜:=ℝ)).norm K.coe_nonneg
    (fun x=>by simpa [Real.norm_of_nonneg (norm_nonneg _)] using norm_fderiv_le_of_lipschitz ℝ hf (x₀:=x))

lemma lipschitz_compact_gradient_norm_integrable {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f):
    Integrable (fun x=>‖gradient f x‖) volume:=by
  simp_rw [gradient_norm_eq]
  exact lipschitz_compact_derivative_norm_integrable hf hS

lemma lipschitz_compact_direction_integrable {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f) (w:X d):
    Integrable (fun x=>fderiv ℝ f x w) volume:=
  integrable_of_compact_support_bounded (measurable_fderiv_apply_const ℝ f w).aestronglyMeasurable
    (hS.fderiv_apply (𝕜:=ℝ) w) (mul_nonneg K.coe_nonneg (norm_nonneg _))
    (directional_derivative_norm_bound hf w)

lemma lipschitz_compact_cone_error_integrable {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f) (w:X d) (γ:ℝ):
    Integrable (fun x=>reverseConeError w (gradient f x) γ) volume:=by
  have hm:Measurable (gradient f):=
    (InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ f)
  have hmE:Measurable (fun x=>reverseConeError w (gradient f x) γ):=by
    unfold reverseConeError
    exact Measurable.ite (measurableSet_le ((continuous_const.inner continuous_id).measurable.comp hm)
      (measurable_const.mul hm.norm)) hm.norm measurable_const
  apply (lipschitz_compact_gradient_norm_integrable hf hS).mono' hmE.aestronglyMeasurable
  apply Eventually.of_forall
  intro x
  unfold reverseConeError
  split_ifs <;> simp

/-- Genuine IBP with actual compact Lipschitz scalar increment and
actual bounded Lipschitz probability weight. A nonnegative integrable
oscillation envelope contributes its literal product with the operator
norm of the derivative of the weight. -/
theorem lipschitz_increment_IBP_bound {b Z v:X d→ℝ} {Kb KZ:ℝ≥0}
    (hb:LipschitzWith Kb b) (hZ:LipschitzWith KZ Z) (hbB:∀x,‖b x‖ ≤ (1:ℝ))
    (hS:HasCompactSupport Z) (hv:Integrable v volume) (hv0:∀x,0 ≤ v x)
    (hZv:∀x,|Z x| ≤ v x) {n:X d} (hn:‖n‖=1):
    Integrable (fun x=>b x*fderiv ℝ Z x n) volume ∧
    Integrable (fun x=>v x*‖fderiv ℝ b x‖) volume ∧
    (∫x,b x*fderiv ℝ Z x n ∂volume) ≤ ∫x,v x*‖fderiv ℝ b x‖ ∂volume:=by
  obtain ⟨M,hM⟩:=hS.exists_bound_of_continuous hZ.continuous
  let M':ℝ≥0:=⟨max M 0,le_max_right _ _⟩
  have hM':∀x,‖Z x‖ ≤ M':=fun x=>(hM x).trans (le_max_left _ _)
  have hI1:Integrable (fun x=>b x*fderiv ℝ Z x n) volume:=
    (lipschitz_compact_direction_integrable hZ hS n).bdd_mul (c:=1) hb.continuous.aestronglyMeasurable (Filter.Eventually.of_forall (hbB))
  have hI2:Integrable (fun x=>v x*‖fderiv ℝ b x‖) volume:=by
    have H:=hv.bdd_mul (c:=(Kb:ℝ)) (measurable_fderiv ℝ b).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun x=>by simpa [Real.norm_of_nonneg (norm_nonneg _)] using norm_fderiv_le_of_lipschitz ℝ hb (x₀:=x)))
    simpa only [mul_comm] using H
  refine ⟨hI1,hI2,?_⟩
  rw [lipschitz_product_IBP (F:=1) (G:=M') hb hZ (fun x=>by simpa using hbB x) hM' hS n,←integral_neg]
  have hI3:Integrable (fun x=>-(Z x*fderiv ℝ b x n)) volume:=by
    have hI:Integrable Z volume:=hZ.continuous.integrable_of_hasCompactSupport hS
    have H:=hI.bdd_mul (c:=(Kb:ℝ)*‖n‖) (measurable_fderiv_apply_const ℝ b n).aestronglyMeasurable
      (Filter.Eventually.of_forall (directional_derivative_norm_bound hb n))
    apply H.neg.congr
    exact Eventually.of_forall fun x=>by simp only [Pi.neg_apply,mul_comm]
  apply integral_mono hI3 hI2
  intro x
  have H:|fderiv ℝ b x n| ≤ ‖fderiv ℝ b x‖:=by
    rw [←Real.norm_eq_abs]
    simpa [hn] using (fderiv ℝ b x).le_opNorm n
  calc
    _ ≤ |Z x*fderiv ℝ b x n|:=neg_le_abs _
    _=|Z x| * |fderiv ℝ b x n|:=abs_mul _ _
    _ ≤ _:=mul_le_mul (hZv x) H (abs_nonneg _) (hv0 x)

end
end R17

end

/-! ## R17.ActualBadLocalCost -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d M:ℕ} [Nonempty (Fin d)]

lemma reverseConeError_measurable (G:X d→ℝ) (n:X d) (γ:ℝ):
    Measurable (fun x=>reverseConeError n (gradient G x) γ):=by
  have hm:Measurable (gradient G):=
    (InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ G)
  unfold reverseConeError
  exact Measurable.ite (measurableSet_le ((continuous_const.inner continuous_id).measurable.comp hm)
      (measurable_const.mul hm.norm)) hm.norm measurable_const

lemma reverseConeError_support {G:X d→ℝ} {n:X d} {γ R:ℝ}
    (hS:Function.support G⊆coordinateBox d R):
    Function.support (fun x=>reverseConeError n (gradient G x) γ)⊆coordinateBox d R:=by
  intro x hx
  apply coordinateBox_bound_gradient hS
  intro H
  exact hx (by simp [reverseConeError,H])

def coneLocalCharge {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d):ℝ:=
  ∑j:ConeIndex d,directionalLocalCharge hg hgc (coneVec e i0 j) hs M k S

lemma coneLocalCharge_nonneg {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d):
    0 ≤ coneLocalCharge hg hgc hs M k S e i0:=
  sum_nonneg fun j _=>directionalLocalCharge_nonneg hg hgc _ hs M k S

def badGridMass (s:ℝ) (g:X d→ℝ) (n e₀:X d) (q:LatticeIndex d M):ℝ:=
  if 1/4<‖n-gridDirection e₀ s q.1 (gradient g)‖ then gridMass s q.1 (gradient g) else 0

lemma badGridMass_nonneg (s:ℝ) (g:X d→ℝ) (n e₀:X d) (q:LatticeIndex d M):
    0 ≤ badGridMass s g n e₀ q:=by
  unfold badGridMass
  split_ifs <;> first | exact gridMass_nonneg _ _ _ | exact le_rfl

/-- Changing the direction used at zero vector mass cannot artificially
charge a bad cell. At nonzero mass both actual direction definitions
coincide; this is the exact receiver for the global angular budget. -/
lemma goodLabel_badMass_eq (s:ℝ) (g:X d→ℝ) (e:OrthonormalBasis (Fin d) ℝ (X d))
    (i0:Fin d) (e₀:X d) (S:Finset (LatticeIndex d M)):
    (∑q∈S.filter (fun q=>goodGridLabel e i0 s g q=false),gridMass s q.1 (gradient g))=
      ∑q∈S,badGridMass s g (e i0) e₀ q:=by
  rw [sum_filter]
  apply sum_congr rfl
  intro q _
  unfold goodGridLabel badGridMass
  by_cases h:gridMass s q.1 (gradient g)=0
  · simp [h]
  · have he:gridDirection (e i0) s q.1 (gradient g)=gridDirection e₀ s q.1 (gradient g):=by simp [gridDirection,h]
    rw [he,norm_sub_rev]
    by_cases hu:‖e i0-gridDirection e₀ s q.1 (gradient g)‖≤1/4
    · simp [hu,not_lt_of_ge hu]
    · have HH:1/4<‖e i0-gridDirection e₀ s q.1 (gradient g)‖:=lt_of_not_ge hu
      simp [hu,HH]

lemma reverseConeError_lintegral (n:ℕ) {G:X (n+1)→ℝ} {K:ℝ≥0}
    (hG:LipschitzWith K G) (hGC:HasCompactSupport G) (c w:X (n+1)) (s γ:ℝ):
    (∫⁻x in closedBall c s,ENNReal.ofReal (reverseConeError w (gradient G x) γ) ∂volume)=
      ENNReal.ofReal (∫x in reverseConeSet G c w s γ,‖gradient G x‖ ∂volume):=by
  let Q:=closedBall c s
  let E:=reverseConeSet G c w s γ
  have hE:MeasurableSet E:=reverseConeSet_measurable G c w s γ
  have hQ:MeasurableSet Q:=measurableSet_closedBall
  rw [←lintegral_indicator hQ,ofReal_integral_eq_lintegral_ofReal
      ((lipschitz_compact_gradient_norm_integrable hG hGC).integrableOn)
      (Eventually.of_forall fun _=>norm_nonneg _),←lintegral_indicator hE]
  apply lintegral_congr
  intro x
  by_cases hx:x∈Q
  · rw [indicator_of_mem hx]
    by_cases h:@inner ℝ _ _ w (gradient G x)≤γ*‖gradient G x‖
    · have hx':x∈E:=⟨hx,h⟩
      rw [indicator_of_mem hx',reverseConeError,if_pos h]
    · have hx':x∉E:=fun H=>h H.2
      rw [indicator_of_notMem hx',reverseConeError,if_neg h,ENNReal.ofReal_zero]
  · rw [indicator_of_notMem hx,indicator_of_notMem (show x∉E from fun H=>hx H.1)]

/-- Complete actual source cone-error local charge. All possible
input directions are literal finite cone vectors, and zero-mass
directions are removed exactly rather than compared by an arbitrary
fallback normalization. -/
theorem dyadicBadError_local_cost (n:ℕ) (hd:2≤ n+1) {amin A L:ℝ}
    (hamin:0< amin) (hA:amin≤ A) (hL:1≤ L) (hL':2*A+4≤ L):
    ∃C:ℝ,0 ≤ C ∧ ∀ (α:ℝ) (_:amin≤α) (_:α≤ A)
      {g:X (n+1)→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0< s₀) (M N k:ℕ) (_:k≤ N)
      (_:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ))
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1)) (e₀:X (n+1))
      {B:ℝ} (_:B+8*forwardScale s₀ N k< forwardScale s₀ N k*(M:ℝ))
      (p:LatticeIndex (n+1) M) (_:p∈validMeshCells (forwardScale s₀ N k) B) (j:Subcell (n+1)),
      let s:=forwardScale s₀ N k
      let l:=N-k
      let S:=gridNeighborhood 5 p
      (∫⁻x in closedBall (subcellCenter s p j) s,
        ENNReal.ofReal (reverseConeError (e i0) (gradient (dyadicG s₀ N L α g k) x) (apertureConeGamma (n+1))) ∂volume)≤
        ENNReal.ofReal (C*(coneLocalCharge hg hgc hs M l S e i0+∑q∈S,badGridMass s g (e i0) e₀ q)):=by
  obtain ⟨C,hC,H⟩:=grid_reverse_mesh_bound (n:=n) hd hamin hA hL hL'
  let C':ℝ:=C*(2*(Fintype.card (ConeIndex (n+1)):ℝ)+1)
  have hC':0 ≤ C':=mul_nonneg hC (by positivity)
  refine ⟨C',hC',?_⟩
  intro α hamin' hαA g hg hgc K hLip s₀ hs M N k hk hbox e i0 e₀ B hpad p hp j
  let s:=forwardScale s₀ N k
  let l:=N-k
  let S:=gridNeighborhood 5 p
  let c:=subcellCenter s p j
  let G:=dyadicG s₀ N L α g k
  have hs':0< s:=forwardScale_pos hs N k
  have hLp:0< L:=by linarith
  have hα:0 ≤ α:=hamin.le.trans hamin'
  have hd0:0< n+1:=by omega
  have hscale:s=physicalScale s₀ l:=forwardScale_physical s₀ hk
  have hpart:∀x∈closedBall c (2*physicalScale s₀ l),∑q∈S,tensorHat (physicalScale s₀ l) q.1 x=1:=by
    intro x hx
    rw [←hscale]
    apply validMesh_local_partition hs' hd0 hpad hp j x
    exact (show closedBall c (2*s)⊆closedBall c (3*s) from closedBall_subset_closedBall (by linarith only [hs'])) (by simpa only [←hscale] using hx)
  have hBand:dyadicBand s₀ N L k⊆Set.Icc (physicalScale s₀ l/L) (2*(physicalScale s₀ l/L)):=by
    rw [←hscale]
    exact subset_rfl
  have H1:=H α hamin' hαA g hg hgc hLip hs M l hbox (dyadicBand s₀ N L k) isCompact_Icc
    (dyadicBand_nonempty hs hLp N k) hBand e i0 c S hpart
  have hGL:LipschitzWith K G:=signedBand_lipschitz hLip isCompact_Icc (dyadicBand_nonempty hs hLp N k) hα
  have hGC:HasCompactSupport G:=signedBand_compactSupport (Rmax:=2*dyadicRadius s₀ N L k) hLip.continuous hgc (dyadicBand_nonempty hs hLp N k) hα
    (by linarith [dyadicRadius_pos hs hLp N k]) (by intro r hr;exact ⟨(dyadicRadius_pos hs hLp N k).le.trans hr.1,hr.2⟩)
  change (∫⁻x in closedBall c s,ENNReal.ofReal (reverseConeError (e i0) (gradient G x) (apertureConeGamma (n+1))) ∂volume)≤_
  rw [reverseConeError_lintegral n hGL hGC c (e i0) s _]
  apply ENNReal.ofReal_le_ofReal
  refine (by simpa only [←hscale, G, dyadicG] using H1 : (∫x in reverseConeSet G c (e i0) s (apertureConeGamma (n+1)),
    ‖gradient G x‖ ∂volume)≤ C*directionalErrorCost hg hgc hs M l S e i0).trans ?_
  have H2:=directionalErrorCost_bound hg hgc hs M l S e i0 hbox
  rw [goodLabel_badMass_eq _ g e i0 e₀ S] at H2
  let D:=coneLocalCharge hg hgc hs M l S e i0
  let A':ℝ:=∑q∈S,badGridMass s g (e i0) e₀ q
  have hD:0 ≤ D:=coneLocalCharge_nonneg hg hgc hs M l S e i0
  have hA':0 ≤ A':=sum_nonneg fun q _=>badGridMass_nonneg _ _ _ _ _
  have h2:directionalErrorCost hg hgc hs M l S e i0≤2*(Fintype.card (ConeIndex (n+1)):ℝ)*A'+D:=by
    simpa [D,A',hscale,coneLocalCharge,directionalLocalCharge] using H2
  refine (mul_le_mul_of_nonneg_left h2 hC).trans ?_
  change _≤ C'*(D+A')
  unfold C'
  calc
    _≤ C*((2*(Fintype.card (ConeIndex (n+1)):ℝ)+1)*(D+A')):=mul_le_mul_of_nonneg_left (by
      nlinarith [mul_nonneg hD (show 0≤2*(Fintype.card (ConeIndex (n+1)):ℝ) by positivity)]) hC
    _=_:=by ring

end
end R17

end

/-! ## R17.WeightedLocalReceiver -/

@[expose] public section

namespace R17
open MeasureTheory Set Finset
open scoped ENNReal Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {E:Type*} [MeasurableSpace E] (μ:Measure E)

/-- A single honest receiver can charge the unweighted cancellation
budget at the capped weight, but charge each neighboring mass at its
own local supremum. The infimum is just a common bound on the receiver,
not an additional selection hypothesis. -/
theorem weightedLocalReceiver {I:Type*} {S:Finset I} {Q:Set E} (hQ:MeasurableSet Q)
    {U w:E→ℝ≥0∞} {C D B:ℝ≥0∞} (hB:B ≠ ⊤)
    (a ψ:I→ℝ≥0∞)
    (hcost:(∫⁻x in Q,U x ∂μ) ≤ C*(D+∑q∈S,a q))
    (hw:∀ᵐx∂μ.restrict Q,w x ≤ B ∧ ∀q∈S,w x ≤ ψ q):
    (∫⁻x in Q,w x*U x ∂μ) ≤ C*(B*D+∑q∈S,ψ q*a q):=by
  let T:=min B (sInf (ψ '' (S:Set I)))
  have hTB:T ≤ B:=min_le_left _ _
  have hT:T ≠ ⊤:=ne_top_of_le_ne_top hB hTB
  have hTq:∀q∈S,T ≤ ψ q:=fun q hq=>(min_le_right _ _).trans (sInf_le ⟨q,hq,rfl⟩)
  have HW:∀ᵐx∂μ.restrict Q,w x ≤ T:=hw.mono (fun x hx=>le_min hx.1
    (le_sInf (by rintro _ ⟨q,hq,rfl⟩;exact hx.2 q hq)))
  calc
    _ ≤ ∫⁻x in Q,T*U x ∂μ:=lintegral_mono_ae (HW.mono (fun x hx=>mul_le_mul_left hx _))
    _=T*(∫⁻x in Q,U x ∂μ):=lintegral_const_mul' T U hT
    _ ≤ T*(C*(D+∑q∈S,a q)):=mul_le_mul_right hcost _
    _=C*(T*D+∑q∈S,T*a q):=by rw [←mul_sum,←mul_add];ac_rfl
    _ ≤ _:=mul_le_mul_right (add_le_add (mul_le_mul_left hTB _)
      (sum_le_sum fun q hq=>mul_le_mul_left (hTq q hq) _)) _

/-- Exact finite measurable cover integration with no disjointness
assumption. The integrand need only vanish off the actual cover a.e. -/
theorem lintegral_finiteCover {I:Type*} (S:Finset I) (Q:I→Set E)
    (hQ:∀i∈S,MeasurableSet (Q i)) {f:E→ℝ≥0∞} (hf:Measurable f)
    (hcov:∀ᵐx∂μ,f x ≠ 0→∃i∈S,x∈Q i):
    (∫⁻x,f x ∂μ) ≤ ∑i∈S,∫⁻x in Q i,f x ∂μ:=by
  have H:∀ᵐx∂μ,f x ≤ ∑i∈S,(Q i).indicator f x:=hcov.mono (fun x hx=>by
    by_cases h:f x=0
    · simp [h]
    · obtain ⟨i,hi,hx'⟩:=hx h
      exact (le_of_eq (indicator_of_mem hx' f).symm).trans (single_le_sum (f:=fun j=>(Q j).indicator f x) (fun _ _=>zero_le) hi))
  refine (lintegral_mono_ae H).trans_eq ?_
  rw [lintegral_finsetSum _ (fun i hi=>hf.indicator (hQ i hi))]
  apply sum_congr rfl
  intro i hi
  exact lintegral_indicator (hQ i hi) f

variable {d M:ℕ}

/-- Every source neighbor charge is counted at most the exact finite
integer-grid overlap, independently of the padded box size. -/
theorem gridNeighborhood_mass_sum (L:ℕ) (a:LatticeIndex d M→ℝ≥0∞):
    (∑p:LatticeIndex d M,∑q∈gridNeighborhood L p,a q) ≤ ((2*L+1)^d:ℕ)*(∑q,a q):=by
  have he0:∀p:LatticeIndex d M,(∑q∈gridNeighborhood L p,a q)=
      ∑q:LatticeIndex d M,if q∈gridNeighborhood L p then a q else 0:=by
    intro p
    rw [←sum_filter]
    have HH:univ.filter (fun q:LatticeIndex d M=>q∈gridNeighborhood L p)=gridNeighborhood L p:=by ext q;simp
    rw [HH]
  simp_rw [he0]
  rw [sum_comm]
  have H:∀q:LatticeIndex d M,(∑p:LatticeIndex d M,if q∈gridNeighborhood L p then a q else 0)=
      (gridNeighborhood L q).card*a q:=by
    intro q
    have he:∀p:LatticeIndex d M,(if q∈gridNeighborhood L p then a q else 0)=
        if p∈gridNeighborhood L q then a q else 0:=by
      intro p
      by_cases h:q∈gridNeighborhood L p
      · simp [h,(gridNeighborhood_symm L p q).mp h]
      · have hn:p∉gridNeighborhood L q:=fun H=>h ((gridNeighborhood_symm L p q).mpr H)
        simp [h,hn]
    simp_rw [he]
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    have HH:univ.filter (fun p:LatticeIndex d M=>p∈gridNeighborhood L q)=gridNeighborhood L q:=by ext p;simp
    rw [HH]
  simp_rw [H]
  refine (sum_le_sum fun q _=>mul_le_mul_left (show ((gridNeighborhood L q).card:ℝ≥0∞) ≤ ((2*L+1)^d:ℕ) by exact_mod_cast gridNeighborhood_card L q) _).trans_eq ?_
  rw [mul_sum]

end
end R17

end

/-! ## R17.ActualMeshWeightedCover -/

@[expose] public section

namespace R17
open MeasureTheory Finset Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d M:ℕ} [Nonempty (Fin d)]

/-- All local inequalities on the true finite subcell covering assemble
to one weighted physical integral, with a dimension-only overlap
factor. Both cancellation and bad-cell/receiver masses are paid in
their separate correct quantities. -/
theorem actualMeshWeightedCover {s B:ℝ} (hs:0< s) (hd:0< d) (hpad:B+4*s< s*(M:ℝ))
    {F w:X d→ℝ≥0∞} (hF:Measurable F) (hw:Measurable w)
    (hS:Function.support F⊆coordinateBox d (B+s))
    {C R:ℝ≥0∞} (hR:R ≠ ⊤) (D a ψ:LatticeIndex d M→ℝ≥0∞)
    (hcost:∀p∈validMeshCells (d:=d) (M:=M) s B,∀j:Subcell d,
      (∫⁻x in closedBall (subcellCenter s p j) s,F x ∂volume)≤
        C*(D p+∑q∈gridNeighborhood 5 p,a q))
    (hweight:∀p∈validMeshCells (d:=d) (M:=M) s B,∀j:Subcell d,
      ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter s p j) s),
        w x ≤ R∧∀q∈gridNeighborhood 5 p,w x ≤ ψ q):
    (∫⁻x,w x*F x ∂volume)≤
      C*((d+1)^d:ℕ)*(R*(∑p,D p)+(11^d:ℕ)*∑q,ψ q*a q):=by
  let S:=validMeshCells (d:=d) (M:=M) s B
  let Q:=fun a:LatticeIndex d M×Subcell d=>closedBall (subcellCenter s a.1 a.2) s
  have hcov:∀ᵐx∂(volume:Measure (X d)),w x*F x≠0→∃a∈S×ˢ(Finset.univ:Finset (Subcell d)),x∈Q a:=by
    apply Eventually.of_forall
    intro x hx
    have hF':F x≠0:=fun H=>hx (by rw [H,mul_zero])
    obtain ⟨p,hp,j,hj⟩:=validMesh_cover hs hd hpad (hS hF')
    exact ⟨(p,j),Finset.mem_product.mpr ⟨hp,mem_univ _⟩,hj⟩
  have H:=lintegral_finiteCover volume (S×ˢ(Finset.univ:Finset (Subcell d))) Q (fun _ _=>measurableSet_closedBall) (hw.mul hF) hcov
  rw [Finset.sum_product] at H
  refine H.trans ?_
  refine (sum_le_sum fun p hp=>sum_le_sum fun j _=>weightedLocalReceiver volume
    (S:=gridNeighborhood 5 p) measurableSet_closedBall hR a ψ (hcost p hp j) (hweight p hp j)).trans ?_
  simp_rw [sum_const,nsmul_eq_mul,Finset.card_univ]
  have hN:Fintype.card (Subcell d)=(d+1)^d:=by simp [Subcell]
  -- The exact subcell number is independent of the cell and the scale.
  simp only [hN]
  have Hsum:(∑p∈S,((d+1)^d:ℕ)*(C*(R*D p+∑q∈gridNeighborhood 5 p,ψ q*a q)))≤
      ((d+1)^d:ℕ)*(C*(R*(∑p,D p)+(11^d:ℕ)*∑q,ψ q*a q)):=by
    simp_rw [←mul_sum]
    apply mul_le_mul_right
    apply mul_le_mul_right
    rw [sum_add_distrib,←mul_sum]
    exact add_le_add
      (mul_le_mul_right (sum_le_sum_of_subset (subset_univ S)) _)
      ((sum_le_sum_of_subset (f:=fun p:LatticeIndex d M=>∑q∈gridNeighborhood 5 p,ψ q*a q) (subset_univ S)).trans
        (gridNeighborhood_mass_sum 5 (fun q=>ψ q*a q)))
  exact Hsum.trans_eq (by ac_rfl)

end
end R17

end

/-! ## R17.ActualWeightedLevelSum -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {d M:ℕ} [Nonempty (Fin d)]

/-- Sum the exact physical weighted-cover estimates over all finite
levels. The constants are independent of the number of levels. -/
theorem actualWeightedLevelSum (s:ℕ→ℝ) (hs:∀k,0< s k) (hd:0< d) (N:ℕ) {B:ℝ}
    (hpad:∀k≤ N,B+4*s k< s k*(M:ℝ))
    (F w:ℕ→X d→ℝ≥0∞) (hF:∀k,Measurable (F k)) (hw:∀k,Measurable (w k))
    (hS:∀k≤ N,Function.support (F k)⊆coordinateBox d (B+s k))
    {C R:ℝ≥0∞} (hR:R≠⊤) (D a ψ:ℕ→LatticeIndex d M→ℝ≥0∞)
    (hcost:∀k≤ N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      (∫⁻x in closedBall (subcellCenter (s k) p j) (s k),F k x ∂volume)≤
        C*(D k p+∑q∈gridNeighborhood 5 p,a k q))
    (hweight:∀k≤ N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter (s k) p j) (s k)),
        w k x ≤ R∧∀q∈gridNeighborhood 5 p,w k x ≤ ψ k q):
    (∑k∈range (N+1),∫⁻x,w k x*F k x ∂volume)≤
      C*((d+1)^d:ℕ)*(R*(∑k∈range (N+1),∑p,D k p)+(11^d:ℕ)*(∑k∈range (N+1),∑q,ψ k q*a k q)):=by
  refine (sum_le_sum fun k hk=>actualMeshWeightedCover (hs k) hd (hpad k (by have H:=mem_range.mp hk;omega))
    (hF k) (hw k) (hS k (by have H:=mem_range.mp hk;omega)) hR (D k) (a k) (ψ k)
    (hcost k (by have H:=mem_range.mp hk;omega)) (hweight k (by have H:=mem_range.mp hk;omega))).trans_eq ?_
  simp_rw [←mul_sum,sum_add_distrib]
  rw [←mul_sum,←mul_sum]

end
end R17

end

/-! ## R17.RealWeightedLevelSum -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {d M:ℕ} [Nonempty (Fin d)]

/-- Real-valued specialization retaining the exact finite budget
constants, without requiring any measure-theoretic dominated convergence
of the finite histories. -/
theorem realWeightedLevelSum (s:ℕ→ℝ) (hs:∀k,0< s k) (hd:0< d) (N:ℕ) {B:ℝ}
    (hpad:∀k≤ N,B+4*s k< s k*(M:ℝ))
    (F w:ℕ→X d→ℝ) (hF:∀k,Measurable (F k)) (hw:∀k,Measurable (w k))
    (hFn:∀k x,0 ≤ F k x) (hwn:∀k x,0 ≤ w k x)
    (hS:∀k≤ N,Function.support (F k)⊆coordinateBox d (B+s k))
    {C R:ℝ} (hC:0≤ C) (hR:0≤ R) (D a ψ:ℕ→LatticeIndex d M→ℝ)
    (hD:∀k p,0 ≤ D k p) (ha:∀k q,0 ≤ a k q) (hψ:∀k q,0 ≤ ψ k q)
    (hcost:∀k≤ N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      (∫⁻x in closedBall (subcellCenter (s k) p j) (s k),ENNReal.ofReal (F k x) ∂volume)≤
        ENNReal.ofReal (C*(D k p+∑q∈gridNeighborhood 5 p,a k q)))
    (hweight:∀k≤ N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter (s k) p j) (s k)),
        w k x ≤ R∧∀q∈gridNeighborhood 5 p,w k x ≤ ψ k q):
    (∑k∈range (N+1),∫⁻x,ENNReal.ofReal (w k x*F k x) ∂volume)≤
      ENNReal.ofReal (C*((d+1)^d:ℕ)*(R*(∑k∈range (N+1),∑p,D k p)+(11^d:ℕ)*(∑k∈range (N+1),∑q,ψ k q*a k q))):=by
  let D':=fun k p=>ENNReal.ofReal (D k p)
  let a':=fun k q=>ENNReal.ofReal (a k q)
  let ψ':=fun k q=>ENNReal.ofReal (ψ k q)
  have hS':∀k≤ N,Function.support (fun x=>ENNReal.ofReal (F k x))⊆coordinateBox d (B+s k):=by
    intro k hk x hx
    apply hS k hk
    intro H
    exact hx (by change ENNReal.ofReal (F k x)=0;rw [H,ENNReal.ofReal_zero])
  have hcost':∀k≤ N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      (∫⁻x in closedBall (subcellCenter (s k) p j) (s k),ENNReal.ofReal (F k x) ∂volume)≤
        ENNReal.ofReal C*(D' k p+∑q∈gridNeighborhood 5 p,a' k q):=by
    intro k hk p hp j
    refine (hcost k hk p hp j).trans_eq ?_
    rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_add (hD _ _) (sum_nonneg fun q _=>ha _ q),
      ENNReal.ofReal_sum_of_nonneg (fun q _=>ha _ q)]
  have hweight':∀k≤ N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter (s k) p j) (s k)),
        ENNReal.ofReal (w k x)≤ ENNReal.ofReal R∧∀q∈gridNeighborhood 5 p,ENNReal.ofReal (w k x)≤ψ' k q:=by
    intro k hk p hp j
    exact (hweight k hk p hp j).mono (fun x hx=>⟨ENNReal.ofReal_le_ofReal hx.1,fun q hq=>ENNReal.ofReal_le_ofReal (hx.2 q hq)⟩)
  have HH:=actualWeightedLevelSum s hs hd N hpad (fun k x=>ENNReal.ofReal (F k x)) (fun k x=>ENNReal.ofReal (w k x))
    (fun k=>(hF k).ennreal_ofReal) (fun k=>(hw k).ennreal_ofReal) hS' ENNReal.ofReal_ne_top D' a' ψ' hcost' hweight'
  simp_rw [←ENNReal.ofReal_mul (hwn _ _)] at HH
  refine HH.trans_eq ?_
  have hDt:(∑k∈range (N+1),∑p,D' k p)=ENNReal.ofReal (∑k∈range (N+1),∑p,D k p):=by
    unfold D'
    simp_rw [←ENNReal.ofReal_sum_of_nonneg (fun p _=>hD _ p)]
    exact (ENNReal.ofReal_sum_of_nonneg (fun k _=>sum_nonneg fun p _=>hD k p)).symm
  have hAt:(∑k∈range (N+1),∑q,ψ' k q*a' k q)=ENNReal.ofReal (∑k∈range (N+1),∑q,ψ k q*a k q):=by
    unfold ψ' a'
    simp_rw [←ENNReal.ofReal_mul (hψ _ _),←ENNReal.ofReal_sum_of_nonneg (fun q _=>mul_nonneg (hψ _ q) (ha _ q))]
    exact (ENNReal.ofReal_sum_of_nonneg (fun k _=>sum_nonneg fun q _=>mul_nonneg (hψ k q) (ha k q))).symm
  rw [hDt,hAt]
  have hDsum:0≤(∑k∈range (N+1),∑p,D k p):=sum_nonneg fun k _=>sum_nonneg fun p _=>hD k p
  have hAsum:0≤(∑k∈range (N+1),∑q,ψ k q*a k q):=sum_nonneg fun k _=>sum_nonneg fun q _=>mul_nonneg (hψ k q) (ha k q)
  rw [←ENNReal.ofReal_natCast ((d+1)^d),←ENNReal.ofReal_natCast (11^d),
    ←ENNReal.ofReal_mul hC,←ENNReal.ofReal_mul hR,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_add (mul_nonneg hR hDsum) (mul_nonneg (Nat.cast_nonneg _) hAsum),
    ←ENNReal.ofReal_mul (mul_nonneg hC (Nat.cast_nonneg _))]

end
end R17

end

/-! ## R17.ActualDyadicSpatialBudget -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma forward_mesh_padding {s₀:ℝ} (hs:0< s₀) {B N:ℕ}
    (hM:(B:ℝ)+30*(2:ℝ)^N< M) {k:ℕ} (hk:k≤ N):
    s₀*(B:ℝ)+8*forwardScale s₀ N k < forwardScale s₀ N k*(M:ℝ):=by
  let s:=forwardScale s₀ N k
  have hs':0< s:=forwardScale_pos hs N k
  have hlow:s₀≤ s:=by
    change s₀≤ forwardScale s₀ N k
    rw [forwardScale_physical s₀ hk]
    unfold physicalScale
    exact (le_mul_iff_one_le_right hs).mpr (one_le_pow₀ (by norm_num))
  have hupper:s≤ s₀*(2:ℝ)^N:=by
    have H:=halvingScale_mono (forwardScale s₀ N) (forwardScale_pos hs N) (forwardScale_half s₀ N) (Nat.zero_le k)
    simpa [forwardScale, s] using H
  have HH:=mul_lt_mul_of_pos_left hM hs
  have H1:=mul_le_mul_of_nonneg_right hlow (Nat.cast_nonneg M)
  have H2:=mul_le_mul_of_nonneg_left hupper (by norm_num:(0:ℝ)≤8)
  nlinarith [hs',H1,H2,show 0≤ s₀*(2:ℝ)^N by positivity]

def spatialBudgetConstant (d:ℕ) (A τ:ℝ):ℝ:=
  localOscillationRealConstant d A*((d+1)^d:ℕ)*
    ((2*rowCap d)*(4*(11:ℝ)^d*(d:ℝ))+(11^d:ℕ)*(d:ℝ)*historyGridConstant d τ)

lemma spatialBudgetConstant_nonneg (d:ℕ) (A τ:ℝ):
    0 ≤ spatialBudgetConstant d A τ:=by
  unfold spatialBudgetConstant historyGridConstant rowCap
  have h0:=localOscillationRealConstant_nonneg d A
  have h1:=rowCompareConstant_nonneg d τ
  have h2:=angularGridConstant_nonneg d
  positivity

/-- Complete actual source (5.7) spatial receiver bound, including both
the baseline gradient and all finer oscillations. The weight is the true
past-decay row-cost weight, not a freely assumed scalar majorant. -/
theorem actualDyadicSpatialBudget {s₀ L A α:ℝ} (hs:0< s₀) (hLp:0< L)
    (hL:2*A+4≤ L) (hα:0≤α) (ha:α≤ A) (hd:0< d)
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (hLip:LipschitzWith K g)
    (N B:ℕ) (hS:Function.support g⊆coordinateBox d (s₀*(B:ℝ)))
    (hM:(B:ℝ)+30*(2:ℝ)^N< M)
    (e₀:X d) (he₀:‖e₀‖=1)
    {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/40) (z₀:LatticeIndex d M)
    (lab:I→X d) (u:I→ℝ) (hu:∀i,0≤ u i) (hum:∑i,u i=1)
    (ν:ℕ→LatticeIndex d M→I)
    (hν:∀k z,‖lab (ν k z)-preferredDirection (forwardMass s₀ N (gradient g) k)
      (forwardDirection e₀ s₀ N (gradient g) k) z‖≤τ/16):
    let s:=forwardScale s₀ N
    let a:=forwardMass (M:=M) s₀ N (gradient g)
    let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
    let Θ:=fun k=>preferredDirection (a k) (θ k)
    (∑k∈range (N+1),∫⁻x,ENNReal.ofReal (gridSpatialWeight s τ z₀ lab Θ ν u k x*
        dyadicOscillationDensity s₀ N L α g k x) ∂volume)≤
      ENNReal.ofReal (spatialBudgetConstant d A τ*(∫x,‖gradient g x‖ ∂volume)):=by
  let s:=forwardScale s₀ N
  let a:=forwardMass (M:=M) s₀ N (gradient g)
  let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let ψ:=fun k q=>spatialReceiverCharge s τ z₀ lab Θ ν u N k q
  let D:=fun k (p:LatticeIndex d M)=>coordinateLocalCharge hg hgc hs M (N-k) (gridNeighborhood 5 p)
  let V:=∫x,‖gradient g x‖ ∂volume
  let W:=gridSpatialWeight s τ z₀ lab Θ ν u
  let F:=dyadicOscillationDensity s₀ N L α g
  have hV:0 ≤ V:=integral_nonneg (fun _=>norm_nonneg _)
  have hD:∀k p,0 ≤ D k p:=fun k p=>coordinateLocalCharge_nonneg hg hgc hs M (N-k) _
  have ha0:∀k q,0 ≤ a k q:=fun k q=>gridMass_nonneg _ _ _
  have hψ:∀k q,0 ≤ ψ k q:=fun k q=>spatialReceiverCharge_nonneg s τ z₀ lab Θ ν u N k q
  have hm:0< M:=by exact_mod_cast ((show (0:ℝ)≤(B:ℝ)+30*(2:ℝ)^N by positivity).trans_lt hM)
  have hboxB:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(B:ℝ):=fun y hy=>coordinateBox_bound_gradient hS hy
  have hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ):=fun y hy i=>
    (hboxB y hy i).trans (mul_le_mul_of_nonneg_left (by linarith [show 0≤30*(2:ℝ)^N by positivity]) hs.le)
  have hpad:∀k≤ N,s₀*(B:ℝ)+8*s k< s k*(M:ℝ):=fun k hk=>forward_mesh_padding hs hM hk
  have hpad':∀k≤ N,s₀*(B:ℝ)+4*s k< s k*(M:ℝ):=fun k hk=>by linarith [hpad k hk,forwardScale_pos hs N k]
  have H:=realWeightedLevelSum s (forwardScale_pos hs N) hd N hpad' F W
    (dyadicOscillationDensity_measurable hs hLp hα N hLip hgc)
    (gridSpatialWeight_measurable s (forwardScale_pos hs N) τ z₀ lab Θ ν u)
    (dyadicOscillationDensity_nonneg hs N L α g)
    (gridSpatialWeight_nonneg s (forwardScale_pos hs N) hτ z₀ lab Θ ν u hu)
    (fun k _=>dyadicOscillationDensity_support hs hLp hL hα ha N hg.continuous hS k)
    (C:=localOscillationRealConstant d A) (R:=2*rowCap d)
    (localOscillationRealConstant_nonneg d A) (by unfold rowCap;positivity)
    D (fun k q=>(d:ℝ)*a k q) ψ hD (fun k q=>mul_nonneg (Nat.cast_nonneg _) (ha0 k q)) hψ
    (by
      intro k hk p hp j
      have HH:=dyadicOscillation_local_cost hs hLp hL hα ha hd N k hk hg hgc hLip hbox (hpad k hk) hp j
      simpa only [←mul_sum] using HH)
    (fun k hk p hp j=>gridSpatialWeight_local s (forwardScale_pos hs N) (forwardScale_half s₀ N) hτ z₀ lab Θ ν u hu hum N k hk hd
      (hpad' k hk) hp j)
  have hDtot:(∑k∈range (N+1),∑p,D k p)≤4*(11:ℝ)^d*(d:ℝ)*V:=by
    unfold D coordinateLocalCharge
    rw [sum_reverse_levels (fun k=>∑p:LatticeIndex d M,∑i:Fin d,directionalLocalCharge hg hgc
      (EuclideanSpace.single i 1) hs M k (gridNeighborhood 5 p)) N]
    have HH:=actualLocalCharge_total hg hgc hs M hm N 5 (fun i:Fin d=>EuclideanSpace.single i 1)
    norm_num [V,EuclideanSpace.single, PiLp.norm_single,nsmul_eq_mul] at HH ⊢
    exact HH
  have Hforward:=actualForward_weights (actualGradient_integrable hg hgc) e₀ he₀ hs N B hboxB hM hτ hτmax z₀ lab u hu hum ν hν
  have hA:(∑k∈range (N+1),∑q,a k q*ψ k q)≤ historyGridConstant d τ*V:=Hforward.1
  have hA':(∑k∈range (N+1),∑q,ψ k q*((d:ℝ)*a k q))≤(d:ℝ)*(historyGridConstant d τ*V):=by
    have he:∀k q,ψ k q*((d:ℝ)*a k q)=(d:ℝ)*(a k q*ψ k q):=by intro k q;ring
    simp_rw [he,←mul_sum]
    exact mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg _)
  refine H.trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hC:=localOscillationRealConstant_nonneg d A
  have hR:0 ≤ 2*rowCap d:=by unfold rowCap;positivity
  have hh:=add_le_add (mul_le_mul_of_nonneg_left hDtot hR)
    (mul_le_mul_of_nonneg_left hA' (Nat.cast_nonneg (11^d)))
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hC (Nat.cast_nonneg _))).trans_eq ?_
  unfold spatialBudgetConstant
  ring

end
end R17

end

/-! ## R17.ActualDyadicBadBudget -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2800000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Complete actual source (5.6), uniform in all grid sizes and
levels. The finite direction-family cardinality is fixed before g. -/
theorem actualDyadicBadBudget (n:ℕ) (hd:2≤ n+1) {amin A L:ℝ}
    (hamin:0< amin) (hA:amin≤ A) (hL:1≤ L) (hL':2*A+4≤ L)
    {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/40):
    ∃Cbad:ℝ,0 ≤ Cbad ∧ ∀(α:ℝ) (_:amin≤α) (_:α≤ A)
      {g:X (n+1)→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0< s₀) (M N B:ℕ) (_:Function.support g⊆coordinateBox (n+1) (s₀*(B:ℝ)))
      (_:(B:ℝ)+30*(2:ℝ)^N< M)
      (e₀:X (n+1)) (_:‖e₀‖=1) (z₀:LatticeIndex (n+1) M)
      (lab:I→X (n+1)) (u:I→ℝ) (_:∀i,0≤ u i) (_:∑i,u i=1)
      (ν:ℕ→LatticeIndex (n+1) M→I)
      (_:∀k z,‖lab (ν k z)-preferredDirection (forwardMass s₀ N (gradient g) k)
        (forwardDirection e₀ s₀ N (gradient g) k) z‖≤τ/16)
      (e:I→OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1)) (_:∀i,e i i0=lab i),
      let s:=forwardScale s₀ N
      let a:=forwardMass (M:=M) s₀ N (gradient g)
      let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
      let Θ:=fun k=>preferredDirection (a k) (θ k)
      (∑k∈range (N+1),∑i:I,∫⁻x,ENNReal.ofReal
        (gridLabelMarginal s τ z₀ lab Θ ν u k i x*
         reverseConeError (lab i) (gradient (dyadicG s₀ N L α g k) x) (apertureConeGamma (n+1))) ∂volume)≤
         ENNReal.ofReal (Cbad*(∫x,‖gradient g x‖ ∂volume)):=by
  obtain ⟨C,hC,H⟩:=dyadicBadError_local_cost n hd hamin hA hL hL'
  let d:=n+1
  let Cd:ℝ:=4*(11:ℝ)^d*(2*(Fintype.card (ConeIndex d):ℝ)*(Fintype.card I:ℝ))
  let Ca:ℝ:=(Fintype.card I:ℝ)/(τ/16)^2*angularGridConstant d
  let Cbad:=C*((d+1)^d:ℕ)*(Cd+(11^d:ℕ)*Ca)
  have hCd:0 ≤ Cd:=by unfold Cd;positivity
  have hCa:0 ≤ Ca:=mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (angularGridConstant_nonneg d)
  have hCbad:0 ≤ Cbad:=mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (add_nonneg hCd (mul_nonneg (Nat.cast_nonneg _) hCa))
  refine ⟨Cbad,hCbad,?_⟩
  intro α hαmin hαA g hg hgc K hLip s₀ hs M N B hS hM e₀ he₀ z₀ lab u hu hum ν hν e i0 he
  let s:=forwardScale s₀ N
  let a:=forwardMass (M:=M) s₀ N (gradient g)
  let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let ψ:=fun (i:I) k q=>gridBadLabelSup s τ z₀ lab Θ ν u k q i
  let D:=fun (i:I) k (p:LatticeIndex d M)=>coneLocalCharge hg hgc hs M (N-k) (gridNeighborhood 5 p) (e i) i0
  let A':=fun (i:I) k (q:LatticeIndex d M)=>badGridMass (s k) g (lab i) e₀ q
  let V:=∫x,‖gradient g x‖ ∂volume
  let E:=fun (i:I) k (x:X d)=>reverseConeError (lab i) (gradient (dyadicG s₀ N L α g k) x) (apertureConeGamma d)
  let W:=fun (i:I) k=>gridLabelMarginal s τ z₀ lab Θ ν u k i
  have hd0:0< d:=by dsimp [d];omega
  have hLp:0< L:=by linarith
  have hα:0 ≤ α:=hamin.le.trans hαmin
  have hD:∀i k p,0 ≤ D i k p:=fun i k p=>coneLocalCharge_nonneg hg hgc hs M (N-k) _ (e i) i0
  have hA':∀i k q,0 ≤ A' i k q:=fun i k q=>badGridMass_nonneg _ _ _ _ _
  have hψ:∀i k q,0 ≤ ψ i k q:=by
    intro i k q
    let x:=gridCenter (s k) q.1
    have hx:x∈receiverCube (s k) q:=by intro j;change |x j-gridCenter (s k) q.1 j|≤24*s k;simp only [x,sub_self,abs_zero];exact mul_nonneg (by norm_num) (forwardScale_pos hs N k).le
    exact (gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k i x).1.trans
      (gridBadLabelSup_ge s hτ z₀ lab Θ ν u hu hum k q i hx)
  have hM0:0< M:=by exact_mod_cast ((show (0:ℝ)≤(B:ℝ)+30*(2:ℝ)^N by positivity).trans_lt hM)
  have hboxB:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(B:ℝ):=fun y hy=>coordinateBox_bound_gradient hS hy
  have hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ):=fun y hy i=>
    (hboxB y hy i).trans (mul_le_mul_of_nonneg_left (by linarith [show 0≤30*(2:ℝ)^N by positivity]) hs.le)
  have hpad:∀k≤ N,s₀*(B:ℝ)+8*s k< s k*(M:ℝ):=fun k hk=>forward_mesh_padding hs hM hk
  have hpad':∀k≤ N,s₀*(B:ℝ)+4*s k< s k*(M:ℝ):=fun k hk=>by linarith [hpad k hk,forwardScale_pos hs N k]
  have hEs:∀i k,Function.support (E i k)⊆coordinateBox d (s₀*(B:ℝ)+s k):=by
    intro i k
    apply reverseConeError_support
    exact signedBand_coordinate_support hg.continuous hS hα hαA hLp hL' (forwardScale_pos hs N k)
      isCompact_Icc (dyadicBand_nonempty hs hLp N k)
      (fun r hr=>⟨(dyadicRadius_pos hs hLp N k).trans_le hr.1,hr.2.trans_eq (by unfold dyadicRadius;ring)⟩)
  have Hloc:∀i:I,(∑k∈range (N+1),∫⁻x,ENNReal.ofReal (W i k x*E i k x) ∂volume)≤
      ENNReal.ofReal (C*((d+1)^d:ℕ)*((∑k∈range (N+1),∑p,D i k p)+(11^d:ℕ)*(∑k∈range (N+1),∑q,ψ i k q*A' i k q))) :=by
    intro i
    have HH:=realWeightedLevelSum s (forwardScale_pos hs N) hd0 N hpad' (E i) (W i)
      (fun k=>reverseConeError_measurable _ _ _) (fun k=>gridLabelMarginal_measurable s (forwardScale_pos hs N) τ z₀ lab Θ ν u k i)
      (fun k x=>reverseConeError_nonneg _ _ _) (fun k x=>(gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k i x).1)
      (fun k _=>hEs i k) (C:=C) (R:=1) hC zero_le_one (D i) (A' i) (ψ i) (hD i) (hA' i) (hψ i)
      (by
        intro k hk p hp j
        have Hloc:=H α hαmin hαA hg hgc hLip hs M N k hk hbox (e i) i0 e₀ (hpad k hk) p hp j
        simpa only [he i] using Hloc)
      (by
        intro k hk p hp j
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
        exact ⟨(gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k i x).2,
          fun q hq=>gridBadLabelSup_ge s hτ z₀ lab Θ ν u hu hum k q i (validMesh_receiverCube (forwardScale_pos hs N k) hd0 hq j hx)⟩)
    simpa only [one_mul] using HH
  have HDtot:(∑i:I,∑k∈range (N+1),∑p,D i k p)≤ Cd*V:=by
    unfold D coneLocalCharge
    have Hrev:∀i:I,(∑k∈range (N+1),∑p:LatticeIndex d M,∑j:ConeIndex d,
        directionalLocalCharge hg hgc (coneVec (e i) i0 j) hs M (N-k) (gridNeighborhood 5 p))=
        ∑k∈range (N+1),∑p:LatticeIndex d M,∑j:ConeIndex d,
          directionalLocalCharge hg hgc (coneVec (e i) i0 j) hs M k (gridNeighborhood 5 p):=fun i=>
      sum_reverse_levels (fun k=>∑p:LatticeIndex d M,∑j:ConeIndex d,directionalLocalCharge hg hgc (coneVec (e i) i0 j) hs M k (gridNeighborhood 5 p)) N
    refine (le_of_eq (sum_congr rfl (fun i _=>Hrev i))).trans ?_
    have Hsum:(∑i:I,∑k∈range (N+1),∑p:LatticeIndex d M,∑j:ConeIndex d,
      directionalLocalCharge hg hgc (coneVec (e i) i0 j) hs M k (gridNeighborhood 5 p))=
      ∑k∈range (N+1),∑p:LatticeIndex d M,∑ij:I×ConeIndex d,
        directionalLocalCharge hg hgc (coneVec (e ij.1) i0 ij.2) hs M k (gridNeighborhood 5 p):=by
      rw [sum_comm]
      apply sum_congr rfl;intro k _
      rw [sum_comm]
      apply sum_congr rfl;intro p _
      rw [Fintype.sum_prod_type]
    rw [Hsum]
    have Htot:=actualLocalCharge_total hg hgc hs M hM0 N 5 (fun ij:I×ConeIndex d=>coneVec (e ij.1) i0 ij.2)
    refine Htot.trans ?_
    have Hv:(∑ij:I×ConeIndex d,‖coneVec (e ij.1) i0 ij.2‖)≤2*(Fintype.card (ConeIndex d):ℝ)*(Fintype.card I:ℝ):=by
      calc
        _≤∑ij:I×ConeIndex d,(2:ℝ):=sum_le_sum fun ij _=>coneVec_norm_le_two _ _ _
        _=_:=by rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul];ring
    have H3:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hv (show 0≤(4:ℝ)*(2*5+1)^d by positivity))
      (show 0 ≤ V from integral_nonneg fun _=>norm_nonneg _)
    norm_num [V,Cd,d] at H3 ⊢
    exact H3
  have Hforward:=actualForward_weights (actualGradient_integrable hg hgc) e₀ he₀ hs N B hboxB hM hτ hτmax z₀ lab u hu hum ν hν
  have HAtot:(∑i:I,∑k∈range (N+1),∑q,ψ i k q*A' i k q)≤ Ca*V:=by
    rw [sum_comm]
    have Hsum:∀k∈range (N+1),(∑i:I,∑q,ψ i k q*A' i k q)=
        ∑q,a k q*(∑i∈univ.filter (fun i=>1/4<‖lab i-θ k q‖),ψ i k q):=by
      intro k hk
      have hk':k≤ N:=by have H:=mem_range.mp hk;omega
      rw [sum_comm]
      apply sum_congr rfl
      intro q _
      have H:∀i,ψ i k q*A' i k q=if 1/4<‖lab i-θ k q‖ then a k q*ψ i k q else 0:=by
        intro i
        unfold A' badGridMass a θ forwardMass forwardDirection s
        rw [forwardScale_physical s₀ hk']
        split_ifs <;> simp [mul_comm]
      calc
        _=∑i:I,if 1/4<‖lab i-θ k q‖ then a k q*ψ i k q else 0:=sum_congr rfl (fun i _=>H i)
        _=∑i∈univ.filter (fun i=>1/4<‖lab i-θ k q‖),a k q*ψ i k q:=by rw [sum_filter]
        _=_:=by rw [←mul_sum]
    rw [sum_congr rfl Hsum]
    exact Hforward.2
  change (∑k∈range (N+1),∑i:I,∫⁻x,ENNReal.ofReal (W i k x*E i k x) ∂volume)≤_
  rw [sum_comm]
  refine (sum_le_sum fun i _=>Hloc i).trans ?_
  have hInner:∀i,0 ≤ (∑k∈range (N+1),∑p,D i k p)+(11^d:ℕ)*(∑k∈range (N+1),∑q,ψ i k q*A' i k q):=fun i=>
    add_nonneg (sum_nonneg fun k _=>sum_nonneg fun p _=>hD i k p)
      (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun k _=>sum_nonneg fun q _=>mul_nonneg (hψ i k q) (hA' i k q)))
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _=>mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (hInner i)),←mul_sum]
  apply ENNReal.ofReal_le_ofReal
  rw [sum_add_distrib,←mul_sum]
  have HH:=add_le_add HDtot (mul_le_mul_of_nonneg_left HAtot (Nat.cast_nonneg (11^d)))
  refine (mul_le_mul_of_nonneg_left HH (mul_nonneg hC (Nat.cast_nonneg _))).trans_eq ?_
  unfold Cbad
  ring

end
end R17

end
/-! ## R17.HistoryVariation -/

@[expose] public section
namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

/-- Full actual finite-depth signed integration-by-parts bound.
All scalar functions are true compactly supported Lipschitz functions,
all history probabilities are the actual finite Markov law, and the
increment envelope is the literal shared-radius oscillation estimate.
Neither global variation nor the integrated cancellation is assumed. -/
theorem finite_history_variation (N:ℕ) (P:ℕ→I→I→X d→ℝ)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤ u a) (hu0:∀a,0< a.1.val→u a=0)
    (hum:∑a,u a=1) (hP:∀k x,RowStochastic (fun i j=>P k i j x))
    (hPL:∀k i j,∃K:ℝ≥0,LipschitzWith K (P k i j))
    (G H:ℕ→X d→ℝ) {KG KH:ℝ≥0}
    (hGL:∀k,LipschitzWith KG (G k)) (hHL:∀k,LipschitzWith KH (H k))
    (hGC:∀k,HasCompactSupport (G k)) (hHC:∀k,HasCompactSupport (H k))
    (lab:I→X d) (hlab:∀n,‖lab n‖=1)
    (v:ℕ→X d→ℝ) (hvi:∀k,Integrable (v k) volume) (hv0:∀k x,0≤ v k x)
    (hv:∀i k,i≤ k→k≤ N→∀x,|blockIncrement G H i k x|≤ v k x)
    {γ:ℝ} (hγ:0≤γ):
    γ*(∫ x,‖gradient (blockMaximum G 0 N) x‖ ∂volume)≤
      (∑k∈range (N+1),∫ x,runStartRate N P u k x*‖gradient (H k) x‖ ∂volume)+
      (∑k∈range (N+1),∫ x,v k x*runDerivativeRate N P u k x ∂volume)+
      (1+γ)*(∑k∈range (N+1),∑n:I,∫ x,runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ ∂volume):=by
  let b:=spatialRunMass N P u
  choose Kb hKb using (fun k i n=>spatialRunMass_lipschitz N P u hu hum hP hPL k i n)
  have hB(k:ℕ)(i:Fin (N+1))(n:I)(x:X d):‖b k i n x‖≤(1:ℝ):=by
    have H:=spatialRunMass_bounds N P u hu hum hP k i n x
    simpa [b,Real.norm_of_nonneg H.1] using H.2
  have hBaseOne(k:ℕ)(i:Fin (N+1))(n:I):
      Integrable (fun x=>b k i n x*‖gradient (H k) x‖) volume:=
    (lipschitz_compact_gradient_norm_integrable (hHL k) (hHC k)).bdd_mul (c:=1)
      (hKb k i n).continuous.aestronglyMeasurable (Filter.Eventually.of_forall (hB k i n))
  have hBase(k:ℕ):
      Integrable (fun x=>runStartRate N P u k x*‖gradient (H k) x‖) volume:=by
    simpa only [runStartRate,b,Finset.sum_mul] using
      (integrable_finsetSum (univ:Finset I) (fun n _=>hBaseOne k (timeTag N k) n))
  have hErrOne(k:ℕ)(i:Fin (N+1))(n:I):
      Integrable (fun x=>b k i n x*reverseConeError (lab n) (gradient (G k) x) γ) volume:=
    (lipschitz_compact_cone_error_integrable (hGL k) (hGC k) (lab n) γ).bdd_mul (c:=1)
      (hKb k i n).continuous.aestronglyMeasurable (Filter.Eventually.of_forall (hB k i n))
  have hErr(k:ℕ)(n:I):
      Integrable (fun x=>runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ) volume:=by
    simpa only [runLabelRate,b,Finset.sum_mul] using
      (integrable_finsetSum (univ:Finset (Fin (N+1))) (fun i _=>hErrOne k i n))
  let A:=fun k:ℕ=>fun x:X d=>runStartRate N P u k x*‖gradient (H k) x‖
  let Z:=fun k:ℕ=>fun x:X d=>∑i:Fin (N+1),∑n:I,b k i n x*fderiv ℝ (blockIncrement G H i.val k) x (lab n)
  let V:=fun k:ℕ=>fun x:X d=>v k x*runDerivativeRate N P u k x
  let E:=fun k:ℕ=>fun x:X d=>∑n:I,runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ
  have hTerm(k:ℕ)(hk:k≤ N)(i:Fin (N+1))(n:I):
      Integrable (fun x=>b k i n x*fderiv ℝ (blockIncrement G H i.val k) x (lab n)) volume ∧
      Integrable (fun x=>v k x*‖fderiv ℝ (b k i n) x‖) volume ∧
      (∫ x,b k i n x*fderiv ℝ (blockIncrement G H i.val k) x (lab n) ∂volume)≤
        ∫ x,v k x*‖fderiv ℝ (b k i n) x‖ ∂volume:=by
    by_cases hi:i.val≤ k
    · obtain ⟨K,hK⟩:=blockIncrement_lipschitz G H hGL hHL i.val k
      exact lipschitz_increment_IBP_bound (hKb k i n) hK (hB k i n)
        (blockIncrement_compact G H hGC hHC _ _) (hvi k) (hv0 k)
        (hv i.val k hi hk) (hlab n)
    · have he:b k i n=0:=spatialRunMass_future_zero N P u hu0 hk (lt_of_not_ge hi) n
      simp only [he,Pi.zero_apply,zero_mul,fderiv_zero,norm_zero,mul_zero,integral_zero,le_refl]
      exact ⟨integrable_zero _ _ _,integrable_zero _ _ _, trivial⟩
  have hZi(k:ℕ)(hk:k≤ N):Integrable (Z k) volume:=
    integrable_finsetSum _ (fun i _=>integrable_finsetSum _ (fun n _=>(hTerm k hk i n).1))
  have hVi(k:ℕ)(hk:k≤ N):Integrable (V k) volume:=by
    simpa only [V,runDerivativeRate,b,mul_sum] using
      (integrable_finsetSum (univ:Finset (Fin (N+1))) (fun i _=>
        integrable_finsetSum (univ:Finset I) (fun n _=>(hTerm k hk i n).2.1)))
  have hEi(k:ℕ):Integrable (E k) volume:=integrable_finsetSum _ (fun n _=>hErr k n)
  have hZV(k:ℕ)(hk:k≤ N):(∫ x,Z k x ∂volume)≤∫ x,V k x ∂volume:=by
    unfold Z V runDerivativeRate
    simp_rw [mul_sum]
    rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun n _=>(hTerm k hk i n).1)),
      integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun n _=>(hTerm k hk i n).2.1))]
    apply sum_le_sum
    intro i _
    rw [integral_finsetSum _ (fun n _=>(hTerm k hk i n).1),
      integral_finsetSum _ (fun n _=>(hTerm k hk i n).2.1)]
    exact sum_le_sum (fun n _=>(hTerm k hk i n).2.2)
  have hAeG:∀ᵐ x ∂(volume:Measure (X d)),∀k,DifferentiableAt ℝ (G k) x:=
    ae_all_iff.mpr (fun k=>(hGL k).ae_differentiableAt (μ:=volume))
  have hAeH:∀ᵐ x ∂(volume:Measure (X d)),∀k,DifferentiableAt ℝ (H k) x:=
    ae_all_iff.mpr (fun k=>(hHL k).ae_differentiableAt (μ:=volume))
  have hAeQ:∀ᵐ x ∂(volume:Measure (X d)),∀i k,DifferentiableAt ℝ (blockMaximum G i k) x:=
    ae_all_iff.mpr (fun i=>ae_all_iff.mpr (fun k=>(blockMaximum_lipschitz G hGL i k).ae_differentiableAt (μ:=volume)))
  have hPoint:∀ᵐ x ∂(volume:Measure (X d)),
    γ*‖gradient (blockMaximum G 0 N) x‖≤
      (∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x)+(1+γ)*(∑k∈range (N+1),E k x):=by
    filter_upwards [hAeG,hAeH,hAeQ] with x hxG hxH hxQ
    exact fullMaximum_history_timeMajor N P u hu hu0 hum hP G H lab hlab hxG hxH hxQ hγ
  have hAS:Integrable (fun x=>∑k∈range (N+1),A k x) volume:=
    integrable_finsetSum _ (fun k _=>hBase k)
  have hZS:Integrable (fun x=>∑k∈range (N+1),Z k x) volume:=
    integrable_finsetSum _ (fun k hk=>hZi k (Nat.le_of_lt_succ (mem_range.mp hk)))
  have hES:Integrable (fun x=>∑k∈range (N+1),E k x) volume:=
    integrable_finsetSum _ (fun k _=>hEi k)
  have hL:Integrable (fun x=>γ*‖gradient (blockMaximum G 0 N) x‖) volume:=
    (lipschitz_compact_gradient_norm_integrable (blockMaximum_lipschitz G hGL 0 N)
      (blockMaximum_compact G hGC 0 N)).const_mul γ
  have hI:=integral_mono_ae hL ((hAS.add hZS).add (hES.const_mul (1+γ))) hPoint
  change (∫ x,γ*‖gradient (blockMaximum G 0 N) x‖ ∂volume)≤∫ x,(∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x)+(1+γ)*(∑k∈range (N+1),E k x) ∂volume at hI
  have hRHS:(∫ x,(∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x)+(1+γ)*(∑k∈range (N+1),E k x) ∂volume)=
      (∑k∈range (N+1),∫ x,A k x ∂volume)+(∑k∈range (N+1),∫ x,Z k x ∂volume)+(1+γ)*(∑k∈range (N+1),∫ x,E k x ∂volume):=by
    calc
      _=(∫ x,(∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x) ∂volume)+
          (∫ x,(1+γ)*(∑k∈range (N+1),E k x) ∂volume):=
        integral_add (hAS.add hZS) (hES.const_mul (1+γ))
      _=((∫ x,∑k∈range (N+1),A k x ∂volume)+(∫ x,∑k∈range (N+1),Z k x ∂volume))+
          (1+γ)*(∫ x,∑k∈range (N+1),E k x ∂volume):=by
        have h:=integral_add hAS hZS
        change (∫ x,(∑k∈range (N+1),A k x)+(∑k∈range (N+1),Z k x) ∂volume)=_ at h
        rw [h,integral_const_mul]
      _=_:=by
        rw [integral_finsetSum _ (fun k _=>hBase k),
          integral_finsetSum _ (fun k hk=>hZi k (Nat.le_of_lt_succ (mem_range.mp hk))),
          integral_finsetSum _ (fun k _=>hEi k)]
  rw [integral_const_mul,hRHS] at hI
  refine hI.trans ?_
  have hEeq(k:ℕ):(∫ x,E k x ∂volume)=∑n:I,∫ x,runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ ∂volume:=
    integral_finsetSum _ (fun n _=>hErr k n)
  simp_rw [hEeq]
  apply add_le_add_left
  exact add_le_add_right (sum_le_sum (fun k hk=>hZV k (Nat.le_of_lt_succ (mem_range.mp hk)))) _

end
end R17

end

/-! ## R17.GridHistoryReceiver -/

@[expose] public section
namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def gridHistoryRows (s:ℕ→ℝ) (τ:ℝ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (k:ℕ) (i j:I) (x:X d):ℝ:=
  gridMixedRow (s k) τ z₀ lab (Θ k) (ν k) k x i j

lemma labelProjection_mass {N:ℕ} (u:Fin (N+1)×I→ℝ):
    (∑n:I,labelProjection u n)=∑a,u a:=by
  unfold labelProjection
  rw [sum_comm,Fintype.sum_prod_type]

/-- Exact literal new-run mass equals expected replacement rate,
including the forced initial row. -/
theorem grid_history_start_eq_rate (N:ℕ) (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16)
    (u:Fin (N+1)×I→ℝ) (hu0:∀a,0< a.1.val→u a=0) (hum:∑a,u a=1)
    {k:ℕ} (hk:k≤ N) (x:X d):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    runStartRate N P u k x=∑i,marginals (fun l a b=>P l a b x) (labelProjection u) k i*
      gridMixedRate (s k) τ z₀ lab (Θ k) k x i:=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  have hP:∀l,RowStochastic (fun a b=>P l a b x):=
    fun l=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  change runStartRate N P u k x=_
  unfold runStartRate spatialRunMass
  cases k with
  | zero=>
    rw [runMass_start_zero N (fun l a b=>P l a b x) u hP hum hu0]
    simp only [marginals,gridMixedRate,if_pos rfl,if_true,mul_one]
    rw [labelProjection_mass,hum]
  | succ k=>
    rw [runMass_start_succ N (fun l a b=>P l a b x) u hP hu0 (by omega)]
    apply sum_congr rfl
    intro i _
    congr 1
    unfold P gridHistoryRows gridMixedRow gridMixedRate
    simp only [Nat.succ_ne_zero,if_false]
    unfold gridReplacementRow gridReplacementRate
    rw [replacementRow_diagonal hτ lab _ _ _ (hν (k+1)) (paddedHat_sum _ _ _) i]
    ring

lemma grid_history_label_eq_marginal (N:ℕ) (s:ℕ→ℝ) (τ:ℝ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:Fin (N+1)×I→ℝ) (k:ℕ)(n:I)(x:X d):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    runLabelRate N P u k n x = marginals (fun l a b=>P l a b x) (labelProjection u) (k+1) n:=by
  exact runMass_label N _ u k n

/-- Exact expected row cost includes the real new-run rate and true
weighted derivative norm of transition rows. -/
theorem grid_history_expected_cost_eq (N:ℕ) (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16)
    (u:Fin (N+1)×I→ℝ) (hu0:∀a,0< a.1.val→u a=0) (hum:∑a,u a=1)
    {k:ℕ}(hk:k≤ N)(x:X d):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    gridExpectedCost s τ z₀ lab Θ ν (labelProjection u) k x=
      runStartRate N P u k x+s k*(∑n,marginals (fun l a b=>P l a b x) (labelProjection u) k n*
        ∑j,‖fderiv ℝ (P k n j) x‖):=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  change _=runStartRate N P u k x+_
  rw [grid_history_start_eq_rate N s hτ z₀ lab Θ ν hν u hu0 hum hk x]
  unfold gridExpectedCost gridMixedCost
  change (∑i,marginals (fun l a b=>P l a b x) (labelProjection u) k i*
    (gridMixedRate (s k) τ z₀ lab (Θ k) k x i+s k*∑j,‖fderiv ℝ (P k i j) x‖))=_
  simp_rw [mul_add,sum_add_distrib]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

/-- Full dyadic R/T receiver: start charge + physical-scale derivative
charge of genuine joint start/label histories is bounded by one causal
geometrically decayed convolution of the actual expected row costs. -/
theorem grid_history_RT_bound (N:ℕ) (s:ℕ→ℝ) (hs:∀k,0< s k) (hhalf:∀k,s (k+1)=s k/2)
    {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M) (lab:I→X d)
    (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤ u a) (hu0:∀a,0< a.1.val→u a=0) (hum:∑a,u a=1)
    {k:ℕ}(hk:k≤ N)(x:X d)
    (hd:∀l i j,DifferentiableAt ℝ (gridHistoryRows s τ z₀ lab Θ ν l i j) x):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    runStartRate N P u k x+s k*runDerivativeRate N P u k x≤
      pastDecay (fun l=>gridExpectedCost s τ z₀ lab Θ ν (labelProjection u) l x) (k+1):=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  let r:=fun l=>runStartRate N P u l x
  let D:=fun l=>∑n,marginals (fun j a b=>P j a b x) (labelProjection u) l n*∑j,‖fderiv ℝ (P l n j) x‖
  let c:=fun l=>gridExpectedCost s τ z₀ lab Θ ν (labelProjection u) l x
  have hP:∀l,RowStochastic (fun a b=>P l a b x):=
    fun l=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  have hu':∀n,0≤ labelProjection u n:=fun n=>sum_nonneg (fun i _=>hu (i,n))
  have hD(l:ℕ):0≤ D l:=sum_nonneg (fun n _=>mul_nonneg
    (marginals_nonneg _ _ hu' hP l n) (sum_nonneg (fun j _=>norm_nonneg _)))
  have hr(l:ℕ):0≤ r l:=sum_nonneg (fun n _=>
    (spatialRunMass_bounds N P u hu hum (fun l y=>gridMixedRow_stochastic hτ z₀ lab _ _ _ y) l (timeTag N l) n x).1)
  have H:=runMass_spatial_gradient N P u hu hP hd k
  change runDerivativeRate N P u k x≤∑l∈range (k+1),D l at H
  change r k+s k*runDerivativeRate N P u k x≤ pastDecay c (k+1)
  rw [pastDecay_sum_formula]
  have hA:r k≤∑l∈range (k+1),(1/2:ℝ)^(k-l)*r l:=by
    have H:=single_le_sum (f:=fun l=>(1/2:ℝ)^(k-l)*r l) (fun l _=>mul_nonneg (by positivity) (hr l))
      (show k∈range (k+1) from mem_range.mpr (Nat.lt_succ_self k))
    simpa only [Nat.sub_self,pow_zero,one_mul] using H
  have hB:s k*runDerivativeRate N P u k x≤∑l∈range (k+1),(1/2:ℝ)^(k-l)*(s l*D l):=by
    refine (mul_le_mul_of_nonneg_left H (hs k).le).trans_eq ?_
    rw [mul_sum]
    apply sum_congr rfl
    intro l hl
    have hlk:l≤ k:=Nat.le_of_lt_succ (mem_range.mp hl)
    rw [←halvingScale_ratio s hs hhalf hlk]
    field_simp [(hs l).ne'] <;> ring
  refine (add_le_add hA hB).trans_eq ?_
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro l hl
  have hlN:l≤ N:=(Nat.le_of_lt_succ (mem_range.mp hl)).trans hk
  rw [←mul_add]
  congr 1
  exact (grid_history_expected_cost_eq N s hτ z₀ lab Θ ν hν u hu0 hum hlN x).symm

/-- The actual grid transition rows are differentiable simultaneously
at Lebesgue-a.e. point, by their genuine Lipschitz bounds and Rademacher.
The separate grid-good hat event can be intersected with this event. -/
theorem grid_history_rows_ae_diff (s:ℕ→ℝ)(hs:∀k,0< s k)(τ:ℝ)
    (z₀:LatticeIndex d M)(lab:I→X d)(Θ:ℕ→LatticeIndex d M→X d)(ν:ℕ→LatticeIndex d M→I):
    ∀ᵐ x ∂(volume:Measure (X d)),∀l i j,DifferentiableAt ℝ (gridHistoryRows s τ z₀ lab Θ ν l i j) x:=by
  apply ae_all_iff.mpr
  intro l
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  obtain ⟨K,hK⟩:=gridMixedRow_lipschitz (hs l) τ z₀ lab (Θ l) (ν l) l i j
  exact hK.ae_differentiableAt (μ:=volume)

end
end R17

end

/-! ## R17.ActualHistoryCombine -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d M:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

lemma ofReal_integral_le_lintegral_nonneg {f:X d→ℝ} (hf:∀x,0≤ f x):
    ENNReal.ofReal (∫x,f x ∂volume)≤∫⁻x,ENNReal.ofReal (f x) ∂volume:=by
  by_cases hI:Integrable f volume
  · rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hf)]
  · rw [integral_undef hI,ENNReal.ofReal_zero];exact zero_le

/-- Actual integrated baseline and signed-increment derivative costs
are bounded by the common genuine past-decay weight, using the
already proved actual R/T history bound. -/
theorem gridHistory_spatial_integrals_bound (N:ℕ) (s:ℕ→ℝ) (hs:∀k,0< s k)
    (hhalf:∀k,s (k+1)=s k/2) {τ:ℝ} (hτ:0<τ) (z₀:LatticeIndex d M)
    (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d) (ν:ℕ→LatticeIndex d M→I)
    (hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤ u a) (hu0:∀a,0< a.1.val→u a=0)
    (hum:∑a,u a=1) (H:ℕ→X d→ℝ) (v:ℕ→X d→ℝ) (hv:∀k x,0≤ v k x)
    {R:ℝ} (hR:0≤ R)
    (hbudget:(∑k∈range (N+1),∫⁻x,ENNReal.ofReal
      (gridSpatialWeight s τ z₀ lab Θ ν (labelProjection u) k x*(‖gradient (H k) x‖+v k x/s k)) ∂volume)≤ ENNReal.ofReal R):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    (∑k∈range (N+1),∫x,runStartRate N P u k x*‖gradient (H k) x‖ ∂volume)+
    (∑k∈range (N+1),∫x,v k x*runDerivativeRate N P u k x ∂volume)≤ R:=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  let A:=fun k (x:X d)=>runStartRate N P u k x*‖gradient (H k) x‖
  let B:=fun k (x:X d)=>v k x*runDerivativeRate N P u k x
  let W:=gridSpatialWeight s τ z₀ lab Θ ν (labelProjection u)
  have hP:∀k x,RowStochastic (fun i j=>P k i j x):=fun k x=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  have hPL:∀k i j,∃K:ℝ≥0,LipschitzWith K (P k i j):=fun k i j=>gridMixedRow_lipschitz (hs k) τ z₀ lab _ _ _ i j
  have hstart:∀k x,0 ≤ runStartRate N P u k x:=fun k x=>sum_nonneg fun i _=>
    (spatialRunMass_bounds N P u hu hum hP k (timeTag N k) i x).1
  have hder:∀k x,0 ≤ runDerivativeRate N P u k x:=fun k x=>sum_nonneg fun i _=>sum_nonneg fun n _=>norm_nonneg _
  have hA:∀k x,0 ≤ A k x:=fun k x=>mul_nonneg (hstart k x) (norm_nonneg _)
  have hB:∀k x,0 ≤ B k x:=fun k x=>mul_nonneg (hv k x) (hder k x)
  have hmA:∀k,Measurable (A k):=by
    intro k
    unfold A runStartRate
    apply Measurable.mul
    · apply Finset.measurable_sum
      intro i _
      obtain ⟨K,hK⟩:=spatialRunMass_lipschitz N P u hu hum hP hPL k (timeTag N k) i
      exact hK.continuous.measurable
    · exact ((InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)).norm
  have hloc:∀k∈range (N+1),ENNReal.ofReal ((∫x,A k x ∂volume)+(∫x,B k x ∂volume))≤
      ∫⁻x,ENNReal.ofReal (W k x*(‖gradient (H k) x‖+v k x/s k)) ∂volume:=by
    intro k hk
    rw [ENNReal.ofReal_add (integral_nonneg (hA k)) (integral_nonneg (hB k))]
    refine (add_le_add (ofReal_integral_le_lintegral_nonneg (hA k)) (ofReal_integral_le_lintegral_nonneg (hB k))).trans ?_
    rw [←lintegral_add_left (hmA k).ennreal_ofReal]
    apply lintegral_mono_ae
    filter_upwards [grid_history_rows_ae_diff s hs τ z₀ lab Θ ν] with x hx
    rw [←ENNReal.ofReal_add (hA k x) (hB k x)]
    apply ENNReal.ofReal_le_ofReal
    have Hrt:=grid_history_RT_bound N s hs hhalf hτ z₀ lab Θ ν hν u hu hu0 hum (k:=k)
      (by have H:=mem_range.mp hk;omega) x hx
    have hRT:runStartRate N P u k x+s k*runDerivativeRate N P u k x ≤ W k x:=Hrt
    have h1:runStartRate N P u k x ≤ W k x:= (le_add_of_nonneg_right (mul_nonneg (hs k).le (hder k x))).trans hRT
    have h2:s k*runDerivativeRate N P u k x ≤ W k x:=(le_add_of_nonneg_left (hstart k x)).trans hRT
    have h3:runDerivativeRate N P u k x ≤ W k x/s k:=by
      apply (le_div_iff₀ (hs k)).mpr
      rwa [mul_comm]
    unfold A B
    rw [mul_add]
    apply add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    have hh:=mul_le_mul_of_nonneg_left h3 (hv k x)
    exact hh.trans_eq (by ring)
  change (∑k∈range (N+1),∫x,A k x ∂volume)+(∑k∈range (N+1),∫x,B k x ∂volume)≤ R
  rw [←sum_add_distrib]
  apply (ENNReal.ofReal_le_ofReal_iff hR).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _=>add_nonneg (integral_nonneg (hA k)) (integral_nonneg (hB k)))]
  exact (sum_le_sum hloc).trans hbudget

/-- Actual cone-error integrals are paid by the exact label marginal
(the source's ζ); conversion to nonnegative Haar integrals is literal. -/
theorem gridHistory_bad_integrals_bound (N:ℕ) (s:ℕ→ℝ) {τ:ℝ} (hτ:0<τ)
    (z₀:LatticeIndex d M) (lab:I→X d) (Θ:ℕ→LatticeIndex d M→X d)
    (ν:ℕ→LatticeIndex d M→I) (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤ u a)
    (hum:∑a,u a=1) (G:ℕ→X d→ℝ) (γ:ℝ) {R:ℝ} (hR:0≤ R)
    (hbudget:(∑k∈range (N+1),∑i:I,∫⁻x,ENNReal.ofReal
      (gridLabelMarginal s τ z₀ lab Θ ν (labelProjection u) k i x*
        reverseConeError (lab i) (gradient (G k) x) γ) ∂volume)≤ ENNReal.ofReal R):
    let P:=gridHistoryRows s τ z₀ lab Θ ν
    (∑k∈range (N+1),∑i:I,∫x,runLabelRate N P u k i x*
      reverseConeError (lab i) (gradient (G k) x) γ ∂volume)≤ R:=by
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  let F:=fun k i x=>runLabelRate N P u k i x*reverseConeError (lab i) (gradient (G k) x) γ
  have hP:∀k x,RowStochastic (fun i j=>P k i j x):=fun k x=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  have hF:∀k i x,0 ≤ F k i x:=fun k i x=>mul_nonneg
    (sum_nonneg fun j _=>(spatialRunMass_bounds N P u hu hum hP k j i x).1)
    (reverseConeError_nonneg _ _ _)
  change (∑k∈range (N+1),∑i:I,∫x,F k i x ∂volume)≤ R
  apply (ENNReal.ofReal_le_ofReal_iff hR).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun k _=>sum_nonneg fun i _=>integral_nonneg (hF k i))]
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun i _=>integral_nonneg (hF _ i))]
  refine (sum_le_sum fun k _=>sum_le_sum fun i _=>ofReal_integral_le_lintegral_nonneg (hF k i)).trans ?_
  have he:∀k i x,runLabelRate N P u k i x=gridLabelMarginal s τ z₀ lab Θ ν (labelProjection u) k i x:=
    fun k i x=>grid_history_label_eq_marginal N s τ z₀ lab Θ ν u k i x
  unfold F
  simp_rw [he]
  exact hbudget

end
end R17

end

/-! ## R17.FiniteDirectionNet -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)]

/-- A genuine finite net on the actual Euclidean unit sphere. Its
cardinality depends only on the dimension and the chosen radius, not
on the gradient, number of levels, or spatial grid. -/
theorem finite_unit_net {δ:ℝ} (hδ:0<δ):
    ∃ P:Finset (sphere (0:X d) 1),P.Nonempty ∧
      ∀u:X d,‖u‖=1→ ∃j:↥P,‖u-(j.1.1:X d)‖≤δ := by
  have H:=isCompact_sphere (0:X d) 1
  let U:=fun z:sphere (0:X d) 1=>ball (z.1:X d) δ
  have hcover:sphere (0:X d) 1⊆⋃z,U z:=by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,by simpa [U] using hδ⟩
  obtain ⟨P,hP⟩:=H.elim_finite_subcover U (fun _=>isOpen_ball) hcover
  have hnet:∀u:X d,‖u‖=1→ ∃j:↥P,‖u-(j.1.1:X d)‖≤δ := by
    intro u hu
    have H:=hP (show u∈sphere (0:X d) 1 from by simpa using hu)
    obtain ⟨z,hz⟩:=mem_iUnion.mp H
    obtain ⟨hzP,hzU⟩:=mem_iUnion.mp hz
    refine ⟨⟨z,hzP⟩,?_⟩
    exact (show dist u (z.1:X d)<δ from hzU).le
  obtain ⟨i⟩:=‹Nonempty (Fin d)›
  obtain ⟨j,_⟩:=hnet (EuclideanSpace.single i 1) (by simp)
  exact ⟨P,⟨j.1,j.2⟩,hnet⟩

/-- Each fixed unit label can be used as a designated direction of
a genuine orthonormal basis, with exactly d basis vectors. -/
theorem basis_with_unit_direction (n:X d) (hn:‖n‖=1) (i0:Fin d):
    ∃e:OrthonormalBasis (Fin d) ℝ (X d),e i0=n := by
  let v:Fin d→X d:=fun _=>n
  let S:Set (Fin d):={i0}
  have H:Orthonormal ℝ (S.restrict v):=by
    rw [orthonormal_iff_ite]
    intro i j
    have hi:i.1=i0:=i.2
    have hj:j.1=i0:=j.2
    have he:i=j:=Subtype.ext (hi.trans hj.symm)
    change @inner ℝ _ _ n n=(if i=j then 1 else 0)
    rw [if_pos he,real_inner_self_eq_norm_sq,hn,one_pow]
  obtain ⟨e,he⟩:=H.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace_fin]:Module.finrank ℝ (X d)=Fintype.card (Fin d))
  exact ⟨e,he i0 (mem_singleton i0)⟩

end
end R17

end

/-! ## R17.ActualSmoothVariation -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 3500000

lemma smooth_compact_lipschitz {d:ℕ} [Nonempty (Fin d)] {g:X d→ℝ}
    (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g):
    ∃K:ℝ≥0,LipschitzWith K g:=by
  obtain ⟨B,hB,hBd⟩:=contDiff_derivative_bounded hg hgc
  refine ⟨⟨B,hB⟩,lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by norm_num)) ?_⟩
  intro x
  exact_mod_cast hBd x

lemma smooth_compact_coordinate_enclosure {d:ℕ} [Nonempty (Fin d)] {g:X d→ℝ}
    (hgc:HasCompactSupport g) {s₀:ℝ} (hs:0< s₀):
    ∃B:ℕ,Function.support g⊆coordinateBox d (s₀*(B:ℝ)):=by
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:X d)).mp hgc.isBounded
  obtain ⟨B,hB⟩:=exists_nat_gt (max 1 (R/s₀))
  refine ⟨B,?_⟩
  intro x hx i
  have HH:‖x‖≤ R:=by simpa using hR (subset_tsupport _ hx)
  exact (PiLp.norm_apply_le x i).trans (HH.trans
    (((div_lt_iff₀ hs).mp ((le_max_right _ _).trans_lt hB)).le.trans_eq (mul_comm _ _)))

/-- Actual complete finite-smooth variation theorem for every full
dyadic band collection, uniform in all mesh scales, input support,
number of levels, and all apertures in the prescribed compact range.
The finite net is chosen before the function, and all actual gradient
densities, Markov probabilities, receiver measures, integration by parts
and signed maxima are constructed without analytic bridge assumptions. -/
theorem actual_smooth_dyadic_variation (n:ℕ) (hd:2≤ n+1) {amin A:ℝ}
    (hamin:0< amin) (hA:amin≤ A):
    let L:=2*A+4
    ∃C:ℝ,0< C ∧ ∀α:ℝ,amin≤α→α≤ A→
      ∀g:X (n+1)→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→
      ∀s₀:ℝ,0< s₀→∀N:ℕ,
      (∫x,‖gradient (signedBand (Set.Icc (dyadicRadius s₀ N L N)
        (2*dyadicRadius s₀ N L 0)) α g) x‖ ∂volume)≤ C*(∫x,‖gradient g x‖ ∂volume):=by
  let d:=n+1
  let L:ℝ:=2*A+4
  let τ:ℝ:=1/40
  have hτ:0<τ:=by norm_num [τ]
  have hτmax:τ≤1/40:=le_rfl
  have hLp:0< L:=by unfold L;linarith
  have hL:1≤ L:=by unfold L;linarith
  have hL':2*A+4≤ L:=le_rfl
  have hd0:0< d:=by dsimp [d];omega
  obtain ⟨S,hS,hnet⟩:=finite_unit_net (d:=d) (δ:=τ/16) (by positivity)
  let I:=↥S
  letI:Fintype I:=inferInstance
  letI:DecidableEq I:=Classical.decEq I
  letI:Nonempty I:=hS.to_subtype
  let iref:I:=Classical.choice (inferInstance:Nonempty I)
  let lab:I→X d:=fun i=>i.1.1
  have hlab:∀i,‖lab i‖=1:=fun i=>by simpa [lab,mem_sphere,dist_zero_right] using i.1.property
  let i0:Fin d:=⟨0,hd0⟩
  choose e he using (fun i:I=>basis_with_unit_direction (lab i) (hlab i) i0)
  let e₀:=lab iref
  have he₀:‖e₀‖=1:=hlab iref
  obtain ⟨Cbad,hCbad,HB⟩:=actualDyadicBadBudget (I:=I) n hd hamin hA hL hL' hτ hτmax
  let γ:=apertureConeGamma d
  have hγ:0<γ:=by unfold γ apertureConeGamma apertureConeEps;positivity
  let Csp:=spatialBudgetConstant d A τ
  have hCsp:0 ≤ Csp:=spatialBudgetConstant_nonneg d A τ
  let C:= (Csp+(1+γ)*Cbad+1)/γ
  have hC:0< C:=div_pos (by linarith [mul_nonneg (show 0≤1+γ by linarith) hCbad]) hγ
  refine ⟨C,hC,?_⟩
  intro α hαmin hαA g hg hgc s₀ hs N
  have hα:0≤α:=hamin.le.trans hαmin
  obtain ⟨K,hLip⟩:=smooth_compact_lipschitz hg hgc
  obtain ⟨B,hBox⟩:=smooth_compact_coordinate_enclosure hgc hs
  obtain ⟨M,hM⟩:=exists_nat_gt ((B:ℝ)+30*(2:ℝ)^N)
  let z₀:LatticeIndex d M:=⟨fun _=>0,gridBox_mem.mpr (fun _=>by constructor <;> omega)⟩
  let s:=forwardScale s₀ N
  let a:=forwardMass (M:=M) s₀ N (gradient g)
  let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  have hΘ:∀k z,‖Θ k z‖=1:=by
    intro k z
    unfold Θ preferredDirection θ forwardDirection
    exact gridDirection_unit e₀ he₀ _ _ _
  choose ν hν' using (fun k z=>hnet (Θ k z) (hΘ k z))
  have hν:∀k z,‖lab (ν k z)-Θ k z‖≤τ/16:=fun k z=>by rw [norm_sub_rev];exact hν' k z
  let u:Fin (N+1)×I→ℝ:=pointMass (timeTag N 0,iref)
  have hu:∀a,0 ≤ u a:=pointMass_nonneg _
  have hum:∑a,u a=1:=pointMass_sum _
  have hu0:∀a,0< a.1.val→u a=0:=by
    intro a ha
    unfold u pointMass
    have h:a≠(timeTag N 0,iref):=by
      intro hh
      have H:a.1.val=(timeTag N 0).val:=congrArg (fun a:Fin (N+1)×I=>a.1.val) hh
      rw [timeTag_val (Nat.zero_le N)] at H
      omega
    simp [h]
  let U:=labelProjection u
  have hU:∀i,0 ≤ U i:=fun i=>sum_nonneg fun j _=>hu (j,i)
  have hUm:∑i,U i=1:=(labelProjection_mass u).trans hum
  let P:=gridHistoryRows s τ z₀ lab Θ ν
  have hP:∀k x,RowStochastic (fun i j=>P k i j x):=fun k x=>gridMixedRow_stochastic hτ z₀ lab _ _ _ x
  have hPL:∀k i j,∃K:ℝ≥0,LipschitzWith K (P k i j):=fun k i j=>gridMixedRow_lipschitz (forwardScale_pos hs N k) τ z₀ lab _ _ _ i j
  let G:=dyadicG s₀ N L α g
  let H:=dyadicH s₀ N g
  let W:=dyadicW s₀ N L α g
  let v:=finerDiameter G H W N
  have hGL:∀k,LipschitzWith K (G k):=fun k=>signedBand_lipschitz hLip isCompact_Icc (dyadicBand_nonempty hs hLp N k) hα
  have hHL:∀k,LipschitzWith K (H k):=fun k=>bumpAverage_lipschitz _ hLip hgc
  have hWL:∀k,LipschitzWith K (W k):=fun k=>signedBand_lipschitz hLip isCompact_singleton (Set.singleton_nonempty _) hα
  have hGC:∀k,HasCompactSupport (G k):=fun k=>signedBand_compactSupport (Rmax:=2*dyadicRadius s₀ N L k)
    hg.continuous hgc (dyadicBand_nonempty hs hLp N k) hα (by linarith [dyadicRadius_pos hs hLp N k])
    (fun r hr=>⟨(dyadicRadius_pos hs hLp N k).le.trans hr.1,hr.2⟩)
  have hHC:∀k,HasCompactSupport (H k):=fun k=>bumpAverage_compact _ hgc
  have hWC:∀k,HasCompactSupport (W k):=by
    intro k
    exact signedBand_compactSupport (Rmax:=2*dyadicRadius s₀ N L k) hg.continuous hgc (Set.singleton_nonempty _) hα
      (by linarith [dyadicRadius_pos hs hLp N k]) (by
        intro r hr
        rw [Set.mem_singleton_iff.mp hr]
        exact ⟨by linarith [dyadicRadius_pos hs hLp N k],le_rfl⟩)
  have hvI:∀k,Integrable (v k) volume:=fun k=>finerDiameter_integrable G H W N k
    (fun l=>(hGL l).continuous.measurable) (fun l=>(hHL l).continuous.measurable) (fun l=>(hWL l).continuous.measurable)
    (fun l=>(hGL l).continuous.integrable_of_hasCompactSupport (hGC l))
    (fun l=>(hHL l).continuous.integrable_of_hasCompactSupport (hHC l))
    (fun l=>(hWL l).continuous.integrable_of_hasCompactSupport (hWC l))
  have hv0:∀k x,0 ≤ v k x:=finerDiameter_nonneg G H W N
  have hv:∀i k,i≤ k→k≤ N→∀x,|blockIncrement G H i k x|≤ v k x:=by
    intro i k hik hk x
    have HH:=finerDiameter_bound_current G H W N k hk x
    unfold blockIncrement
    by_cases he:k=i
    · rw [if_pos he,he,blockMaximum_self]
      simpa [v,he] using HH.1
    · rw [if_neg he]
      have hlt:i≤ k-1:=by omega
      have hk0:0< k:=by omega
      have HB:=blockMaximum_succ G hlt x
      rw [show k-1+1=k by omega] at HB
      rw [HB]
      have H1:=max_increment_shared ((dyadicW_previous hα hg.continuous N k x hk0 hs hLp).trans
        (blockMaximum_ge G hlt le_rfl x)) (dyadicW_current hs hLp hα hg.continuous N k x)
        ((le_abs_self _).trans HH.2)
      rw [abs_of_nonneg H1.1]
      exact H1.2
  let V:=∫x,‖gradient g x‖ ∂volume
  have hV:0 ≤ V:=integral_nonneg fun _=>norm_nonneg _
  have Hsp:=actualDyadicSpatialBudget hs hLp hL' hα hαA hd0 hg hgc hLip N B hBox hM e₀ he₀ hτ hτmax z₀ lab U hU hUm ν hν
  have Hbad:=HB α hαmin hαA hg hgc hLip hs M N B hBox hM e₀ he₀ z₀ lab U hU hUm ν hν e i0 he
  have Hsp':(∑k∈range (N+1),∫⁻x,ENNReal.ofReal (gridSpatialWeight s τ z₀ lab Θ ν U k x*
      (‖gradient (H k) x‖+v k x/s k)) ∂volume)≤ ENNReal.ofReal (Csp*V):=Hsp
  have H1:=gridHistory_spatial_integrals_bound N s (forwardScale_pos hs N) (forwardScale_half s₀ N)
    hτ z₀ lab Θ ν hν u hu hu0 hum H v hv0 (mul_nonneg hCsp hV) Hsp'
  have H2:=gridHistory_bad_integrals_bound N s hτ z₀ lab Θ ν u hu hum G γ (mul_nonneg hCbad hV) Hbad
  have Htotal:=finite_history_variation N P u hu hu0 hum hP hPL G H hGL hHL hGC hHC lab hlab v hvI hv0 hv hγ.le
  have H3:γ*(∫x,‖gradient (blockMaximum G 0 N) x‖ ∂volume)≤(Csp+(1+γ)*Cbad)*V:=by
    refine Htotal.trans ?_
    have HH:=add_le_add H1 (mul_le_mul_of_nonneg_left H2 (show 0≤1+γ by linarith))
    exact HH.trans_eq (by ring)
  rw [dyadicG_fullBand hs hLp hα hg.continuous N] at H3
  change _≤ C*V
  apply (mul_le_mul_iff_of_pos_left hγ).mp
  refine H3.trans ?_
  have heq:γ*(C*V)=(Csp+(1+γ)*Cbad+1)*V:=by unfold C;field_simp [hγ.ne']
  rw [heq]
  linarith [hV]

/-- Symmetric dyadic exhaustion [2^-N,2^(N+1)], the exact compact
intervals used by the all-radius BV limit receiver. -/
theorem actual_smooth_symmetric_variation (n:ℕ) (hd:2≤ n+1) {amin A:ℝ}
    (hamin:0< amin) (hA:amin≤ A):
    ∃C:ℝ,0< C ∧ ∀α:ℝ,amin≤α→α≤ A→∀g:X (n+1)→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→
      ∀N:ℕ,(∫x,‖gradient (signedBand (Set.Icc ((2:ℝ)^N)⁻¹ ((2:ℝ)^(N+1))) α g) x‖ ∂volume)≤
        C*(∫x,‖gradient g x‖ ∂volume):=by
  obtain ⟨C,hC,H⟩:=actual_smooth_dyadic_variation n hd hamin hA
  refine ⟨C,hC,?_⟩
  intro α ha hαA g hg hgc N
  let L:ℝ:=2*A+4
  have hL:0< L:=by unfold L;linarith
  let s₀:=L*((2:ℝ)^N)⁻¹
  have hs:0< s₀:=mul_pos hL (inv_pos.mpr (by positivity))
  have H1:=H α ha hαA g hg hgc s₀ hs (2*N)
  have hlo:dyadicRadius s₀ (2*N) L (2*N)=((2:ℝ)^N)⁻¹:=by
    unfold dyadicRadius forwardScale s₀
    field_simp [hL.ne'] <;> ring
  have hup:2*dyadicRadius s₀ (2*N) L 0=(2:ℝ)^(N+1):=by
    unfold dyadicRadius forwardScale s₀
    rw [pow_zero,div_one,show 2*N=N+N by omega,pow_add,pow_succ]
    field_simp [hL.ne'] <;> ring
  change (∫x,‖gradient (signedBand (Set.Icc (dyadicRadius s₀ (2*N) L (2*N))
    (2*dyadicRadius s₀ (2*N) L 0)) α g) x‖ ∂volume)≤_ at H1
  rw [hlo,hup] at H1
  exact H1

end
end R17

end
