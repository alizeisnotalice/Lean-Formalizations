module

public import Mathlib
public import R132Data
public import R17.PotentialKernelBounds

@[expose] public section
noncomputable section
open MeasureTheory Set Metric Filter Finset R17
open scoped Topology ENNReal NNReal Classical BigOperators
namespace PTZ.R132.MeasureGrid
variable {d : ℕ} [Nonempty (Fin d)]
set_option maxHeartbeats 3400000

/- The finite box and angular estimates adapt the arguments of R17.ActualGridMeasure,
R17.GridMassDefect and R17.GlobalAngularCharge to arbitrary vector measures. -/

/-- The vector moment of a tensor hat at an arbitrary positive physical scale. -/
def vec (s : ℝ) (p : Grid d) (v : Derivative d) := ∫ᵛ x, tensorHat s p x ∂•v

/-- The mass of a tensor hat. -/
def weight (s : ℝ) (p : Grid d) (v : Derivative d) := ‖vec s p v‖

/-- The tensor hats are integrable for every finite variation measure. -/
lemma hat_integrable {v : Derivative d} (hv : v.variation Set.univ < ⊤)
    {s : ℝ} (hs : 0 < s) (p : Grid d) : v.Integrable (tensorHat s p) := by
  letI : IsFiniteMeasure v.variation := ⟨hv⟩
  apply (integrable_const (1:ℝ)).mono' (tensorHat_lipschitz hs p).continuous.aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_of_nonneg (tensorHat_nonneg _ _ _)]
  exact prod_le_one₀ (fun _ _ => hat_nonneg _) (fun _ _ => hat_le_one _)

/-- A finite subpartition of nonnegative hats cannot use more than the total
variation of the underlying vector measure. -/
lemma weight_sum {v : Derivative d} (hv : v.variation Set.univ < ⊤)
    {s : ℝ} (hs : 0 < s) (M : ℕ) :
    (∑ p : LatticeIndex d M, weight s p.val v) ≤ v.variation.real Set.univ := by
  letI : IsFiniteMeasure v.variation := ⟨hv⟩
  have hb (p : LatticeIndex d M) : weight s p.val v ≤ ∫ y, tensorHat s p.val y ∂v.variation := by
    let A : ℝ →L[ℝ] Space d →L[ℝ] Space d := ContinuousLinearMap.lsmul ℝ ℝ
    apply (VectorMeasure.norm_integral_le_integral_norm
      (B := A) (μ := v) (f := tensorHat s p.val)).trans
    simp_rw [Real.norm_of_nonneg (tensorHat_nonneg _ _ _)]
    exact mul_le_of_le_one_left (integral_nonneg (tensorHat_nonneg _ _))
      ContinuousLinearMap.opNorm_lsmul_le
  refine (sum_le_sum (fun p _ => hb p)).trans ?_
  rw [← integral_finsetSum _ (fun p _ => hat_integrable hv hs p.val)]
  refine (integral_mono (integrable_finsetSum _ (fun p _ => hat_integrable hv hs p.val))
    (integrable_const (1:ℝ)) (fun y => subtype_hats_subpartition s y)).trans_eq ?_
  simp

/-- The old tensor refinement identity is an equality almost everywhere for
the variation. Integrating it gives exact vector refinement, also for atoms. -/
lemma vec_refine {v : Derivative d} (hv : v.variation Set.univ < ⊤) {s₀ : ℝ} (hs : 0 < s₀)
    {M : ℕ} (hbox : ∀ᵐ y ∂v.variation, ∀ i, |y i| ≤ s₀*(M:ℝ)) (k : ℕ)
    (p : LatticeIndex d M) :
    vec (physicalScale s₀ (k+1)) p.val v = ∑ q : LatticeIndex d M,
      actualGridWeight s₀ M k p q • vec (physicalScale s₀ k) q.val v := by
  let T (q : LatticeIndex d M) (y : Space d) :=
    actualGridWeight s₀ M k p q • tensorHat (physicalScale s₀ k) q.val y
  have ht (q) (_ : q ∈ (univ : Finset (LatticeIndex d M))) : v.Integrable (T q) :=
    (hat_integrable hv (physicalScale_pos hs k) q.val).fun_smul _
  unfold vec
  simp_rw [← VectorMeasure.integral_fun_smul]
  rw [← VectorMeasure.integral_finsetSum univ ht]
  apply VectorMeasure.integral_congr_ae
  filter_upwards [hbox] with y hy
  have hh : ∀ i, |y i| ≤ physicalScale s₀ k * (M:ℝ) :=
    fun i => (hy i).trans (mul_le_mul_of_nonneg_right
      (by simpa [physicalScale] using (physicalScale_mono hs (l := 0) (k := k) (by omega)))
      (Nat.cast_nonneg _))
  have hf := actual_finite_refinement (physicalScale_pos hs (k+1)) p.val (gridBox d M) y
    (fun q hq => omitted_grid_hat_zero (div_pos (physicalScale_pos hs _) (by norm_num))
      (by rw [physicalScale_succ]; exact hh) hq)
  rw [physicalScale_succ] at hf
  rw [hf]
  exact (sum_attach (gridBox d M) (fun q => interpolationCoeff (physicalScale s₀ (k+1)) p.val q *
    tensorHat (physicalScale s₀ k) q y)).symm

/-- A positive hat moment localizes its center to one mesh width of the carrier. -/
lemma center_bound {v : Derivative d} {s s₀ : ℝ} (hs : 0 < s) {B : ℕ}
    (hbox : ∀ᵐ y ∂v.variation, ∀ i, |y i| ≤ s₀*(B:ℝ)) {q : Grid d}
    (hm : 0 < weight s q v) (i : Fin d) : |gridCenter s q i| ≤ s + s₀*(B:ℝ) := by
  by_contra h
  have hz : tensorHat s q =ᵐ[v.variation] 0 := by
    filter_upwards [hbox] with y hy
    by_contra hn
    have hu : |gridCenter s q i - y i| < s := by
      rw [abs_sub_comm]
      exact tensorHat_support_coordinate hs hn i
    have hh := abs_add_le (gridCenter s q i - y i) (y i)
    rw [sub_add_cancel] at hh
    exact h (hh.trans (add_le_add hu.le (hy i)))
  have he : vec s q v = 0 := VectorMeasure.integral_eq_zero_of_ae hz
  simp [weight,he] at hm

/-- Choose the normalized vector at every nonzero node and a fixed unit vector elsewhere. -/
def unitDir (e:X d) (s:ℝ) (p:Fin d→ℤ) (v:Derivative d):X d :=
  if weight s p v=0 then e else (weight s p v)⁻¹ • vec s p v

/-- The chosen direction is a unit vector. -/
lemma unitDir_unit (e:X d) (he:‖e‖=1) (s:ℝ) (p:Fin d→ℤ) (v:Derivative d):
    ‖unitDir e s p v‖=1 := by
  unfold unitDir
  split_ifs with h
  · exact he
  · unfold weight at h ⊢
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ h]

/-- Multiplying the direction by its mass recovers the exact moment. -/
lemma unitDir_vector (e:X d) (s:ℝ) (p:Fin d→ℤ) (v:Derivative d):
    weight s p v • unitDir e s p v=vec s p v := by
  unfold unitDir
  split_ifs with h
  · rw [h,zero_smul]
    exact (norm_eq_zero.mp h).symm
  · rw [smul_smul,mul_inv_cancel₀ h,one_smul]

/-- Every nodal mass is nonnegative. -/
lemma weight_nonneg (s:ℝ) (p:Fin d→ℤ) (v:Derivative d):
    0≤ weight s p v:=norm_nonneg _

/-- Exact actual vector-moment composition across arbitrary levels. -/
theorem vec_composed {v:Derivative d} (hv:v.variation Set.univ < ⊤)
    {s₀:ℝ} (hs:0<s₀) {M:ℕ} (hbox:∀ᵐ y ∂v.variation, ∀i,|y i|≤ s₀*(M:ℝ)):
    ∀k l,l≤ k→ ∀p:LatticeIndex d M,
      vec (physicalScale s₀ k) p.1 v =
        ∑q:LatticeIndex d M,composedCoeff (actualGridWeight s₀ M) k l p q •
          vec (physicalScale s₀ l) q.1 v := by
  intro k
  induction k with
  | zero =>
    intro l hl p
    have he:l=0:=by omega
    subst l
    simp_rw [composedCoeff_same,pointMass,ite_smul,one_smul,zero_smul]
    simp
  | succ k ih =>
    intro l hl p
    by_cases h:l=k+1
    · subst l
      simp_rw [composedCoeff_same,pointMass,ite_smul,one_smul,zero_smul]
      simp
    · have hle:l≤ k:=by omega
      rw [vec_refine hv hs hbox k p]
      simp_rw [ih l hle,composedCoeff_succ hle,smul_sum,Finset.sum_smul,smul_smul]
      rw [sum_comm]

/-- The total nodal mass of the finite grid. -/
def levelMass (s₀:ℝ) (M k:ℕ) (v:Derivative d):ℝ :=
  ∑p:LatticeIndex d M,weight (physicalScale s₀ k) p.1 v

/-- The total nodal mass is nonnegative. -/
lemma levelMass_nonneg (s₀:ℝ) (M k:ℕ) (v:Derivative d):
    0≤ levelMass s₀ M k v:=sum_nonneg fun p _=>weight_nonneg _ _ _

/-- The squared angular defect at a physical grid point. -/
def defect (e:X d) (s₀:ℝ) (M k:ℕ) (v:Derivative d) (q:LatticeIndex d M):ℝ :=
    spatialDefect (fun p=>weight (physicalScale s₀ k) p.1 v)
      (fun p=>unitDir e (physicalScale s₀ k) p.1 v) q

/-- The change of nodal mass across eleven levels pays for the local angular defects. -/
theorem defect_paid {v:Derivative d} (hv:v.variation Set.univ < ⊤)
    (e:X d) (he:‖e‖=1) {s₀:ℝ} (hs:0<s₀) {M:ℕ} (hM:0<M)
    (hbox:∀ᵐ y ∂v.variation, ∀i,|y i|≤ s₀*(M:ℝ)) (k:ℕ):
    (∑q:LatticeIndex d M,weight (physicalScale s₀ k) q.1 v*defect e s₀ M k v q)≤
      (8*(2048^d:ℝ)/(1/3)^d)*(levelMass s₀ M k v-levelMass s₀ M (k+11) v) := by
  let a:=fun q:LatticeIndex d M=>weight (physicalScale s₀ k) q.1 v
  let θ:=fun q:LatticeIndex d M=>unitDir e (physicalScale s₀ k) q.1 v
  let A:=fun p:LatticeIndex d M=>weight (physicalScale s₀ (k+11)) p.1 v
  let θp:=fun p:LatticeIndex d M=>unitDir e (physicalScale s₀ (k+11)) p.1 v
  let w:LatticeIndex d M→LatticeIndex d M→ℝ:=fun p q=>composedCoeff (actualGridWeight s₀ M) (k+11) k p q
  let W:LatticeIndex d M→LatticeIndex d M:=fun q=>maxMassNeighbor 128 a (worstAngularChoice a θ q)
  have hvect:∀p,(∑q,(w p q*a q) • θ q)=A p • θp p := by
    intro p
    unfold a θ A θp
    simp_rw [mul_smul,unitDir_vector]
    exact (vec_composed hv hs hbox (k+11) k (by omega) p).symm
  have hW:∀q,coordNeighbor 208 q.1 (W q).1 ∧ a q≤ a (W q):=fun q=>
    nearMaxMass_208 a (worstAngularChoice_mem a θ q)
  have hlower(q z:LatticeIndex d M)(hn:coordNeighbor 208 q.1 z.1):
      (1/3:ℝ)^d≤ w (nearest11Index q) z:=by
    unfold w
    rw [actualGrid_composedCoeff hs M (k+11) k (by omega),physicalScale_eleven,mul_comm (2048:ℝ)]
    exact neighbor208_coarse_hat_lower hn (physicalScale_pos hs k)
  have H:=spatial_direction_charge w a θ A θp nearest11Index W (2048^d:ℕ)
    (c:=(1/3:ℝ)^d) (by positivity)
    (fun p q=>composedCoeff_nonneg _ (fun _ _ _=>interpolationCoeff_nonneg _ _ _) _ _ _ _)
    (fun q=>weight_nonneg _ _ _)
    (fun q=>unitDir_unit e he _ _ _) (fun p=>unitDir_unit e he _ _ _) hvect
    (composedCoeff_column _ (actualGridWeight_columns hs hM) _ _ (by omega))
    (fun q=>(hW q).2) (fun q=>hlower q q (coordNeighbor_refl 208 _)) (fun q=>hlower q _ (hW q).1)
    nearest11_fiber_card
  simpa only [Nat.cast_pow,Nat.cast_ofNat,defect,spatialDefect,preferredDirection,levelMass,
    a,θ,A,θp,W] using H

/-- The spatial defect summed over all levels is charged to the variation by
telescoping over eleven levels. -/
theorem angular_total {v:Derivative d} (hv:v.variation Set.univ < ⊤)
    (e:X d) (he:‖e‖=1) {s₀:ℝ} (hs:0<s₀) {M:ℕ} (hM:0<M)
    (hbox:∀ᵐ y ∂v.variation, ∀i,|y i|≤ s₀*(M:ℝ)) (N:ℕ):
    (∑k∈range N,∑q:LatticeIndex d M,weight (physicalScale s₀ k) q.1 v*
      defect e s₀ M k v q)≤
      (8*(2048^d:ℝ)/(1/3)^d)*11*(v.variation.real Set.univ) := by
  let A:=fun k=>levelMass s₀ M k v
  let V:=v.variation.real Set.univ
  have h0:∀k,0≤ A k:=fun k=>levelMass_nonneg _ _ _ _
  have hV:∀k,A k≤ V:=fun k=>weight_sum hv (physicalScale_pos hs k) M
  refine (sum_le_sum (fun k _=>defect_paid hv e he hs hM hbox k)).trans ?_
  rw [←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sliding_mass_defect_bound A h0 hV N 11) (by positivity)

variable {M : ℕ}

/-- The mass in order from coarse to fine. -/
def levelWeight (s₀:ℝ) (N:ℕ) (v:Derivative d) (k:ℕ) (q:LatticeIndex d M):ℝ:=
  weight (physicalScale s₀ (N-k)) q.1 v

/-- The unit direction in order from coarse to fine. -/
def levelDirection (e:X d) (s₀:ℝ) (N:ℕ) (v:Derivative d) (k:ℕ) (q:LatticeIndex d M):X d:=
  unitDir e (physicalScale s₀ (N-k)) q.1 v

/-- A coarse moment is the weighted sum of its fine descendants. -/
theorem forward_vector {v:Derivative d} (hv:v.variation Set.univ < ⊤)
    (e:X d) {s₀:ℝ} (hs:0<s₀) (N k:ℕ)
    (hbox:∀ᵐ y ∂v.variation, ∀i,|y i|≤ s₀*(M:ℝ))
    (p:LatticeIndex d M):
    (∑q,(forwardWeight s₀ N k p q*levelWeight s₀ N v (k+1) q) •
      levelDirection e s₀ N v (k+1) q)=
      levelWeight s₀ N v k p • levelDirection e s₀ N v k p:=by
  unfold levelWeight levelDirection
  simp_rw [mul_smul,unitDir_vector]
  by_cases hk:k<N
  · simp_rw [forwardWeight,if_pos hk,forwardScale_physical s₀ hk.le]
    have he:N-k=N-(k+1)+1:=by omega
    rw [he]
    exact (vec_refine hv hs hbox (N-(k+1)) p).symm
  · have h0:N-k=0:=by omega
    have h1:N-(k+1)=0:=by omega
    simp_rw [forwardWeight,if_neg hk,h0,h1,ite_smul,one_smul,zero_smul]
    rw [sum_ite_eq]
    simp

/-- Genuine padding of every positive terminal path. The endpoint
has positive actual vector mass so its hat meets the true input
support. All earlier ancestors and receiver cubes are then safely
inside the finite box by the exact path-centre drop. -/
theorem path_padding {v:Derivative d} {s₀:ℝ} (hs:0<s₀) (N B:ℕ)
    (hbox:∀ᵐ y ∂v.variation, ∀i,|y i|≤ s₀*(B:ℝ))
    (hM:(B:ℝ)+30*(2:ℝ)^N<M)
    (p:Fin (N+1)→LatticeIndex d M)
    (hp:prefixCoeff (forwardWeight s₀ N) N p≠0)
    (hm:0<levelWeight s₀ N v N (p (Fin.last N))):
    let s:=forwardScale s₀ N
    (∀k≤ N,∀i,|gridCenter (s N) (p (Fin.last N)).1 i|<s k*(M:ℝ))∧
    (∀k (hk:k≤ N),∀x∈receiverCube (s k) (p ⟨k,by omega⟩),∀l≤ k,∀i,|x i|<s l*(M:ℝ)):=by
  let s:=forwardScale s₀ N
  have hpos:∀k,0<s k:=forwardScale_pos hs N
  have hhalf:∀k,s (k+1)=s k/2:=forwardScale_half s₀ N
  have hN:s N=s₀:=by change forwardScale s₀ N N=s₀;rw [forwardScale_physical s₀ le_rfl];simp [physicalScale]
  have hsB:∀k,s k≤ s₀*(2:ℝ)^N:=fun k=>by
    have H:=halvingScale_mono s hpos hhalf (Nat.zero_le k)
    simpa [s,forwardScale] using H
  have hs0:∀k≤ N,s₀≤ s k:=fun k hk=>by rw [←hN];exact halvingScale_mono s hpos hhalf hk
  have hM0:0≤(M:ℝ):=Nat.cast_nonneg _
  have hmargin:s₀*(B:ℝ)+30*(s₀*(2:ℝ)^N)<s₀*(M:ℝ):=by
    nlinarith only [mul_lt_mul_of_pos_left hM hs]
  have hp':prefixCoeff (fun l p q=>interpolationCoeff (s l) p.1 q.1) N p≠0:=by
    rw [←prefixCoeff_congr_before (forwardWeight s₀ N) _ N
      (fun l hl p q=>by unfold forwardWeight;rw [if_pos hl]) N le_rfl p]
    exact hp
  have hcenter:∀i,|gridCenter (s N) (p (Fin.last N)).1 i|≤ s₀+s₀*(B:ℝ):=by
    intro i
    unfold levelWeight at hm
    simp only [Nat.sub_self,physicalScale,pow_zero,mul_one] at hm
    rw [hN]
    exact center_bound hs hbox hm i
  have hbase:s₀≤ s₀*(2:ℝ)^N:=by
    exact (hs0 0 (Nat.zero_le _)).trans (hsB 0)
  refine ⟨?_,?_⟩
  · intro k hk i
    refine (hcenter i).trans_lt ((show s₀+s₀*(B:ℝ)<s₀*(M:ℝ) by linarith [hbase,hmargin]).trans_le ?_)
    exact mul_le_mul_of_nonneg_right (hs0 k hk) hM0
  · intro k hk x hx l hl i
    have H1:=refinementPath_center_drop s hpos hhalf N p hp' k hk i
    have H2:=abs_add_le (x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i)
      (gridCenter (s k) (p ⟨k,by omega⟩).1 i-gridCenter (s N) (p (Fin.last N)).1 i)
    rw [sub_add_sub_cancel] at H2
    have H3:=abs_add_le (x i-gridCenter (s N) (p (Fin.last N)).1 i)
      (gridCenter (s N) (p (Fin.last N)).1 i)
    rw [sub_add_cancel] at H3
    have H4:|x i-gridCenter (s k) (p ⟨k,by omega⟩).1 i|≤24*s k:=hx i
    have H5:=hcenter i
    have H6:=hsB k
    have H7:=hpos N
    refine (show |x i|<s₀*(M:ℝ) by
      linarith only [H1,H2,H3,H4,H5,H6,H7,hbase,hmargin,hs]).trans_le ?_
    exact mul_le_mul_of_nonneg_right (hs0 l (hl.trans hk)) hM0


end PTZ.R132.MeasureGrid
