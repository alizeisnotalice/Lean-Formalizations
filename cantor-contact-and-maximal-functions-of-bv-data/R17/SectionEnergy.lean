module

public import R17.ActualForwardWeights
public import R17.PrefixMarkBudget
public import R17.HatLipschitz
public import R17.PotentialKernel
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import R136.BVFullLocality
public import Mathlib.MeasureTheory.Integral.Prod

/-! ## R17.SmallMeshCover -/

@[expose] public section

namespace R17
open Finset Real Metric Set MeasureTheory
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2600000
variable {d M:ℕ} [Nonempty (Fin d)]

abbrev Subcell (d:ℕ):=Fin d→Fin (d+1)

def subcellCenter (s:ℝ) (p:LatticeIndex d M) (j:Subcell d):X d:=
  WithLp.toLp 2 (fun i=>gridCenter s p.1 i+(s/(d:ℝ))*((j i).val:ℝ))

lemma subcellCenter_near {s:ℝ} (hs:0< s) (hd:0< d) (p:LatticeIndex d M) (j:Subcell d) (i:Fin d):
    |subcellCenter s p j i-gridCenter s p.1 i|≤ s:=by
  unfold subcellCenter
  simp only [PiLp.toLp_apply]
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
  have hj:(j i).val≤ d:=Nat.le_of_lt_succ (j i).isLt
  have Hd:0<(d:ℝ):=by exact_mod_cast hd
  have Hj:((j i).val:ℝ)≤(d:ℝ):=by exact_mod_cast hj
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ Hd).mpr
  exact mul_le_mul_of_nonneg_left Hj hs.le

/-- Every point in the honest padded interior is covered by a ball of
radius one mesh scale centred at a finite subcell of a coarse cube.
The number of subcells per coarse cell is (d+1)^d; this avoids any
dimension-dependent receiver radius in the angular comparison. -/
theorem smallMeshCover_exists {s:ℝ} (hs:0< s) (hd:0< d) (x:X d)
    (hx:∀i,|x i|< s*(M:ℝ)):
    ∃p:LatticeIndex d M,∃j:Subcell d,
      x∈closedBall (subcellCenter s p j) s∧∀i,|x i-gridCenter s p.1 i|≤ s:=by
  let p₀:Fin d→ℤ:=fun i=>⌊x i/s⌋
  have hp:p₀∈gridBox d M:=by
    rw [gridBox_mem]
    intro i
    have H:|x i/s|<(M:ℝ):=by rw [abs_div,abs_of_pos hs,div_lt_iff₀ hs];simpa [mul_comm] using hx i
    have HH:=abs_lt.mp H
    constructor
    · change -(M:ℤ)≤⌊x i/s⌋
      rw [Int.le_floor]
      exact_mod_cast HH.1.le
    · change ⌊x i/s⌋≤(M:ℤ)
      have Hf:=Int.floor_le (x i/s)
      have HH':((⌊x i/s⌋:ℤ):ℝ)≤(M:ℝ):=Hf.trans HH.2.le
      exact_mod_cast HH'
  let p:LatticeIndex d M:=⟨p₀,hp⟩
  let t:=fun i:Fin d=>x i/s-(p₀ i:ℝ)
  have ht:∀i,0≤ t i∧t i<1:=fun i=>⟨sub_nonneg.mpr (Int.floor_le _),by unfold t p₀;linarith [Int.lt_floor_add_one (x i/s)]⟩
  have Hd:0<(d:ℝ):=by exact_mod_cast hd
  let J:=fun i:Fin d=>⌊(d:ℝ)*t i⌋
  have hJ:∀i,0≤ J i∧J i<(d:ℤ):=by
    intro i
    refine ⟨Int.floor_nonneg.mpr (mul_nonneg Hd.le (ht i).1),?_⟩
    rw [Int.floor_lt]
    simpa using mul_lt_mul_of_pos_left (ht i).2 Hd
  let j:Subcell d:=fun i=>⟨(J i).toNat,by have H:=hJ i;omega⟩
  have hjcast:∀i,((j i).val:ℝ)=(J i:ℝ):=by
    intro i
    exact_mod_cast Int.toNat_of_nonneg (hJ i).1
  have Hc:∀i,|x i-subcellCenter s p j i|≤ s/(d:ℝ):=by
    intro i
    have He:x i-subcellCenter s p j i=(s/(d:ℝ))*((d:ℝ)*t i-(J i:ℝ)):=by
      unfold subcellCenter gridCenter t
      simp only [PiLp.toLp_apply]
      change x i-(s*(p₀ i:ℝ)+s/(d:ℝ)*((j i).val:ℝ))=_
      rw [hjcast]
      field_simp [hs.ne',Hd.ne']
      ring
    rw [He,abs_mul,abs_of_pos (div_pos hs Hd)]
    have HH:|(d:ℝ)*t i-(J i:ℝ)|≤1:=by
      have H1:=Int.floor_le ((d:ℝ)*t i)
      have H2:=Int.lt_floor_add_one ((d:ℝ)*t i)
      change (J i:ℝ)≤(d:ℝ)*t i at H1
      change (d:ℝ)*t i<(J i:ℝ)+1 at H2
      exact abs_le.mpr ⟨by linarith [H1],by linarith [H2]⟩
    simpa only [mul_one] using mul_le_mul_of_nonneg_left HH (div_nonneg hs.le Hd.le)
  refine ⟨p,j,?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm]
    refine (euclidean_norm_le_coord_sum _).trans ?_
    have H:=sum_le_sum (s:=univ) (fun i:Fin d=>fun _=>Hc i)
    refine H.trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [Hd.ne']
  · intro i
    have he:x i-gridCenter s p.1 i=s*t i:=by unfold gridCenter t;change x i-s*(p₀ i:ℝ)=s*(x i/s-(p₀ i:ℝ));field_simp [hs.ne'] <;> ring
    rw [he,abs_mul,abs_of_pos hs,abs_of_nonneg (ht i).1]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (ht i).2.le hs.le

/-- The literal finite local hat partition based on a coordinate
neighborhood, so all covering subcells have the same coarse
neighborhood regardless of ambient dimension. -/
theorem gridNeighborhood_partition_coord {s:ℝ} (hs:0< s)
    {p:LatticeIndex d M} {x:X d} {R:ℝ} {L:ℕ}
    (hx:∀i,|x i|< s*(M:ℝ)) (hR:∀i,|x i-gridCenter s p.1 i|≤ s*R)
    (hL:R+1≤(L:ℝ)):
    (∑q∈gridNeighborhood L p,tensorHat s q.1 x)=1:=by
  have H:=subtype_hat_partition hs hx
  rw [←H]
  apply sum_subset (subset_univ _)
  intro z hz hnot
  by_contra Hnz
  apply hnot
  apply Finset.mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  intro i
  have H1:=tensorHat_support_coordinate hs Hnz i
  have H2:=abs_sub_le (gridCenter s p.1 i) (x i) (gridCenter s z.1 i)
  rw [abs_sub_comm (gridCenter s p.1 i) (x i)] at H2
  change |x i-gridCenter s z.1 i|< s at H1
  have Hb:|gridCenter s p.1 i-gridCenter s z.1 i|≤ s*(L:ℝ):=by
    refine H2.trans ((add_le_add (hR i) H1.le).trans ?_)
    calc
      s*R+s=s*(R+1):=by ring
      _≤ s*(L:ℝ):=mul_le_mul_of_nonneg_left hL hs.le
  unfold gridCenter at Hb
  rw [←mul_sub,abs_mul,abs_of_pos hs] at Hb
  have Hb':|(p.1 i:ℝ)-(z.1 i:ℝ)|≤(L:ℝ):=(mul_le_mul_iff_of_pos_left hs).mp Hb
  exact_mod_cast Hb'

end
end R17

end

/-! ## R17.PaddedMeshReceiver -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d M:ℕ} [Nonempty (Fin d)]

def coordinateBox (d:ℕ) (R:ℝ):Set (X d):={x|∀i,|x i| ≤ R}

lemma coordinateBox_closed (d:ℕ) (R:ℝ):IsClosed (coordinateBox d R):=by
  change IsClosed {x:X d|∀i,|x i| ≤ R}
  rw [show {x:X d|∀i,|x i| ≤ R}=⋂i:Fin d,{x:X d | |x i| ≤ R} by ext x;simp]
  exact isClosed_iInter (fun i=>isClosed_le ((EuclideanSpace.proj i).continuous.abs) continuous_const)

lemma coordinateBox_bound_gradient {g:X d→ℝ} {R:ℝ} (hS:Function.support g⊆coordinateBox d R):
    Function.support (gradient g)⊆coordinateBox d R:=by
  intro x hx
  by_contra h
  have hv:g =ᶠ[𝓝 x] (fun _:X d=>(0:ℝ)):=by
    filter_upwards [(coordinateBox_closed d R).isOpen_compl.mem_nhds h] with y hy
    by_contra H
    exact hy (hS H)
  have hF:fderiv ℝ g x=fderiv ℝ (fun _:X d=>(0:ℝ)) x:=hv.fderiv_eq
  apply hx
  unfold gradient
  rw [hF]
  simp

/-- Every true compact-radius aperture sample and normalized bump
lies in a mesh-s enlargement of the input's literal coordinate box. -/
theorem signedBand_coordinate_support {g:X d→ℝ} (hg:Continuous g)
    {R A α s L:ℝ} (hS:Function.support g⊆coordinateBox d R)
    (hα:0 ≤ α) (ha:α ≤ A) (hLp:0 < L) (hL:2*A+4 ≤ L) (hs:0 < s)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    (hJr:∀r∈J,0 < r∧r ≤ 2*s/L):
    Function.support (signedBand J α g)⊆coordinateBox d (R+s):=by
  intro x hx
  by_contra hbad
  have H:∃i:Fin d,R+s < |x i|:=by
    by_contra! H
    exact hbad H
  obtain ⟨i,hi⟩:=H
  obtain ⟨p,hp,he⟩:=band_exists_maximizer g hg hJ hJn hα x
  have hr:0 < p.1:=(hJr p.1 hp.1).1
  have hb:‖p.2‖ ≤ α:=by simpa using hp.2
  have hR:(α+1)*p.1 ≤ s:=by
    calc
      _ ≤ (A+1)*(2*s/L):=mul_le_mul (by linarith) (hJr p.1 hp.1).2 hr.le (by linarith)
      _ ≤ s:=by rw [←mul_div_assoc];apply (div_le_iff₀ hLp).mpr;nlinarith [mul_le_mul_of_nonneg_right hL hs.le]
  have hzero:∀z∈ball (0:X d) 1,g (x-p.1 • p.2+p.1 • z)=0:=by
    intro z hz
    by_contra hn
    have hcoord:=hS hn i
    have hz':‖z‖<1:=by simpa using hz
    have hB:|p.2 i| ≤ α:=(PiLp.norm_apply_le _ i).trans hb
    have hZ:|z i| ≤ 1:=(PiLp.norm_apply_le _ i).trans hz'.le
    have h1:=abs_sub_le (x i) ((x-p.1 • p.2+p.1 • z) i) 0
    have h2:|x i-((x-p.1 • p.2+p.1 • z) i)| ≤ p.1*(α+1):=by
      change |x i-(x i-p.1*p.2 i+p.1*z i)| ≤ _
      rw [show x i-(x i-p.1*p.2 i+p.1*z i)=p.1*(p.2 i-z i) by ring,
        abs_mul,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hB hZ)) hr.le
    rw [sub_zero,sub_zero] at h1
    change |((x-p.1 • p.2+p.1 • z) i)| ≤ R at hcoord
    linarith only [h1,h2,hcoord,hR,hi,mul_comm p.1 (α+1)]
  apply hx
  rw [he,bandValue]
  unfold unitAvg R136.ballAvg
  rw [setIntegral_eq_zero_of_forall_eq_zero hzero,zero_div]

lemma bumpAverage_coordinate_support {g:X d→ℝ} {R r s:ℝ}
    (hS:Function.support g⊆coordinateBox d R) (hr:0 ≤ r) (hrs:r ≤ s):
    Function.support (bumpAverage r g)⊆coordinateBox d (R+s):=by
  intro x hx
  by_contra hbad
  have H:∃i:Fin d,R+s < |x i|:=by by_contra! H;exact hbad H
  obtain ⟨i,hi⟩:=H
  have hz:∀ᵐz ∂bumpLaw d 1,g (x-r • z)=0:=by
    filter_upwards [bumpLaw_ae_ball (d:=d) (by norm_num:(0:ℝ) < 1)] with z hz
    by_contra hn
    have hcoord:=hS hn i
    have hzn:‖z‖<1:=by simpa using hz
    have hZi:|z i| ≤ 1:=(PiLp.norm_apply_le _ i).trans hzn.le
    have h:=abs_sub_le (x i) ((x-r • z) i) 0
    rw [sub_zero,sub_zero] at h
    have h2:|x i-(x-r • z) i| ≤ r:=by
      change |x i-(x i-r*z i)| ≤ _
      rw [show x i-(x i-r*z i)=r*z i by ring,abs_mul,abs_of_nonneg hr]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hZi hr
    linarith only [h,hcoord,h2,hrs,hi]
  exact hx (integral_eq_zero_of_ae hz)

def validMeshCells (s B:ℝ):Finset (LatticeIndex d M):=
  univ.filter fun p=>gridCenter s p.1∈coordinateBox d (B+2*s)

lemma validMesh_cover {s B:ℝ} (hs:0 < s) (hd:0 < d)
    (hpad:B+4*s < s*(M:ℝ)) {x:X d}
    (hx:x∈coordinateBox d (B+s)):
    ∃p∈validMeshCells (d:=d) (M:=M) s B,∃j:Subcell d,x∈closedBall (subcellCenter s p j) s:=by
  obtain ⟨p,j,hj,hp⟩:=smallMeshCover_exists hs hd x
    (fun i=>(hx i).trans_lt (by linarith))
  refine ⟨p,mem_filter.mpr ⟨mem_univ _,?_⟩,j,hj⟩
  intro i
  have H:=abs_sub_le (gridCenter s p.1 i) (x i) 0
  rw [sub_zero,sub_zero,abs_sub_comm] at H
  linarith only [H,hp i,hx i]

lemma meshBall_coordinate_near {s:ℝ} (hs:0 < s) (hd:0 < d)
    (p:LatticeIndex d M) (j:Subcell d) {x:X d} {r:ℝ}
    (hx:x∈closedBall (subcellCenter s p j) r):
    ∀i,|x i-gridCenter s p.1 i| ≤ r+s:=by
  intro i
  have H:|x i-subcellCenter s p j i| ≤ r:=(PiLp.norm_apply_le (x-subcellCenter s p j) i).trans
    (by simpa [mem_closedBall,dist_eq_norm] using hx)
  exact (abs_sub_le _ _ _).trans (add_le_add H (subcellCenter_near hs hd p j i))

lemma validMesh_local_partition {s B:ℝ} (hs:0 < s) (hd:0 < d)
    (hpad:B+8*s < s*(M:ℝ)) {p:LatticeIndex d M}
    (hp:p∈validMeshCells (d:=d) (M:=M) s B) (j:Subcell d):
    ∀x∈closedBall (subcellCenter s p j) (3*s),
      ∑q∈gridNeighborhood 5 p,tensorHat s q.1 x=1:=by
  intro x hx
  have H:=meshBall_coordinate_near hs hd p j hx
  have hp':gridCenter s p.1∈coordinateBox d (B+2*s):=(mem_filter.mp hp).2
  apply gridNeighborhood_partition_coord hs (p:=p) (R:=4) (L:=5)
  · intro i
    have hh:=abs_sub_le (x i) (gridCenter s p.1 i) 0
    rw [sub_zero,sub_zero] at hh
    linarith only [hh,H i,hp' i,hpad,hs]
  · intro i
    linarith only [H i]
  · norm_num

lemma validMesh_receiverCube {s:ℝ} (hs:0 < s) (hd:0 < d)
    {p q:LatticeIndex d M} (hq:q∈gridNeighborhood 5 p) (j:Subcell d):
    closedBall (subcellCenter s p j) s⊆receiverCube s q:=by
  intro x hx i
  have H:=meshBall_coordinate_near hs hd p j hx i
  have Hq:|gridCenter s p.1 i-gridCenter s q.1 i| ≤ 5*s:=by
    have h:=((Finset.mem_filter.mp hq).2 i)
    have hc:|(p.1 i:ℝ)-(q.1 i:ℝ)| ≤ 5:=by exact_mod_cast h
    unfold gridCenter
    rw [←mul_sub,abs_mul,abs_of_pos hs]
    linarith [mul_le_mul_of_nonneg_left hc hs.le]
  exact (abs_sub_le _ _ _).trans (by linarith [H,Hq,hs])

lemma validMesh_neighborhood_center {s:ℝ} (hs:0 < s) (hd:0 < d)
    {p q:LatticeIndex d M} (hq:q∈gridNeighborhood 5 p) (j:Subcell d):
    ∀i,|gridCenter s q.1 i-subcellCenter s p j i| ≤ 6*s:=by
  intro i
  have Hq:|gridCenter s q.1 i-gridCenter s p.1 i| ≤ 5*s:=by
    have h:=((Finset.mem_filter.mp hq).2 i)
    have hc:|(p.1 i:ℝ)-(q.1 i:ℝ)| ≤ 5:=by exact_mod_cast h
    unfold gridCenter
    rw [←mul_sub,abs_mul,abs_of_pos hs,abs_sub_comm]
    linarith [mul_le_mul_of_nonneg_left hc hs.le]
  have H:=subcellCenter_near hs hd p j i
  rw [abs_sub_comm] at H
  exact (abs_sub_le _ _ _).trans (by linarith [H,Hq])

end
end R17

end

/-! ## R17.PotentialSupport -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- The source bump's convex support enclosure is respected by the
actual kernel, exactly (not merely an enlarged radial bound). -/
theorem potentialKernel_support {ψ:X d→ℝ} {U:Set (X d)} (hU:Convex ℝ U)
    (hS:Function.support ψ⊆U) {x y:X d} (hx:x∈U) (hy:y∉U) :
    potentialKernel ψ x y=0 := by
  have hzero:∀t∈Ioc (0:ℝ) 1,ψ (x+t⁻¹ • (y-x))=0 := by
    intro t ht
    by_contra hne
    let z:=x+t⁻¹ • (y-x)
    have hz:z∈U:=hS hne
    have hcomb := hU hx hz (sub_nonneg.mpr ht.2) ht.1.le (sub_add_cancel 1 t)
    have he:(1-t) • x+t • z=y := by
      unfold z
      rw [sub_smul,smul_add,smul_smul,mul_inv_cancel₀ ht.1.ne',one_smul,one_smul]
      abel
    exact hy (he ▸ hcomb)
  have H:(∫ t in Ioc (0:ℝ) 1,t^(-(d:ℝ)-1)*ψ (x+t⁻¹ • (y-x)) ∂volume)=0:=by
    calc
      _= ∫ _t:ℝ in Ioc (0:ℝ) 1,(0:ℝ) ∂volume := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [hzero t ht,mul_zero]
      _=0:=integral_zero _ _
  simp [potentialKernel,potentialIntegral,H]

/-- Scoped support form of the fixed-bump representation. It is valid
on a closed convex geometric receiver U containing the bump. -/
theorem potential_representation_on {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ)
    (hnorm:∫ z,ψ z ∂volume=1) {U:Set (X d)} (hU:Convex ℝ U)
    (hUm:MeasurableSet U) (hS:Function.support ψ⊆U) {x:X d} (hx:x∈U):
    g x-(∫ z,ψ z*g z ∂volume)=
      ∫ y in U,fderiv ℝ g y (potentialKernel ψ x y) ∂volume := by
  rw [potential_representation hg hgc hψ hψc hnorm,
    ←integral_indicator hUm]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  by_cases hy:y∈U
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy]
    change fderiv ℝ g y (potentialKernel ψ x y)=0
    rw [potentialKernel_support hU hS hx hy,map_zero]

/-- Integrability in the source variable, with the actual singularity
r^{1-d}, whenever the receiver and support lie in the same fixed ball. -/
theorem potentialKernel_integrable_source {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R) (hbound:∀x,|ψ x|≤ B)
    {x:X d} (hx:‖x‖≤ R) :
    IntegrableOn (fun y=>potentialKernel ψ x y) (closedBall 0 R) volume := by
  let q:=1-(d:ℝ)
  have hI:(∫⁻ y,nearRadial x (3*R) q y ∂volume)<⊤ := by
    rw [nearRadial_integral _ (by positivity:0<3*R) (by dsimp [q];linarith:0< q+(d:ℝ))]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) measure_ball_lt_top) ENNReal.ofReal_lt_top
  have H : ∀y∈closedBall (0:X d) R, ‖potentialKernel ψ x y‖ₑ≤
      ENNReal.ofReal (potentialSizeConstant d B R)*nearRadial x (3*R) q y := by
    intro y hy
    have hyn:‖y‖≤ R:=by simpa using hy
    have H := potentialKernel_size_moment_point hψ hB hR hS hbound (p:=1) zero_lt_one hx
      (y:=y) (T:=3*R) (by have H:=norm_sub_le x y;linarith)
    rw [Real.rpow_one,Real.rpow_one,mul_one,ofReal_norm] at H
    -- radial symmetry: the preceding bound used x as receiver and y as source.
    unfold nearRadial at H ⊢
    by_cases hxy:x=y
    · subst y
      simp [potentialKernel_self]
    · have hp:0<‖x-y‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hT:‖x-y‖<3*R:=by have H:=norm_sub_le x y;linarith
      rw [indicator_of_mem (show y∈{z:X d|0<‖z-x‖∧‖z-x‖<3*R} from
        by change 0<‖y-x‖∧‖y-x‖<3*R;rw [norm_sub_rev y x];exact ⟨hp,hT⟩),norm_sub_rev y x]
      rw [indicator_of_mem (show x∈{z:X d|0<‖z-y‖∧‖z-y‖<3*R} from ⟨hp,hT⟩)] at H
      exact H
  refine ⟨((potentialKernel_measurable hψ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,?_⟩
  apply hasFiniteIntegral_iff_enorm.2
  have H' := lintegral_mono_ae (((ae_restrict_iff' measurableSet_closedBall).mpr (Eventually.of_forall H)):∀ᵐ y∂(volume:Measure (X d)).restrict (closedBall 0 R), ‖potentialKernel ψ x y‖ₑ≤ ENNReal.ofReal (potentialSizeConstant d B R)*nearRadial x (3*R) q y)
  refine (H'.trans (lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl))).trans_lt ?_
  rw [lintegral_const_mul _ (nearRadial_measurable _ _ _)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI

end
end R17

end

/-! ## R17.PotentialCancellation -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def potentialCoord (ψ:X d→ℝ) (i:Fin d) (x y:X d):ℝ :=
    (potentialKernel ψ x y) i

lemma potentialCoord_measurable {ψ:X d→ℝ} (hψ:Measurable ψ) (i:Fin d):
    Measurable (fun q:X d×X d=>potentialCoord ψ i q.1 q.2) :=
  (EuclideanSpace.proj i).continuous.measurable.comp (potentialKernel_measurable hψ)

lemma potentialCoord_abs_le (ψ:X d→ℝ) (i:Fin d) (x y:X d):
    |potentialCoord ψ i x y|≤‖potentialKernel ψ x y‖ :=
  by simpa [potentialCoord,Real.norm_eq_abs] using (PiLp.norm_apply_le (potentialKernel ψ x y) i)

lemma potentialCoord_sub_abs_le (ψ:X d→ℝ) (i:Fin d) (x y y':X d):
    |potentialCoord ψ i x y-potentialCoord ψ i x y'|≤‖potentialKernel ψ x y-potentialKernel ψ x y'‖ :=
  by simpa [potentialCoord,Real.norm_eq_abs] using (PiLp.norm_apply_le (potentialKernel ψ x y-potentialKernel ψ x y') i)

def potentialSizeMomentConstant (d:ℕ) (B R:ℝ):ℝ≥0∞ :=
  let p:=potentialExponent d
  ENNReal.ofReal ((potentialSizeConstant d B R)^p)*
    ((d:ℝ≥0∞)*volume (ball (0:X d) 1)*ENNReal.ofReal ((3*R)^(p/2)/(p/2)))

theorem potentialCoord_pair_size {ψ β:X d→ℝ} (hψ:Measurable ψ)
    (hβm:Measurable β) (hβ:Integrable β volume) {B R:ℝ}
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) (hβS:Function.support β⊆closedBall 0 R)
    (hd:1≤ d) (i:Fin d):
    let p:=potentialExponent d
    (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (|∫ y,potentialCoord ψ i x y*β y ∂volume|^p) ∂volume)≤
      potentialSizeMomentConstant d B R*(ENNReal.ofReal (∫ y,|β y| ∂volume))^p := by
  let p:=potentialExponent d
  change (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (|∫ y,potentialCoord ψ i x y*β y ∂volume|^p) ∂volume)≤_
  have hp:=potentialExponent_gt_one hd
  refine signed_density_moment volume (volume.restrict (closedBall (0:X d) R)) (potentialCoord_measurable hψ i)
    hβm hβ measurableSet_closedBall hβS hp ?_
  intro y hy
  refine (lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (abs_nonneg _) (potentialCoord_abs_le ψ i x y) (by linarith:0≤ p)))).trans ?_
  exact potentialKernel_size_moment hψ hB hR hS hbound hd (by simpa using hy)

lemma potentialCoord_pair_integrable {ψ β:X d→ℝ} (hψ:Measurable ψ) (hβm:Measurable β)
    {B R T:ℝ} (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤ B) (hβS:Function.support β⊆closedBall 0 R)
    (hT:0≤ T) (hβb:∀y,|β y|≤ T) {x:X d} (hx:‖x‖≤ R) (i:Fin d):
    Integrable (fun y=>potentialCoord ψ i x y*β y) volume := by
  have hI:IntegrableOn (fun y=>potentialKernel ψ x y) (closedBall 0 R) volume:=
    potentialKernel_integrable_source hψ hB hR hS hb hx
  have H:IntegrableOn (fun y=>potentialCoord ψ i x y*β y) (closedBall 0 R) volume:=by
    apply (hI.norm.const_mul T).mono' (((potentialCoord_measurable hψ i).comp
      (measurable_const.prodMk measurable_id)).mul hβm).aestronglyMeasurable
    apply Eventually.of_forall
    intro y
    change ‖potentialCoord ψ i x y*β y‖≤T*‖potentialKernel ψ x y‖
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (potentialCoord_abs_le ψ i x y) (hβb y) (abs_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)
  have he:(fun y=>potentialCoord ψ i x y*β y)=(closedBall (0:X d) R).indicator (fun y=>potentialCoord ψ i x y*β y):=by
    funext y
    by_cases hy:y∈closedBall (0:X d) R
    · rw [indicator_of_mem hy]
    · have hzero:β y=0:=by by_contra hne;exact hy (hβS hne)
      rw [indicator_of_notMem hy,hzero,mul_zero]
  rw [he,integrable_indicator_iff measurableSet_closedBall]
  exact H

/-- Actual p*-moment of one localized zero-mass derivative component;
the exact sqrt diameter improvement is inherited from source K,
and the integrability needed for subtracting K(x,z₀) is proved
from the genuine radial singularity and bounded input density. -/
theorem potentialCoord_pair_cancel {ψ β:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    (hβm:Measurable β) (hβ:Integrable β volume) (h0:∫ y,β y ∂volume=0)
    {B R T D:ℝ} (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤ B) {S:Set (X d)} (hSm:MeasurableSet S)
    (hβS:Function.support β⊆S) (hSb:S⊆closedBall 0 R)
    (hT:0≤ T) (hβb:∀y,|β y|≤ T) (hD:0≤ D) (z₀:X d) (hdiam:∀y∈S,‖y-z₀‖≤ D)
    (hd:1≤ d) (i:Fin d) :
    let p:=potentialExponent d
    (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (|∫ y,potentialCoord ψ i x y*β y ∂volume|^p) ∂volume)≤
      potentialMomentConstant d B (L:ℝ) R*ENNReal.ofReal (D^(p/2))*
        (ENNReal.ofReal (∫ y,|β y| ∂volume))^p := by
  let p:=potentialExponent d
  change (∫⁻ x in closedBall (0:X d) R,ENNReal.ofReal (|∫ y,potentialCoord ψ i x y*β y ∂volume|^p) ∂volume)≤_
  have hp:=potentialExponent_gt_one hd
  have hi:∀ᵐ x∂(volume:Measure (X d)).restrict (closedBall 0 R),
      Integrable (fun y=>potentialCoord ψ i x y*β y) volume := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    exact potentialCoord_pair_integrable hψ.continuous.measurable hβm hB hR hS hb
      (hβS.trans hSb) hT hβb (by simpa using hx) i
  refine signed_density_moment_cancel volume (volume.restrict (closedBall (0:X d) R))
    (potentialCoord_measurable hψ.continuous.measurable i) hβm hβ h0 hSm hβS hp z₀ hi ?_
  intro y hy
  have H := potentialKernel_difference_moment hψ hB hR hS hb hd y z₀
  refine ((lintegral_mono (fun x=>ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (abs_nonneg _) (potentialCoord_sub_abs_le ψ i x y z₀) (by linarith:0≤ p)))).trans H).trans ?_
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (norm_nonneg _) (hdiam y hy) (by linarith:0≤ p/2))) _

end
end R17

end

/-! ## R17.PotentialLp -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2200000

variable {Y:Type*} [MeasurableSpace Y] (μ:Measure Y)

def realMomentNorm (p:ℝ) (f:Y→ℝ):ℝ≥0∞ :=
    (∫⁻ y,ENNReal.ofReal (|f y|^p) ∂μ)^(1/p)

lemma realMomentNorm_eq {p:ℝ} (hp:0< p) (f:Y→ℝ) (hf : AEStronglyMeasurable f μ):
    realMomentNorm μ p f=eLpNorm f (ENNReal.ofReal p) μ := by
  unfold realMomentNorm
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hp]) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp.le]
  simp_rw [←ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le,←Real.norm_eq_abs,ofReal_norm]

theorem realMomentNorm_sum_le {J:Type*} [Fintype J] {f:J→Y→ℝ}
    (hf:∀j, AEStronglyMeasurable (f j) μ) {p:ℝ} (hp:1≤ p):
    realMomentNorm μ p (fun y=>∑ j,f j y) ≤ ∑ j,realMomentNorm μ p (f j) := by
  have hp0:0< p:=(by norm_num:(0:ℝ)<1).trans_le hp
  have he:(fun y=>∑ j,f j y)=(∑ j,f j):=by funext y;rw [Finset.sum_apply]
  have hm : AEStronglyMeasurable (fun y=>∑ j,f j y) μ := by
    exact Finset.aestronglyMeasurable_fun_sum _ (fun j _=>hf j)
  rw [realMomentNorm_eq μ hp0 _ hm]
  simp_rw [realMomentNorm_eq μ hp0 _ (hf _)]
  rw [he]
  exact eLpNorm_sum_le (μ:=μ) (s:=Finset.univ) (p:=ENNReal.ofReal p) (by simpa using ENNReal.ofReal_le_ofReal hp)

variable {d:ℕ} [Nonempty (Fin d)]

lemma realMomentNorm_pair_measurable {ψ β:X d→ℝ} (hψ:Measurable ψ) (hβm:Measurable β) (i:Fin d):
    Measurable (fun x=>∫ y,potentialCoord ψ i x y*β y ∂volume) := by
  exact (((potentialCoord_measurable hψ i).mul (hβm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν:=volume)).measurable

theorem potentialCoord_pair_size_Lp {ψ β:X d→ℝ} (hψ:Measurable ψ)
    (hβm:Measurable β) (hβ:Integrable β volume) {B R:ℝ}
    (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤ B) (hβS:Function.support β⊆closedBall 0 R)
    (hd:1≤ d) (i:Fin d) :
    let p:=potentialExponent d
    realMomentNorm (volume.restrict (closedBall (0:X d) R)) p
      (fun x=>∫ y,potentialCoord ψ i x y*β y ∂volume)≤
      (potentialSizeMomentConstant d B R)^(1/p)*ENNReal.ofReal (∫ y,|β y| ∂volume) := by
  let p:=potentialExponent d
  have hp:0< p:=(by norm_num:(0:ℝ)<1).trans (potentialExponent_gt_one hd)
  unfold realMomentNorm
  have H:=ENNReal.rpow_le_rpow (potentialCoord_pair_size hψ hβm hβ hB hR hS hbound hβS hd i) (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp,ENNReal.rpow_one] at H
  exact H

theorem potentialCoord_pair_cancel_Lp {ψ β:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    (hβm:Measurable β) (hβ:Integrable β volume) (h0:∫ y,β y ∂volume=0)
    {B R T D:ℝ} (hB:0≤ B) (hR:0< R) (hS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤ B) {S:Set (X d)} (hSm:MeasurableSet S)
    (hβS:Function.support β⊆S) (hSb:S⊆closedBall 0 R)
    (hT:0≤ T) (hβb:∀y,|β y|≤ T) (hD:0≤ D) (z₀:X d) (hdiam:∀y∈S,‖y-z₀‖≤ D)
    (hd:1≤ d) (i:Fin d) :
    let p:=potentialExponent d
    realMomentNorm (volume.restrict (closedBall (0:X d) R)) p
      (fun x=>∫ y,potentialCoord ψ i x y*β y ∂volume)≤
      (potentialMomentConstant d B (L:ℝ) R)^(1/p)*ENNReal.ofReal (Real.sqrt D)*
        ENNReal.ofReal (∫ y,|β y| ∂volume) := by
  let p:=potentialExponent d
  have hp:0< p:=(by norm_num:(0:ℝ)<1).trans (potentialExponent_gt_one hd)
  unfold realMomentNorm
  have H:=ENNReal.rpow_le_rpow (potentialCoord_pair_cancel hψ hβm hβ h0 hB hR hS hb hSm
    hβS hSb hT hβb hD z₀ hdiam hd i) (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp,ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ (show 0≤1/p by positivity),
    ←ENNReal.ofReal_rpow_of_nonneg hD (by positivity:0≤ p/2),
    ←ENNReal.rpow_mul,show p/2*(1/p)=1/2 by field_simp <;> ring,
    ENNReal.ofReal_rpow_of_nonneg hD (by norm_num),←Real.sqrt_eq_rpow] at H
  exact H

end
end R17

end

/-! ## R17.PotentialAssembly -/

@[expose] public section

namespace R17
open MeasureTheory Set Real Filter Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {d:ℕ} [Nonempty (Fin d)]

lemma derivative_coordinate_sum (g:X d→ℝ) (y v:X d):
    fderiv ℝ g y v=∑ i:Fin d,v i*fderiv ℝ g y (EuclideanSpace.single i 1) := by
  have he : (∑ i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v := by
    ext j
    change EuclideanSpace.proj j (∑ i:Fin d,v i • EuclideanSpace.single i (1:ℝ))=v j
    rw [map_sum]
    change (∑i:Fin d,(v i • EuclideanSpace.single i (1:ℝ)) j)=v j
    simp only [PiLp.smul_apply,PiLp.single_apply,smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp
    · intro b hb hne
      simp [Ne.symm hne]
    · simp
  conv_lhs => rw [←he]
  simp [map_sum,map_smul,smul_eq_mul]

/-- Exact finite local derivative decomposition through the source
potential K. There is no integration of an unproved distributional
identity: the input derivative is the actual Frechet derivative of g,
the scalar component densities are integrable and bounded, and every
pairing is proved integrable. -/
theorem potential_pair_assembly {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ) (hnorm:∫ z,ψ z ∂volume=1)
    {U:Set (X d)} (hU:Convex ℝ U) (hUm:MeasurableSet U) (hψU:Function.support ψ⊆U)
    {B R:ℝ} (hB:0≤ B) (hR:0< R) (hψS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤ B) (hUR:U⊆closedBall 0 R)
    {J:Type*} [Fintype J] (β:Fin d→J→X d→ℝ)
    (hβm:∀i j,Measurable (β i j)) (hβS:∀i j,Function.support (β i j)⊆closedBall 0 R)
    (T:Fin d→J→ℝ) (hT:∀i j,0≤ T i j) (hβb:∀i j y,|β i j y|≤ T i j)
    (hdec:∀y∈U,∀i,fderiv ℝ g y (EuclideanSpace.single i 1)=∑j,β i j y)
    {x:X d} (hx:x∈U):
    g x-(∫z,ψ z*g z ∂volume)=∑i:Fin d,∑j,∫ y,potentialCoord ψ i x y*β i j y ∂volume := by
  rw [potential_representation hg hgc hψ hψc hnorm]
  have he : ∀y,fderiv ℝ g y (potentialKernel ψ x y)=
      ∑i:Fin d,∑j,potentialCoord ψ i x y*β i j y := by
    intro y
    by_cases hy:y∈U
    · rw [derivative_coordinate_sum]
      simp_rw [hdec y hy,potentialCoord,Finset.mul_sum]
    · rw [potentialKernel_support hU hψU hx hy,map_zero]
      simp [potentialCoord,potentialKernel_support hU hψU hx hy]
  simp_rw [he]
  have hI (i:Fin d) (j:J):Integrable (fun y=>potentialCoord ψ i x y*β i j y) volume:=
    potentialCoord_pair_integrable hψ.measurable (hβm i j) hB hR hψS hb (hβS i j)
      (hT i j) (hβb i j) (by simpa using hUR hx) i
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j))]
  apply Finset.sum_congr rfl
  intro i hi
  exact integral_finsetSum _ (fun j _=>hI i j)

/-- Finite triangle assembly on the real receiver U (not merely at a
single point), using every actual signed scalar density pairing. The
cost may include the ordinary residual estimate and the proven
zero-mass square-root support saving, independently for each component. -/
theorem potential_Lp_assembly {g ψ:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (hψ:Continuous ψ) (hψc:HasCompactSupport ψ) (hnorm:∫ z,ψ z ∂volume=1)
    {U:Set (X d)} (hU:Convex ℝ U) (hUm:MeasurableSet U) (hψU:Function.support ψ⊆U)
    {B R:ℝ} (hB:0≤ B) (hR:0< R) (hψS:tsupport ψ⊆closedBall 0 R)
    (hb:∀x,|ψ x|≤ B) (hUR:U⊆closedBall 0 R)
    {J:Type*} [Fintype J] (β:Fin d→J→X d→ℝ)
    (hβm:∀i j,Measurable (β i j)) (hβS:∀i j,Function.support (β i j)⊆closedBall 0 R)
    (T:Fin d→J→ℝ) (hT:∀i j,0≤ T i j) (hβb:∀i j y,|β i j y|≤ T i j)
    (hdec:∀y∈U,∀i,fderiv ℝ g y (EuclideanSpace.single i 1)=∑j,β i j y)
    (hd:1≤ d) (cost:Fin d→J→ℝ≥0∞)
    (hcost:∀i j,realMomentNorm (volume.restrict (closedBall (0:X d) R)) (potentialExponent d)
      (fun x=>∫ y,potentialCoord ψ i x y*β i j y ∂volume)≤ cost i j) :
    realMomentNorm (volume.restrict U) (potentialExponent d) (fun x=>g x-(∫ z,ψ z*g z ∂volume))
      ≤∑i:Fin d,∑j,cost i j := by
  let p:=potentialExponent d
  let ν:Measure (X d):=volume.restrict (closedBall 0 R)
  let μ:Measure (X d):=volume.restrict U
  let F:=fun (i:Fin d) (j:J) (x:X d)=>∫y,potentialCoord ψ i x y*β i j y ∂volume
  have hF:∀i j,Measurable (F i j):=fun i j=>realMomentNorm_pair_measurable hψ.measurable (hβm i j) i
  have hp:1≤ p:=(potentialExponent_gt_one hd).le
  have H0:∀x∈U,g x-(∫ z,ψ z*g z ∂volume)=∑i:Fin d,∑j,F i j x :=
    fun x hx=>potential_pair_assembly hg hgc hψ hψc hnorm hU hUm hψU hB hR hψS hb hUR β hβm hβS T hT hβb hdec hx
  have Heq:realMomentNorm μ p (fun x=>g x-(∫ z,ψ z*g z ∂volume))=
      realMomentNorm μ p (fun x=>∑i:Fin d,∑j,F i j x):=by
    unfold realMomentNorm
    congr 1
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hUm] with x hx
    rw [H0 x hx]
  rw [Heq]
  have Hmono:realMomentNorm μ p (fun x=>∑i:Fin d,∑j,F i j x)≤
      realMomentNorm ν p (fun x=>∑i:Fin d,∑j,F i j x):=by
    unfold realMomentNorm
    exact ENNReal.rpow_le_rpow (lintegral_mono_set hUR) (by have H:=potentialExponent_gt_one hd;positivity)
  refine Hmono.trans ?_
  have hsum : ∀i:Fin d,AEStronglyMeasurable (fun x=>∑j,F i j x) ν:=fun i=>
    (Finset.measurable_sum _ (fun j _=>hF i j)).aestronglyMeasurable
  refine (realMomentNorm_sum_le ν hsum hp).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  refine (realMomentNorm_sum_le ν (fun j=>(hF i j).aestronglyMeasurable) hp).trans ?_
  exact Finset.sum_le_sum (fun j _=>hcost i j)

end
end R17

end

/-! ## R17.GridPacketWitness -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ} [Nonempty (Fin d)]

def packetScale (s₀:ℝ) {M k:ℕ} (i:GridPacketIndex d M k):ℝ :=
  match i with
  | Sum.inl _=>1
  | Sum.inr t=>physicalScale s₀ t.2.1.val/physicalScale s₀ k

def packetAnchor (s₀:ℝ) {M k:ℕ} (i:GridPacketIndex d M k):X d:=
  match i with
  | Sum.inl q=>gridCenter (physicalScale s₀ k) q.1
  | Sum.inr t=>gridCenter (physicalScale s₀ t.2.1.val) t.2.2.1

lemma packetScale_pos {s₀:ℝ} (hs:0< s₀) {M k:ℕ} (i:GridPacketIndex d M k):
    0< packetScale s₀ i:=by
  cases i with
  | inl => norm_num [packetScale]
  | inr t =>
    exact div_pos (physicalScale_pos hs _) (physicalScale_pos hs _)

lemma packetScale_le_one {s₀:ℝ} (hs:0< s₀) {M k:ℕ} (i:GridPacketIndex d M k):
    packetScale s₀ i≤1:=by
  cases i with
  | inl => norm_num [packetScale]
  | inr t =>
    apply (div_le_one (physicalScale_pos hs _)).mpr
    apply physicalScale_mono hs
    exact Nat.le_of_lt_succ t.2.1.isLt

/-- Explicit local signed error packet supplies all actual hypotheses
of the single-scale reverse-gradient theorem. No assumed local measure
decomposition remains; each norm and support saving comes from
the constructed finite grid cancellation. -/
def localErrorWitness {f:X d→ℝ} (hf:Measurable f) (hI:Integrable f volume)
    {s₀:ℝ} (hs:0< s₀) (M k:ℕ) (S:Finset (LatticeIndex d M))
    (good:LatticeIndex d M→Bool) (i:GridPacketIndex d M k):
    DensityError (localErrorPacket hf hI hs M k S good i) (physicalScale s₀ k*(d:ℝ)) where
  integrable:=localError_integrable hf hI hs M k S good i
  scale:=packetScale s₀ i
  scale_pos:=packetScale_pos hs i
  scale_le:=packetScale_le_one hs i
  anchor:=packetAnchor s₀ i
  support_diameter:=by
    intro y hy
    cases i with
    | inl q =>
      have h: y∈Function.support (tensorHat (physicalScale s₀ k) q.1):=by
        by_cases hb:q∈S ∧ good q=false
        · exact (actualGrid_cancellation_support hf hI hs M k q).1 (by
            simpa [localErrorPacket,hb] using hy)
        · exact (hy (by simp [localErrorPacket,hb])).elim
      simpa [packetScale,packetAnchor,mul_comm] using tensorHat_radius_bound (physicalScale_pos hs k) h
    | inr t =>
      let l:=t.2.1.val
      let q:=t.2.2
      have h:y∈Function.support (tensorHat (physicalScale s₀ l) q.1):=by
        by_cases hq:t.1∈S
        · apply (actualGrid_cancellation_support hf hI hs M l q).2
          intro hz
          apply hy
          simp [localErrorPacket,hq,l,q] at hz ⊢
          exact Or.inr hz
        · exact (hy (by simp [localErrorPacket,hq])).elim
      have he:physicalScale s₀ k*(d:ℝ)*packetScale s₀ (.inr t)=
          (d:ℝ)*physicalScale s₀ l:=by
        unfold packetScale l
        field_simp [(physicalScale_pos hs k).ne']
      rw [he]
      exact tensorHat_radius_bound (physicalScale_pos hs l) h
  zero_mass:=by
    intro hscale
    cases i with
    | inl q => exact ((lt_irrefl (1:ℝ)) hscale).elim
    | inr t =>
      by_cases hq:t.1∈S
      · simp only [localErrorPacket,hq,if_true,integral_const_mul,cancellationError_zero,mul_zero]
      · simp [localErrorPacket,hq]

lemma packetScale_sqrt_le {s₀:ℝ} (hs:0< s₀) {M k:ℕ} (t:LatticeIndex d M×Fin (k+1)×LatticeIndex d M):
    Real.sqrt (packetScale s₀ (.inr t))≤(3/4:ℝ)^(k-t.2.1.val):=by
  let l:=t.2.1.val
  have hk:l≤ k:=Nat.le_of_lt_succ t.2.1.isLt
  have he:packetScale s₀ (.inr t)=(1/2:ℝ)^(k-l):=by
    change s₀*(2:ℝ)^l/(s₀*(2:ℝ)^k)=(1/2:ℝ)^(k-l)
    have ht:(k-l)+l=k:=Nat.sub_add_cancel hk
    have hpow:(2:ℝ)^k=2^(k-l)*2^l:=(congrArg (fun n:ℕ=>(2:ℝ)^n) ht.symm).trans (pow_add _ _ _)
    rw [hpow,div_pow,one_pow]
    field_simp [hs.ne',pow_ne_zero _ (by norm_num : (2:ℝ)≠0)]
  have hsqrt:∀m:ℕ,Real.sqrt ((1/2:ℝ)^m)=(Real.sqrt (1/2))^m:=by
    intro m
    induction m with
    | zero=>simp
    | succ m ih=>rw [pow_succ,Real.sqrt_mul (by positivity),ih,pow_succ]
  rw [he,hsqrt]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by
    apply Real.sqrt_le_iff.mpr
    constructor <;> norm_num) _

end
end R17

end

/-! ## R17.BallDensity -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual normalized open Euclidean ball density, not an abstract weight. -/
def ballDensity (d:ℕ) (r:ℝ) (y:X d):ℝ :=
  (ball (0:X d) r).indicator (fun _=>(volume (ball (0:X d) r)).toReal⁻¹) y

lemma ballDensity_measurable (d:ℕ) (r:ℝ) : Measurable (ballDensity d r) :=
  measurable_const.indicator measurableSet_ball

lemma ballDensity_bound (d:ℕ) (r:ℝ) (y:X d) :
    0≤ ballDensity d r y ∧ ‖ballDensity d r y‖≤(volume (ball (0:X d) r)).toReal⁻¹ := by
  unfold ballDensity
  by_cases hy:y∈ball (0:X d) r
  · rw [indicator_of_mem hy,Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
    exact ⟨inv_nonneg.mpr ENNReal.toReal_nonneg,le_rfl⟩
  · rw [indicator_of_notMem hy,norm_zero]
    exact ⟨le_rfl,inv_nonneg.mpr ENNReal.toReal_nonneg⟩

lemma ballDensity_equal_ballAvg (f:X d→ℝ) (c:X d) {r:ℝ} (hr:0< r) :
    (∫ y, f y*ballDensity d r (y-c) ∂volume)=R136.ballAvg f c r := by
  unfold R136.ballAvg
  have hv : volume (ball c r)=volume (ball (0:X d) r) := by
    have hm := measurePreserving_add_left (volume:Measure (X d)) c
    have hp : (fun z:X d=>c+z) ⁻¹' ball c r=ball 0 r := by ext z; simp [mem_ball,dist_eq_norm]
    rw [←hp]
    exact (hm.measure_preimage (show MeasurableSet (ball c r) from measurableSet_ball).nullMeasurableSet).symm
  have hEq :
      (fun y:X d=>f y*ballDensity d r (y-c)) =
      (ball c r).indicator (fun y=>f y*(volume (ball (0:X d) r)).toReal⁻¹) := by
    funext y
    by_cases hy:y∈ball c r
    · have hy':y-c∈ball (0:X d) r:=by simpa [mem_ball,dist_eq_norm] using hy
      simp only [ballDensity,indicator_of_mem hy,indicator_of_mem hy']
    · have hy':y-c∉ball (0:X d) r:=by simpa [mem_ball,dist_eq_norm] using hy
      rw [ballDensity,indicator_of_notMem hy,indicator_of_notMem hy',mul_zero]
  rw [hEq,integral_indicator measurableSet_ball,integral_mul_const,hv]
  ring

/-- Actual directional derivative of the normalized moving-ball average
is the pairing with its literal density, for every smooth compactly
supported real input and every direction. -/
theorem unitAvgDerivative_ballDensity {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (c v:X d) {r:ℝ} (hr:0< r) :
    unitAvgDerivative g c r v =
      ∫ y, fderiv ℝ g y v*ballDensity d r (y-c) ∂volume := by
  let f:X d→ℝ:=fun y=>fderiv ℝ g y v
  rw [ballDensity_equal_ballAvg f c hr,←unitAvg_eq_ballAvg f c hr,
    unitAvgDerivative_apply hg]
  unfold unitAvg R136.ballAvg f
  ring

end
end R17

end

/-! ## R17.MovingTerm -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

lemma unitAvgDerivative_bound {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    {B:ℝ} (hB:0≤ B) (hDb:∀y,‖fderiv ℝ g y‖≤ B)
    (c u:X d) (r:ℝ) :
    ‖unitAvgDerivative g c r u‖≤ B*‖u‖ := by
  rw [unitAvgDerivative_apply hg,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  have hI : IntegrableOn (fun z=>fderiv ℝ g (c+r • z) u) (ball 0 1) volume :=
    ((hg.continuous_fderiv (by norm_num)).comp
      (show Continuous (fun z:X d=>c+r • z) by fun_prop)).clm_apply continuous_const
      |>.continuousOn.integrableOn_compact (isCompact_closedBall 0 1) |>.mono_set ball_subset_closedBall
  have hm : (∫ z in ball (0:X d) 1,‖fderiv ℝ g (c+r • z) u‖ ∂volume)≤
      ∫ _z in ball (0:X d) 1,B*‖u‖ ∂volume :=
    setIntegral_mono_on hI.norm (integrableOn_const measure_ball_lt_top.ne)
      measurableSet_ball (fun z _=> ((fderiv ℝ g (c+r • z)).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (hDb _) (norm_nonneg _)))
  have hnorm := (norm_integral_le_integral_norm _).trans hm
  have H := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr
    (show 0≤(volume (ball (0:X d) 1)).toReal from ENNReal.toReal_nonneg))
  rw [setIntegral_const,Measure.real_def,smul_eq_mul,←mul_assoc,
    inv_mul_cancel₀ (unitVolume_real_pos d).ne',one_mul] at H
  exact H

/-- Kernel of one literal directional term in the moving-centre average. -/
def actualMovingTerm (f:X d→ℝ) (c w b:X d) (r ε t:ℝ) (y:X d):ℝ :=
  sweptKernel f (fun s=>ballDensity d r (s-c)) ε (-w-ε • b) y t

/-- This theorem exactly rewrites a true directional swept kernel paired
with a spatial gradient into the actual weighted moving-center derivative
integral, including both orders of integration and the ball normalization.
It is the Fubini bridge necessary for source §3. -/
theorem actualMovingTerm_pair {g f:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) (hf:Integrable f volume) (hfm:Measurable f)
    (c w b u:X d) {r t ε:ℝ} (hr:0< r) (ht:0≤ t) :
    (∫ y, fderiv ℝ g y u*actualMovingTerm f c w b r ε t y ∂volume) =
      ∫ z,f z*intervalIntegral (fun l:ℝ=>unitAvgDerivative g
        (c+l • velocity w b ε z) r u) 0 t volume ∂volume := by
  let H:X d→ℝ:=fun y=>fderiv ℝ g y u
  have hHc:Continuous H := (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hH:Integrable H volume:=hHc.integrable_of_hasCompactSupport (hS.fderiv_apply (𝕜:=ℝ) u)
  have hHm:=hHc.measurable
  let κ:X d→ℝ:=fun s=>ballDensity d r (s-c)
  let B:ℝ:=(volume (ball (0:X d) r)).toReal⁻¹
  have hκ:Measurable κ := (ballDensity_measurable d r).comp (by fun_prop : Measurable (fun s:X d=>s-c))
  have hB:0≤ B:=inv_nonneg.mpr ENNReal.toReal_nonneg
  have hKb:∀y,‖κ y‖≤ B := fun y=>(ballDensity_bound d r (y-c)).2
  change (∫ y,H y*sweptKernel f κ ε (-w-ε • b) y t ∂volume)=_
  rw [sweptKernel_pair_swap hf hfm hH hHm hκ hB hKb]
  have heq (l:ℝ) (z:X d):
      (∫ y,H y*κ (y+l • (-w-ε • b)+(ε*l) • z) ∂volume) =
      unitAvgDerivative g (c+l • velocity w b ε z) r u := by
    rw [unitAvgDerivative_ballDensity hg (c+l • velocity w b ε z) u hr]
    apply integral_congr_ae (Eventually.of_forall _)
    intro y
    change H y*ballDensity d r (y+l • (-w-ε • b)+(ε*l) • z-c)=_
    have htEq:y+l • (-w-ε • b)+(ε*l) • z-c=
        y-(c+l • velocity w b ε z):=by
      unfold velocity
      simp only [smul_sub,smul_neg,smul_add,smul_smul]
      rw [mul_comm ε l]
      abel
    rw [htEq]
  simp_rw [heq]
  let μ:Measure ℝ:=volume.restrict (Ioc 0 t)
  let D:ℝ×X d→ℝ:=fun p=>unitAvgDerivative g (c+p.1 • velocity w b ε p.2) r u
  have hD:Measurable D := by
    apply Continuous.measurable
    exact ((continuous_unitAvgDerivative hg r).comp
      (show Continuous (fun p:ℝ×X d=>c+p.1 • velocity w b ε p.2) by unfold velocity;fun_prop)).clm_apply continuous_const
  obtain ⟨C,hC,hCed⟩:=contDiff_derivative_bounded hg hS
  have hDb:∀p,‖D p‖≤ C*‖u‖:=fun p=>unitAvgDerivative_bound hg hC hCed _ u r
  have h1:Integrable (fun (_:ℝ)=>(1:ℝ)) μ:=integrableOn_const measure_Ioc_lt_top.ne
  have hi:=integrable_bounded_kernel_product (μ:=μ) (ν:=volume)
    h1 hf measurable_const hfm hD (mul_nonneg hC (norm_nonneg u)) hDb
  have hi' : Integrable (fun p:ℝ×X d=>f p.2*D p) (μ.prod volume) := by
    simpa only [one_mul] using hi
  change (∫ l,∫ z,f z*D (l,z) ∂volume ∂μ)=_
  rw [integral_integral_swap hi']
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  change (∫ l in Ioc 0 t, f z*unitAvgDerivative g (c+l • velocity w b ε z) r u ∂volume)=
      f z*intervalIntegral (fun l:ℝ=>unitAvgDerivative g (c+l • velocity w b ε z) r u) 0 t volume
  rw [intervalIntegral.integral_of_le ht,←integral_const_mul]

end
end R17

end

/-! ## R17.SweepMeasurability -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 800000
variable {d:ℕ}

theorem sweptKernel_measurable {f κ:X d→ℝ} (hf:Measurable f) (hκ:Measurable κ)
    (ε:ℝ) (v:X d) (t:ℝ) :
    Measurable (fun y:X d=>sweptKernel f κ ε v y t) := by
  let ν:Measure ℝ:=volume.restrict (Ioc 0 t)
  let F:X d×ℝ→ℝ:=fun p=>centerKernel f κ (ε*p.2) (p.1+p.2 • v)
  let M:X d×ℝ→ℝ×X d:=fun p=>(ε*p.2,p.1+p.2 • v)
  have hm : Continuous M := by dsimp [M];fun_prop
  have hF:Measurable F := (centerKernel_measurable_param hf hκ).comp hm.measurable
  have hsm : StronglyMeasurable F := hF.stronglyMeasurable
  have hInt : StronglyMeasurable (fun y:X d=>∫ l,F (y,l) ∂ν) :=
    hsm.integral_prod_right' (ν:=ν)
  exact hInt.measurable

variable [Nonempty (Fin d)]

theorem actualMovingTerm_measurable {f:X d→ℝ} (hf:Measurable f)
    (c w b:X d) (r ε t:ℝ) :
    Measurable (actualMovingTerm f c w b r ε t) := by
  unfold actualMovingTerm
  apply sweptKernel_measurable hf
  exact (ballDensity_measurable d r).comp (continuous_id.sub continuous_const).measurable

end
end R17

end

/-! ## R17.WeightedBump -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}

def bumpNormConstant (d:ℕ) (ρ:ℝ):ℝ :=
  (∫ z:X d,rawBump ρ z ∂volume)⁻¹

lemma normalizedBump_uniform_lipschitz {ρ:ℝ} (hρ:0<ρ) :
    LipschitzWith ⟨bumpNormConstant d ρ,inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le⟩
      (normalizedBump (d:=d) ρ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change |bumpNormConstant d ρ*rawBump ρ x-
    bumpNormConstant d ρ*rawBump ρ y|≤ bumpNormConstant d ρ*dist x y
  have hc : 0≤ bumpNormConstant d ρ := inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le
  rw [←mul_sub,abs_mul,abs_of_nonneg hc]
  exact mul_le_mul_of_nonneg_left
    (by simpa [Real.dist_eq] using (rawBump_lipschitz ρ).dist_le_mul x y)
    (inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le)

lemma normalizedBump_uniform_bound {ρ:ℝ} (hρ:0<ρ) (z:X d):
    ‖normalizedBump ρ z‖≤ bumpNormConstant d ρ*ρ := by
  change |bumpNormConstant d ρ*rawBump ρ z|≤_
  have hc : 0≤ bumpNormConstant d ρ:=inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le
  rw [abs_mul,abs_of_nonneg hc,abs_of_nonneg (show 0≤ rawBump ρ z from le_max_left _ _)]
  apply mul_le_mul_of_nonneg_left _ hc
  exact max_le hρ.le (by linarith [norm_nonneg z])

/-- Clipped velocity coefficient with an actual normalized tent density.
Clipping only outside the support preserves the exact product, while
proving true global compact support, boundedness, positivity and a
uniform Lipschitz constant. -/
def weightedBump (ρ M:ℝ) (A:X d→ℝ) (z:X d):ℝ :=
  normalizedBump ρ z*max 0 (min M (A z))

theorem weightedBump_properties {ρ:ℝ} (hρ:0<ρ) (M:ℝ≥0)
    {A:X d→ℝ} {K:ℝ≥0} (hA:LipschitzWith K A)
    (hAB:∀ z∈ball (0:X d) ρ,0≤ A z ∧ A z≤ M) :
    (∀ z,weightedBump ρ M A z=normalizedBump ρ z*A z) ∧
    HasCompactSupport (weightedBump ρ M A) ∧
    (Function.support (weightedBump ρ M A)⊆ball 0 ρ) ∧
    (∀ z,0≤ weightedBump ρ M A z) ∧
    Integrable (weightedBump ρ M A) volume ∧
    (∫ z,weightedBump ρ M A z ∂volume)≤ M ∧
    LipschitzWith
      (⟨bumpNormConstant d ρ*ρ,mul_nonneg (inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le) hρ.le⟩ *K+
        M*⟨bumpNormConstant d ρ,inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le⟩)
      (weightedBump ρ M A) := by
  let ψ:=normalizedBump (d:=d) ρ
  let B:X d→ℝ:=fun z=>max 0 (min (M:ℝ) (A z))
  have hp:=normalizedBump_properties (d:=d) hρ
  have hB0 (z:X d):0≤ B z:=le_max_left _ _
  have hB1 (z:X d):B z≤ M:=max_le M.coe_nonneg (min_le_left _ _)
  have hBlip : LipschitzWith K B := (hA.const_min _).const_max _
  have hN : ∀ z,0≤ weightedBump ρ M A z := fun z=>mul_nonneg (hp.1 z) (hB0 z)
  have hS : HasCompactSupport (weightedBump ρ M A) := hp.2.2.2.1.mul_right
  have hLip:=bounded_lipschitz_mul (F:=⟨bumpNormConstant d ρ*ρ,mul_nonneg (inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le) hρ.le⟩)
    (G:=M) (normalizedBump_uniform_lipschitz (d:=d) hρ)
    hBlip (normalizedBump_uniform_bound (d:=d) hρ)
    (fun z=>by rw [Real.norm_of_nonneg (hB0 z)];exact hB1 z)
  have hI:Integrable (weightedBump ρ M A) volume :=
    hLip.continuous.integrable_of_hasCompactSupport hS
  refine ⟨?_,hS,?_,hN,hI,?_,hLip⟩
  · intro z
    by_cases hz:z∈ball (0:X d) ρ
    · unfold weightedBump
      rw [min_eq_right (hAB z hz).2,max_eq_right (hAB z hz).1]
    · have hz':normalizedBump ρ z=0:=by
        by_contra hn
        exact hz (hp.2.2.2.2.1 hn)
      simp [weightedBump,hz']
  · intro z hz
    apply hp.2.2.2.2.1
    intro hz'
    exact hz (by simp [weightedBump,hz'])
  · have hmon := integral_mono hI (hp.2.1.mul_const (M:ℝ)) (fun z=>by
      change ψ z*B z≤ψ z*(M:ℝ)
      exact mul_le_mul_of_nonneg_left (hB1 z) (hp.1 z))
    rw [integral_mul_const,hp.2.2.1,one_mul] at hmon
    exact hmon

end
end R17

end

/-! ## R17.MovingTermBounds -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ} [Nonempty (Fin d)]

lemma ballDensity_bound_radius_one {r:ℝ} (hr:1≤ r)(y:X d):
    ‖ballDensity d r y‖≤(volume (ball (0:X d) 1)).toReal⁻¹ := by
  have H := (ballDensity_bound d r y).2
  refine H.trans ?_
  have hv : volume (ball (0:X d) 1)≤ volume (ball (0:X d) r) :=
    measure_mono (ball_subset_ball hr)
  exact inv_anti₀ (unitVolume_real_pos d) (ENNReal.toReal_mono measure_ball_lt_top.ne hv)

theorem actualMovingTerm_nonneg {f:X d→ℝ} (hf:∀z,0≤ f z)
    (c w b y:X d) (r ε t:ℝ):
    0≤ actualMovingTerm f c w b r ε t y := by
  unfold actualMovingTerm sweptKernel
  apply integral_nonneg
  intro l
  unfold centerKernel
  exact integral_nonneg (fun z=>mul_nonneg (hf z) (ballDensity_bound d r _).1)

/-- A single genuine spatial term has bounded size and a square-root
Hölder modulus with explicit, uniformly controllable constants. -/
theorem actualMovingTerm_uniform {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (R:ℝ) (hR:tsupport f⊆closedBall 0 R)
    (c w b:X d) {r ε t:ℝ} (hr:1≤ r) (he:0<ε) (ht:0≤ t) (ht1:t≤1)
    (hfn:∀z,0≤ f z) {M:ℝ} (hM:0≤ M) (hMass:(∫z,f z ∂volume)≤ M) :
    let B:ℝ:=(volume (ball (0:X d) 1)).toReal⁻¹
    (∀y:X d,0≤ actualMovingTerm f c w b r ε t y ∧
      actualMovingTerm f c w b r ε t y≤ B*M) ∧
    (∀y y':X d,|actualMovingTerm f c w b r ε t y-actualMovingTerm f c w b r ε t y'|≤
      B*translationConstant f K R*(1+ε⁻¹)*Real.sqrt (dist y y')) := by
  let B:ℝ:=(volume (ball (0:X d) 1)).toReal⁻¹
  let κ:X d→ℝ:=fun s=>ballDensity d r (s-c)
  have hB:0≤ B:=inv_nonneg.mpr ENNReal.toReal_nonneg
  have hκ:Measurable κ:=(ballDensity_measurable d r).comp (by fun_prop : Measurable (fun s:X d=>s-c))
  have hk:∀s,‖κ s‖≤ B:=fun s=>ballDensity_bound_radius_one hr (s-c)
  have hi:Integrable f volume:=hf.continuous.integrable_of_hasCompactSupport hS
  have hnorm : (∫z,‖f z‖ ∂volume)≤ M:=by
    simpa only [Real.norm_of_nonneg,hfn] using hMass
  change (∀y:X d,0≤ actualMovingTerm f c w b r ε t y ∧
      actualMovingTerm f c w b r ε t y≤ B*M) ∧ _
  constructor
  · intro y
    refine ⟨actualMovingTerm_nonneg hfn c w b y r ε t,?_⟩
    unfold actualMovingTerm sweptKernel
    have hI:=sweptKernel_integrable hi hf.continuous.measurable hκ hB hk ε (-w-ε • b) y t
    have hm := setIntegral_mono_on hI (integrableOn_const (C:=B*M) measure_Ioc_lt_top.ne)
      measurableSet_Ioc (fun l _ => (le_abs_self _).trans (
        (centerKernel_abs_le hi hκ hB hk (ε*l) _).trans (mul_le_mul_of_nonneg_left hnorm hB)))
    rw [setIntegral_const,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith:0≤ t-0),
      sub_zero,smul_eq_mul] at hm
    exact hm.trans (mul_le_of_le_one_left (mul_nonneg hB hM) ht1)
  · intro y y'
    have H:=sweptKernel_half_holder_explicit hf hS hκ hB hk he R hR
      (-w-ε • b) y' (y-y') ht ht1
    rw [show y'+(y-y')=y by abel,←dist_eq_norm] at H
    exact H

/-- The literal swept term lives in the bounded neighborhood of the
initial center. This is the support gate needed to use the local density
decompositions rather than a global signed input. -/
theorem actualMovingTerm_support {f:X d→ℝ}
    (c w b:X d) {ρ r t ε:ℝ} (hρ:0≤ρ) (hr:0≤ r) (ht:0≤ t) (he:0≤ε)
    (hS:Function.support f⊆closedBall (0:X d) ρ):
    Function.support (actualMovingTerm f c w b r ε t) ⊆
      closedBall c (r+t*(‖w‖+ε*(‖b‖+ρ))) := by
  intro y hy
  by_contra hy'
  have hfar : r+t*(‖w‖+ε*(‖b‖+ρ))<‖y-c‖ := by
    apply lt_of_not_ge
    intro H
    exact hy' (by simpa [mem_closedBall,dist_eq_norm] using H)
  have hz : (actualMovingTerm f c w b r ε t y)=0 := by
    unfold actualMovingTerm sweptKernel
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro l hl
    unfold centerKernel
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro z
    by_cases h:f z=0
    · simp [h]
    · have hnorm:‖z‖≤ρ:=by simpa using hS h
      have hl0:0≤ l:=hl.1.le
      have hv:‖velocity w b ε z‖≤‖w‖+ε*(‖b‖+ρ) := by
        unfold velocity
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul,Real.norm_of_nonneg he]
        have H:‖b-z‖≤‖b‖+ρ:=(norm_sub_le _ _).trans (add_le_add_right hnorm _)
        linarith [mul_le_mul_of_nonneg_left H he]
      have hEq:y+l • (-w-ε • b)+(ε*l) • z-c=y-(c+l • velocity w b ε z):=by
        unfold velocity
        simp only [smul_sub,smul_neg,smul_add,smul_smul]
        rw [mul_comm ε l]
        abel
      have hnot : (y+l • (-w-ε • b)+(ε*l) • z-c)∉ball (0:X d) r:=by
        rw [hEq,mem_ball,dist_zero_right]
        intro hh
        have htri : ‖y-c‖≤‖y-(c+l • velocity w b ε z)‖+‖l • velocity w b ε z‖ := by
          have H:=norm_add_le (y-(c+l • velocity w b ε z)) (l • velocity w b ε z)
          rw [show y-(c+l • velocity w b ε z)+l • velocity w b ε z=y-c by abel] at H
          exact H
        rw [norm_smul,Real.norm_of_nonneg hl0] at htri
        have hb1 := mul_le_mul_of_nonneg_left hv hl0
        have hb2 := mul_le_mul_of_nonneg_right hl.2
          (add_nonneg (norm_nonneg w) (mul_nonneg he (add_nonneg (norm_nonneg b) hρ)))
        linarith
      change f z*ballDensity d r (y+l • (-w-ε • b)+(ε*l) • z-c)=0
      rw [ballDensity,indicator_of_notMem hnot,mul_zero]
  exact hy hz

end
end R17

end

/-! ## R17.ConeFamily -/

@[expose] public section

namespace R17
open Finset Set Real
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}

/-- A fixed finite index set carrying n and n±u_i. The two entries
with i=i0 have coefficient zero, so no change of dimension/cardinality
is hidden in the sum. -/
abbrev ConeIndex (d:ℕ):=Option (Fin d×Bool)

def coneVec (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d) :
    ConeIndex d→X d
  | none=>e i0
  | some (i,b)=>if b then e i0+e i else e i0-e i

def coneCoeff (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d) (v:X d):
    ConeIndex d→ℝ
  | none=>coeff0 e i0 v
  | some (i,b)=>if i=i0 then 0 else if b then coeffPlus e v i else coeffMinus e v i

theorem coneFamily_decomposition (e:OrthonormalBasis (Fin d) ℝ (X d))
    (i0:Fin d) (hd:2≤ d) (v:X d) :
    ∑ j:ConeIndex d,coneCoeff e i0 v j • coneVec e i0 j=v := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_bool]
  have hzero :
      (coneCoeff e i0 v (some (i0,true)) • coneVec e i0 (some (i0,true))+
        coneCoeff e i0 v (some (i0,false)) • coneVec e i0 (some (i0,false)))=0 := by
    simp [coneCoeff,coneVec]
  rw [←sum_erase_add univ _ (mem_univ i0),hzero,add_zero]
  have hsum : (∑ i ∈ univ.erase i0,
      (coneCoeff e i0 v (some (i,true)) • coneVec e i0 (some (i,true))+
       coneCoeff e i0 v (some (i,false)) • coneVec e i0 (some (i,false)))) =
      ∑ i ∈ univ.erase i0,
        (coeffPlus e v i • (e i0+e i)+coeffMinus e v i • (e i0-e i)) := by
    apply sum_congr rfl
    intro i hi
    have hn:i≠i0:=(mem_erase.mp hi).1
    simp [coneCoeff,coneVec,hn]
  rw [hsum]
  exact direction_decomposition e i0 hd v

lemma unit_inner_affine_lipschitz (u:X d) (hu:‖u‖=1) (c s:ℝ) (hs:|s|≤1):
    LipschitzWith 1 (fun v:X d=>c+s*(@inner ℝ _ _ u v)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,NNReal.coe_one,one_mul,show c+s*(@inner ℝ _ _ u x) -
    (c+s*(@inner ℝ _ _ u y))=s*(@inner ℝ _ _ u (x-y)) by rw [inner_sub_right];ring,
    abs_mul]
  have h := abs_real_inner_le_norm u (x-y)
  rw [hu,one_mul] at h
  exact (mul_le_mul hs h (abs_nonneg _) zero_le_one).trans_eq
    (by rw [one_mul,dist_eq_norm])

theorem coneCoeff_lipschitz (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)
    (j:ConeIndex d) : LipschitzWith 1 (fun v=>coneCoeff e i0 v j) := by
  rcases j with _|⟨i,b⟩
  · have h:=unit_inner_affine_lipschitz (e i0) (e.orthonormal.norm_eq_one i0) (-1/2) 1 (by norm_num)
    convert h using 1
    funext v
    simp only [coneCoeff,coeff0,one_mul];ring
  · by_cases hi:i=i0
    · apply LipschitzWith.of_dist_le_mul
      intro v v'
      simp [coneCoeff,hi,dist_nonneg]

    · cases b
      · have h:=unit_inner_affine_lipschitz (e i) (e.orthonormal.norm_eq_one i)
          (1/(4*((d:ℝ)-1))) (-1/2) (by rw [abs_of_nonpos (by norm_num : -(1:ℝ)/2≤0)];norm_num)
        convert h using 1
        funext v
        simp only [coneCoeff,hi,if_false,coeffMinus,Bool.false_eq_true]
        ring
      · have h:=unit_inner_affine_lipschitz (e i) (e.orthonormal.norm_eq_one i)
          (1/(4*((d:ℝ)-1))) (1/2) (by rw [abs_of_nonneg (by norm_num : 0≤(1:ℝ)/2)];norm_num)
        convert h using 1
        funext v
        simp only [coneCoeff,hi,if_false,coeffPlus,Bool.true_eq,ite_true]
        ring

/-- Uniform actual coefficient range for every direction in the finite
family, in the source cone. The upper bound 2 is convenient for the
fixed normalizing bump. -/
theorem coneCoeff_bound (e:OrthonormalBasis (Fin d) ℝ (X d))
    (i0:Fin d) (hd:2≤ d) {v:X d} (hclose:‖v-e i0‖≤3/(32*(d:ℝ)))
    (j:ConeIndex d):0≤ coneCoeff e i0 v j ∧ coneCoeff e i0 v j≤2 := by
  have hp:=direction_coefficients_nonneg e i0 hd hclose
  have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
  have h1:3/(32*(d:ℝ))≤1:=by
    apply (div_le_iff₀ (by positivity:0<32*(d:ℝ))).mpr
    linarith
  have hv:‖v‖≤2:=by
    have H:=norm_add_le (v-e i0) (e i0)
    rw [sub_add_cancel,e.orthonormal.norm_eq_one] at H
    linarith
  have hinner (i:Fin d):|@inner ℝ _ _ (e i) v|≤2:=by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [e.orthonormal.norm_eq_one,one_mul]
    exact hv
  have hc:1/(4*((d:ℝ)-1))≤1:=by
    apply (div_le_iff₀ (by linarith:0<4*((d:ℝ)-1)) ).mpr
    linarith
  rcases j with _|⟨i,b⟩
  · constructor
    · exact hp.1
    · change (@inner ℝ _ _ (e i0) v)-1/2≤2
      linarith only [(abs_le.mp (hinner i0)).2]
  · by_cases hi:i=i0
    · simp [coneCoeff,hi]
    · cases b
      · constructor
        · simpa only [coneCoeff,hi,if_false,Bool.false_eq_true] using (hp.2 i hi).2
        · change (if i=i0 then 0 else _)≤2
          rw [if_neg hi]
          change 1/(4*((d:ℝ)-1))-(@inner ℝ _ _ (e i) v)/2≤2
          linarith only [hc,(abs_le.mp (hinner i)).1]
      · constructor
        · simpa only [coneCoeff,hi,if_false,ite_true] using (hp.2 i hi).1
        · change (if i=i0 then 0 else _)≤2
          rw [if_neg hi]
          change 1/(4*((d:ℝ)-1))+(@inner ℝ _ _ (e i) v)/2≤2
          linarith only [hc,(abs_le.mp (hinner i)).2]

lemma velocity_lipschitz (w b:X d) (ε:ℝ≥0) :
    LipschitzWith ε (velocity w b ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,show velocity w b ε x-velocity w b ε y=
      -(ε:ℝ) • (x-y) by unfold velocity;simp only [smul_sub,neg_smul];abel,
      norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg ε.coe_nonneg]

lemma velocity_cone_close (e:OrthonormalBasis (Fin d) ℝ (X d))
    (i0:Fin d) {w b z:X d} {ε A ρ:ℝ}
    (hw:‖w-e i0‖≤1/(16*(d:ℝ))) (hb:‖b‖≤ A) (hz:‖z‖≤ρ)
    (he:0≤ε) (hbudget:ε*(A+ρ)≤1/(32*(d:ℝ))) (hd:2≤ d):
    ‖velocity w b ε z-e i0‖≤3/(32*(d:ℝ)) := by
  rw [show velocity w b ε z-e i0=(w-e i0)+ε • (b-z) by unfold velocity;abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg he]
  have H:=mul_le_mul_of_nonneg_left
    ((norm_sub_le b z).trans (add_le_add hb hz)) he
  have hE:1/(16*(d:ℝ))+1/(32*(d:ℝ))=3/(32*(d:ℝ)):=by
    have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
    field_simp [show (d:ℝ)≠0 by linarith] <;> ring
  linarith

/-- For each unit normal there exists an actual orthonormal basis with
that vector first. The singleton orthonormal frame is extended in the
literal finite-dimensional Euclidean space. -/
theorem orthonormalBasis_first {d:ℕ} (i0:Fin d) (n:X d) (hn:‖n‖=1):
    ∃ e:OrthonormalBasis (Fin d) ℝ (X d),e i0=n := by
  let v:Fin d→X d := fun _=>n
  have h : Orthonormal ℝ (({i0}:Set (Fin d)).restrict v) := by
    refine ⟨fun i=>hn,?_⟩
    intro i j hij
    exfalso
    apply hij
    apply Subtype.ext
    exact (mem_singleton_iff.mp i.2).trans (mem_singleton_iff.mp j.2).symm
  obtain ⟨e,he⟩:=h.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin,Fintype.card_fin])
  exact ⟨e,he i0 (mem_singleton i0)⟩

end
end R17

end

/-! ## R17.BandSweepDecomposition -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ} [Nonempty (Fin d)]

lemma weighted_direction_interval_integrable {g f:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) (hf:Integrable f volume) (hfm:Measurable f)
    (c w b u:X d) (r ε:ℝ) {t:ℝ} (ht:0≤ t):
    Integrable (fun z=>f z*intervalIntegral (fun l:ℝ=>unitAvgDerivative g
      (c+l • velocity w b ε z) r u) 0 t volume) volume := by
  let μ:Measure ℝ:=volume.restrict (Ioc 0 t)
  let D:X d×ℝ→ℝ:=fun p=>unitAvgDerivative g
    (c+p.2 • velocity w b ε p.1) r u
  have hD:Measurable D := by
    apply Continuous.measurable
    exact ((continuous_unitAvgDerivative hg r).comp
      (show Continuous (fun p:X d×ℝ=>c+p.2 • velocity w b ε p.1) by unfold velocity;fun_prop)).clm_apply continuous_const
  obtain ⟨C,hC,hCed⟩:=contDiff_derivative_bounded hg hS
  have hDb:∀p,‖D p‖≤ C*‖u‖:=fun p=>unitAvgDerivative_bound hg hC hCed _ u r
  have h1:Integrable (fun (_:ℝ)=>(1:ℝ)) μ:=integrableOn_const measure_Ioc_lt_top.ne
  have hi:=integrable_bounded_kernel_product (μ:=volume) (ν:=μ)
    hf h1 hfm measurable_const hD (mul_nonneg hC (norm_nonneg u)) hDb
  have hi' : Integrable (fun p:X d×ℝ=>f p.1*D p) (volume.prod μ) := by
    simpa only [mul_one] using hi
  have H:=hi'.integral_prod_left
  have he : (fun z=>∫ l,f z*D (z,l) ∂μ) =
      fun z=>f z*intervalIntegral (fun l:ℝ=>unitAvgDerivative g (c+l • velocity w b ε z) r u) 0 t volume := by
    funext z
    rw [integral_const_mul,intervalIntegral.integral_of_le ht]
  rw [he] at H
  exact H

/-- Actual moving-center derivative expanded over a finite family of
directional terms, paired with their true swept kernels. The geometric
direction representation on the support is the only input, and no
estimate on the original maximal gradient is assumed. -/
theorem band_move_swept_decomposition {ι:Type*} [Fintype ι]
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hS:HasCompactSupport g)
    {J:Set ℝ} (hJ:IsCompact J) {α r ε t ρ:ℝ}
    (hr:0< r) (hrJ:r∈J) (ht:0≤ t) (he:0≤ε) (hle:t*ε≤ r)
    {x b w:X d} (hb:‖b‖≤α) (hρ:0<ρ) (hρα:ρ≤α)
    (hm:signedBand J α g x=unitAvg g (x-r • b) r)
    (u:ι→X d) (A f:ι→X d→ℝ)
    (hrep:∀ z∈ball (0:X d) ρ, velocity w b ε z=∑ i,A i z • u i)
    (hf:∀i,Integrable (f i) volume) (hfm:∀i,Measurable (f i))
    (hf_eq:∀i z,f i z=normalizedBump ρ z*A i z) :
    (∑ i,∫ y, fderiv ℝ g y (u i)*actualMovingTerm (f i) (x-r • b) w b r ε t y ∂volume)≤
      signedBand J α g (x+t • w)-signedBand J α g x := by
  let c:=x-r • b
  let μ:Measure ℝ:=volume.restrict (Ioc 0 t)
  let D:X d→ℝ→(X d→L[ℝ]ℝ):=fun z l=>unitAvgDerivative g (c+l • velocity w b ε z) r
  have hband:=band_move_bump hg hS hJ hr hrJ ht he hle hb hρ hρα (w:=w) hm
  have hψ:=normalizedBump_properties (d:=d) hρ
  have hFi (i:ι) : Integrable (fun z=>f i z*
      intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume) volume :=
    weighted_direction_interval_integrable hg hS (hf i) (hfm i) c w b (u i) r ε ht
  have hEq : (fun z=>normalizedBump ρ z*intervalIntegral (fun l:ℝ=>D z l (velocity w b ε z)) 0 t volume)=
      (fun z=>∑ i,f i z*intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume) := by
    funext z
    by_cases hz:normalizedBump ρ z=0
    · simp [hf_eq,hz]
    · have hz' := hψ.2.2.2.2.1 hz
      have hrp := hrep z hz'
      have hI (i:ι):Integrable (fun l:ℝ=>D z l (u i)) μ := by
        have hc : Continuous (fun l:ℝ=>D z l (u i)) :=
          ((continuous_unitAvgDerivative hg r).comp (show Continuous
            (fun l:ℝ=>c+l • velocity w b ε z) by fun_prop)).clm_apply continuous_const
        exact (hc.continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:ℝ)) (b:=t))).mono_set Set.Ioc_subset_Icc_self
      have hDrep : (fun l:ℝ=>D z l (velocity w b ε z)) =
          (fun l:ℝ=>∑ i,A i z*D z l (u i)) := by
        funext l
        rw [hrp,map_sum]
        apply sum_congr rfl
        intro i hi
        rw [map_smul,smul_eq_mul]
      rw [hDrep,intervalIntegral.integral_of_le ht,integral_finsetSum _ (fun i _=>(hI i).const_mul (A i z)),
        mul_sum]
      simp_rw [integral_const_mul,hf_eq,intervalIntegral.integral_of_le ht,mul_assoc]
      rfl
  have hPair : (∑ i,∫ y, fderiv ℝ g y (u i)*actualMovingTerm (f i) (x-r • b) w b r ε t y ∂volume) =
      ∑ i,∫ z,f i z*intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume ∂volume := by
    apply sum_congr rfl
    intro i hi
    exact actualMovingTerm_pair hg hS (hf i) (hfm i) c w b (u i) hr ht
  rw [hPair]
  have hsumSwap := integral_finsetSum (s:=(univ:Finset ι)) (fun i _=>hFi i)
  change (∑ i,∫ z,f i z*intervalIntegral (fun l:ℝ=>D z l (u i)) 0 t volume ∂volume)≤_
  rw [←hsumSwap,←hEq]
  exact hband

end
end R17

end

/-! ## R17.PointwiseDrop -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Source §3 moving-center drop theorem for the genuine continuum-centre
Euclidean-ball band at scale one. All coefficients, probability weights,
swept kernels, support, uniformity and cancellation have actual definitions.
The supplied local directional signed-density decomposition is the explicit
mathematical hypothesis of the original single-scale lemma. The constant
is uniform in g, the chosen maximizing center/radius, x,w,t, and errors. -/
theorem actual_band_drop_uniform (hd:2≤ d) {α A ρ ε D:ℝ}
    (hα:0<α) (hαA:α≤ A) (hρ:0<ρ) (hρα:ρ≤α)
    (he:0<ε) (he1:ε≤1) (hbudget:ε*(A+ρ)≤1/(32*(d:ℝ)))
    (hD:0≤ D) :
    ∃ C:ℝ,0≤ C ∧ ∀ {ι:Type} [Fintype ι]
      (g:X d→ℝ) (hg:ContDiff ℝ 1 g) (hgS:HasCompactSupport g)
      (J:Set ℝ) (hJ:IsCompact J) (hJn:J.Nonempty) (hJsub:J⊆Set.Icc 1 2)
      (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)
      (x w:X d) (hw:‖w‖=1) (hwclose:‖w-e i0‖≤1/(16*(d:ℝ)))
      (t:ℝ) (ht:0≤ t) (ht1:t≤1)
      (σ:ConeIndex d→X d→ℝ) (β:ConeIndex d→ι→X d→ℝ)
      (E:∀j i,DensityError (β j i) D)
      (hσn:∀j y,0≤σ j y) (hσI:∀j,Integrable (σ j) volume)
      (hdecomp:∀j,∀y∈closedBall x (2*A+4),
        fderiv ℝ g y (coneVec e i0 j)=σ j y+∑i,β j i y),
      signedBand J α g x-signedBand J α g (x+t • w)≤
        C*∑ j,∑ i,errorCost (E j i) := by
  let B:ℝ:=(volume (ball (0:X d) 1)).toReal⁻¹
  let Cp:ℝ:=bumpNormConstant d ρ
  have hCp : 0≤ Cp:=inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le
  let Kp:ℝ≥0:=⟨Cp,hCp⟩
  let Kb:ℝ≥0:=⟨Cp*ρ,mul_nonneg hCp hρ.le⟩
  let eN:ℝ≥0:=⟨ε,he.le⟩
  let K:ℝ≥0:=Kb*eN+2*Kp
  let C0:ℝ:=max ((volume (closedBall (0:X d) (ρ+1))).toReal*(K:ℝ)) 4
  let L:ℝ:= B*C0*(1+ε⁻¹)
  let C:ℝ:=max (B*2) (L*Real.sqrt D)
  have hB:0≤ B:=inv_nonneg.mpr ENNReal.toReal_nonneg
  have hC0:0≤ C0:=(show (0:ℝ)≤4 by norm_num).trans (le_max_right _ _)
  have hL:0≤ L:=mul_nonneg (mul_nonneg hB hC0) (by positivity)
  have hC:0≤ C:=(mul_nonneg hB (by norm_num)).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro ι inst g hg hgS J hJ hJn hJsub e i0 x w hw hwclose t ht ht1 σ β E hσn hσI hdecomp
  have hA:0≤ A:=hα.le.trans hαA
  obtain ⟨par,hpar,hm⟩:=band_exists_maximizer g hg.continuous hJ hJn hα.le x
  let r:=par.1
  let b:=par.2
  let c:=x-r • b
  have hr1:1≤ r:=(hJsub hpar.1).1
  have hr2:r≤2:=(hJsub hpar.1).2
  have hr:0< r:=one_pos.trans_le hr1
  have hb:‖b‖≤α:=by simpa using hpar.2
  have hle:t*ε≤ r:=((mul_le_mul ht1 he1 he.le zero_le_one).trans_eq (by norm_num)).trans hr1
  let co:ConeIndex d→X d→ℝ:=fun j z=>coneCoeff e i0 (velocity w b ε z) j
  let f:ConeIndex d→X d→ℝ:=fun j=>weightedBump ρ 2 (co j)
  have hClip (j:ConeIndex d):LipschitzWith eN (co j):=by
    have H:=(coneCoeff_lipschitz e i0 j).comp (velocity_lipschitz w b eN)
    have hE : (eN : ℝ)=ε := rfl
    simpa only [one_mul, Function.comp_def, co, hE] using H
  have hCOb (j:ConeIndex d) (z:X d) (hz:z∈ball (0:X d) ρ):0≤ co j z ∧ co j z≤(2:ℝ≥0) := by
    have hzn:‖z‖≤ρ:=(show ‖z‖<ρ by simpa using hz).le
    exact coneCoeff_bound e i0 hd (velocity_cone_close e i0 hwclose (hb.trans hαA)
      hzn he.le hbudget hd) j
  have hp (j:ConeIndex d):=
    weightedBump_properties hρ (2:ℝ≥0) (hClip j) (hCOb j)
  let u:=coneVec e i0
  have hrep:∀z∈ball (0:X d) ρ,velocity w b ε z=∑ j,co j z • u j:=fun z _=>
    (coneFamily_decomposition e i0 hd (velocity w b ε z)).symm
  have hS (j:ConeIndex d):HasCompactSupport (f j):=(hp j).2.1
  have hfs (j:ConeIndex d):Function.support (f j)⊆ball (0:X d) ρ:=(hp j).2.2.1
  have hts (j:ConeIndex d):tsupport (f j)⊆closedBall (0:X d) ρ:=
    closure_minimal ((hfs j).trans ball_subset_closedBall) isClosed_closedBall
  have hfn (j:ConeIndex d):∀z,0≤ f j z:=(hp j).2.2.2.1
  have hfi (j:ConeIndex d):Integrable (f j) volume:=(hp j).2.2.2.2.1
  have hfmass (j:ConeIndex d):(∫z,f j z ∂volume)≤2:=(hp j).2.2.2.2.2.1
  have hfl (j:ConeIndex d):LipschitzWith K (f j):=(hp j).2.2.2.2.2.2
  have hfm (j:ConeIndex d):Measurable (f j):=(hfl j).continuous.measurable
  have hCT (j:ConeIndex d):translationConstant (f j) K ρ≤ C0:=by
    unfold translationConstant C0
    apply max_le (le_max_left _ _)
    have hEq : (∫z,|f j z| ∂volume)=∫z,f j z ∂volume :=
      integral_congr_ae (Eventually.of_forall fun z=>abs_of_nonneg (hfn j z))
    rw [hEq]
    exact (show 2*(∫ z,f j z ∂volume)≤4 by linarith [hfmass j]).trans (le_max_right _ _)
  let T:ConeIndex d→X d→ℝ:=fun j=>actualMovingTerm (f j) c w b r ε t
  have hTprops (j:ConeIndex d) :=
    actualMovingTerm_uniform (hfl j) (hS j) ρ (hts j) c w b hr1 he ht ht1
      (hfn j) (by norm_num :0≤(2:ℝ)) (hfmass j)
  have hTn (j:ConeIndex d):∀y,0≤ T j y:=fun y=>((hTprops j).1 y).1
  have hTb (j:ConeIndex d):∀y,|T j y|≤ B*2:=fun y=>by
    rw [abs_of_nonneg (hTn j y)]
    exact ((hTprops j).1 y).2
  have hTh (j:ConeIndex d):∀y y',|T j y-T j y'|≤ L*Real.sqrt (dist y y'):=by
    intro y y'
    refine ((hTprops j).2 y y').trans ?_
    dsimp [L]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCT j) hB) (by positivity))
      (Real.sqrt_nonneg _)
  have hTs (j:ConeIndex d):Function.support (T j)⊆closedBall x (2*A+4):=by
    have H:=actualMovingTerm_support c w b hρ.le hr.le ht he.le
      ((hfs j).trans ball_subset_closedBall)
    intro y hy
    have h1 := H hy
    have hdist:dist y c≤ r+t*(‖w‖+ε*(‖b‖+ρ)):=h1
    have hc:dist c x≤2*A:=by
      rw [dist_eq_norm,show c-x=-(r • b) by dsimp [c];abel,norm_neg,norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_mul hr2 (hb.trans hαA) (norm_nonneg _) (by norm_num)
    have hbudget':ε*(‖b‖+ρ)≤1:=by
      have hh := (mul_le_mul_of_nonneg_left (add_le_add_left (hb.trans hαA) _) he.le).trans hbudget
      have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
      have hh' : 1/(32*(d:ℝ))≤1:=by apply (div_le_iff₀ (by positivity)).mpr;linarith
      exact hh.trans hh'
    have hvel:‖w‖+ε*(‖b‖+ρ)≤2:=by rw [hw];linarith
    have hmul := mul_le_mul ht1 hvel
      (add_nonneg (norm_nonneg _) (mul_nonneg he.le (add_nonneg (norm_nonneg _) hρ.le)))
      (by norm_num :0≤(1:ℝ))
    change dist y x≤2*A+4
    linarith [dist_triangle y c x]
  have hpair (j:ConeIndex d):
      -(C*∑ i,errorCost (E j i))≤∫ y,fderiv ℝ g y (u j)*T j y ∂volume :=
    local_density_error_lower (β j) (E j) hD hL (mul_nonneg hB (by norm_num))
      (actualMovingTerm_measurable (hfm j) c w b r ε t)
      (hTb j) (hTh j) (hTn j) (hσn j) (hσI j) (hTs j) (hdecomp j)
  have hSum:=sum_le_sum (s:=(univ:Finset (ConeIndex d))) (fun j _=>hpair j)
  rw [sum_neg_distrib,←mul_sum] at hSum
  have hm' : signedBand J α g x=unitAvg g c r:=hm
  have hMove:=band_move_swept_decomposition hg hgS hJ hr hpar.1 ht he.le hle hb hρ hρα
    (w:=w) hm' u co f hrep hfi hfm (fun j z=>(hp j).1 z)
  linarith

end
end R17

end

/-! ## R17.UniformDrop -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000
variable {d:ℕ} [Nonempty (Fin d)]
/-- Uniform version of the actual moving-center pointwise drop, across
all apertures in a fixed compact positive interval [a,A]. The explicit
kernel support and normalization constant depend only on a,A,ρ,ε,D,d. -/
theorem actual_band_drop_uniform_aperture (hd:2≤ d) {a A ρ ε D:ℝ}
    (ha:0< a) (haA:a≤ A) (hρ:0<ρ) (hρa:ρ≤ a)
    (he:0<ε) (he1:ε≤1) (hbudget:ε*(A+ρ)≤1/(32*(d:ℝ)))
    (hD:0≤ D) :
    ∃ C:ℝ,0≤ C ∧ ∀ {ι:Type} [Fintype ι]
      (α:ℝ) (hαl:a≤α) (hαA:α≤ A) (g:X d→ℝ) (hg:ContDiff ℝ 1 g) (hgS:HasCompactSupport g)
      (J:Set ℝ) (hJ:IsCompact J) (hJn:J.Nonempty) (hJsub:J⊆Set.Icc 1 2)
      (e:OrthonormalBasis (Fin d) ℝ (X d)) (i0:Fin d)
      (x w:X d) (hw:‖w‖=1) (hwclose:‖w-e i0‖≤1/(16*(d:ℝ)))
      (t:ℝ) (ht:0≤ t) (ht1:t≤1)
      (σ:ConeIndex d→X d→ℝ) (β:ConeIndex d→ι→X d→ℝ)
      (E:∀j i,DensityError (β j i) D)
      (hσn:∀j y,0≤σ j y) (hσI:∀j,Integrable (σ j) volume)
      (hdecomp:∀j,∀y∈closedBall x (2*A+4),
        fderiv ℝ g y (coneVec e i0 j)=σ j y+∑i,β j i y),
      signedBand J α g x-signedBand J α g (x+t • w)≤
        C*∑ j,∑ i,errorCost (E j i) := by
  let B:ℝ:=(volume (ball (0:X d) 1)).toReal⁻¹
  let Cp:ℝ:=bumpNormConstant d ρ
  have hCp : 0≤ Cp:=inv_nonneg.mpr (rawBump_integral_pos (d:=d) hρ).le
  let Kp:ℝ≥0:=⟨Cp,hCp⟩
  let Kb:ℝ≥0:=⟨Cp*ρ,mul_nonneg hCp hρ.le⟩
  let eN:ℝ≥0:=⟨ε,he.le⟩
  let K:ℝ≥0:=Kb*eN+2*Kp
  let C0:ℝ:=max ((volume (closedBall (0:X d) (ρ+1))).toReal*(K:ℝ)) 4
  let L:ℝ:= B*C0*(1+ε⁻¹)
  let C:ℝ:=max (B*2) (L*Real.sqrt D)
  have hB:0≤ B:=inv_nonneg.mpr ENNReal.toReal_nonneg
  have hC0:0≤ C0:=(show (0:ℝ)≤4 by norm_num).trans (le_max_right _ _)
  have hL:0≤ L:=mul_nonneg (mul_nonneg hB hC0) (by positivity)
  have hC:0≤ C:=(mul_nonneg hB (by norm_num)).trans (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro ι inst α hαl hαA g hg hgS J hJ hJn hJsub e i0 x w hw hwclose t ht ht1 σ β E hσn hσI hdecomp
  have hα:0<α:=ha.trans_le hαl
  have hρα:ρ≤α:=hρa.trans hαl
  have hA:0≤ A:=ha.le.trans haA
  obtain ⟨par,hpar,hm⟩:=band_exists_maximizer g hg.continuous hJ hJn hα.le x
  let r:=par.1
  let b:=par.2
  let c:=x-r • b
  have hr1:1≤ r:=(hJsub hpar.1).1
  have hr2:r≤2:=(hJsub hpar.1).2
  have hr:0< r:=one_pos.trans_le hr1
  have hb:‖b‖≤α:=by simpa using hpar.2
  have hle:t*ε≤ r:=((mul_le_mul ht1 he1 he.le zero_le_one).trans_eq (by norm_num)).trans hr1
  let co:ConeIndex d→X d→ℝ:=fun j z=>coneCoeff e i0 (velocity w b ε z) j
  let f:ConeIndex d→X d→ℝ:=fun j=>weightedBump ρ 2 (co j)
  have hClip (j:ConeIndex d):LipschitzWith eN (co j):=by
    have H:=(coneCoeff_lipschitz e i0 j).comp (velocity_lipschitz w b eN)
    have hE : (eN : ℝ)=ε := rfl
    simpa only [one_mul, Function.comp_def, co, hE] using H
  have hCOb (j:ConeIndex d) (z:X d) (hz:z∈ball (0:X d) ρ):0≤ co j z ∧ co j z≤(2:ℝ≥0) := by
    have hzn:‖z‖≤ρ:=(show ‖z‖<ρ by simpa using hz).le
    exact coneCoeff_bound e i0 hd (velocity_cone_close e i0 hwclose (hb.trans hαA)
      hzn he.le hbudget hd) j
  have hp (j:ConeIndex d):=
    weightedBump_properties hρ (2:ℝ≥0) (hClip j) (hCOb j)
  let u:=coneVec e i0
  have hrep:∀z∈ball (0:X d) ρ,velocity w b ε z=∑ j,co j z • u j:=fun z _=>
    (coneFamily_decomposition e i0 hd (velocity w b ε z)).symm
  have hS (j:ConeIndex d):HasCompactSupport (f j):=(hp j).2.1
  have hfs (j:ConeIndex d):Function.support (f j)⊆ball (0:X d) ρ:=(hp j).2.2.1
  have hts (j:ConeIndex d):tsupport (f j)⊆closedBall (0:X d) ρ:=
    closure_minimal ((hfs j).trans ball_subset_closedBall) isClosed_closedBall
  have hfn (j:ConeIndex d):∀z,0≤ f j z:=(hp j).2.2.2.1
  have hfi (j:ConeIndex d):Integrable (f j) volume:=(hp j).2.2.2.2.1
  have hfmass (j:ConeIndex d):(∫z,f j z ∂volume)≤2:=(hp j).2.2.2.2.2.1
  have hfl (j:ConeIndex d):LipschitzWith K (f j):=(hp j).2.2.2.2.2.2
  have hfm (j:ConeIndex d):Measurable (f j):=(hfl j).continuous.measurable
  have hCT (j:ConeIndex d):translationConstant (f j) K ρ≤ C0:=by
    unfold translationConstant C0
    apply max_le (le_max_left _ _)
    have hEq : (∫z,|f j z| ∂volume)=∫z,f j z ∂volume :=
      integral_congr_ae (Eventually.of_forall fun z=>abs_of_nonneg (hfn j z))
    rw [hEq]
    exact (show 2*(∫ z,f j z ∂volume)≤4 by linarith [hfmass j]).trans (le_max_right _ _)
  let T:ConeIndex d→X d→ℝ:=fun j=>actualMovingTerm (f j) c w b r ε t
  have hTprops (j:ConeIndex d) :=
    actualMovingTerm_uniform (hfl j) (hS j) ρ (hts j) c w b hr1 he ht ht1
      (hfn j) (by norm_num :0≤(2:ℝ)) (hfmass j)
  have hTn (j:ConeIndex d):∀y,0≤ T j y:=fun y=>((hTprops j).1 y).1
  have hTb (j:ConeIndex d):∀y,|T j y|≤ B*2:=fun y=>by
    rw [abs_of_nonneg (hTn j y)]
    exact ((hTprops j).1 y).2
  have hTh (j:ConeIndex d):∀y y',|T j y-T j y'|≤ L*Real.sqrt (dist y y'):=by
    intro y y'
    refine ((hTprops j).2 y y').trans ?_
    dsimp [L]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCT j) hB) (by positivity))
      (Real.sqrt_nonneg _)
  have hTs (j:ConeIndex d):Function.support (T j)⊆closedBall x (2*A+4):=by
    have H:=actualMovingTerm_support c w b hρ.le hr.le ht he.le
      ((hfs j).trans ball_subset_closedBall)
    intro y hy
    have h1 := H hy
    have hdist:dist y c≤ r+t*(‖w‖+ε*(‖b‖+ρ)):=h1
    have hc:dist c x≤2*A:=by
      rw [dist_eq_norm,show c-x=-(r • b) by dsimp [c];abel,norm_neg,norm_smul,Real.norm_of_nonneg hr.le]
      exact mul_le_mul hr2 (hb.trans hαA) (norm_nonneg _) (by norm_num)
    have hbudget':ε*(‖b‖+ρ)≤1:=by
      have hh := (mul_le_mul_of_nonneg_left (add_le_add_left (hb.trans hαA) _) he.le).trans hbudget
      have hd':(2:ℝ)≤(d:ℝ):=by exact_mod_cast hd
      have hh' : 1/(32*(d:ℝ))≤1:=by apply (div_le_iff₀ (by positivity)).mpr;linarith
      exact hh.trans hh'
    have hvel:‖w‖+ε*(‖b‖+ρ)≤2:=by rw [hw];linarith
    have hmul := mul_le_mul ht1 hvel
      (add_nonneg (norm_nonneg _) (mul_nonneg he.le (add_nonneg (norm_nonneg _) hρ.le)))
      (by norm_num :0≤(1:ℝ))
    change dist y x≤2*A+4
    linarith [dist_triangle y c x]
  have hpair (j:ConeIndex d):
      -(C*∑ i,errorCost (E j i))≤∫ y,fderiv ℝ g y (u j)*T j y ∂volume :=
    local_density_error_lower (β j) (E j) hD hL (mul_nonneg hB (by norm_num))
      (actualMovingTerm_measurable (hfm j) c w b r ε t)
      (hTb j) (hTh j) (hTn j) (hσn j) (hσI j) (hTs j) (hdecomp j)
  have hSum:=sum_le_sum (s:=(univ:Finset (ConeIndex d))) (fun j _=>hpair j)
  rw [sum_neg_distrib,←mul_sum] at hSum
  have hm' : signedBand J α g x=unitAvg g c r:=hm
  have hMove:=band_move_swept_decomposition hg hgS hJ hr hpar.1 ht he.le hle hb hρ hρα
    (w:=w) hm' u co f hrep hfi hfm (fun j z=>(hp j).1 z)
  linarith

end
end R17

end

/-! ## R17.OrientedFubini -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000

variable {n:ℕ}

def lineChart (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i:Fin (n+1)) :
    (ℝ×(Fin n→ℝ)) ≃ᵐ X (n+1) :=
  (R136.coordSplit i).symm.trans e.measurableEquiv.symm

lemma lineChart_preserving (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i:Fin (n+1)) :
    MeasurePreserving (lineChart e i) :=
  e.measurePreserving_measurableEquiv.symm.comp (R136.coordSplit_preserving i).symm

lemma coordSplit_symm_apply_same (i:Fin (n+1)) (t:ℝ) (z:Fin n→ℝ):
    ((R136.coordSplit i).symm (t,z)) i=t := by
  change (Fin.insertNth (α:=fun _=>ℝ) i t z) i=t
  simp

lemma coordSplit_symm_apply_other (i:Fin (n+1)) (t:ℝ) (z:Fin n→ℝ) (j:Fin n):
    ((R136.coordSplit i).symm (t,z)) (i.succAbove j)=z j := by
  change (Fin.insertNth (α:=fun _=>ℝ) i t z) (i.succAbove j)=z j
  simp

/-- Actual line chart of every Euclidean direction in an orthonormal
basis: no Jacobian factor is omitted. -/
theorem lineChart_affine (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i:Fin (n+1)) (t:ℝ) (z:Fin n→ℝ) :
    lineChart e i (t,z)=lineChart e i (0,z)+t • e i := by
  apply e.repr.injective
  change e.repr (e.repr.symm ((R136.coordSplit i).symm (t,z))) =
    e.repr (e.repr.symm ((R136.coordSplit i).symm (0,z))+t • e i)
  rw [map_add,map_smul,e.repr.apply_symm_apply,e.repr.apply_symm_apply,e.repr_self]
  ext j
  by_cases hj:j=i
  · subst j
    simp only [PiLp.add_apply,PiLp.smul_apply,coordSplit_symm_apply_same,
      PiLp.single_apply,Pi.single_eq_same,smul_eq_mul,mul_one,zero_add,ite_true]
  · obtain ⟨j',rfl⟩ := Fin.exists_succAbove_eq hj
    simp only [PiLp.add_apply,PiLp.smul_apply,coordSplit_symm_apply_other,
      PiLp.single_apply,Pi.single_eq_of_ne (Fin.succAbove_ne i j'),smul_eq_mul,mul_zero,add_zero,hj,ite_false]

/-- Exact affine Haar-preserving chart, obtained by genuine rotation
and coordinate decomposition of Lebesgue measure. -/
def affineLineChart (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i:Fin (n+1)) (a:X (n+1)) : (ℝ×(Fin n→ℝ))→X (n+1):=
    fun p=>a+lineChart e i p

lemma affineLineChart_preserving (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i:Fin (n+1)) (a:X (n+1)):
    MeasurePreserving (affineLineChart e i a) :=
  (measurePreserving_add_left volume a).comp (lineChart_preserving e i)

/-- Genuine section support estimate: physical ball support of radius R
forces every transverse coordinate to have magnitude ≤ R. -/
theorem affineLineChart_ball_coords (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i:Fin (n+1)) (a:X (n+1)) {t R:ℝ} {z:Fin n→ℝ}
    (h:affineLineChart e i a (t,z)∈closedBall a R):
    |t|≤ R ∧ ∀ j,|z j|≤ R := by
  have H : ‖lineChart e i (t,z)‖≤ R:=by simpa [affineLineChart,mem_closedBall,dist_eq_norm] using h
  change ‖e.repr.symm ((R136.coordSplit i).symm (t,z))‖≤ R at H
  rw [e.repr.symm.norm_map] at H
  constructor
  · have hb := PiLp.norm_apply_le ((R136.coordSplit i).symm (t,z)) i
    rw [coordSplit_symm_apply_same,Real.norm_eq_abs] at hb
    exact hb.trans H
  · intro j
    have hb:=PiLp.norm_apply_le ((R136.coordSplit i).symm (t,z)) (i.succAbove j)
    rw [coordSplit_symm_apply_other,Real.norm_eq_abs] at hb
    exact hb.trans H

/-- Exact oriented Fubini formula, using actual Euclidean Haar measure.
The product normalization comes from R136.coordinate split and
orthonormality; t is literal signed distance along the unit normal. -/
theorem integral_affine_line_sections (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i:Fin (n+1)) (a:X (n+1)) {H:X (n+1)→ℝ} (hH:Integrable H volume):
    (∫ x,H x ∂volume)=
      ∫ z:Fin n→ℝ,∫ t:ℝ,H (a+lineChart e i (0,z)+t • e i) ∂volume := by
  let E := ((lineChart e i).trans (MeasurableEquiv.addLeft a))
  have hE : MeasurePreserving E := affineLineChart_preserving e i a
  have hI : Integrable (fun p:ℝ×(Fin n→ℝ)=>H (E p)) volume :=
    (hE.integrable_comp_emb E.measurableEmbedding).mpr hH
  have hEq:=hE.integral_comp E.measurableEmbedding H
  rw [←hEq]
  change (∫ p:ℝ×(Fin n→ℝ),H (affineLineChart e i a p) ∂(volume.prod volume))=_
  have hI' : Integrable (fun p:ℝ×(Fin n→ℝ)=>H (affineLineChart e i a p)) (volume.prod volume):=hI
  rw [integral_prod_symm _ hI']
  apply integral_congr_ae
  apply Eventually.of_forall
  intro z
  apply integral_congr_ae
  apply Eventually.of_forall
  intro t
  change H (a+lineChart e i (t,z))=H (a+lineChart e i (0,z)+t • e i)
  rw [lineChart_affine]
  congr 1
  abel

end
end R17

end

/-! ## R17.SectionEnergy -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000

variable {n:ℕ}

/-- Actual line-section estimate lifted to the entire Euclidean integral
with a finite transverse volume. Every component is a real Lebesgue
integral and the measure-preserving affine chart is proved separately. -/
theorem oriented_section_energy (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1)))
    (i:Fin (n+1)) (a:X (n+1)) {H:X (n+1)→ℝ} (hH:Integrable H volume)
    (hHm:Measurable H) (hHn:∀x,0≤ H x)
    {R M:ℝ} (hR:0≤ R) (hM:0≤ M)
    (hS:Function.support H⊆closedBall a R)
    (hline:∀z∈closedBall (0:Fin n→ℝ) R,
      (∫ t:ℝ,H (a+lineChart e i (0,z)+t • e i) ∂volume)≤ M):
    (∫x,H x ∂volume)≤(volume (closedBall (0:Fin n→ℝ) R)).toReal*M := by
  let F: (Fin n→ℝ)→ℝ:=fun z=>∫ t:ℝ,H (affineLineChart e i a (t,z)) ∂volume
  let Z:=closedBall (0:Fin n→ℝ) R
  have hFn : ∀z,0≤ F z:=fun z=>integral_nonneg (fun t=>hHn _)
  have hFmeas:Measurable F := by
    have Hm : Measurable (fun p:(Fin n→ℝ)×ℝ=>H (affineLineChart e i a (p.2,p.1))) :=
      hHm.comp ((affineLineChart_preserving e i a).measurable.comp measurable_swap)
    exact Hm.stronglyMeasurable.integral_prod_right'.measurable
  have hzero:∀z∉Z,F z=0:=by
    intro z hz
    unfold F
    apply integral_eq_zero_of_ae
    apply Eventually.of_forall
    intro t
    change H (affineLineChart e i a (t,z))=0
    by_contra hnon
    have Hx:=hS hnon
    have Hcoord:∀j,|z j|≤ R:=(affineLineChart_ball_coords e i a Hx).2
    have hn:‖z‖≤ R:=(pi_norm_le_iff_of_nonneg hR).mpr (fun j=>by simpa [Real.norm_eq_abs] using Hcoord j)
    exact hz (by simpa [Z,mem_closedBall,dist_zero_right] using hn)
  have hDom:∀z,F z≤ Z.indicator (fun _=>M) z := by
    intro z
    by_cases hz:z∈Z
    · rw [indicator_of_mem hz]
      have heq : F z=∫ t:ℝ,H (a+lineChart e i (0,z)+t • e i) ∂volume := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro t
        change H (a+lineChart e i (t,z))=_
        rw [lineChart_affine]
        congr 1;abel
      rw [heq]
      exact hline z hz
    · rw [indicator_of_notMem hz,hzero z hz]
  have hIind:Integrable (Z.indicator (fun _=>M)) volume:=by
    rw [integrable_indicator_iff (show MeasurableSet Z from measurableSet_closedBall)]
    exact integrableOn_const measure_closedBall_lt_top.ne
  have hI:Integrable F volume:=hIind.mono' hFmeas.aestronglyMeasurable
    (Eventually.of_forall fun z=>by rw [Real.norm_of_nonneg (hFn z)];exact hDom z)
  have hbound:=integral_mono hI hIind hDom
  rw [integral_indicator (show MeasurableSet Z from measurableSet_closedBall),
    setIntegral_const,Measure.real_def,smul_eq_mul] at hbound
  rw [integral_affine_line_sections e i a hH]
  have heq : (fun z:Fin n→ℝ=>∫ t:ℝ,H (a+lineChart e i (0,z)+t • e i) ∂volume)=F:=by
    funext z
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    change _=H (a+lineChart e i (t,z))
    rw [lineChart_affine e i t z]
    congr 1;abel
  rw [heq]
  exact hbound

/-- Disjoint consecutive real intervals have exactly additive real
integrals, even for merely integrable densities. -/
theorem partition_interval_integral {F:ℝ→ℝ} (hF:Integrable F volume)
    (a δ:ℝ) (hδ:0≤δ) (N:ℕ):
    (∫ x in Set.Ioc a (a+(N:ℝ)*δ),F x ∂volume)=
      ∑ k∈range N,∫ x in Set.Ioc (a+(k:ℝ)*δ) (a+((k+1:ℕ):ℝ)*δ),F x ∂volume := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h0:a≤ a+(N:ℝ)*δ:=le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hδ)
    have h1:a+(N:ℝ)*δ≤ a+((N+1:ℕ):ℝ)*δ:=by
      push_cast
      linarith
    have h2:a≤ a+((N+1:ℕ):ℝ)*δ:=h0.trans h1
    have H:=intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (a:=a) (b:=a+(N:ℝ)*δ))
      (hF.intervalIntegrable (a:=a+(N:ℝ)*δ) (b:=a+((N+1:ℕ):ℝ)*δ))
    rw [intervalIntegral.integral_of_le h0,intervalIntegral.integral_of_le h1,
      intervalIntegral.integral_of_le h2] at H
    rw [sum_range_succ,←ih]
    exact H.symm

/-- Finite-section total bound from the actual consecutive short interval
estimates and genuine support inclusion. -/
theorem finite_interval_energy {F:ℝ→ℝ} (hF:Integrable F volume)
    (a δ:ℝ) (hδ:0≤δ) (N:ℕ) {M:ℝ}
    (hS:Function.support F⊆Set.Ioc a (a+(N:ℝ)*δ))
    (hbound:∀ k< N,(∫ x in Set.Ioc (a+(k:ℝ)*δ) (a+((k+1:ℕ):ℝ)*δ),F x ∂volume)≤ M):
    (∫x,F x ∂volume)≤(N:ℝ)*M := by
  have heq : (∫x,F x ∂volume)=∫ x in Set.Ioc a (a+(N:ℝ)*δ),F x ∂volume:=by
    rw [←integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    by_cases hx:x∈Set.Ioc a (a+(N:ℝ)*δ)
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      exact not_not.mp (fun hn=>hx (hS hn))
  rw [heq,partition_interval_integral hF a δ hδ N]
  exact (sum_le_sum fun k hk=>hbound k (mem_range.mp hk)).trans_eq
    (by simp [nsmul_eq_mul])

end
end R17

end
