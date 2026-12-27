module

public import R17.GeneralGridOscillation
public import R17.AffineNormalize
public import R17.GeneralSingleScaleAllRadii
public import R17.ActualEndpointBVLimit
public import R136.BVAbsoluteValueBudget
public import R17.ActualSmoothVariation

/-! ## R17.GeneralSampleSupport -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I:Type*} [Fintype I] [Nonempty I] [DecidableEq I]

theorem generalFiniteBand_coordinate_support (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ) {g:X d→ℝ} (hg:Continuous g)
    {R s L:ℝ} (hS:Function.support g⊆coordinateBox d R)
    (hLp:0 < L) (hL:6 ≤ L) (hs:0 < s)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    (hJr:∀r∈J,0 < r∧r ≤ 2*s/L):
    Function.support (generalFiniteBand F g J)⊆coordinateBox d (R+s):=by
  intro x hx
  by_contra hbad
  have H:∃i:Fin d,R+s < |x i|:=by
    by_contra! H
    exact hbad H
  obtain ⟨i,hi⟩:=H
  obtain ⟨idx,p,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn x
  have hr:0 < p.1:=(hJr p.1 hp.1).1
  have hb:‖p.2‖ ≤ 1:=by simpa using (F idx).L.bounded_body hp.2
  have hR:2*p.1 ≤ s:=by
    calc
      _ ≤ 2*(2*s/L):=mul_le_mul (by linarith) (hJr p.1 hp.1).2 hr.le (by linarith)
      _ ≤ s:=by rw [←mul_div_assoc];apply (div_le_iff₀ hLp).mpr;nlinarith [mul_le_mul_of_nonneg_right hL hs.le]
  have hzero:∀ᵐ z∂densityLaw (F idx).κ,g (x-p.1 • p.2+p.1 • z)=0:=by
    filter_upwards [densityLaw_ae_support (F idx).κ] with z hz
    by_contra hn
    have hcoord:=hS hn i
    have hz':‖z‖≤1:=by simpa using hz
    have hB:|p.2 i| ≤ 1:=(PiLp.norm_apply_le _ i).trans hb
    have hZ:|z i| ≤ 1:=(PiLp.norm_apply_le _ i).trans hz'
    have h1:=abs_sub_le (x i) ((x-p.1 • p.2+p.1 • z) i) 0
    have h2:|x i-((x-p.1 • p.2+p.1 • z) i)| ≤ p.1*2:=by
      change |x i-(x i-p.1*p.2 i+p.1*z i)| ≤ _
      rw [show x i-(x i-p.1*p.2 i+p.1*z i)=p.1*(p.2 i-z i) by ring,
        abs_mul,abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith [add_le_add hB hZ])) hr.le
    rw [sub_zero,sub_zero] at h1
    change |((x-p.1 • p.2+p.1 • z) i)| ≤ R at hcoord
    linarith only [h1,h2,hcoord,hR,hi,mul_comm p.1 2]
  apply hx
  rw [he,pairValue]
  exact integral_eq_zero_of_ae hzero

lemma generalFiniteBand_compactSupport (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    {g:X d→ℝ} (hg:Continuous g) (hgc:HasCompactSupport g)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty) {Rmax:ℝ} (hRmax:0<Rmax)
    (hsub:J⊆Ioc 0 Rmax):
    HasCompactSupport (generalFiniteBand F g J):=by
  obtain ⟨R,hR⟩:=(Metric.isBounded_iff_subset_closedBall (0:X d)).mp hgc.isBounded
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:X d) (R+2*Rmax))
  intro x hx
  by_contra hfar
  have hxR:R+2*Rmax<‖x‖:=by simpa using hfar
  obtain ⟨idx,⟨r,b⟩,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn x
  have hr:0<r:=(hsub hp.1).1
  have hr':r≤ Rmax:=(hsub hp.1).2
  have hb:‖b‖≤1:=by simpa using (F idx).L.bounded_body hp.2
  have hzero:∀ᵐ z∂densityLaw (F idx).κ,g (x-r • b+r • z)=0:=by
    filter_upwards [densityLaw_ae_support (F idx).κ] with z hz
    have hz':‖z‖≤1:=by simpa using hz
    by_contra hn
    have hN:‖x-r • b+r • z‖≤ R:=by simpa using hR (subset_tsupport _ hn)
    have htri:‖x‖≤‖x-r • b+r • z‖+‖r • (b-z)‖:=by
      have H:=norm_add_le (x-r • b+r • z) (r • (b-z))
      rw [show (x-r • b+r • z)+r • (b-z)=x by module] at H
      exact H
    rw [norm_smul,Real.norm_of_nonneg hr.le] at htri
    have hbz:‖b-z‖≤2:=(norm_sub_le _ _).trans (by linarith)
    linarith [mul_le_mul_of_nonneg_left hbz hr.le]
  apply hx
  rw [he,pairValue]
  exact integral_eq_zero_of_ae hzero
end
end R17

end

/-! ## R17.GeneralBandSchedule -/

@[expose] public section
namespace R17
open MeasureTheory Set Real Metric Finset Filter
open scoped ENNReal NNReal BigOperators Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Arbitrary compact bands inside the physical dyadic receiver scales,
with a common attained radius to link consecutive levels. This is the
sole radius interface needed by multiscale history; clipped compact
intervals will instantiate it without asserting their variation monotonic. -/
structure GeneralBandSchedule (s₀:ℝ) (N:ℕ) (L:ℝ) where
  J:ℕ→Set ℝ
  w:ℕ→ℝ
  compact:∀k,IsCompact (J k)
  nonempty:∀k,(J k).Nonempty
  sub:∀k,J k⊆dyadicBand s₀ N L k
  current:∀k,w k∈J k
  previous:∀k,0<k→k≤ N→w k∈J (k-1)

variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I:Type*} [Fintype I] [Nonempty I] [DecidableEq I]
variable {s₀ L:ℝ} {N:ℕ}

def generalDyadicG (F:I→GeneralPair d B ρ δ) (S:GeneralBandSchedule s₀ N L)
    (g:X d→ℝ) (k:ℕ):X d→ℝ:=generalFiniteBand F g (S.J k)

def generalDyadicW (F:I→GeneralPair d B ρ δ) (S:GeneralBandSchedule s₀ N L)
    (g:X d→ℝ) (k:ℕ):X d→ℝ:=generalFiniteBand F g ({S.w k}:Set ℝ)

lemma GeneralBandSchedule.positive (S:GeneralBandSchedule s₀ N L) (hs:0<s₀) (hLp:0<L)
    (k:ℕ) {r:ℝ} (hr:r∈S.J k):0<r:=
  (dyadicRadius_pos hs hLp N k).trans_le (S.sub k hr).1

lemma GeneralBandSchedule.upper (S:GeneralBandSchedule s₀ N L) (k:ℕ) {r:ℝ}
    (hr:r∈S.J k):r≤2*dyadicRadius s₀ N L k:=(S.sub k hr).2

lemma generalDyadicW_current (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    (S:GeneralBandSchedule s₀ N L) {g:X d→ℝ} (hg:Continuous g) (k:ℕ) (x:X d):
    generalDyadicW F S g k x≤ generalDyadicG F S g k x:=by
  apply generalFiniteBand_mono_radius F hρ hg isCompact_singleton
    (Set.singleton_nonempty _) (S.compact k)
  intro r hr
  rw [Set.mem_singleton_iff.mp hr]
  exact S.current k

lemma generalDyadicW_previous (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    (S:GeneralBandSchedule s₀ N L) {g:X d→ℝ} (hg:Continuous g) {k:ℕ}
    (hk:0<k) (hkN:k≤ N) (x:X d):
    generalDyadicW F S g k x≤ generalDyadicG F S g (k-1) x:=by
  apply generalFiniteBand_mono_radius F hρ hg isCompact_singleton
    (Set.singleton_nonempty _) (S.compact (k-1))
  intro r hr
  rw [Set.mem_singleton_iff.mp hr]
  exact S.previous k hk hkN

lemma generalDyadicG_fullBand (F:I→GeneralPair d B ρ δ) (hρ:0≤ρ)
    (S:GeneralBandSchedule s₀ N L) {g:X d→ℝ} (hg:Continuous g)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    (hCover:(⋃k∈(Finset.range (N+1):Set ℕ),S.J k)=J):
    blockMaximum (generalDyadicG F S g) 0 N=generalFiniteBand F g J:=by
  funext x
  apply le_antisymm
  · obtain ⟨k,hk,he⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr (Nat.zero_le N)) (generalDyadicG F S g) x
    change blockMaximum (generalDyadicG F S g) 0 N x=generalDyadicG F S g k x at he
    rw [he]
    apply generalFiniteBand_mono_radius F hρ hg (S.compact k) (S.nonempty k) hJ
    intro r hr
    rw [←hCover]
    exact Set.mem_iUnion₂.mpr ⟨k,mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2),hr⟩
  · obtain ⟨idx,p,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn x
    have hr:p.1∈J:=hp.1
    rw [←hCover] at hr
    obtain ⟨k,hk,hr'⟩:=Set.mem_iUnion₂.mp hr
    rw [he]
    exact (generalFiniteBand_ge_value F hg (S.compact k) idx x ⟨hr',hp.2⟩).trans
      (blockMaximum_ge (generalDyadicG F S g) (i:=0) (k:=N) (j:=k) (Nat.zero_le k)
        (by have H:=mem_range.mp hk;omega) x)

def fullGeneralBandSchedule {s₀ L:ℝ} (hs:0<s₀) (hL:0<L) (N:ℕ):
    GeneralBandSchedule s₀ N L where
  J:=dyadicBand s₀ N L
  w:=fun k=>2*dyadicRadius s₀ N L k
  compact:=fun _=>isCompact_Icc
  nonempty:=dyadicBand_nonempty hs hL N
  sub:=fun _=>subset_rfl
  current:=fun k=>⟨by linarith [dyadicRadius_pos hs hL N k],le_rfl⟩
  previous:=by
    intro k hk _
    have H:=dyadicRadius_half s₀ N L (k-1)
    rw [show k-1+1=k by omega] at H
    exact ⟨by linarith [H],by linarith [H,dyadicRadius_pos hs hL N (k-1)]⟩
end
end R17

end

/-! ## R17.GeneralGridMeshReverse -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2500000

/-- Mesh enlargement for arbitrary compact aperture ranges. A small
receiver ball has physical radius s, while maximizing radii are in
[s/L,2s/L]. The local partition is required only in B(a,2s). -/
theorem general_grid_reverse_mesh_bound {n:ℕ} (hd:2≤ n+1) {B ρ δ L:ℝ}
    (hB:0≤ B) (hρ:0<ρ) (hδ:0<δ) (hL:1≤ L) (hL':6≤ L) :
    ∃C:ℝ,0≤ C ∧ ∀ {I:Type} [Fintype I] [Nonempty I] [DecidableEq I] (F:I→GeneralPair (n+1) B ρ δ)
      (g:X (n+1)→ℝ) (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
      {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0<s₀) (M k:ℕ)
      (_:∀y,gradient g y≠0→ ∀i,|y i|≤ s₀*(M:ℝ))
      (J:Set ℝ) (_:IsCompact J) (_:J.Nonempty)
      (_:J⊆Icc (physicalScale s₀ k/L) (2*(physicalScale s₀ k/L)))
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1))
      (a:X (n+1)) (S:Finset (LatticeIndex (n+1) M))
      (_:∀x∈closedBall a (2*physicalScale s₀ k),
        ∑q∈S,tensorHat (physicalScale s₀ k) q.1 x=1),
      (∫ x in reverseConeSet (generalFiniteBand F g J) a (e i0) (physicalScale s₀ k) (generalEta (n+1)),
        ‖gradient (generalFiniteBand F g J) x‖ ∂volume) ≤
      C*directionalErrorCost hg hgc hs M k S e i0 := by
  obtain ⟨C,hC,H⟩:=general_singleScale_all_scales hd hB hρ hδ (R:=L) (by linarith)
    (D:=L*((n+1:ℕ):ℝ)) (by positivity)
  refine ⟨C,hC,?_⟩
  intro I _ _ _ F g hg hgc K hLip s₀ hs M k hbox J hJ hJn hJsub e i0 a S hpart
  let s:=physicalScale s₀ k
  let r:=s/L
  have hLp:0<L:=by linarith
  have hR:0<r:=div_pos (physicalScale_pos hs k) hLp
  let f:=fun j:ConeIndex (n+1)=>fun y=>fderiv ℝ g y (coneVec e i0 j)
  have hm:∀j,Measurable (f j):=fun j=>((hg.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  have hI:∀j,Integrable (f j) volume:=fun j=>scalar_directional_integrable hg hgc (coneVec e i0 j)
  let good:LatticeIndex (n+1) M→Bool:=goodGridLabel e i0 s g
  let σ:=fun j=>localPositiveDensity (hm j) (hI j) hs M k S good
  let β:=fun j=>localErrorPacket (hm j) (hI j) hs M k S good
  let E:∀j (i:GridPacketIndex (n+1) M k),DensityError (β j i) (s*((n+1:ℕ):ℝ)):=
    fun j i=>localErrorWitness (hm j) (hI j) hs M k S good i
  have hσn:∀j x,0≤σ j x:=by
    intro j
    apply localPositive_nonneg
    intro q hq hgood
    have hθ:‖gridDirection (e i0) s q.1 (gradient g)-e i0‖≤1/4:=by
      simpa [good,goodGridLabel] using hgood
    exact directional_residual_nonnegative hg hgc hs M hbox (e i0) (coneVec e i0 j) k q
      (coneVec_close_nonneg e i0 _ hθ j)
  have hσI:∀j,Integrable (σ j) volume:=fun j=>localPositive_integrable (hm j) (hI j) hs M k S good
  have hdec:∀j,∀x∈closedBall a (r*(L+6)),
      fderiv ℝ g x (coneVec e i0 j)=σ j x+∑i,β j i x:=by
    intro j x hx
    exact localGrid_packet_identity (hm j) (hI j) hs M k S good
      (scalar_directional_box hbox (coneVec e i0 j)) x (hpart x (closedBall_subset_closedBall (by
        change r*(L+6)≤2*s
        have H:r*L=s:=div_mul_cancel₀ _ hLp.ne'
        nlinarith [mul_le_mul_of_nonneg_left hL' hR.le]) hx))
  have hD:r*(L*((n+1:ℕ):ℝ))=s*((n+1:ℕ):ℝ):=by unfold r;field_simp [hLp.ne'] <;> ring
  let E':∀j (i:GridPacketIndex (n+1) M k),DensityError (β j i) (r*(L*((n+1:ℕ):ℝ))):=
    fun j i=>⟨(E j i).integrable,(E j i).scale,(E j i).scale_pos,(E j i).scale_le,(E j i).anchor,
      (fun x hx=>by rw [hD];exact (E j i).support_diameter x hx),(E j i).zero_mass⟩
  have hcost:∀j i,errorCost (E' j i)=errorCost (E j i):=by
    intro j i
    rfl
  have H0:=H F r hR g hg hgc hLip J hJ hJn hJsub e i0 a σ β E' hσn hσI hdec
  simp_rw [hcost] at H0
  have heq:r*L=s:=div_mul_cancel₀ _ hLp.ne'
  rw [heq] at H0
  exact H0


end
end R17

end

/-! ## R17.GeneralBadLocalCost -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2500000
theorem generalDyadicBadError_local_cost (n:ℕ) (hd:2≤ n+1) {B0 ρ δ L:ℝ}
    (hB0:0≤ B0) (hρ:0<ρ) (hδ:0<δ) (hL:1≤ L) (hL':6≤ L):
    ∃C:ℝ,0 ≤ C ∧ ∀ {I0:Type} [Fintype I0] [Nonempty I0] [DecidableEq I0] (F0:I0→GeneralPair (n+1) B0 ρ δ)
      {g:X (n+1)→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0<s₀) (M N k:ℕ) (_:k≤ N) (sch:GeneralBandSchedule s₀ N L)
      (_:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ))
      (e:OrthonormalBasis (Fin (n+1)) ℝ (X (n+1))) (i0:Fin (n+1)) (e₀:X (n+1))
      {B:ℝ} (_:B+8*forwardScale s₀ N k<forwardScale s₀ N k*(M:ℝ))
      (p:LatticeIndex (n+1) M) (_:p∈validMeshCells (forwardScale s₀ N k) B) (j:Subcell (n+1)),
      let s:=forwardScale s₀ N k
      let l:=N-k
      let S:=gridNeighborhood 5 p
      (∫⁻x in closedBall (subcellCenter s p j) s,
        ENNReal.ofReal (reverseConeError (e i0) (gradient (generalDyadicG F0 sch g k) x) (generalEta (n+1))) ∂volume)≤
        ENNReal.ofReal (C*(coneLocalCharge hg hgc hs M l S e i0+∑q∈S,badGridMass s g (e i0) e₀ q)):=by
  obtain ⟨C,hC,H⟩:=general_grid_reverse_mesh_bound (n:=n) hd hB0 hρ hδ hL hL'
  let C':ℝ:=C*(2*(Fintype.card (ConeIndex (n+1)):ℝ)+1)
  have hC':0 ≤ C':=mul_nonneg hC (by positivity)
  refine ⟨C',hC',?_⟩
  intro I0 _ _ _ F0 g hg hgc K hLip s₀ hs M N k hk sch hbox e i0 e₀ B hpad p hp j
  let s:=forwardScale s₀ N k
  let l:=N-k
  let S:=gridNeighborhood 5 p
  let c:=subcellCenter s p j
  let G:=generalDyadicG F0 sch g k
  have hs':0<s:=forwardScale_pos hs N k
  have hLp:0<L:=by linarith
  have hd0:0<n+1:=by omega
  have hscale:s=physicalScale s₀ l:=forwardScale_physical s₀ hk
  have hpart:∀x∈closedBall c (2*physicalScale s₀ l),∑q∈S,tensorHat (physicalScale s₀ l) q.1 x=1:=by
    intro x hx
    rw [←hscale]
    apply validMesh_local_partition hs' hd0 hpad hp j x
    exact (show closedBall c (2*s)⊆closedBall c (3*s) from closedBall_subset_closedBall (by linarith only [hs'])) (by simpa only [←hscale] using hx)
  have hBand:sch.J k⊆Set.Icc (physicalScale s₀ l/L) (2*(physicalScale s₀ l/L)):=by
    rw [←hscale]
    exact sch.sub k
  have H1:=H F0 g hg hgc hLip hs M l hbox (sch.J k) (sch.compact k)
    (sch.nonempty k) hBand e i0 c S hpart
  have hGL:LipschitzWith K G:=generalFiniteBand_lipschitz F0 hρ.le hLip (sch.compact k) (sch.nonempty k)
  have hGC:HasCompactSupport G:=generalFiniteBand_compactSupport F0 hρ.le (Rmax:=2*dyadicRadius s₀ N L k) hLip.continuous hgc (sch.compact k) (sch.nonempty k)
    (by linarith [dyadicRadius_pos hs hLp N k]) (by intro r hr;exact ⟨sch.positive hs hLp k hr,sch.upper k hr⟩)
  change (∫⁻x in closedBall c s,ENNReal.ofReal (reverseConeError (e i0) (gradient G x) (generalEta (n+1))) ∂volume)≤ _
  rw [reverseConeError_lintegral n hGL hGC c (e i0) s _]
  apply ENNReal.ofReal_le_ofReal
  rw [←hscale] at H1
  change (∫x in reverseConeSet G c (e i0) s (generalEta (n+1)), ‖gradient G x‖ ∂volume)≤C*directionalErrorCost hg hgc hs M l S e i0 at H1
  refine (H1 : (∫x in reverseConeSet G c (e i0) s (generalEta (n+1)),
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

/-! ## R17.GeneralDyadicLocalOscillation -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2500000
variable {d M N:ℕ} [Nonempty (Fin d)] {s₀ L B0 ρ δ:ℝ}
variable {I0:Type*} [Fintype I0] [Nonempty I0] [DecidableEq I0]
def generalDyadicOscillationDensity (F0:I0→GeneralPair d B0 ρ δ) (sch:GeneralBandSchedule s₀ N L) (g:X d→ℝ) (k:ℕ) (x:X d):ℝ:=
  ‖gradient (dyadicH s₀ N g k) x‖+
    finerDiameter (generalDyadicG F0 sch g) (dyadicH s₀ N g) (generalDyadicW F0 sch g) N k x/(forwardScale s₀ N k)

lemma generalDyadicOscillationDensity_nonneg (F0:I0→GeneralPair d B0 ρ δ) (sch:GeneralBandSchedule s₀ N L) (hs:0<s₀) (g:X d→ℝ) (k:ℕ) (x:X d):
    0 ≤ generalDyadicOscillationDensity F0 sch g k x:=
  add_nonneg (norm_nonneg _) (div_nonneg (finerDiameter_nonneg _ _ _ _ _ _) (forwardScale_pos hs N k).le)

lemma generalDyadicOscillationDensity_measurable (F0:I0→GeneralPair d B0 ρ δ) (sch:GeneralBandSchedule s₀ N L) (hρ:0≤ρ) {g:X d→ℝ} {K:ℝ≥0} (hG:LipschitzWith K g) (hgc:HasCompactSupport g) (k:ℕ):
    Measurable (generalDyadicOscillationDensity F0 sch g k):=by
  unfold generalDyadicOscillationDensity
  apply Measurable.add
  · exact ((InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ _)).norm
  · apply Measurable.div_const
    exact finerDiameter_measurable _ _ _ _ _
      (fun l=>(generalFiniteBand_lipschitz F0 hρ hG (sch.compact l) (sch.nonempty l)).continuous.measurable)
      (fun l=>(bumpAverage_lipschitz _ hG hgc).continuous.measurable)
      (fun l=>(generalFiniteBand_lipschitz F0 hρ hG isCompact_singleton (singleton_nonempty _)).continuous.measurable)

/-- All finer actual sampled balls and bump supports stay inside the
same physical padded receiver envelope. -/
lemma generalDyadicOscillationDensity_support (F0:I0→GeneralPair d B0 ρ δ) (sch:GeneralBandSchedule s₀ N L) (hs:0<s₀) (hLp:0<L)
    (hL:6≤ L) (hρ:0≤ρ) {g:X d→ℝ} (hg:Continuous g) {B:ℝ} (hS:Function.support g⊆coordinateBox d B)
    (k:ℕ):
    Function.support (generalDyadicOscillationDensity F0 sch g k)⊆coordinateBox d (B+forwardScale s₀ N k):=by
  intro x hx
  by_contra hbad
  have hH:gradient (dyadicH s₀ N g k) x=0:=by
    by_contra hn
    exact hbad (coordinateBox_bound_gradient (bumpAverage_coordinate_support
      (r:=forwardScale s₀ N k) (s:=forwardScale s₀ N k) hS (forwardScale_pos hs N k).le le_rfl) hn)
  have hD:finerDiameter (generalDyadicG F0 sch g) (dyadicH s₀ N g) (generalDyadicW F0 sch g) N k x=0:=by
    apply finerDiameter_eq_zero
    intro l hkl hlN
    have hm:=halvingScale_mono (forwardScale s₀ N) (forwardScale_pos hs N) (forwardScale_half s₀ N) hkl
    have H:∀r∈sch.J l,0<r∧r≤2*forwardScale s₀ N k/L:=by
      intro r hr
      refine ⟨sch.positive hs hLp l hr,(sch.upper l hr).trans ?_⟩
      change 2*(forwardScale s₀ N l/L)≤2*forwardScale s₀ N k/L
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hLp.le) (by norm_num:(0:ℝ)≤2)).trans_eq (by ring)
    have H':∀r∈({sch.w l}:Set ℝ),0<r∧r≤2*forwardScale s₀ N k/L:=by
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      apply H
      exact sch.current l
    refine ⟨?_,?_,?_⟩
    · apply not_not.mp
      intro hn
      exact hbad (generalFiniteBand_coordinate_support F0 hρ hg hS hLp hL (forwardScale_pos hs N k) (sch.compact l)
        (sch.nonempty l) H hn)
    · apply not_not.mp
      intro hn
      exact hbad (bumpAverage_coordinate_support hS (forwardScale_pos hs N l).le hm hn)
    · apply not_not.mp
      intro hn
      exact hbad (generalFiniteBand_coordinate_support F0 hρ hg hS hLp hL (forwardScale_pos hs N k) isCompact_singleton
        (singleton_nonempty _) H' hn)
  exact hx (by simp [generalDyadicOscillationDensity,hH,hD])

def generalLocalOscillationRealConstant (d:ℕ) (B0:ℝ):ℝ:=
  actualBumpCostConstant d+(generalGridOscillationConstant d B0 6).toReal

lemma generalLocalOscillationRealConstant_nonneg (d:ℕ) (B0:ℝ):
    0 ≤ generalLocalOscillationRealConstant d B0:=add_nonneg (actualBumpCostConstant_nonneg d) ENNReal.toReal_nonneg

/-- Complete actual source (5.5), both gradient H and oscillation v,
on every valid physical mesh subcell, uniformly over the aperture. -/
theorem generalDyadicOscillation_local_cost (F0:I0→GeneralPair d B0 ρ δ) (sch:GeneralBandSchedule s₀ N L) (hB0:0≤ B0) (hs:0<s₀) (hLp:0<L)
    (hL:6≤ L) (hρ:0≤ρ) (hd:0<d) (k:ℕ) (hk:k≤ N)
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (hLip:LipschitzWith K g)
    (hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ)) {B:ℝ}
    (hpad:B+8*forwardScale s₀ N k<forwardScale s₀ N k*(M:ℝ))
    {p:LatticeIndex d M} (hp:p∈validMeshCells (forwardScale s₀ N k) B) (j:Subcell d):
    let s:=forwardScale s₀ N k
    let l:=N-k
    let S:=gridNeighborhood 5 p
    (∫⁻x in closedBall (subcellCenter s p j) s,ENNReal.ofReal (generalDyadicOscillationDensity F0 sch g k x) ∂volume)≤
       ENNReal.ofReal (generalLocalOscillationRealConstant d B0*
         (coordinateLocalCharge hg hgc hs M l S+(d:ℝ)*∑q∈S,forwardMass s₀ N (gradient g) k q)):=by
  let s:=forwardScale s₀ N k
  let l:=N-k
  let S:=gridNeighborhood 5 p
  let c:=subcellCenter s p j
  let Q:=closedBall c s
  let U:=closedBall c (3*s)
  have hscale:s=physicalScale s₀ l:=forwardScale_physical s₀ hk
  have hs':0<s:=forwardScale_pos hs N k
  have hpart:∀x∈U,∑q∈S,tensorHat s q.1 x=1:=validMesh_local_partition hs' hd hpad hp j
  have hball:∀x∈Q,ball x s⊆U:=by
    intro x hx z hz
    have H:=dist_triangle z x c
    change dist x c≤ s at hx
    change dist z x<s at hz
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
  let F:=finerSample (generalDyadicG F0 sch g) (dyadicH s₀ N g) (generalDyadicW F0 sch g) N k
  have hFm:∀i,Measurable (F i):=finerSample_measurable _ _ _ _ _
      (fun l=>(generalFiniteBand_lipschitz F0 hρ hLip (sch.compact l) (sch.nonempty l)).continuous.measurable)
      (fun l=>(bumpAverage_lipschitz _ hLip hgc).continuous.measurable)
      (fun l=>(generalFiniteBand_lipschitz F0 hρ hLip isCompact_singleton (singleton_nonempty _)).continuous.measurable)
  have hFam:∀i,(∃ J:Set ℝ,IsCompact J ∧ J.Nonempty ∧
      (∀r∈J,0<r ∧ r≤2*physicalScale s₀ l/L) ∧ F i=generalFiniteBand F0 g J) ∨
      (∃r:ℝ,0<r ∧ r≤ physicalScale s₀ l ∧ F i=bumpAverage r g):=by
    intro i
    let t:=k+i.1.val
    have ht:k≤ t:=by dsimp [t];omega
    have hm:=halvingScale_mono (forwardScale s₀ N) (forwardScale_pos hs N) (forwardScale_half s₀ N) ht
    have H:∀r∈sch.J t,0<r∧r≤2*physicalScale s₀ l/L:=by
      intro r hr
      refine ⟨sch.positive hs hLp t hr,(sch.upper t hr).trans ?_⟩
      change 2*(forwardScale s₀ N t/L)≤2*physicalScale s₀ l/L
      rw [←hscale]
      exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm hLp.le) (by norm_num:(0:ℝ)≤2)).trans_eq (by ring)
    unfold F finerSample
    split_ifs with h0 h1
    · left
      exact ⟨_,sch.compact t,sch.nonempty t,H,rfl⟩
    · right
      exact ⟨_,forwardScale_pos hs N t,hm.trans_eq hscale,rfl⟩
    · left
      refine ⟨_,isCompact_singleton,singleton_nonempty _,?_,rfl⟩
      intro r hr
      rw [Set.mem_singleton_iff.mp hr]
      exact H _ (sch.current t)
  have HO:=generalGrid_localOscillation F0 hB0 hρ hg hgc hs M l S hbox c (H:=6) (by norm_num) hd hLp hL
    (by simpa only [←hscale] using hcenter) (by simpa only [←hscale] using hpart) F hFm hFam
  have hd1:1≤ d:=hd
  have hCfinite:=generalGridOscillationConstant_finite (A:=B0) d hd1 B0 6
  have hcost:=coordinatePacketCost_bound hg hgc hs M l S hbox
  have H2:(∫⁻x in Q,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume)≤
      ENNReal.ofReal ((generalGridOscillationConstant d B0 6).toReal*(D+(d:ℝ)*m)):=by
    refine (by simpa only [←hscale] using HO :
      (∫⁻x in Q,ENNReal.ofReal (finiteSampleDiameter F x/s) ∂volume)≤
        generalGridOscillationConstant d B0 6*ENNReal.ofReal (coordinatePacketCost hg hgc hs M l S)).trans ?_
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hCfinite.ne]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (by simpa [D,m,forwardMass,add_comm] using hcost)) _
  change (∫⁻x in Q,ENNReal.ofReal (generalDyadicOscillationDensity F0 sch g k x) ∂volume)≤ _
  have he:∀x,ENNReal.ofReal (generalDyadicOscillationDensity F0 sch g k x)=
      ENNReal.ofReal ‖gradient (dyadicH s₀ N g k) x‖+ENNReal.ofReal (finiteSampleDiameter F x/s):=by
    intro x
    unfold generalDyadicOscillationDensity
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

/-! ## R17.GeneralDyadicSpatialBudget -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d M:ℕ} [Nonempty (Fin d)] {I I0:Type*} [Fintype I] [DecidableEq I] [Fintype I0] [Nonempty I0] [DecidableEq I0] {B0 ρ δ:ℝ}
def generalSpatialBudgetConstant (d:ℕ) (B0 τ:ℝ):ℝ:=
  generalLocalOscillationRealConstant d B0*((d+1)^d:ℕ)*
    ((2*rowCap d)*(4*(11:ℝ)^d*(d:ℝ))+(11^d:ℕ)*(d:ℝ)*historyGridConstant d τ)

lemma generalSpatialBudgetConstant_nonneg (d:ℕ) (B0 τ:ℝ):
    0 ≤ generalSpatialBudgetConstant d B0 τ:=by
  unfold generalSpatialBudgetConstant historyGridConstant rowCap
  have h0:=generalLocalOscillationRealConstant_nonneg d B0
  have h1:=rowCompareConstant_nonneg d τ
  have h2:=angularGridConstant_nonneg d
  positivity

/-- Complete actual source (5.7) spatial receiver bound, including both
the baseline gradient and all finer oscillations. The weight is the true
past-decay row-cost weight, not a freely assumed scalar majorant. -/
theorem generalDyadicSpatialBudget {s₀ L:ℝ} {N:ℕ} (F0:I0→GeneralPair d B0 ρ δ) (sch:GeneralBandSchedule s₀ N L) (hB0:0≤ B0) (hs:0<s₀) (hLp:0<L)
    (hL:6≤ L) (hρ:0≤ρ) (hd:0<d)
    {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (hLip:LipschitzWith K g)
    (B:ℕ) (hS:Function.support g⊆coordinateBox d (s₀*(B:ℝ)))
    (hM:(B:ℝ)+30*(2:ℝ)^N<M)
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
        generalDyadicOscillationDensity F0 sch g k x) ∂volume)≤
      ENNReal.ofReal (generalSpatialBudgetConstant d B0 τ*(∫x,‖gradient g x‖ ∂volume)):=by
  let s:=forwardScale s₀ N
  let a:=forwardMass (M:=M) s₀ N (gradient g)
  let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let ψ:=fun k q=>spatialReceiverCharge s τ z₀ lab Θ ν u N k q
  let D:=fun k (p:LatticeIndex d M)=>coordinateLocalCharge hg hgc hs M (N-k) (gridNeighborhood 5 p)
  let V:=∫x,‖gradient g x‖ ∂volume
  let W:=gridSpatialWeight s τ z₀ lab Θ ν u
  let F:=generalDyadicOscillationDensity F0 sch g
  have hV:0 ≤ V:=integral_nonneg (fun _=>norm_nonneg _)
  have hD:∀k p,0 ≤ D k p:=fun k p=>coordinateLocalCharge_nonneg hg hgc hs M (N-k) _
  have ha0:∀k q,0 ≤ a k q:=fun k q=>gridMass_nonneg _ _ _
  have hψ:∀k q,0 ≤ ψ k q:=fun k q=>spatialReceiverCharge_nonneg s τ z₀ lab Θ ν u N k q
  have hm:0<M:=by exact_mod_cast ((show (0:ℝ)≤(B:ℝ)+30*(2:ℝ)^N by positivity).trans_lt hM)
  have hboxB:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(B:ℝ):=fun y hy=>coordinateBox_bound_gradient hS hy
  have hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ):=fun y hy i=>
    (hboxB y hy i).trans (mul_le_mul_of_nonneg_left (by linarith [show 0≤30*(2:ℝ)^N by positivity]) hs.le)
  have hpad:∀k≤ N,s₀*(B:ℝ)+8*s k<s k*(M:ℝ):=fun k hk=>forward_mesh_padding hs hM hk
  have hpad':∀k≤ N,s₀*(B:ℝ)+4*s k<s k*(M:ℝ):=fun k hk=>by linarith [hpad k hk,forwardScale_pos hs N k]
  have H:=realWeightedLevelSum s (forwardScale_pos hs N) hd N hpad' F W
    (generalDyadicOscillationDensity_measurable F0 sch hρ hLip hgc)
    (gridSpatialWeight_measurable s (forwardScale_pos hs N) τ z₀ lab Θ ν u)
    (generalDyadicOscillationDensity_nonneg F0 sch hs g)
    (gridSpatialWeight_nonneg s (forwardScale_pos hs N) hτ z₀ lab Θ ν u hu)
    (fun k _=>generalDyadicOscillationDensity_support F0 sch hs hLp hL hρ hg.continuous hS k)
    (C:=generalLocalOscillationRealConstant d B0) (R:=2*rowCap d)
    (generalLocalOscillationRealConstant_nonneg d B0) (by unfold rowCap;positivity)
    D (fun k q=>(d:ℝ)*a k q) ψ hD (fun k q=>mul_nonneg (Nat.cast_nonneg _) (ha0 k q)) hψ
    (by
      intro k hk p hp j
      have HH:=generalDyadicOscillation_local_cost F0 sch hB0 hs hLp hL hρ hd k hk hg hgc hLip hbox (hpad k hk) hp j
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
  have hC:=generalLocalOscillationRealConstant_nonneg d B0
  have hR:0 ≤ 2*rowCap d:=by unfold rowCap;positivity
  have hh:=add_le_add (mul_le_mul_of_nonneg_left hDtot hR)
    (mul_le_mul_of_nonneg_left hA' (Nat.cast_nonneg (11^d)))
  refine (mul_le_mul_of_nonneg_left hh (mul_nonneg hC (Nat.cast_nonneg _))).trans_eq ?_
  unfold generalSpatialBudgetConstant
  ring

end
end R17

end

/-! ## R17.GeneralDyadicBadBudget -/

@[expose] public section

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2800000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Complete actual source (5.6), uniform in all grid sizes and
levels. The finite direction-family cardinality is fixed before g. -/
theorem generalDyadicBadBudget (n:ℕ) (hd:2≤ n+1) {B0 ρ δ L:ℝ}
    (hB0:0≤ B0) (hρ:0<ρ) (hδ:0<δ) (hL:1≤ L) (hL':6≤ L)
    {τ:ℝ} (hτ:0<τ) (hτmax:τ≤1/40):
    ∃Cbad:ℝ,0 ≤ Cbad ∧ ∀{I0:Type} [Fintype I0] [Nonempty I0] [DecidableEq I0] (F0:I0→GeneralPair (n+1) B0 ρ δ)
      {g:X (n+1)→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g) {K:ℝ≥0} (_:LipschitzWith K g)
      {s₀:ℝ} (hs:0<s₀) (M N B:ℕ) (sch:GeneralBandSchedule s₀ N L) (_:Function.support g⊆coordinateBox (n+1) (s₀*(B:ℝ)))
      (_:(B:ℝ)+30*(2:ℝ)^N<M)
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
         reverseConeError (lab i) (gradient (generalDyadicG F0 sch g k) x) (generalEta (n+1))) ∂volume)≤
         ENNReal.ofReal (Cbad*(∫x,‖gradient g x‖ ∂volume)):=by
  obtain ⟨C,hC,H⟩:=generalDyadicBadError_local_cost n hd hB0 hρ hδ hL hL'
  let d:=n+1
  let Cd:ℝ:=4*(11:ℝ)^d*(2*(Fintype.card (ConeIndex d):ℝ)*(Fintype.card I:ℝ))
  let Ca:ℝ:=(Fintype.card I:ℝ)/(τ/16)^2*angularGridConstant d
  let Cbad:=C*((d+1)^d:ℕ)*(Cd+(11^d:ℕ)*Ca)
  have hCd:0 ≤ Cd:=by unfold Cd;positivity
  have hCa:0 ≤ Ca:=mul_nonneg (div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (angularGridConstant_nonneg d)
  have hCbad:0 ≤ Cbad:=mul_nonneg (mul_nonneg hC (Nat.cast_nonneg _)) (add_nonneg hCd (mul_nonneg (Nat.cast_nonneg _) hCa))
  refine ⟨Cbad,hCbad,?_⟩
  intro I0 _ _ _ F0 g hg hgc K hLip s₀ hs M N B sch hS hM e₀ he₀ z₀ lab u hu hum ν hν e i0 he
  let s:=forwardScale s₀ N
  let a:=forwardMass (M:=M) s₀ N (gradient g)
  let θ:=forwardDirection (M:=M) e₀ s₀ N (gradient g)
  let Θ:=fun k=>preferredDirection (a k) (θ k)
  let ψ:=fun (i:I) k q=>gridBadLabelSup s τ z₀ lab Θ ν u k q i
  let D:=fun (i:I) k (p:LatticeIndex d M)=>coneLocalCharge hg hgc hs M (N-k) (gridNeighborhood 5 p) (e i) i0
  let A':=fun (i:I) k (q:LatticeIndex d M)=>badGridMass (s k) g (lab i) e₀ q
  let V:=∫x,‖gradient g x‖ ∂volume
  let E:=fun (i:I) k (x:X d)=>reverseConeError (lab i) (gradient (generalDyadicG F0 sch g k) x) (generalEta d)
  let W:=fun (i:I) k=>gridLabelMarginal s τ z₀ lab Θ ν u k i
  have hd0:0<d:=by dsimp [d];omega
  have hLp:0<L:=by linarith
  have hD:∀i k p,0 ≤ D i k p:=fun i k p=>coneLocalCharge_nonneg hg hgc hs M (N-k) _ (e i) i0
  have hA':∀i k q,0 ≤ A' i k q:=fun i k q=>badGridMass_nonneg _ _ _ _ _
  have hψ:∀i k q,0 ≤ ψ i k q:=by
    intro i k q
    let x:=gridCenter (s k) q.1
    have hx:x∈receiverCube (s k) q:=by intro j;change |x j-gridCenter (s k) q.1 j|≤24*s k;simp only [x,sub_self,abs_zero];exact mul_nonneg (by norm_num) (forwardScale_pos hs N k).le
    exact (gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k i x).1.trans
      (gridBadLabelSup_ge s hτ z₀ lab Θ ν u hu hum k q i hx)
  have hM0:0<M:=by exact_mod_cast ((show (0:ℝ)≤(B:ℝ)+30*(2:ℝ)^N by positivity).trans_lt hM)
  have hboxB:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(B:ℝ):=fun y hy=>coordinateBox_bound_gradient hS hy
  have hbox:∀y,gradient g y≠0→∀i,|y i|≤ s₀*(M:ℝ):=fun y hy i=>
    (hboxB y hy i).trans (mul_le_mul_of_nonneg_left (by linarith [show 0≤30*(2:ℝ)^N by positivity]) hs.le)
  have hpad:∀k≤ N,s₀*(B:ℝ)+8*s k<s k*(M:ℝ):=fun k hk=>forward_mesh_padding hs hM hk
  have hpad':∀k≤ N,s₀*(B:ℝ)+4*s k<s k*(M:ℝ):=fun k hk=>by linarith [hpad k hk,forwardScale_pos hs N k]
  have hEs:∀i k,Function.support (E i k)⊆coordinateBox d (s₀*(B:ℝ)+s k):=by
    intro i k
    apply reverseConeError_support
    exact generalFiniteBand_coordinate_support F0 hρ.le hg.continuous hS hLp hL' (forwardScale_pos hs N k)
      (sch.compact k) (sch.nonempty k)
      (fun r hr=>⟨sch.positive hs hLp k hr,(sch.upper k hr).trans_eq (by unfold dyadicRadius;ring)⟩)
  have Hloc:∀i:I,(∑k∈range (N+1),∫⁻x,ENNReal.ofReal (W i k x*E i k x) ∂volume)≤
      ENNReal.ofReal (C*((d+1)^d:ℕ)*((∑k∈range (N+1),∑p,D i k p)+(11^d:ℕ)*(∑k∈range (N+1),∑q,ψ i k q*A' i k q))) :=by
    intro i
    have HH:=realWeightedLevelSum s (forwardScale_pos hs N) hd0 N hpad' (E i) (W i)
      (fun k=>reverseConeError_measurable _ _ _) (fun k=>gridLabelMarginal_measurable s (forwardScale_pos hs N) τ z₀ lab Θ ν u k i)
      (fun k x=>reverseConeError_nonneg _ _ _) (fun k x=>(gridLabelMarginal_bounds s hτ z₀ lab Θ ν u hu hum k i x).1)
      (fun k _=>hEs i k) (C:=C) (R:=1) hC zero_le_one (D i) (A' i) (ψ i) (hD i) (hA' i) (hψ i)
      (by
        intro k hk p hp j
        have Hloc:=H F0 hg hgc hLip hs M N k hk sch hbox (e i) i0 e₀ (hpad k hk) p hp j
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
  change (∑k∈range (N+1),∑i:I,∫⁻x,ENNReal.ofReal (W i k x*E i k x) ∂volume)≤ _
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

/-! ## R17.GeneralSmoothVariation -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 3500000
theorem general_smooth_dyadic_variation (n:ℕ) (hd:2≤ n+1) {B0 ρ δ:ℝ}
    (hB0:0≤ B0) (hρ:0<ρ) (hδ:0<δ):
    ∃C:ℝ,0<C ∧ ∀ {I0:Type} [Fintype I0] [Nonempty I0] [DecidableEq I0] (F0:I0→GeneralPair (n+1) B0 ρ δ),
      ∀g:X (n+1)→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→
      ∀s₀:ℝ,0<s₀→∀N:ℕ,∀sch:GeneralBandSchedule s₀ N 6,
      (∫x,‖gradient (blockMaximum (generalDyadicG F0 sch g) 0 N) x‖ ∂volume)≤ C*(∫x,‖gradient g x‖ ∂volume):=by
  let d:=n+1
  let L:ℝ:=6
  let τ:ℝ:=1/40
  have hτ:0<τ:=by norm_num [τ]
  have hτmax:τ≤1/40:=le_rfl
  have hLp:0<L:=by unfold L;norm_num
  have hL:1≤ L:=by unfold L;norm_num
  have hL':6≤ L:=le_rfl
  have hd0:0<d:=by dsimp [d];omega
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
  obtain ⟨Cbad,hCbad,HB⟩:=generalDyadicBadBudget (I:=I) n hd hB0 hρ hδ hL hL' hτ hτmax
  let γ:=generalEta d
  have hγ:0<γ:=by unfold γ generalEta;positivity
  let Csp:=generalSpatialBudgetConstant d B0 τ
  have hCsp:0 ≤ Csp:=generalSpatialBudgetConstant_nonneg d B0 τ
  let C:= (Csp+(1+γ)*Cbad+1)/γ
  have hC:0<C:=div_pos (by linarith [mul_nonneg (show 0≤1+γ by linarith) hCbad]) hγ
  refine ⟨C,hC,?_⟩
  intro I0 _ _ _ F0 g hg hgc s₀ hs N sch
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
  have hu0:∀a,0<a.1.val→u a=0:=by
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
  let G:=generalDyadicG F0 sch g
  let H:=dyadicH s₀ N g
  let W:=generalDyadicW F0 sch g
  let v:=finerDiameter G H W N
  have hGL:∀k,LipschitzWith K (G k):=fun k=>generalFiniteBand_lipschitz F0 hρ.le hLip (sch.compact k) (sch.nonempty k)
  have hHL:∀k,LipschitzWith K (H k):=fun k=>bumpAverage_lipschitz _ hLip hgc
  have hWL:∀k,LipschitzWith K (W k):=fun k=>generalFiniteBand_lipschitz F0 hρ.le hLip isCompact_singleton (Set.singleton_nonempty _)
  have hGC:∀k,HasCompactSupport (G k):=fun k=>generalFiniteBand_compactSupport F0 hρ.le
    (Rmax:=2*dyadicRadius s₀ N L k) hg.continuous hgc (sch.compact k) (sch.nonempty k)
    (by linarith [dyadicRadius_pos hs hLp N k])
    (fun r hr=>⟨sch.positive hs hLp k hr,sch.upper k hr⟩)
  have hHC:∀k,HasCompactSupport (H k):=fun k=>bumpAverage_compact _ hgc
  have hWC:∀k,HasCompactSupport (W k):=by
    intro k
    exact generalFiniteBand_compactSupport F0 hρ.le (Rmax:=2*dyadicRadius s₀ N L k)
      hg.continuous hgc isCompact_singleton (Set.singleton_nonempty _)
      (by linarith [dyadicRadius_pos hs hLp N k]) (by
        intro r hr
        rw [Set.mem_singleton_iff.mp hr]
        exact ⟨sch.positive hs hLp k (sch.current k),sch.upper k (sch.current k)⟩)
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
      have hk0:0<k:=by omega
      have HB:=blockMaximum_succ G hlt x
      rw [show k-1+1=k by omega] at HB
      rw [HB]
      have H1:=max_increment_shared ((generalDyadicW_previous F0 hρ.le sch hg.continuous hk0 hk x).trans
        (blockMaximum_ge G hlt le_rfl x)) (generalDyadicW_current F0 hρ.le sch hg.continuous k x)
        ((le_abs_self _).trans HH.2)
      rw [abs_of_nonneg H1.1]
      exact H1.2
  let V:=∫x,‖gradient g x‖ ∂volume
  have hV:0 ≤ V:=integral_nonneg fun _=>norm_nonneg _
  have Hsp:=generalDyadicSpatialBudget F0 sch hB0 hs hLp hL' hρ.le hd0 hg hgc hLip B hBox hM e₀ he₀ hτ hτmax z₀ lab U hU hUm ν hν
  have Hbad:=HB F0 hg hgc hLip hs M N B sch hBox hM e₀ he₀ z₀ lab U hU hUm ν hν e i0 he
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
  change _≤ C*V
  apply (mul_le_mul_iff_of_pos_left hγ).mp
  refine H3.trans ?_
  have heq:γ*(C*V)=(Csp+(1+γ)*Cbad+1)*V:=by unfold C;field_simp [hγ.ne']
  rw [heq]
  linarith [hV]


end
end R17

end

/-! ## R17.GeneralClippedSchedule -/

@[expose] public section
namespace R17
open MeasureTheory Set Real Metric Finset Filter
open scoped ENNReal NNReal BigOperators Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1700000

lemma interval_dyadic_number {a b:ℝ} (ha:0<a) (hab:a≤ b):
    ∃N:ℕ,dyadicRadius (6*a) N 6 0≤ b ∧ b≤2*dyadicRadius (6*a) N 6 0:=by
  have H:∃N:ℕ,b≤2*(a*(2:ℝ)^N):=by
    obtain ⟨n,hn⟩:=pow_unbounded_of_one_lt (b/a) (by norm_num : (1:ℝ)<2)
    exact ⟨n,by nlinarith [(div_lt_iff₀ ha).mp hn,show 0≤ a*(2:ℝ)^n by positivity]⟩
  let N:=Nat.find H
  have hu:=Nat.find_spec H
  have hlo:a*(2:ℝ)^N≤ b:=by
    by_cases hz:N=0
    · simpa [hz] using hab
    · have hh:=Nat.find_min H (show N-1<N by omega)
      have hh':b>2*(a*(2:ℝ)^(N-1)):=lt_of_not_ge hh
      have he:N=N-1+1:=by omega
      conv_lhs => rw [he,pow_succ]
      linarith
  have he:dyadicRadius (6*a) N 6 0=a*(2:ℝ)^N:=by unfold dyadicRadius forwardScale;simp;ring
  exact ⟨N,he.symm ▸ hlo,by rw [he];exact hu⟩

/-- Literal clipped bands for a compact positive interval. Outside the
finite iteration horizon use the full dyadic bands, only to keep all
auxiliary sequences well-defined. -/
def clippedGeneralBandSchedule {a b:ℝ} (ha:0<a) (hab:a≤ b) (N:ℕ)
    (hlo:dyadicRadius (6*a) N 6 0≤ b):
    GeneralBandSchedule (6*a) N 6:=by
  let s:=6*a
  let r:=dyadicRadius s N 6
  have hs:0<s:=by positivity
  have hL:0<(6:ℝ):=by norm_num
  have hr:∀k,0<r k:=dyadicRadius_pos hs hL N
  have hmono:Antitone r:=fun i j hij=>dyadicRadius_mono hs hL N hij
  have hlast:r N=a:=by unfold r s dyadicRadius forwardScale;field_simp <;> ring
  have h0:r 0≤ b:=hlo
  have hlow:∀k≤ N,a≤ r k:=fun k hk=>hlast ▸ hmono hk
  have hhigh:∀k,r k≤ b:=fun k=>(hmono (Nat.zero_le k)).trans h0
  let J:=fun k=>if k≤ N then dyadicBand s N 6 k ∩ Set.Icc a b else dyadicBand s N 6 k
  let w:=fun k=>if k=0 then r 0 else 2*r k
  have hJsub:∀k,J k⊆dyadicBand s N 6 k:=by intro k;dsimp [J];split_ifs;exact inter_subset_left;exact subset_rfl
  have hcomp:∀k,IsCompact (J k):=by
    intro k
    unfold J
    split_ifs
    · exact isCompact_Icc.inter isCompact_Icc
    · exact isCompact_Icc
  have hnon:∀k,(J k).Nonempty:=by
    intro k
    by_cases hk:k≤ N
    · rw [show J k=dyadicBand s N 6 k∩Set.Icc a b by simp [J,hk]]
      refine ⟨r k,⟨le_rfl,by linarith [hr k]⟩,hlow k hk,hhigh k⟩
    · simpa [J,hk] using dyadicBand_nonempty hs hL N k
  have hhalf:∀k>0,2*r k=r (k-1):=by
    intro k hk
    have H:=dyadicRadius_half s N 6 (k-1)
    rw [show k-1+1=k by omega] at H
    change 2*r k=r (k-1)
    linarith
  have hcurrent:∀k,w k∈J k:=by
    intro k
    by_cases hk:k≤ N
    · rw [show J k=dyadicBand s N 6 k∩Set.Icc a b by simp [J,hk]]
      by_cases hz:k=0
      · subst k
        simpa only [w,if_pos rfl] using
          (show r 0∈dyadicBand s N 6 0∩Set.Icc a b from
            ⟨⟨le_rfl,by linarith [hr 0]⟩,hlow 0 (Nat.zero_le _),h0⟩)
      · have hp:0<k:=Nat.pos_of_ne_zero hz
        rw [show w k=2*r k by simp [w,hz]]
        refine ⟨⟨by linarith [hr k],le_rfl⟩,?_,?_⟩
        · linarith [hlow k hk,hr k]
        · rw [hhalf k hp]
          exact hhigh _
    · have hz:k≠0:=by omega
      simp only [J,w,if_neg hk,if_neg hz]
      exact ⟨by linarith [hr k],le_rfl⟩
  have hprev:∀k,0<k→k≤ N→w k∈J (k-1):=by
    intro k hk hkN
    have hk':k-1≤ N:=by omega
    rw [show J (k-1)=dyadicBand s N 6 (k-1)∩Set.Icc a b by simp [J,hk'],
      show w k=2*r k by simp [w,Nat.ne_of_gt hk],hhalf k hk]
    exact ⟨⟨le_rfl,by linarith [hr (k-1)]⟩,hlow _ hk',hhigh _⟩
  exact ⟨J,w,hcomp,hnon,hJsub,hcurrent,hprev⟩

lemma clippedGeneralBandSchedule_cover {a b:ℝ} (ha:0<a) (hab:a≤ b) (N:ℕ)
    (hlo:dyadicRadius (6*a) N 6 0≤ b) (hhi:b≤2*dyadicRadius (6*a) N 6 0):
    (⋃k∈(Finset.range (N+1):Set ℕ),(clippedGeneralBandSchedule ha hab N hlo).J k)=Set.Icc a b:=by
  have hs:0<6*a:=by positivity
  have hL:0<(6:ℝ):=by norm_num
  have hlast:dyadicRadius (6*a) N 6 N=a:=by unfold dyadicRadius forwardScale;field_simp <;> ring
  have hCover:=dyadicBand_cover hs hL N N
  rw [hlast] at hCover
  ext r
  constructor
  · intro hr
    obtain ⟨k,hk,hr⟩:=Set.mem_iUnion₂.mp hr
    have hk':k≤ N:=by have h:=Finset.mem_range.mp hk;omega
    change r∈(if k≤ N then dyadicBand (6*a) N 6 k∩Set.Icc a b else _) at hr
    rw [if_pos hk'] at hr
    exact hr.2
  · intro hr
    have hr':r∈Set.Icc a (2*dyadicRadius (6*a) N 6 0):=⟨hr.1,hr.2.trans hhi⟩
    rw [←hCover] at hr'
    obtain ⟨k,hk,hr'⟩:=Set.mem_iUnion₂.mp hr'
    have hk':k≤ N:=by have h:=Finset.mem_range.mp hk;omega
    apply Set.mem_iUnion₂.mpr
    refine ⟨k,hk,?_⟩
    change r∈(if k≤ N then dyadicBand (6*a) N 6 k∩Set.Icc a b else _)
    rw [if_pos hk']
    exact ⟨hr',hr⟩

/-- Actual full smooth variation on every compact positive interval. -/
theorem general_smooth_compact_interval_variation (n:ℕ) (hd:2≤ n+1) {B0 ρ δ:ℝ}
    (hB0:0≤ B0) (hρ:0<ρ) (hδ:0<δ):
    ∃C:ℝ,0<C ∧ ∀ {I0:Type} [Fintype I0] [Nonempty I0] [DecidableEq I0]
      (F0:I0→GeneralPair (n+1) B0 ρ δ) (g:X (n+1)→ℝ),ContDiff ℝ 1 g→HasCompactSupport g→
      ∀a b:ℝ,0<a→a≤ b→
      (∫x,‖gradient (generalFiniteBand F0 g (Set.Icc a b)) x‖ ∂volume)≤
        C*(∫x,‖gradient g x‖ ∂volume):=by
  obtain ⟨C,hC,H⟩:=general_smooth_dyadic_variation n hd hB0 hρ hδ
  refine ⟨C,hC,?_⟩
  intro I0 _ _ _ F0 g hg hgc a b ha hab
  obtain ⟨N,hlo,hhi⟩:=interval_dyadic_number ha hab
  let sch:=clippedGeneralBandSchedule ha hab N hlo
  have hCove:=clippedGeneralBandSchedule_cover ha hab N hlo hhi
  have hB:=H F0 g hg hgc (6*a) (by positivity) N sch
  rw [generalDyadicG_fullBand F0 hρ.le sch hg.continuous isCompact_Icc ⟨a,le_rfl,hab⟩ hCove] at hB
  exact hB
end
end R17

end

/-! ## R17.BVSignedCompactApprox -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open R136
open scoped ENNReal NNReal Topology Classical Convolution Gradient
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual signed mollification energy and integrability; positivity of
the input is unnecessary for these two statements. -/
theorem actual_signed_mollification_energy {u:X d→ℝ}
    (hu:Integrable u volume)(G:PolarGradient univ u)(n:ℕ):
    let f:=mollification u n
    ContDiff ℝ 1 f ∧ Integrable f volume ∧ Integrable (fun x=>‖fderiv ℝ f x‖) volume ∧
      (∫ x,‖fderiv ℝ f x‖ ∂volume)≤(G.mass univ).toReal:=by
  let f:=mollification u n
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (X d))
  have hkc:Continuous k:=φ.continuous_normed
  have hkI:Integrable k volume:=hkc.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
  have hfi:Integrable f volume:=hu.integrable_convolution (lsmul ℝ ℝ) hkI
  have hfs:ContDiff ℝ 1 f:=φ.hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hu.locallyIntegrable φ.contDiff_normed
  have hE:=mollification_total_energy hu.locallyIntegrable G n
  have hDf:Integrable (fun x=>‖fderiv ℝ f x‖) volume:=by
    refine ⟨(hfs.continuous_fderiv (by norm_num)).norm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x=>norm_nonneg (fderiv ℝ f x))]
    exact hE.trans_lt G.finite
  refine ⟨hfs,hfi,hDf,?_⟩
  have H:=ofReal_integral_eq_lintegral_ofReal hDf (Eventually.of_forall fun x=>norm_nonneg (fderiv ℝ f x))
  have h:=ENNReal.toReal_mono G.finite.ne (H.trans_le hE)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)] at h

theorem actual_signed_mollification_approx {u:X d→ℝ}
    (hu:Integrable u volume)(G:PolarGradient univ u){ε:ℝ}(hε:0<ε):
    ∃ n:ℕ,(∫x,|mollification u n x-u x| ∂volume)<ε:=by
  have HT:Tendsto (fun n=> (shrinkingBump d n).rOut*(G.mass univ).toReal)
      atTop (𝓝 0):=by simpa using (shrinkingBump_radius_tends d).mul_const ((G.mass univ).toReal)
  obtain ⟨n,hn⟩:∃n:ℕ,(shrinkingBump d n).rOut*(G.mass univ).toReal<ε:=
    (HT.eventually (Iio_mem_nhds hε)).exists
  have hF:Integrable (mollification u n) volume:=(actual_signed_mollification_energy hu G n).2.1
  have hI:Integrable (fun x=>|mollification u n x-u x|) volume:=(hF.sub hu).abs
  have H:=bv_mollification_L1_error hu.locallyIntegrable G n
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _),
    ←ENNReal.ofReal_toReal G.finite.ne,←ENNReal.ofReal_mul (shrinkingBump d n).rOut_pos.le] at H
  exact ⟨n,((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (shrinkingBump d n).rOut_pos.le ENNReal.toReal_nonneg)).mp H).trans_lt hn⟩

/-- Signed BV global approximation with arbitrarily small true L¹
error and unit coefficient on the total variation energy. -/
theorem actual_signed_BV_smooth_compact_approx {u:X d→ℝ}
    (hu:Integrable u volume)(G:PolarGradient univ u){ε:ℝ}(hε:0<ε):
    ∃ f:X d→ℝ,ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      (∫x,|f x-u x| ∂volume)<ε ∧ (∫x,‖gradient f x‖ ∂volume)≤(G.mass univ).toReal+ε:=by
  obtain ⟨n,hn⟩:=actual_signed_mollification_approx hu G (show 0<ε/2 by positivity)
  let m:=mollification u n
  obtain ⟨hms,hmi,hmD,hmE⟩:=actual_signed_mollification_energy hu G n
  obtain ⟨f,hfs,hfK,_,hfE,hfD⟩:=actual_cutoff_approx hmi hms hmD (show 0<ε/2 by positivity)
  have hfi:Integrable f volume:=hfs.continuous.integrable_of_hasCompactSupport hfK
  refine ⟨f,hfs,hfK,?_,?_⟩
  · refine (integral_mono ((hfi.sub hu).abs) (((hfi.sub hmi).abs).add ((hmi.sub hu).abs)) ?_).trans_lt ?_
    · intro x
      have H:=abs_add_le (f x-m x) (m x-u x)
      change |f x-u x| ≤ |f x-m x|+|m x-u x|
      simpa only [sub_add_sub_cancel] using H
    · have H:=integral_add ((hfi.sub hmi).abs) ((hmi.sub hu).abs)
      change (∫ x,|f x-m x|+|m x-u x| ∂volume)=(∫x,|f x-m x| ∂volume)+(∫x,|m x-u x| ∂volume) at H
      change (∫ x,|f x-m x|+|m x-u x| ∂volume)<ε
      rw [H]
      linarith
  · simp_rw [gradient_norm_eq]
    linarith

end
end R17

end

/-! ## R17.GeneralActualAverages -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}

lemma scaledDensity_bound_positive (k:GeneralDensity d B) {r:ℝ} (hr:0<r) (z:X d):
    ‖scaledDensity k r z‖≤ B/(r^d):=by
  rw [Real.norm_of_nonneg (scaledDensity_nonneg k hr z),scaledDensity,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (k.bounded _) (inv_nonneg.mpr (pow_nonneg hr.le _))

lemma kernelAvg_product_integrable (k:GeneralDensity d B) {g:X d→ℝ} (hg:Integrable g volume)
    (c:X d) {r:ℝ} (hr:0<r):
    Integrable (fun y=>g y*scaledDensity k r (y-c)) volume:=by
  simp_rw [mul_comm (g _)]
  apply hg.bdd_mul (c:=B/r^d)
  · exact ((scaledDensity_measurable k r).comp (by fun_prop : Measurable (fun y:X d=>y-c))).aestronglyMeasurable
  · exact Eventually.of_forall (fun y=>scaledDensity_bound_positive k hr (y-c))

lemma kernelAvg_L1_bound (k:GeneralDensity d B) {f g:X d→ℝ} (hf:Integrable f volume)
    (hg:Integrable g volume) (c:X d) {r a:ℝ} (ha:0<a) (har:a≤ r):
    |kernelAvg k f c r-kernelAvg k g c r|≤(B/a^d)*(∫ y,|f y-g y| ∂volume):=by
  have hr:=ha.trans_le har
  have hB:0≤ B:=(k.nonnegative 0).trans (k.bounded 0)
  rw [kernelAvg_density k f c hr,kernelAvg_density k g c hr,←integral_sub
    (kernelAvg_product_integrable k hf c hr) (kernelAvg_product_integrable k hg c hr),←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI:Integrable (fun y=>f y*scaledDensity k r (y-c)-g y*scaledDensity k r (y-c)) volume:=
    (kernelAvg_product_integrable k hf c hr).sub (kernelAvg_product_integrable k hg c hr)
  rw [←integral_const_mul]
  refine integral_mono hI.norm ((hf.sub hg).abs.const_mul _) ?_
  intro y
  change ‖f y*scaledDensity k r (y-c)-g y*scaledDensity k r (y-c)‖≤(B/a^d)*|f y-g y|
  rw [←sub_mul,norm_mul,Real.norm_eq_abs (f y-g y),mul_comm]
  exact mul_le_mul_of_nonneg_right ((scaledDensity_bound_positive k hr _).trans
    (div_le_div_of_nonneg_left hB (pow_pos ha _) (pow_le_pow_left₀ ha.le har _))) (abs_nonneg _)

lemma kernelAvg_ae_congr (k:GeneralDensity d B) {g h:X d→ℝ}
    (he:g=ᵐ[(volume:Measure (X d))]h) (c:X d) {r:ℝ}(hr:0<r):
    kernelAvg k g c r=kernelAvg k h c r:=by
  rw [kernelAvg_density k _ c hr,kernelAvg_density k _ c hr]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

/-- True continuity of each actual rough-kernel sample for BV data.
Uniform L1 approximation of the input is sufficient; the density is
only bounded and measurable. -/
lemma kernelAvg_continuous_BV (k:GeneralDensity d B) {g:X d→ℝ}
    (hg:Integrable g volume) (G:R136.PolarGradient univ g) {r:ℝ}(hr:0<r):
    Continuous (fun c=>kernelAvg k g c r):=by
  let ε:=fun n:ℕ=>1/((n:ℝ)+1)
  have he(n:ℕ):0<ε n:=by unfold ε;positivity
  choose f hf hfK hfe hD using (fun n=>actual_signed_BV_smooth_compact_approx hg G (he n))
  have hi(n:ℕ):Integrable (f n) volume:=(hf n).continuous.integrable_of_hasCompactSupport (hfK n)
  have hT:TendstoUniformly (fun n c=>kernelAvg k (f n) c r) (fun c=>kernelAvg k g c r) atTop:=by
    rw [Metric.tendstoUniformly_iff]
    intro η hη
    have hB:0≤ B:=(k.nonnegative 0).trans (k.bounded 0)
    have ht:Tendsto (fun n=>(B/r^d)*ε n) atTop (𝓝 0):=by
      simpa only [mul_zero] using (show Tendsto ε atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (B/r^d)
    filter_upwards [ht.eventually (Iio_mem_nhds hη)] with n hn c
    rw [Real.dist_eq,abs_sub_comm]
    refine (kernelAvg_L1_bound k (hi n) hg c hr le_rfl).trans_lt ?_
    exact (mul_le_mul_of_nonneg_left (hfe n).le (div_nonneg hB (pow_nonneg hr.le _))).trans_lt hn
  exact hT.continuous ((Eventually.of_forall fun n : ℕ => (show Continuous (fun c => kernelAvg k (f n) c r) from (kernelAvg_continuous k (f n) (hf n).continuous).comp
    (show Continuous (fun x:X d=>(x,r)) by fun_prop))).frequently)

/-- Actual sample domination for integrable data (not only continuous).
A doubled ball contains the entire density support; the source
normalization B r^(-d) is retained exactly. -/
lemma kernelAvg_abs_le_max (k:GeneralDensity d B) {g:X d→ℝ} (hg:Integrable g volume)
    (c x:X d) {r:ℝ}(hr:0<r)(hxy:dist c x≤ r)
    (hM:R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x≠⊤):
    |kernelAvg k g c r|≤ generalKernelBallRatio d B*maxReal 1 (fun y=>|g y|) x:=by
  have hB:0≤ B:=(k.nonnegative 0).trans (k.bounded 0)
  have hratio:0≤ generalKernelBallRatio d B:=generalKernelBallRatio_nonneg hB
  let q:=fun y:X d=>scaledDensity k r (y-c)
  have hqs:Function.support q⊆ball c (2*r):=by
    intro y hy
    have H:=scaledDensity_support k hr (show scaledDensity k r (y-c)≠0 from hy)
    have hN:‖y-c‖≤ r:=by simpa using H
    rw [mem_ball,dist_eq_norm];linarith
  have hdom:∀y,‖g y*q y‖≤(ball c (2*r)).indicator (fun y=>(B/r^d)*|g y|) y:=by
    intro y
    by_cases hy:y∈ball c (2*r)
    · rw [indicator_of_mem hy,norm_mul,Real.norm_eq_abs (g y),mul_comm]
      exact mul_le_mul_of_nonneg_right (scaledDensity_bound_positive k hr _) (abs_nonneg _)
    · have hq:q y=0:=not_not.mp (fun hn=>hy (hqs hn))
      simp [hq,indicator_of_notMem hy]
  have hI:Integrable (fun y=>g y*q y) volume:=kernelAvg_product_integrable k hg c hr
  have hII:Integrable ((ball c (2*r)).indicator (fun y=>(B/r^d)*|g y|)) volume:=
    (hg.abs.const_mul _).indicator measurableSet_ball
  rw [kernelAvg_density k g c hr,←Real.norm_eq_abs]
  change ‖∫y,g y*q y ∂volume‖≤ _
  have H:‖∫y,g y*q y ∂volume‖≤(B/r^d)*(∫y in ball c (2*r),|g y| ∂volume):=by
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hI.norm hII hdom).trans_eq ?_)
    rw [integral_indicator measurableSet_ball,integral_const_mul]
  refine H.trans ?_
  have hv:0<(volume (ball c (2*r))).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ (by positivity)).ne' measure_ball_lt_top.ne
  have hEq:generalKernelBallRatio d B/(volume (ball c (2*r))).toReal=B/r^d:=by
    rw [Measure.addHaar_ball_of_pos (volume:Measure (X d)) c (by positivity),finrank_euclideanSpace_fin,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity:0≤(2*r)^d)]
    unfold generalKernelBallRatio
    rw [mul_pow]
    field_simp [pow_ne_zero _ hr.ne',(unitVolume_real_pos d).ne'] <;> ring
  have hA:ENNReal.ofReal (R136.ballAvg (fun y=>|g y|) c (2*r))≤
      R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x:=by
    rw [actual_ballAvg_ofReal hg.abs (fun _=>abs_nonneg _) c (by positivity)]
    apply R136.posAvg_le_max (by positivity)
    simpa using hxy.trans (by linarith : r≤2*r)
  have hA':R136.ballAvg (fun y=>|g y|) c (2*r) ≤ maxReal 1 (fun y=>|g y|) x:=by
    have HH:=ENNReal.toReal_mono hM hA
    unfold R136.ballAvg at HH
    rwa [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _=>abs_nonneg _) ENNReal.toReal_nonneg)] at HH
  calc
    _=generalKernelBallRatio d B*R136.ballAvg (fun y=>|g y|) c (2*r):=by
      rw [←hEq]
      unfold R136.ballAvg
      ring
    _≤ _:=mul_le_mul_of_nonneg_left hA' hratio

end
end R17

end

/-! ## R17.GeneralArbitraryBand -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I0:Type*} [Nonempty I0]

/-- Full source parameters, for a family of arbitrary cardinality. -/
structure GeneralParameter (F:I0→GeneralPair d B ρ δ) (J:Set ℝ) where
  i:I0
  r:ℝ
  hr:r∈J
  b:X d
  hb:b∈(F i).L.body

variable (F:I0→GeneralPair d B ρ δ) {J:Set ℝ}

def generalParameterValue (g:X d→ℝ) (x:X d) (p:GeneralParameter F J):ℝ:=
  pairValue (F p.i) g x (p.r,p.b)

/-- Actual source signed supremum over all pair choices, all radii and
all receiver offsets. The real representative on infinite-value null
sets is arbitrary; the finite-a.e. statement is separately proved. -/
def generalBand (g:X d→ℝ) (J:Set ℝ):X d→ℝ:=
  fun x=>sSup (Set.range (generalParameterValue F g x (J:=J)))

lemma generalParameter_nonempty (hρ:0≤ρ) (hJn:J.Nonempty):
    Nonempty (GeneralParameter F J):=by
  obtain ⟨r,hr⟩:=hJn
  let i:I0:=Classical.choice inferInstance
  exact ⟨⟨i,r,hr,(F i).L.anchor,(F i).L.inner_ball (by simpa using hρ)⟩⟩

lemma generalParameterValue_L1_bound {f g:X d→ℝ} (hf:Integrable f volume) (hg:Integrable g volume)
    {a:ℝ}(ha:0<a)(hJ:∀r∈J,a≤ r)(x:X d)(p:GeneralParameter F J):
    |generalParameterValue F f x p-generalParameterValue F g x p|≤
      (B/a^d)*(∫y,|f y-g y| ∂volume):=
  kernelAvg_L1_bound (F p.i).κ hf hg (x-p.r • p.b) ha (hJ p.r p.hr)

lemma generalParameterValue_abs_le_max {g:X d→ℝ} (hg:Integrable g volume)
    (hJ:∀r∈J,0<r)(x:X d)(p:GeneralParameter F J)
    (hM:R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x≠⊤):
    |generalParameterValue F g x p|≤ generalKernelBallRatio d B*maxReal 1 (fun y=>|g y|) x:=by
  have hr:=hJ p.r p.hr
  have hbr:‖p.b‖≤1:=by simpa using (F p.i).L.bounded_body p.hb
  have hc:dist (x-p.r • p.b) x≤ p.r:=by
    rw [dist_eq_norm,show x-p.r • p.b-x= -(p.r • p.b) by abel,norm_neg,norm_smul,Real.norm_of_nonneg hr.le]
    exact (mul_le_mul_of_nonneg_left hbr hr.le).trans_eq (mul_one _)
  exact kernelAvg_abs_le_max (F p.i).κ hg _ _ hr hc hM

lemma generalBand_value_bddAbove {g:X d→ℝ} (hg:Integrable g volume)
    {a:ℝ}(ha:0<a)(hJ:∀r∈J,a≤ r)(x:X d):
    BddAbove (Set.range (generalParameterValue F g x (J:=J))):=by
  refine ⟨(B/a^d)*(∫y,|g y| ∂volume),?_⟩
  rintro _ ⟨p,rfl⟩
  have H:=generalParameterValue_L1_bound F hg (integrable_zero (X d) ℝ volume) ha hJ x p
  have he:generalParameterValue F (fun _=>0) x p=0:=by simp [generalParameterValue,pairValue,kernelAvg]
  change |generalParameterValue F g x p - generalParameterValue F (fun _=>0) x p| ≤ B/a^d * (∫y,|g y-0| ∂volume) at H
  rw [he] at H
  exact (le_abs_self _).trans (by simpa using H)

lemma generalBand_L1_bound (hρ:0≤ρ) {f g:X d→ℝ} (hf:Integrable f volume) (hg:Integrable g volume)
    {a:ℝ}(ha:0<a)(hJ:∀r∈J,a≤ r)(hJn:J.Nonempty)(x:X d):
    |generalBand F f J x-generalBand F g J x|≤(B/a^d)*(∫y,|f y-g y| ∂volume):=by
  letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ hJn
  let C:ℝ:=(B/a^d)*(∫y,|f y-g y| ∂volume)
  have hfB:=generalBand_value_bddAbove F hf ha hJ x
  have hgB:=generalBand_value_bddAbove F hg ha hJ x
  have hLeft:generalBand F f J x≤ generalBand F g J x+C:=by
    unfold generalBand
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨p,rfl⟩
    have H:=generalParameterValue_L1_bound F hf hg ha hJ x p
    change |generalParameterValue F f x p-generalParameterValue F g x p|≤ C at H
    have h:=le_csSup hgB (Set.mem_range_self p)
    linarith [le_abs_self (generalParameterValue F f x p-generalParameterValue F g x p)]
  have hRight:generalBand F g J x≤ generalBand F f J x+C:=by
    unfold generalBand
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨p,rfl⟩
    have H:=generalParameterValue_L1_bound F hf hg ha hJ x p
    change |generalParameterValue F f x p-generalParameterValue F g x p|≤ C at H
    have h:=le_csSup hfB (Set.mem_range_self p)
    linarith [neg_abs_le (generalParameterValue F f x p-generalParameterValue F g x p)]
  change |generalBand F f J x-generalBand F g J x|≤ C
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma generalBand_ae_congr {g h:X d→ℝ}(he:g=ᵐ[(volume:Measure (X d))]h)
    (hJ:∀r∈J,0<r):generalBand F g J=generalBand F h J:=by
  funext x
  unfold generalBand
  congr 1
  apply congrArg Set.range
  funext p
  exact kernelAvg_ae_congr (F p.i).κ he _ (hJ p.r p.hr)

lemma generalBand_abs_le_max (hρ:0≤ρ) {g:X d→ℝ}(hg:Integrable g volume)
    (hJ:∀r∈J,0<r)(hJn:J.Nonempty)(x:X d)
    (hM:R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x≠⊤):
    |generalBand F g J x|≤ generalKernelBallRatio d B*maxReal 1 (fun y=>|g y|) x:=by
  let U:=generalKernelBallRatio d B*maxReal 1 (fun y=>|g y|) x
  letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ hJn
  let S:=Set.range (generalParameterValue F g x (J:=J))
  have hS:S.Nonempty:=Set.range_nonempty _
  have hA:∀y∈S,|y|≤ U:=by
    rintro _ ⟨p,rfl⟩
    exact generalParameterValue_abs_le_max F hg hJ x p hM
  have hB:BddAbove S:=⟨U,fun y hy=>(abs_le.mp (hA y hy)).2⟩
  apply abs_le.mpr
  refine ⟨?_,csSup_le hS (fun y hy=>(abs_le.mp (hA y hy)).2)⟩
  obtain ⟨z,hz⟩:=hS
  exact (abs_le.mp (hA z hz)).1.trans (le_csSup hB hz)

lemma generalBand_eq_finite [Fintype I0] [DecidableEq I0] (hρ:0≤ρ)
    {g:X d→ℝ}(hg:Continuous g)(hJ:IsCompact J)(hJn:J.Nonempty):
    generalBand F g J=generalFiniteBand F g J:=by
  letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ hJn
  funext x
  have hB:BddAbove (Set.range (generalParameterValue F g x (J:=J))):=by
    refine ⟨generalFiniteBand F g J x,?_⟩
    rintro _ ⟨p,rfl⟩
    exact generalFiniteBand_ge_value F hg hJ p.i x ⟨p.hr,p.hb⟩
  apply le_antisymm
  · exact csSup_le (Set.range_nonempty _) (fun y hy=> (show y≤ generalFiniteBand F g J x by
      obtain ⟨p,rfl⟩:=hy
      exact generalFiniteBand_ge_value F hg hJ p.i x ⟨p.hr,p.hb⟩))
  · obtain ⟨idx,⟨r,b⟩,hp,he⟩:=generalFiniteBand_exists_maximizer F hρ hg hJ hJn x
    rw [he]
    exact le_csSup hB ⟨⟨idx,r,hp.1,b,hp.2⟩,rfl⟩

/-- Countable receiver lemma, for a completely arbitrary collection of
continuous functions: every strict comparison below one sample can
be witnessed by a common countable sequence. No separability of the
body/density parameter space is needed. -/
theorem countable_strict_receiver {A:Type*} [Nonempty A] (V:A→X d→ℝ)
    (hV:∀i,Continuous (V i)):
    ∃s:ℕ→A,∀x t, (∃i,t<V i x)→∃n,t<V (s n) x:=by
  have H(q:ℚ):∃s:ℕ→A, (⋃i:A,{x:X d | (q:ℝ)<V i x})⊆⋃n,{x:X d|(q:ℝ)<V (s n) x}:=by
    let S:=⋃i:A,{x:X d|(q:ℝ)<V i x}
    have hS:IsLindelof S:=HereditarilyLindelofSpace.isLindelof S
    exact hS.indexed_countable_subcover _ (fun i=>isOpen_lt continuous_const (hV i)) subset_rfl
  choose s hs using H
  obtain ⟨e,he⟩:=exists_surjective_nat (ℚ×ℕ)
  refine ⟨fun n=>s (e n).1 (e n).2,?_⟩
  intro x t ht
  obtain ⟨i,hi⟩:=ht
  obtain ⟨q,hq,hq'⟩:=exists_rat_btwn hi
  have hx:x∈⋃i:A,{x:X d|(q:ℝ)<V i x}:=Set.mem_iUnion.mpr ⟨i,hq'⟩
  obtain ⟨k,hk⟩:=Set.mem_iUnion.mp (hs q hx)
  obtain ⟨n,hn⟩:=he (q,k)
  exact ⟨n,by change t<V (s (e n).1 (e n).2) x;rw [hn];exact hq.trans hk⟩

end
end R17

end

/-! ## R17.GeneralCountableExhaustion -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ} [Nonempty (Fin d)] {B ρ δ:ℝ}
variable {I0:Type*} [Nonempty I0] {F:I0→GeneralPair d B ρ δ} {J:Set ℝ}

def prefixRadii (s:ℕ→GeneralParameter F J) (n:ℕ):Finset ℝ:=
  (Finset.range (n+1)).image fun j=>(s j).r

lemma prefixRadii_nonempty (s:ℕ→GeneralParameter F J) (n:ℕ):
    (prefixRadii s n).Nonempty:=⟨(s 0).r,Finset.mem_image.mpr ⟨0,by simp,rfl⟩⟩

def prefixLo (s:ℕ→GeneralParameter F J) (n:ℕ):ℝ:=(prefixRadii s n).min' (prefixRadii_nonempty s n)
def prefixHi (s:ℕ→GeneralParameter F J) (n:ℕ):ℝ:=(prefixRadii s n).max' (prefixRadii_nonempty s n)

lemma prefixLo_mem (s:ℕ→GeneralParameter F J) (n:ℕ):prefixLo s n∈J:=by
  obtain ⟨j,_,he⟩:=Finset.mem_image.mp (Finset.min'_mem (prefixRadii s n) (prefixRadii_nonempty s n))
  rw [prefixLo,←he]
  exact (s j).hr

lemma prefixHi_mem (s:ℕ→GeneralParameter F J) (n:ℕ):prefixHi s n∈J:=by
  obtain ⟨j,_,he⟩:=Finset.mem_image.mp (Finset.max'_mem (prefixRadii s n) (prefixRadii_nonempty s n))
  rw [prefixHi,←he]
  exact (s j).hr

lemma prefixRadius_mem (s:ℕ→GeneralParameter F J) {i n:ℕ}(hi:i≤ n):
    (s i).r∈Set.Icc (prefixLo s n) (prefixHi s n):=by
  have h:(s i).r∈prefixRadii s n:=Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩
  exact ⟨Finset.min'_le _ _ h,Finset.le_max' _ _ h⟩

lemma prefixLo_le_hi (s:ℕ→GeneralParameter F J) (n:ℕ):prefixLo s n≤ prefixHi s n:=
  (prefixRadius_mem s (show 0≤ n from Nat.zero_le _)).1.trans
    (prefixRadius_mem s (show 0≤ n from Nat.zero_le _)).2

lemma prefixRadius_interval_sub (s:ℕ→GeneralParameter F J) (hJ:OrdConnected J) (n:ℕ):
    Set.Icc (prefixLo s n) (prefixHi s n)⊆J:=
  hJ.out (prefixLo_mem s n) (prefixHi_mem s n)

lemma prefixRadii_mono (s:ℕ→GeneralParameter F J):Monotone (prefixRadii s):=by
  intro n m hnm r hr
  obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hr
  exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by have H:=Finset.mem_range.mp hi;omega),rfl⟩

lemma prefixInterval_mono (s:ℕ→GeneralParameter F J):
    Monotone (fun n=>Set.Icc (prefixLo s n) (prefixHi s n)):=by
  intro n m hnm r hr
  have H:=prefixRadii_mono s hnm
  have hlo:prefixLo s m≤ prefixLo s n:=Finset.min'_le _ _ (H (Finset.min'_mem _ _))
  have hhi:prefixHi s n≤ prefixHi s m:=Finset.le_max' _ _ (H (Finset.max'_mem _ _))
  exact ⟨hlo.trans hr.1,hr.2.trans hhi⟩

def prefixFamily (s:ℕ→GeneralParameter F J) (n:ℕ):Fin (n+1)→GeneralPair d B ρ δ:=
  fun i=>F (s i.val).i

def prefixBand (s:ℕ→GeneralParameter F J) (g:X d→ℝ) (n:ℕ):X d→ℝ:=
  generalBand (prefixFamily s n) g (Set.Icc (prefixLo s n) (prefixHi s n))

lemma prefixBand_parameter_lift (s:ℕ→GeneralParameter F J) (hJ:OrdConnected J) (n:ℕ)
    (p:GeneralParameter (prefixFamily s n) (Set.Icc (prefixLo s n) (prefixHi s n))):
    ∃q:GeneralParameter F J,∀g x,generalParameterValue (prefixFamily s n) g x p=generalParameterValue F g x q:=by
  exact ⟨⟨(s p.i.val).i,p.r,prefixRadius_interval_sub s hJ n p.hr,p.b,p.hb⟩,fun _ _=>rfl⟩

lemma prefixBand_parameter_mono (s:ℕ→GeneralParameter F J) {n m:ℕ}(hnm:n ≤ m)
    (p:GeneralParameter (prefixFamily s n) (Set.Icc (prefixLo s n) (prefixHi s n))):
    ∃q:GeneralParameter (prefixFamily s m) (Set.Icc (prefixLo s m) (prefixHi s m)),
      ∀g x,generalParameterValue (prefixFamily s n) g x p=generalParameterValue (prefixFamily s m) g x q:=by
  let i:Fin (m+1):=⟨p.i.val,by have h:=p.i.isLt;omega⟩
  exact ⟨⟨i,p.r,prefixInterval_mono s hnm p.hr,p.b,p.hb⟩,fun _ _=>rfl⟩

lemma prefixBand_mono (s:ℕ→GeneralParameter F J) (hρ:0≤ρ) {g:X d→ℝ}
    (hg:Integrable g volume)(hJp:∀r∈J,0<r)(x:X d):
    Monotone (fun n=>prefixBand s g n x):=by
  intro n m hnm
  letI:Nonempty (GeneralParameter (prefixFamily s n) (Set.Icc (prefixLo s n) (prefixHi s n))):=
    generalParameter_nonempty _ hρ ⟨_,le_rfl,prefixLo_le_hi s n⟩
  have hB:=generalBand_value_bddAbove (prefixFamily s m) hg (hJp _ (prefixLo_mem s m))
    (J:=Set.Icc (prefixLo s m) (prefixHi s m)) (fun r hr=>hr.1) x
  unfold prefixBand generalBand
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p,rfl⟩
  obtain ⟨q,hq⟩:=prefixBand_parameter_mono s hnm p
  exact (le_of_eq (hq g x)).trans (le_csSup hB (Set.mem_range_self q))

lemma prefixBand_le_generalBand (s:ℕ→GeneralParameter F J) (hρ:0≤ρ)
    (hJ:OrdConnected J) {g:X d→ℝ}(hg:Integrable g volume)(hJp:∀r∈J,0<r)(x:X d)
    (hM:R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x≠⊤)(n:ℕ):
    prefixBand s g n x≤ generalBand F g J x:=by
  letI:Nonempty (GeneralParameter (prefixFamily s n) (Set.Icc (prefixLo s n) (prefixHi s n))):=
    generalParameter_nonempty _ hρ ⟨_,le_rfl,prefixLo_le_hi s n⟩
  have hB:BddAbove (Set.range (generalParameterValue F g x (J:=J))):=by
    refine ⟨generalKernelBallRatio d B*maxReal 1 (fun y=>|g y|) x,?_⟩
    rintro _ ⟨q,rfl⟩
    exact (le_abs_self _).trans (generalParameterValue_abs_le_max F hg hJp x q hM)
  unfold prefixBand generalBand
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨p,rfl⟩
  obtain ⟨q,hq⟩:=prefixBand_parameter_lift s hJ n p
  exact (le_of_eq (hq g x)).trans (le_csSup hB (Set.mem_range_self q))

lemma prefixBand_ge_sample (s:ℕ→GeneralParameter F J) {g:X d→ℝ}(hg:Integrable g volume)
    (hJp:∀r∈J,0<r)(x:X d){i n:ℕ}(hi:i≤ n):
    generalParameterValue F g x (s i)≤ prefixBand s g n x:=by
  have hB:=generalBand_value_bddAbove (prefixFamily s n) hg (hJp _ (prefixLo_mem s n))
    (J:=Set.Icc (prefixLo s n) (prefixHi s n)) (fun r hr=>hr.1) x
  let p:GeneralParameter (prefixFamily s n) (Set.Icc (prefixLo s n) (prefixHi s n)):=
    ⟨⟨i,by omega⟩,(s i).r,prefixRadius_mem s hi,(s i).b,(s i).hb⟩
  exact le_csSup hB (Set.mem_range_self p)

/-- Monotone true prefix maxima, not a fixed artificial finite grid,
converge to the actual signed source operator at every finite point. -/
theorem prefixBand_tendsto (s:ℕ→GeneralParameter F J) (hρ:0≤ρ) (hJn:J.Nonempty)
    (hJ:OrdConnected J) (hJp:∀r∈J,0<r)
    {g:X d→ℝ}(hg:Integrable g volume)
    (hs:∀x t,(∃p:GeneralParameter F J,t<generalParameterValue F g x p)→
      ∃n,t<generalParameterValue F g x (s n))
    (x:X d)(hM:R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x≠⊤):
    Tendsto (fun n=>prefixBand s g n x) atTop (𝓝 (generalBand F g J x)):=by
  let V:=fun n=>prefixBand s g n x
  have HMono:Monotone V:=prefixBand_mono s hρ hg hJp x
  have HUp:∀n,V n≤ generalBand F g J x:=prefixBand_le_generalBand s hρ hJ hg hJp x hM
  have hVB:BddAbove (range V):=⟨_,by rintro _ ⟨n,rfl⟩;exact HUp n⟩
  have hEq:(⨆n:ℕ,V n)=generalBand F g J x:=by
    apply le_antisymm (ciSup_le HUp)
    letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ hJn
    unfold generalBand
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨p,rfl⟩
    by_contra hn
    obtain ⟨k,hk⟩:=hs x (⨆n:ℕ,V n) ⟨p,lt_of_not_ge hn⟩
    exact (not_lt_of_ge (le_ciSup hVB k)) (hk.trans_le (prefixBand_ge_sample s hg hJp x (le_refl k)))
  rw [←hEq]
  exact tendsto_atTop_ciSup HMono hVB
end
end R17

end

/-! ## R17.GeneralGlobalBV -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 3200000
theorem general_actual_global_BV_measurable (n:ℕ) (hd:2≤ n+1) {B0 ρ δ:ℝ}
    (hB0:0≤ B0)(hρ:0<ρ)(hδ:0<δ) {I0:Type*} [Nonempty I0]
    (F:I0→GeneralPair (n+1) B0 ρ δ)
    {J:Set ℝ}(hJn:J.Nonempty)(hJp:∀r∈J,0<r)(hJc:OrdConnected J)
    {C:ℝ}(hC:0<C)
    (hSmooth:∀ {I':Type} [Fintype I'] [Nonempty I'] [DecidableEq I']
      (F':I'→GeneralPair (n+1) B0 ρ δ) (f:X (n+1)→ℝ),ContDiff ℝ 1 f→HasCompactSupport f→
      ∀a b:ℝ,0<a→a≤ b→
      (∫x,‖gradient (generalFiniteBand F' f (Set.Icc a b)) x‖ ∂volume)≤ C*(∫x,‖gradient f x‖ ∂volume))
    {g:X (n+1)→ℝ}(hm:Measurable g)(hg:Integrable g volume)
    (G:R136.PolarGradient univ g):
    LocallyIntegrable (generalBand F g J) volume ∧
    ∃ K:R136.PolarGradient univ (generalBand F g J),
      K.mass univ≤ ENNReal.ofReal (3*((n+1:ℕ):ℝ)*C)*G.mass univ:=by
  let d:=n+1
  letI:Nonempty (GeneralParameter F J):=generalParameter_nonempty F hρ.le hJn
  have hCont(p:GeneralParameter F J):Continuous (fun x=>generalParameterValue F g x p):=
    (kernelAvg_continuous_BV (F p.i).κ hg G (hJp p.r p.hr)).comp (continuous_id.sub continuous_const)
  obtain ⟨s,hs⟩:=countable_strict_receiver (fun p:GeneralParameter F J=>fun x=>generalParameterValue F g x p) hCont
  let U:=generalBand F g J
  let V0:=maxReal 1 (fun y=>|g y|)
  let ratio:=generalKernelBallRatio d B0
  let Vabs:=fun x=>ratio*V0 x
  have hratio:0≤ ratio:=generalKernelBallRatio_nonneg hB0
  obtain ⟨Gabs,_⟩:=R136.actualBV_absolute_polar_budget hg.locallyIntegrable G
  have hV0Loc:LocallyIntegrable V0 volume:=actual_BV_max_locallyIntegrable hd hm.abs hg.abs (fun _=>abs_nonneg _) Gabs (by norm_num)
  have hVabsLoc:LocallyIntegrable Vabs volume:=hV0Loc.smul ratio
  let lo:=prefixLo s
  let hi:=prefixHi s
  let rate:=fun k:ℕ=>B0/(lo k)^d
  have hlo(k:ℕ):0<lo k:=hJp _ (prefixLo_mem s k)
  have hRate(k:ℕ):0≤ rate k:=div_nonneg hB0 (pow_nonneg (hlo k).le _)
  let epsBase:=fun n:ℕ=>1/((n:ℝ)+1)
  have hδ(n:ℕ):0<epsBase n:=by unfold epsBase;positivity
  have hδ1(n:ℕ):epsBase n≤1:=by
    unfold epsBase
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num:0<(1:ℝ))
      (show (1:ℝ)≤(n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hδT:Tendsto epsBase atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let ε:=fun n=>min (epsBase n) (epsBase n/(1+rate n))
  have hε(n:ℕ):0<ε n:=lt_min_iff.mpr ⟨hδ n,div_pos (hδ n) (by linarith [hRate n])⟩
  have hεT:Tendsto ε atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun n=>(hε n).le) (fun _=>min_le_left _ _)
  choose f hfs hfK hfE hfD using (fun n=>actual_signed_BV_smooth_compact_approx hg G (hε n))
  have hfi(n:ℕ):Integrable (f n) volume:=(hfs n).continuous.integrable_of_hasCompactSupport (hfK n)
  let B:=fun k=>generalFiniteBand (prefixFamily s k) (f k) (Set.Icc (lo k) (hi k))
  let V:=fun k=>prefixBand s g k
  have hBL(k:ℕ):∃ K:ℝ≥0,LipschitzWith K (B k):=by
    obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport (hfK k) (hfs k) (by norm_num)
    exact ⟨K,generalFiniteBand_lipschitz (prefixFamily s k) hρ.le hK isCompact_Icc ⟨_,le_rfl,prefixLo_le_hi s k⟩⟩
  choose KB hKB using hBL
  have hBC(k:ℕ):HasCompactSupport (B k):=
    generalFiniteBand_compactSupport (prefixFamily s k) hρ.le (hfs k).continuous (hfK k) isCompact_Icc
      ⟨_,le_rfl,prefixLo_le_hi s k⟩ ((hlo k).trans_le (prefixLo_le_hi s k))
      (fun r hr=>⟨(hlo k).trans_le hr.1,hr.2⟩)
  have hBE(k:ℕ):(∫x,‖gradient (B k) x‖ ∂volume)≤ C*((G.mass univ).toReal+ε k):=
    (hSmooth (prefixFamily s k) (f k) (hfs k) (hfK k) (lo k) (hi k) (hlo k) (prefixLo_le_hi s k)).trans
      (mul_le_mul_of_nonneg_left (hfD k) hC.le)
  have hBV(k:ℕ)(x:X d):|B k x-V k x|≤ epsBase k:=by
    have H:=generalBand_L1_bound (prefixFamily s k) hρ.le (hfi k) hg (hlo k)
      (J:=Set.Icc (lo k) (hi k)) (fun r hr=>hr.1) ⟨_,le_rfl,prefixLo_le_hi s k⟩ x
    rw [generalBand_eq_finite (prefixFamily s k) hρ.le (hfs k).continuous isCompact_Icc ⟨_,le_rfl,prefixLo_le_hi s k⟩] at H
    change |B k x-V k x|≤ rate k*(∫y,|f k y-g y| ∂volume) at H
    refine H.trans ((mul_le_mul_of_nonneg_left (hfE k).le (hRate k)).trans ?_)
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (hRate k)).trans ?_
    rw [←mul_div_assoc]
    apply (div_le_iff₀ (by linarith [hRate k] : 0<1+rate k)).mpr
    nlinarith [hδ k]
  have hFinite:∀ᵐ x ∂volume,R136.posMax 1 (fun y=>ENNReal.ofReal |g y|) x≠⊤:=
    R136.apertureMax_ae_finite (by omega) (by norm_num : (0:ℝ)≤1) _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hg.abs (Eventually.of_forall fun _=>abs_nonneg _)]
      exact ENNReal.ofReal_ne_top)
  have hAe:∀ᵐ x ∂volume,Tendsto (fun n=>B n x) atTop (𝓝 (U x)):=by
    filter_upwards [hFinite] with x hx
    have hDiff:Tendsto (fun n=>B n x-V n x) atTop (𝓝 0):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero,Real.norm_eq_abs]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun _=>abs_nonneg _) (fun n=>hBV n x)
    have H:=hDiff.add (prefixBand_tendsto s hρ.le hJn hJc hJp hg hs x hx)
    rw [zero_add] at H
    exact H.congr (fun n=>sub_add_cancel _ _)
  have hUm:AEStronglyMeasurable U volume:=aestronglyMeasurable_of_tendsto_ae atTop
    (fun n=>(hKB n).continuous.aestronglyMeasurable) hAe
  have hUloc:LocallyIntegrable U volume:=hVabsLoc.mono hUm (by
    filter_upwards [hFinite] with x hx
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (show 0≤ Vabs x from mul_nonneg hratio ENNReal.toReal_nonneg)]
    exact generalBand_abs_le_max F hρ.le hg hJp hJn x hx)
  have hDom(n:ℕ):∀ᵐ x ∂volume,‖B n x‖≤ Vabs x+1:=by
    filter_upwards [hFinite] with x hx
    have H:=generalBand_abs_le_max (prefixFamily s n) hρ.le hg (J:=Set.Icc (lo n) (hi n)) (fun r hr=> (hlo n).trans_le hr.1) ⟨_,le_rfl,prefixLo_le_hi s n⟩ x hx
    change |V n x|≤ Vabs x at H
    rw [Real.norm_eq_abs]
    calc
      |B n x|=|(B n x-V n x)+V n x|:=by rw [sub_add_cancel]
      _≤|B n x-V n x|+|V n x|:=abs_add_le _ _
      _≤ Vabs x+1:=by linarith [hBV n x,hδ1 n]
  have hTestConv(φ:X d→ℝ)(hφ:ContDiff ℝ 1 φ)(hK:HasCompactSupport φ)(v:X d):
      Tendsto (fun n=>∫x,B n x*fderiv ℝ φ x v ∂volume) atTop
      (𝓝 (∫x,U x*fderiv ℝ φ x v ∂volume)):=by
    have hDomI:Integrable (fun x=>‖(Vabs x+1)*fderiv ℝ φ x v‖) volume:=
      (R136.local_test_product_integrable (hVabsLoc.add (locallyIntegrable_const 1)) φ hφ hK v).norm
    have hMeas(n:ℕ):AEStronglyMeasurable (fun x=>B n x*fderiv ℝ φ x v) volume:=
      ((hKB n).continuous.mul ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)).aestronglyMeasurable
    have hD(n:ℕ):∀ᵐ x ∂volume,‖B n x*fderiv ℝ φ x v‖≤‖(Vabs x+1)*fderiv ℝ φ x v‖:=by
      filter_upwards [hDom n] with x hx
      have hUx:0≤ Vabs x:=mul_nonneg hratio ENNReal.toReal_nonneg
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (add_nonneg hUx (by norm_num:0≤(1:ℝ)))]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have hLim:∀ᵐ x ∂volume,Tendsto (fun n=>B n x*fderiv ℝ φ x v) atTop (𝓝 (U x*fderiv ℝ φ x v)):=by
      filter_upwards [hAe] with x hx
      exact hx.mul_const _
    exact tendsto_integral_of_dominated_convergence _ hMeas hDomI hD hLim
  let C₀:=C*(G.mass univ).toReal
  obtain ⟨K,hK⟩:=R136.actualGradient_of_sup_actions U hUloc (fun _=>C₀)
    (fun _=>mul_nonneg hC.le ENNReal.toReal_nonneg) (by
      intro i φ L hL hbound
      let v:=EuclideanSpace.single i (1:ℝ)
      have hv:‖v‖=1:=by simp [v]
      change ‖-(∫x,U x*fderiv ℝ φ.1 x v)‖≤ C₀*L
      rw [norm_neg]
      have hT: Tendsto (fun n=>‖∫x,B n x*fderiv ℝ φ.1 x v‖) atTop (𝓝 ‖∫x,U x*fderiv ℝ φ.1 x v‖):=
        (hTestConv φ.1 (φ.2.1.of_le (by norm_num)) φ.2.2 v).norm
      have hT':Tendsto (fun n=>L*C*((G.mass univ).toReal+ε n)) atTop (𝓝 (C₀*L)):=by
        have H:=((tendsto_const_nhds (x:=(G.mass univ).toReal)).add hεT).const_mul (L*C)
        simpa only [add_zero,C₀,mul_assoc,mul_left_comm,mul_comm] using H
      apply le_of_tendsto_of_tendsto' hT hT'
      intro n
      have H:=compact_lipschitz_test_gradient_bound (hKB n) (hBC n) φ.1 (φ.2.1.of_le (by norm_num)) φ.2.2 hL hbound v
      rw [hv,mul_one] at H
      exact H.trans ((mul_le_mul_of_nonneg_left (hBE n) hL).trans_eq (by ring)))
  refine ⟨hUloc,K,hK.trans_eq ?_⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,←ENNReal.ofReal_mul (by positivity)]
  unfold C₀
  rw [show (d:ℝ)*(3*(C*(G.mass univ).toReal))=3*(d:ℝ)*C*(G.mass univ).toReal by ring,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal G.finite.ne]




end
end R17

end

/-! ## R17.GeneralEndpoint -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2200000

/-- True unrestricted-cardinality source global variation bound, with
literal arbitrary nonempty positive radius intervals and actual signed
BV data, not an assumed uniform family of finite-dimensional models. -/
theorem general_actual_global_BV (n:ℕ) (hd:2≤ n+1) {B0 ρ δ:ℝ}
    (hB0:0≤ B0)(hρ:0<ρ)(hδ:0<δ):
    ∃C:ℝ,0<C ∧ ∀ {I0:Type*} [Nonempty I0]
      (F:I0→GeneralPair (n+1) B0 ρ δ) (g:X (n+1)→ℝ) (hg:Integrable g volume)
      (G:R136.PolarGradient univ g) {J:Set ℝ}(hJn:J.Nonempty)(hJp:∀r∈J,0<r)(hJc:OrdConnected J),
      LocallyIntegrable (generalBand F g J) volume ∧
      ∃ K:R136.PolarGradient univ (generalBand F g J),
        K.mass univ≤ ENNReal.ofReal C*G.mass univ:=by
  obtain ⟨C,hC,hSmooth⟩:=general_smooth_compact_interval_variation n hd hB0 hρ hδ
  refine ⟨3*((n+1:ℕ):ℝ)*C,by positivity,?_⟩
  intro I0 _ F g hg G J hJn hJp hJc
  let g':=hg.1.mk g
  have hm:Measurable g':=hg.1.stronglyMeasurable_mk.measurable
  have he:g=ᵐ[(volume:Measure (X (n+1)))]g':=hg.1.ae_eq_mk
  have hi:Integrable g' volume:=hg.congr he
  rw [generalBand_ae_congr F he hJp]
  exact general_actual_global_BV_measurable n hd hB0 hρ hδ F hJn hJp hJc hC hSmooth hm hi
    (R136.polarGradient_ae_congr G he)

/-- Actual strong endpoint source value estimate in its equivalent
q-th moment form. The multiplicative constant is explicit and
depends only on d,B; the global variation also establishes measurability. -/
theorem general_actual_strong_endpoint (n:ℕ)(hd:2≤ n+1) {B0 ρ δ:ℝ}
    (hB0:0≤ B0)(hρ:0<ρ)(hδ:0<δ) {I0:Type*} [Nonempty I0]
    (F:I0→GeneralPair (n+1) B0 ρ δ) (g:X (n+1)→ℝ) (hg:Integrable g volume)
    (G:R136.PolarGradient univ g) {J:Set ℝ}(hJn:J.Nonempty)(hJp:∀r∈J,0<r)(hJc:OrdConnected J):
    let d:=n+1
    let p:=R136.bvSobolevExponent d
    (∫⁻x,ENNReal.ofReal (|generalBand F g J x|^p) ∂volume)≤
      (ENNReal.ofReal (generalKernelBallRatio d B0))^p*
      ENNReal.ofReal ((2*((1+(1:ℝ))^d)*(3:ℝ)^d)*p*(2:ℝ)^(p-1)/(p-1))*
      ∫⁻x,ENNReal.ofReal (|g x|^p) ∂volume:=by
  let d:=n+1
  let p:=R136.bvSobolevExponent d
  have hp:1<p:=bvSobolevExponent_gt_one hd
  have hratio:0≤ generalKernelBallRatio d B0:=generalKernelBallRatio_nonneg hB0
  let g':=hg.1.mk g
  have hm:Measurable g':=hg.1.stronglyMeasurable_mk.measurable
  have he:g=ᵐ[(volume:Measure (X d))]g':=hg.1.ae_eq_mk
  have hi:Integrable g' volume:=hg.congr he
  have hfin:∀ᵐ x∂volume,R136.posMax 1 (fun y=>ENNReal.ofReal |g' y|) x≠⊤:=
    R136.apertureMax_ae_finite (by omega) (by norm_num : (0:ℝ)≤1) _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hi.abs (Eventually.of_forall fun _=>abs_nonneg _)]
      exact ENNReal.ofReal_ne_top)
  rw [generalBand_ae_congr F he hJp]
  have H:=actual_maximal_strong_rpow hm.abs hi.abs (fun _=>abs_nonneg _) (by norm_num:(0:ℝ)≤1) hp
  change (∫⁻x,ENNReal.ofReal (|generalBand F g' J x|^p) ∂volume)≤ _
  let C:=ENNReal.ofReal (generalKernelBallRatio d B0)^p
  have hh:(∫⁻x,ENNReal.ofReal (|generalBand F g' J x|^p) ∂volume)≤
      C*∫⁻x,ENNReal.ofReal ((maxReal 1 (fun y=>|g' y|) x)^p) ∂volume:=by
    rw [←lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg (le_of_lt (zero_lt_one.trans hp)) ENNReal.ofReal_ne_top).ne]
    apply lintegral_mono_ae
    filter_upwards [hfin] with x hx
    have hA:=generalBand_abs_le_max F hρ.le hi hJp hJn x hx
    have H:=Real.rpow_le_rpow (abs_nonneg _) hA (le_of_lt (zero_lt_one.trans hp))
    refine (ENNReal.ofReal_le_ofReal H).trans_eq ?_
    have hM0:0 ≤ maxReal 1 (fun y=>|g' y|) x:=ENNReal.toReal_nonneg
    rw [Real.mul_rpow hratio hM0,ENNReal.ofReal_mul (Real.rpow_nonneg hratio _),
      ENNReal.ofReal_rpow_of_nonneg hratio (le_of_lt (zero_lt_one.trans hp))]
  refine hh.trans ((mul_le_mul_right H C).trans_eq ?_)
  rw [←mul_assoc]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

end
end R17

end

/-! ## R17.SignedBandExhaustion -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Every genuine signed ball average is dominated in absolute value
by the actual nonnegative maximal function of the absolute datum. -/
theorem signed_bandValue_abs_le_posMax {g:X d→ℝ}(hg:Integrable g volume)
    {I:Set ℝ}(hI:∀r∈I,0<r){α:ℝ}(x:X d)
    {z:ℝ×X d}(hz:z∈bandParam I α)
    (hM:R136.posMax α (fun y=>ENNReal.ofReal |g y|) x≠⊤):
    |bandValue g x z| ≤ maxReal α (fun y=>|g y|) x:=by
  have hr:=hI z.1 hz.1
  have hn:‖z.2‖≤α:=by simpa [mem_closedBall,dist_zero_right] using hz.2
  have hxy:dist (x-z.1 • z.2) x≤α*z.1:=by
    rw [dist_eq_norm,show x-z.1 • z.2-x=-(z.1 • z.2) by abel,norm_neg,norm_smul,
      Real.norm_of_nonneg hr.le,mul_comm]
    exact mul_le_mul_of_nonneg_right hn hr.le
  have H:=R136.posAvg_le_max (g:=fun y=>ENNReal.ofReal |g y|) hr hxy
  have H':ENNReal.ofReal (R136.ballAvg (fun y=>|g y|) (x-z.1 • z.2) z.1)≤
      R136.posMax α (fun y=>ENNReal.ofReal |g y|) x:=by
    rw [actual_ballAvg_ofReal hg.abs (fun _=>abs_nonneg _) _ hr]
    exact H
  have h1:R136.ballAvg (fun y=>|g y|) (x-z.1 • z.2) z.1≤ maxReal α (fun y=>|g y|) x:=by
    have HH:=ENNReal.toReal_mono hM H'
    unfold R136.ballAvg at HH
    rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg (fun _=>abs_nonneg _)) ENNReal.toReal_nonneg)] at HH
    exact HH
  refine (le_trans ?_ h1)
  unfold bandValue
  rw [unitAvg_eq_ballAvg _ _ hr]
  unfold R136.ballAvg
  rw [abs_div,abs_of_nonneg ENNReal.toReal_nonneg]
  apply div_le_div_of_nonneg_right _ ENNReal.toReal_nonneg
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume.restrict (ball (x-z.1 • z.2) z.1)) g

/-- True signed all-radius restricted supremum is bounded on every
point where the absolute maximal value is finite; no sign assumption. -/
theorem signedBand_abs_le_max {g:X d→ℝ}(hg:Integrable g volume)
    {I:Set ℝ}(hI:∀r∈I,0<r)(hIn:I.Nonempty){α:ℝ}(hα:0≤α)(x:X d)
    (hM:R136.posMax α (fun y=>ENNReal.ofReal |g y|) x≠⊤):
    |signedBand I α g x| ≤ maxReal α (fun y=>|g y|) x:=by
  let U:=maxReal α (fun y=>|g y|) x
  let S:=bandValue g x '' bandParam I α
  have hS:S.Nonempty:=(bandParam_nonempty (d:=d) hIn hα).image _
  have hA:∀y∈S,|y|≤ U:=by
    rintro _ ⟨z,hz,rfl⟩
    exact signed_bandValue_abs_le_posMax hg hI x hz hM
  have hB:BddAbove S:=⟨U,fun y hy=>(abs_le.mp (hA y hy)).2⟩
  apply abs_le.mpr
  refine ⟨?_,csSup_le hS (fun y hy=>(abs_le.mp (hA y hy)).2)⟩
  obtain ⟨z,hz⟩:=hS
  exact (abs_le.mp (hA z hz)).1.trans (le_csSup hB hz)

/-- Signed finite band exhaustion on a genuine nested union of positive
radii. Real supremum is taken only where it is bounded, with the a.e.
finite absolute maximal function providing that bound. -/
theorem signedBand_exhaustion_tendsto {g:X d→ℝ}(hg:Integrable g volume)
    {I:Set ℝ}(hI:∀r∈I,0<r)(J:ℕ→Set ℝ)(hJn:∀n,(J n).Nonempty)
    (hJm:Monotone J)(hJI:∀n,J n⊆I)(hCover:I⊆⋃n,J n)
    {α:ℝ}(hα:0≤α)(x:X d)(hM:R136.posMax α (fun y=>ENNReal.ofReal |g y|) x≠⊤):
    Tendsto (fun n=>signedBand (J n) α g x) atTop (𝓝 (signedBand I α g x)):=by
  let U:=maxReal α (fun y=>|g y|) x
  let V:=fun n=>signedBand (J n) α g x
  have hB(T:Set ℝ)(hT:T⊆I):BddAbove (bandValue g x '' bandParam T α):=by
    refine ⟨U,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact (abs_le.mp (signed_bandValue_abs_le_posMax hg hI x (⟨hT hz.1,hz.2⟩:z∈bandParam I α) hM)).2
  have HMono:Monotone V:=by
    intro n m hnm
    unfold V signedBand
    apply csSup_le ((bandParam_nonempty (d:=d) (hJn n) hα).image _)
    rintro _ ⟨z,hz,rfl⟩
    exact le_csSup (hB (J m) (hJI m)) ⟨z,⟨hJm hnm hz.1,hz.2⟩,rfl⟩
  have hUpper(n:ℕ):V n≤ signedBand I α g x:=by
    unfold V signedBand
    apply csSup_le ((bandParam_nonempty (d:=d) (hJn n) hα).image _)
    rintro _ ⟨z,hz,rfl⟩
    exact le_csSup (hB I (subset_refl _)) ⟨z,⟨hJI n hz.1,hz.2⟩,rfl⟩
  have hVB:BddAbove (range V):=⟨signedBand I α g x,by rintro _ ⟨n,rfl⟩;exact hUpper n⟩
  have hEq:(⨆n:ℕ,V n)=signedBand I α g x:=by
    apply le_antisymm (ciSup_le hUpper)
    unfold signedBand
    have hIN:I.Nonempty:=(hJn 0).mono (hJI 0)
    apply csSup_le ((bandParam_nonempty (d:=d) hIN hα).image _)
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨n,hn⟩:=mem_iUnion.mp (hCover hz.1)
    exact (le_csSup (hB (J n) (hJI n)) ⟨z,⟨hn,hz.2⟩,rfl⟩).trans (le_ciSup hVB n)
  rw [←hEq]
  exact tendsto_atTop_ciSup HMono hVB

end
end R17

end

/-! ## R17.SignedBandBVLimit -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Signed continuum band variation from a verified family of true smooth
compact bands, allowing an arbitrarily small positive lower radius. -/
theorem actual_signed_interval_from_smooth_measurable (hd:2≤ d) {α C:ℝ}(hα:0≤α)(hC:0<C)
    {I:Set ℝ}(hI:∀r∈I,0<r)(J:ℕ→Set ℝ)(hJc:∀n,IsCompact (J n))
    (hJn:∀n,(J n).Nonempty)(hJm:Monotone J)(hJI:∀n,J n⊆I)(hCover:I⊆⋃n,J n)
    (ρ:ℕ→ℝ)(hρ:∀n,0<ρ n)(hρJ:∀n r,r∈J n→ρ n≤ r)
    (hSmooth:∀g:X d→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→∀N:ℕ,
      (∫x,‖gradient (signedBand (J N) α g) x‖ ∂volume)≤ C*(∫x,‖gradient g x‖ ∂volume))
    {g:X d→ℝ}(hm:Measurable g)(hg:Integrable g volume)
    (G:R136.PolarGradient univ g):
    LocallyIntegrable (signedBand I α g) volume ∧
    ∃ K:R136.PolarGradient univ (signedBand I α g),
      K.mass univ≤ ENNReal.ofReal (3*(d:ℝ)*C)*G.mass univ:=by
  let U:=signedBand I α g
  let Vabs:=maxReal α (fun y=>|g y|)
  obtain ⟨Gabs,_⟩:=R136.actualBV_absolute_polar_budget hg.locallyIntegrable G
  have hVabsLoc:LocallyIntegrable Vabs volume:=actual_BV_max_locallyIntegrable hd hm.abs hg.abs (fun _=>abs_nonneg _) Gabs hα
  let ballVol:=fun n=>(volume (ball (0:X d) (ρ n))).toReal
  have hVol(n:ℕ):0<ballVol n:=ENNReal.toReal_pos (measure_ball_pos volume _ (hρ n)).ne' measure_ball_lt_top.ne
  let δ:=fun n:ℕ=>1/((n:ℝ)+1)
  have hδ(n:ℕ):0<δ n:=by unfold δ;positivity
  have hδ1(n:ℕ):δ n≤1:=by
    unfold δ
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num:0<(1:ℝ))
      (show (1:ℝ)≤(n:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hδT:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  let ε:=fun n=>min (δ n) (ballVol n*δ n)
  have hε(n:ℕ):0<ε n:=lt_min_iff.mpr ⟨hδ n,mul_pos (hVol n) (hδ n)⟩
  have hεT:Tendsto ε atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun n=>(hε n).le) (fun _=>min_le_left _ _)
  choose f hfs hfK hfE hfD using (fun n=>actual_signed_BV_smooth_compact_approx hg G (hε n))
  have hfi(n:ℕ):Integrable (f n) volume:=(hfs n).continuous.integrable_of_hasCompactSupport (hfK n)
  let B:=fun n=>signedBand (J n) α (f n)
  let V:=fun n=>signedBand (J n) α g
  have hBL(n:ℕ):∃ K:ℝ≥0,LipschitzWith K (B n):=by
    obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport (hfK n) (hfs n) (by norm_num)
    exact ⟨K,signedBand_lipschitz hK (hJc n) (hJn n) hα⟩
  choose KB hKB using hBL
  have hBC(n:ℕ):HasCompactSupport (B n):=by
    obtain ⟨hi,hhi⟩:BddAbove (J n):=(hJc n).bddAbove
    obtain ⟨r,hr⟩:=hJn n
    have hip:0≤ hi:=((hρ n).le.trans (hρJ n r hr)).trans (hhi hr)
    apply signedBand_compactSupport (hfs n).continuous (hfK n) (hJn n) hα hip
    intro r hr
    exact ⟨(hρ n).le.trans (hρJ n r hr),hhi hr⟩
  have hBE(n:ℕ):(∫x,‖gradient (B n) x‖ ∂volume)≤ C*((G.mass univ).toReal+ε n):=
    (hSmooth (f n) (hfs n) (hfK n) n).trans (mul_le_mul_of_nonneg_left (hfD n) hC.le)
  have hBV(n:ℕ)(x:X d):|B n x-V n x|≤δ n:=by
    have H:=actual_signedBand_L1_bound (hfi n) hg (hρ n)
      (J:=J n) (hρJ n) (hJn n) hα x
    change |B n x-V n x|≤(∫y,|f n y-g y| ∂volume)/ballVol n at H
    refine H.trans ?_
    apply (div_le_iff₀ (hVol n)).mpr
    exact (hfE n).le.trans ((min_le_right _ _).trans_eq (mul_comm _ _))
  have hFinite:∀ᵐ x ∂volume,R136.posMax α (fun y=>ENNReal.ofReal |g y|) x≠⊤:=
    R136.apertureMax_ae_finite (by omega) hα _ (by
      rw [←ofReal_integral_eq_lintegral_ofReal hg.abs (Eventually.of_forall fun _=>abs_nonneg _)]
      exact ENNReal.ofReal_ne_top)
  have hAe:∀ᵐ x ∂volume,Tendsto (fun n=>B n x) atTop (𝓝 (U x)):=by
    filter_upwards [hFinite] with x hx
    have hDiff:Tendsto (fun n=>B n x-V n x) atTop (𝓝 0):=by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simp only [sub_zero,Real.norm_eq_abs]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδT (fun _=>abs_nonneg _) (fun n=>hBV n x)
    have H:=hDiff.add (signedBand_exhaustion_tendsto hg hI J hJn hJm hJI hCover hα x hx)
    rw [zero_add] at H
    exact H.congr (fun n=>sub_add_cancel _ _)
  have hUm:AEStronglyMeasurable U volume:=aestronglyMeasurable_of_tendsto_ae atTop
    (fun n=>(hKB n).continuous.aestronglyMeasurable) hAe
  have hUloc:LocallyIntegrable U volume:=hVabsLoc.mono hUm (by
    filter_upwards [hFinite] with x hx
    rw [Real.norm_eq_abs,Real.norm_of_nonneg (show 0≤ Vabs x from ENNReal.toReal_nonneg)]
    exact signedBand_abs_le_max hg hI ((hJn 0).mono (hJI 0)) hα x hx)
  have hDom(n:ℕ):∀ᵐ x ∂volume,‖B n x‖≤ Vabs x+1:=by
    filter_upwards [hFinite] with x hx
    have H:=signedBand_abs_le_max hg (fun r hr=>hI r (hJI n hr)) (hJn n) hα x hx
    rw [Real.norm_eq_abs]
    calc
      |B n x|=|(B n x-V n x)+V n x|:=by rw [sub_add_cancel]
      _≤|B n x-V n x|+|V n x|:=abs_add_le _ _
      _≤ Vabs x+1:=by linarith [hBV n x,hδ1 n]
  have hTestConv(φ:X d→ℝ)(hφ:ContDiff ℝ 1 φ)(hK:HasCompactSupport φ)(v:X d):
      Tendsto (fun n=>∫x,B n x*fderiv ℝ φ x v ∂volume) atTop
      (𝓝 (∫x,U x*fderiv ℝ φ x v ∂volume)):=by
    have hDomI:Integrable (fun x=>‖(Vabs x+1)*fderiv ℝ φ x v‖) volume:=
      (R136.local_test_product_integrable (hVabsLoc.add (locallyIntegrable_const 1)) φ hφ hK v).norm
    have hMeas(n:ℕ):AEStronglyMeasurable (fun x=>B n x*fderiv ℝ φ x v) volume:=
      ((hKB n).continuous.mul ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const)).aestronglyMeasurable
    have hD(n:ℕ):∀ᵐ x ∂volume,‖B n x*fderiv ℝ φ x v‖≤‖(Vabs x+1)*fderiv ℝ φ x v‖:=by
      filter_upwards [hDom n] with x hx
      have hUx:0≤ Vabs x:=ENNReal.toReal_nonneg
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (add_nonneg hUx (by norm_num:0≤(1:ℝ)))]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    have hLim:∀ᵐ x ∂volume,Tendsto (fun n=>B n x*fderiv ℝ φ x v) atTop (𝓝 (U x*fderiv ℝ φ x v)):=by
      filter_upwards [hAe] with x hx
      exact hx.mul_const _
    exact tendsto_integral_of_dominated_convergence _ hMeas hDomI hD hLim
  let C₀:=C*(G.mass univ).toReal
  obtain ⟨K,hK⟩:=R136.actualGradient_of_sup_actions U hUloc (fun _=>C₀)
    (fun _=>mul_nonneg hC.le ENNReal.toReal_nonneg) (by
      intro i φ L hL hbound
      let v:=EuclideanSpace.single i (1:ℝ)
      have hv:‖v‖=1:=by simp [v]
      change ‖-(∫x,U x*fderiv ℝ φ.1 x v)‖≤ C₀*L
      rw [norm_neg]
      have hT: Tendsto (fun n=>‖∫x,B n x*fderiv ℝ φ.1 x v‖) atTop (𝓝 ‖∫x,U x*fderiv ℝ φ.1 x v‖):=
        (hTestConv φ.1 (φ.2.1.of_le (by norm_num)) φ.2.2 v).norm
      have hT':Tendsto (fun n=>L*C*((G.mass univ).toReal+ε n)) atTop (𝓝 (C₀*L)):=by
        have H:=((tendsto_const_nhds (x:=(G.mass univ).toReal)).add hεT).const_mul (L*C)
        simpa only [add_zero,C₀,mul_assoc,mul_left_comm,mul_comm] using H
      apply le_of_tendsto_of_tendsto' hT hT'
      intro n
      have H:=compact_lipschitz_test_gradient_bound (hKB n) (hBC n) φ.1 (φ.2.1.of_le (by norm_num)) φ.2.2 hL hbound v
      rw [hv,mul_one] at H
      exact H.trans ((mul_le_mul_of_nonneg_left (hBE n) hL).trans_eq (by ring)))
  refine ⟨hUloc,K,hK.trans_eq ?_⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (d:ℝ≥0∞)=ENNReal.ofReal (d:ℝ) by simp,←ENNReal.ofReal_mul (by positivity)]
  unfold C₀
  rw [show (d:ℝ)*(3*(C*(G.mass univ).toReal))=3*(d:ℝ)*C*(G.mass univ).toReal by ring,
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_toReal G.finite.ne]



/-- Actual signed ball averages depend only on the Lebesgue equivalence
class of the datum for every positive radius, not just almost everywhere. -/
theorem signedBand_ae_congr {g h:X d→ℝ}(he:g=ᵐ[(volume:Measure (X d))]h)
    {I:Set ℝ}(hI:∀r∈I,0<r)(α:ℝ):signedBand I α g=signedBand I α h:=by
  funext x
  unfold signedBand
  congr 1
  ext v
  constructor <;> rintro ⟨z,hz,rfl⟩ <;> refine ⟨z,hz,?_⟩
  all_goals
    unfold bandValue
    rw [unitAvg_eq_ballAvg _ _ (hI z.1 hz.1),unitAvg_eq_ballAvg _ _ (hI z.1 hz.1)]
    unfold R136.ballAvg
    first | rw [integral_congr_ae (ae_restrict_of_ae he)] | rw [integral_congr_ae (ae_restrict_of_ae he.symm)]

theorem actual_signed_interval_from_smooth (hd:2≤ d) {α C:ℝ}(hα:0≤α)(hC:0<C)
    {I:Set ℝ}(hI:∀r∈I,0<r)(J:ℕ→Set ℝ)(hJc:∀n,IsCompact (J n))
    (hJn:∀n,(J n).Nonempty)(hJm:Monotone J)(hJI:∀n,J n⊆I)(hCover:I⊆⋃n,J n)
    (ρ:ℕ→ℝ)(hρ:∀n,0<ρ n)(hρJ:∀n r,r∈J n→ρ n≤ r)
    (hSmooth:∀g:X d→ℝ,ContDiff ℝ 1 g→HasCompactSupport g→∀N:ℕ,
      (∫x,‖gradient (signedBand (J N) α g) x‖ ∂volume)≤ C*(∫x,‖gradient g x‖ ∂volume))
    {g:X d→ℝ}(hg:Integrable g volume)(G:R136.PolarGradient univ g):
    LocallyIntegrable (signedBand I α g) volume ∧
    ∃ K:R136.PolarGradient univ (signedBand I α g),
      K.mass univ≤ ENNReal.ofReal (3*(d:ℝ)*C)*G.mass univ:=by
  let g':=hg.1.mk g
  have hm:Measurable g':=hg.1.stronglyMeasurable_mk.measurable
  have he:g=ᵐ[(volume:Measure (X d))]g':=hg.1.ae_eq_mk
  have hi:Integrable g' volume:=hg.congr he
  rw [signedBand_ae_congr he hI α]
  exact actual_signed_interval_from_smooth_measurable hd hα hC hI J hJc hJn hJm hJI hCover ρ hρ hρJ hSmooth hm hi (R136.polarGradient_ae_congr G he)

end
end R17

end

/-! ## R17.ActualSignedHalfBands -/

@[expose] public section
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1800000

def smallExhaust (t:ℝ)(N:ℕ):Set ℝ:=Icc (t/(2:ℝ)^(N+1)) t
def largeExhaust (t:ℝ)(N:ℕ):Set ℝ:=Icc t (t*(2:ℝ)^(N+1))

lemma smallExhaust_lower_pos {t:ℝ}(ht:0<t)(N:ℕ):0<t/(2:ℝ)^(N+1):=by positivity
lemma smallExhaust_nonempty {t:ℝ}(ht:0<t)(N:ℕ):(smallExhaust t N).Nonempty:=by
  refine ⟨t,?_,le_rfl⟩
  exact (div_le_iff₀ (by positivity:0<(2:ℝ)^(N+1))).mpr
    (le_mul_of_one_le_right ht.le (one_le_pow₀ (by norm_num:1≤(2:ℝ))))
lemma smallExhaust_mono {t:ℝ}(ht:0<t):Monotone (smallExhaust t):=by
  intro n m hnm r hr
  exact ⟨(div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by omega))).trans hr.1,hr.2⟩
lemma smallExhaust_cover {t:ℝ}(ht:0<t):Ioc 0 t⊆⋃N,smallExhaust t N:=by
  intro r hr
  have H:Tendsto (fun n:ℕ=>t/(2:ℝ)^(n+1)) atTop (𝓝 0):=by
    have HH:=tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).comp (tendsto_add_atTop_nat 1))
    simpa [div_eq_mul_inv,mul_zero] using HH.const_mul t
  obtain ⟨N,hN⟩:∃N:ℕ,t/(2:ℝ)^(N+1)<r:=(H.eventually (Iio_mem_nhds hr.1)).exists
  exact mem_iUnion.mpr ⟨N,hN.le,hr.2⟩

lemma largeExhaust_nonempty {t:ℝ}(ht:0<t)(N:ℕ):(largeExhaust t N).Nonempty:=
  ⟨t,le_rfl,le_mul_of_one_le_right ht.le (one_le_pow₀ (by norm_num:1≤(2:ℝ)))⟩
lemma largeExhaust_mono {t:ℝ}(ht:0<t):Monotone (largeExhaust t):=by
  intro n m hnm r hr
  exact ⟨hr.1,hr.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num:1≤(2:ℝ)) (by omega)) ht.le)⟩
lemma largeExhaust_cover {t:ℝ}(ht:0<t):Ici t⊆⋃N,largeExhaust t N:=by
  intro r hr
  have H:Tendsto (fun n:ℕ=>(2:ℝ)^(n+1)) atTop atTop:=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:1<(2:ℝ))).comp (tendsto_add_atTop_nat 1)
  obtain ⟨N,hN⟩:∃N:ℕ,r/t≤(2:ℝ)^(N+1):=(H.eventually_ge_atTop (r/t)).exists
  exact mem_iUnion.mpr ⟨N,hr,((div_le_iff₀ ht).mp hN).trans_eq (mul_comm _ _)⟩

lemma dyadicRadius_end {s L:ℝ}(hL:0<L)(N:ℕ):
    dyadicRadius s N L N=s/L ∧ 2*dyadicRadius s N L 0=2*s*(2:ℝ)^N/L:=by
  constructor <;> unfold dyadicRadius forwardScale
  · field_simp [ne_of_gt hL]
  · simp
    ring

/-- Signed actual small (0,t] and large [t,∞) maximal bands have one
uniform global BV coefficient, for every positive cutoff t, with actual
arbitrary integrable input and no hypothesis on the signs. -/
theorem actual_signed_halfBands_BV (d:ℕ)(hd:2≤ d)(a A:ℝ)(ha:0<a)(hA:a≤ A):
    ∃C:ℝ,0<C ∧ ∀α:ℝ,a≤α→α≤ A→∀t:ℝ,0<t→∀g:X d→ℝ,Integrable g volume→
      ∀G:R136.PolarGradient univ g,∀I:Set ℝ,I=Ioc 0 t ∨ I=Ici t→
      LocallyIntegrable (signedBand I α g) volume ∧
      ∃ H:R136.PolarGradient univ (signedBand I α g),
        H.mass univ≤ ENNReal.ofReal C*G.mass univ:=by
  cases d with
  | zero=>omega
  | succ n=>
    letI:Nonempty (Fin (n+1)):=⟨⟨0,by omega⟩⟩
    let L:ℝ:=2*A+4
    have hL:0<L:=by unfold L;linarith
    obtain ⟨C,hC,H⟩:=actual_smooth_dyadic_variation n hd ha hA
    refine ⟨3*((n+1:ℕ):ℝ)*C,by positivity,?_⟩
    intro α hα hαA t ht g hg G I hI
    have hα0:0≤α:=ha.le.trans hα
    rcases hI with rfl|rfl
    · apply actual_signed_interval_from_smooth (I:=Ioc 0 t) hd hα0 hC (fun r hr=>hr.1) (smallExhaust t)
          (fun _=>isCompact_Icc) (smallExhaust_nonempty ht) (smallExhaust_mono ht)
          (fun N r hr=>⟨(smallExhaust_lower_pos ht N).trans_le hr.1,hr.2⟩)
          (smallExhaust_cover ht) (fun N=>t/(2:ℝ)^(N+1)) (smallExhaust_lower_pos ht)
          (fun _ _ hr=>hr.1) _ hg G
      intro f hf hfK N
      let s:=L*t/(2:ℝ)^(N+1)
      have hs:0<s:=by unfold s;positivity
      have HH:=H α hα hαA f hf hfK s hs N
      change (∫x,‖gradient (signedBand (Icc (dyadicRadius s N L N) (2*dyadicRadius s N L 0)) α f) x‖ ∂volume)≤ _ at HH
      rw [(dyadicRadius_end (s:=s) hL N).1,(dyadicRadius_end (s:=s) hL N).2] at HH
      have h1:s/L=t/(2:ℝ)^(N+1):=by unfold s;field_simp <;> ring
      have h2:2*s*(2:ℝ)^N/L=t:=by unfold s;rw [pow_succ];field_simp <;> ring
      rw [h1,h2] at HH
      exact HH
    · apply actual_signed_interval_from_smooth (I:=Ici t) hd hα0 hC (fun r hr=>ht.trans_le hr) (largeExhaust t)
          (fun _=>isCompact_Icc) (largeExhaust_nonempty ht) (largeExhaust_mono ht)
          (fun N r hr=>hr.1) (largeExhaust_cover ht) (fun _=>t) (fun _=>ht)
          (fun _ _ hr=>hr.1) _ hg G
      intro f hf hfK N
      let s:=L*t
      have hs:0<s:=mul_pos hL ht
      have HH:=H α hα hαA f hf hfK s hs N
      change (∫x,‖gradient (signedBand (Icc (dyadicRadius s N L N) (2*dyadicRadius s N L 0)) α f) x‖ ∂volume)≤ _ at HH
      rw [(dyadicRadius_end (s:=s) hL N).1,(dyadicRadius_end (s:=s) hL N).2] at HH
      have h1:s/L=t:=by unfold s;field_simp
      have h2:2*s*(2:ℝ)^N/L=t*(2:ℝ)^(N+1):=by unfold s;rw [pow_succ];field_simp <;> ring
      rw [h1,h2] at HH
      exact HH

end
end R17

end
