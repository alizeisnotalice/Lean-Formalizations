module
public import R545.ActualVectorJets

@[expose] public section
namespace R545.Actual
open MeasureTheory Set Metric R543.Actual R543.GroupedConvolution
open scoped ENNReal NNReal Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000

/-- Ordered coordinate words of lengths 1,...,k. They are literal
iterated directional derivatives in the standard coordinates. -/
abbrev CoordWord (d k:ℕ):=Σl:Fin k,Fin (l.val+1)→Fin d
def wordDirections {d k:ℕ}(hd:0<d) (w:CoordWord d k) (j:ℕ):EVec d:=
  EuclideanSpace.basisFun (Fin d) ℝ
    (if hj:j<w.1.val+1 then w.2 ⟨j,hj⟩ else ⟨0,hd⟩)

theorem wordDirections_unit {d k:ℕ}(hd:0<d) (w:CoordWord d k) (j:ℕ):
    ‖wordDirections hd w j‖=1:=(EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.norm_eq_one _

def coordJet {d n k:ℕ}(F:EVec d→EVec n) (hd:0<d) (w:CoordWord d k) (x:EVec d):EVec n:=
  vectorJet F (wordDirections hd w) (w.1.val+1) x

def finiteJetSpanning {d n k:ℕ}(F:EVec d→EVec n) (hd:0<d) (K:Set (EVec d)):Prop:=
  ∀x∈K,Submodule.span ℝ (range (fun w:CoordWord d k=>coordJet F hd w x))=⊤

theorem actual_jet_normal_exists {d n k:ℕ}(F:EVec d→EVec n) (hd:0<d)
    (K:Set (EVec d)) (hSpan:finiteJetSpanning (k:=k) F hd K)
    (x:EVec d) (hx:x∈K) (θ:EVec n) (hθ:‖θ‖=1):
    ∃w:CoordWord d k,0 < |⟪θ,coordJet F hd w x⟫|:=by
  by_contra! h
  have hzero (w:CoordWord d k):⟪θ,coordJet F hd w x⟫=0:=
    abs_eq_zero.mp (le_antisymm (h w) (abs_nonneg _))
  have hall (y:EVec n) (hy:y∈Submodule.span ℝ (range (fun w:CoordWord d k=>coordJet F hd w x))):
      ⟪θ,y⟫=0:=by
    refine Submodule.span_induction (p:=fun y _=>⟪θ,y⟫=0) ?_ (by simp) ?_ ?_ hy
    · rintro y ⟨w,rfl⟩;exact hzero w
    · intro u v hu hv hu' hv';simp[inner_add_right,hu',hv']
    · intro a u hu hu';simp[real_inner_smul_right,hu']
  have hz:=hall θ (by rw[hSpan x hx];trivial)
  rw[real_inner_self_eq_norm_sq,hθ] at hz
  norm_num at hz

theorem coordJet_continuousOn {d n k:ℕ}(F:EVec d→EVec n) (hd:0<d)
    {U:Set (EVec d)}(hU:IsOpen U) (hF:ContDiffOn ℝ k F U) (w:CoordWord d k):
    ContinuousOn (coordJet F hd w) U:=
  (vectorJet_contDiffOn F _ hU hF (w.1.val+1) 0 (by omega)).continuousOn

def jetNormalSum {d n k:ℕ}(F:EVec d→EVec n) (hd:0<d) (z:EVec d×EVec n):ℝ:=
  ∑w:CoordWord d k,|⟪z.2,coordJet F hd w z.1⟫|

theorem jetNormalSum_continuousOn {d n k:ℕ}(F:EVec d→EVec n) (hd:0<d)
    {U:Set (EVec d)}(hU:IsOpen U) (hF:ContDiffOn ℝ k F U):
    ContinuousOn (jetNormalSum (k:=k) F hd) (U×ˢ (univ:Set (EVec n))):=by
  unfold jetNormalSum
  apply continuousOn_finsetSum
  intro w _
  let S:=U×ˢ(univ:Set (EVec n))
  have h1:ContinuousOn (fun z:EVec d×EVec n=>coordJet F hd w z.1) S:=
    (coordJet_continuousOn F hd hU hF w).comp continuous_fst.continuousOn
      (fun z hz=>(show z.1∈U ∧ z.2∈(univ:Set (EVec n)) from hz).1)
  exact (continuous_snd.continuousOn.inner h1).abs

/-- Uniform spanning lower bound from the actual compact support and
actual C^k jets, not from an added quantitative spanning hypothesis. -/
theorem actual_compact_jet_lower {d n k:ℕ}(F:EVec d→EVec n) (hd:0<d) (hn:0<n) (hk:0<k)
    (K U:Set (EVec d)) (hK:IsCompact K) (hKn:K.Nonempty) (hU:IsOpen U) (hKU:K⊆U)
    (hF:ContDiffOn ℝ k F U) (hSpan:finiteJetSpanning (k:=k) F hd K):
    ∃m>0,∀x∈K,∀θ:EVec n,‖θ‖=1→∃w:CoordWord d k,m≤|⟪θ,coordJet F hd w x⟫|:=by
  let S:=K×ˢsphere (0:EVec n) 1
  have hS:IsCompact S:=hK.prod (isCompact_sphere _ _)
  have hSn:S.Nonempty:=hKn.prod ⟨EuclideanSpace.basisFun (Fin n) ℝ ⟨0,hn⟩,
    by simp[mem_sphere,dist_zero_right]⟩
  have hCont:ContinuousOn (jetNormalSum (k:=k) F hd) S:=
    (jetNormalSum_continuousOn F hd hU hF).mono (fun x hx=>⟨hKU hx.1,mem_univ _⟩)
  obtain ⟨z,hz,hMin⟩:=hS.exists_isMinOn hSn hCont
  have hθ:‖z.2‖=1:=by simpa[mem_sphere,dist_zero_right] using hz.2
  obtain ⟨w,hw⟩:=actual_jet_normal_exists F hd K hSpan z.1 hz.1 z.2 hθ
  have hpos:0<jetNormalSum (k:=k) F hd z:=by
    unfold jetNormalSum
    exact hw.trans_le (Finset.single_le_sum (f:=fun j:CoordWord d k=>|⟪z.2,coordJet F hd j z.1⟫|) (fun j _=>abs_nonneg _) (Finset.mem_univ w))
  let M:ℕ:=Fintype.card (CoordWord d k)
  have hM:0<(M:ℝ):=by
    exact_mod_cast (Fintype.card_pos_iff.mpr (⟨w⟩:Nonempty (CoordWord d k)))
  let m:=jetNormalSum (k:=k) F hd z/(M:ℝ)
  refine ⟨m,by dsimp[m];positivity,fun x hx θ hθ=>?_⟩
  have hm:jetNormalSum (k:=k) F hd z≤jetNormalSum (k:=k) F hd (x,θ):=
    hMin ⟨hx,by simpa[mem_sphere,dist_zero_right] using hθ⟩
  by_contra! hh
  have hsum:jetNormalSum (k:=k) F hd (x,θ)<(M:ℝ)*m:=by
    unfold jetNormalSum
    have h:∑w:CoordWord d k,|⟪θ,coordJet F hd w x⟫|<∑_:CoordWord d k,m:=
      Finset.sum_lt_sum_of_nonempty ⟨w,Finset.mem_univ w⟩ (fun w _=>hh w)
    simpa[M,Finset.sum_const,nsmul_eq_mul] using h
  have he:(M:ℝ)*m=jetNormalSum (k:=k) F hd z:=by dsimp[m];field_simp[hM.ne']
  rw[he] at hsum
  exact not_lt_of_ge hm hsum

theorem vectorJet_tail {d n:ℕ}(F:EVec d→EVec n) (e:ℕ→EVec d) (l:ℕ):
    vectorJet (vectorJet F e 1) (fun j=>e (j+1)) l=vectorJet F e (l+1):=by
  induction l with
  | zero => rfl
  | succ l ih =>
    change (fun x=>fderiv ℝ (vectorJet (vectorJet F e 1) (fun j=>e (j+1)) l) x (e (l+1)))=
      (fun x=>fderiv ℝ (vectorJet F e (l+1)) x (e (l+1)))
    rw[ih]

end
end R545.Actual
