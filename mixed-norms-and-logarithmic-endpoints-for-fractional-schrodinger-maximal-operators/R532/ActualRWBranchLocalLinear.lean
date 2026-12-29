module
public import R532.ActualRWBranchGaps

@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

def rwBranchSlope (f:ℝ→ℝ) (a b:ℝ):ℝ:=(f b-f a)/(b-a)

def rwBranchLinear (f:ℝ→ℝ) (ε a b:ℝ):Prop :=
  ∀ z∈Icc a b, |f z-f a-rwBranchSlope f a b*(z-a)| ≤ ε*(b-a)

def rwBranchTent (f:ℝ→ℝ) (s u ε a b:ℝ):Prop :=
  (∀ z∈Icc a b, f a+rwBranchSlope f a b*(z-a)-ε*(b-a) ≤ f z) ∧
  ∀ z∈Icc a b,min (f a+u*(z-a)) (f b-s*(b-z))-ε*(b-a) ≤ f z

theorem rwBranchContact_slope {s u:ℝ}{f:ℝ→ℝ}
    (hsu:s ≤ u) (hf:ContinuousOn f (Icc (0:ℝ) 1)) {a b:ℝ}
    (ha:a∈rwBranchContacts s u f) (hb:b∈rwBranchContacts s u f) (hab:a < b):
    s ≤ rwBranchSlope f a b ∧ rwBranchSlope f a b ≤ u:=by
  obtain ⟨h1,h2⟩:=rwBranchEnvelope_slope hsu hf hab.le
  rw [ha.2,hb.2] at h1 h2
  unfold rwBranchSlope
  exact ⟨(le_div_iff₀ (sub_pos.mpr hab)).2 h1,(div_le_iff₀ (sub_pos.mpr hab)).2 h2⟩

theorem rwBranchGap_tent {s u:ℝ}{f:ℝ→ℝ}
    (hsu:s ≤ u) (hf:ContinuousOn f (Icc (0:ℝ) 1)) {p:ℝ×ℝ}
    (hp:rwBranchGap (rwBranchContacts s u f) p):
    s ≤ rwBranchSlope f p.1 p.2 ∧ rwBranchSlope f p.1 p.2 ≤ u ∧
    rwBranchTent f s u 0 p.1 p.2:=by
  obtain ⟨h1,h2⟩:=rwBranchContact_slope hsu hf hp.2.1 hp.2.2.1 hp.1
  refine ⟨h1,h2,?_,?_⟩
  · intro z hz
    have H:=rwBranchContacts_tent hsu hf hp.2.1 hp.2.2.1 hp.1.le hp.2.2.2 hz
    have hEq:rwBranchSlope f p.1 p.2*(p.2-p.1)=f p.2-f p.1:=by
      unfold rwBranchSlope;field_simp [sub_ne_zero.mpr hp.1.ne']
    simp only [zero_mul,sub_zero]
    apply le_trans _ H
    apply le_min
    · linarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hz.1)]
    · have H2:=mul_le_mul_of_nonneg_right h1 (sub_nonneg.mpr hz.2)
      nlinarith only [hEq,H2]
  · intro z hz
    simpa using rwBranchContacts_tent hsu hf hp.2.1 hp.2.2.1 hp.1.le hp.2.2.2 hz

/-- At any differentiability contact, arbitrarily short centered intervals
are truly near affine, with slope in a slightly enlarged interval. -/
theorem rwBranchContact_local_linear {s u e η:ℝ}{f:ℝ→ℝ}
    (hsu:s ≤ u) (he:0 < e) (hη:0 < η)
    (hf:ContinuousOn f (Icc (0:ℝ) 1)) {x d:ℝ}
    (hx:x∈rwBranchContacts s u f) (hx0:0 < x) (hx1:x < 1) (hd:HasDerivAt f d x):
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r < r₀ → Icc (x-r) (x+r)⊆Icc 0 1 ∧
      s-η ≤ rwBranchSlope f (x-r) (x+r) ∧ rwBranchSlope f (x-r) (x+r) ≤ u+η ∧
      rwBranchLinear f e (x-r) (x+r):=by
  let k:=min (e/4) (η/4)
  have hk:0 < k:=lt_min (by positivity) (by positivity)
  have hke:k ≤ e/4:=min_le_left _ _
  have hkη:k ≤ η/4:=min_le_right _ _
  have H:=hd.isLittleO.def hk
  obtain ⟨δ,hδ,hD⟩:=Metric.eventually_nhds_iff.mp H
  let r₀:=min δ (min x (1-x))
  have hr₀:0 < r₀:=lt_min hδ (lt_min hx0 (by linarith))
  refine ⟨r₀,hr₀,?_⟩
  intro r hr hr'
  have hrδ:r < δ:=hr'.trans_le (min_le_left _ _)
  have hrx:r < x:=hr'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr1:r < 1-x:=hr'.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hSub:Icc (x-r) (x+r)⊆Icc 0 1:=fun z hz=>⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hErr:∀z∈Icc (x-r) (x+r),|f z-f x-d*(z-x)| ≤ k*r:=by
    intro z hz
    have hz':|z-x| ≤ r:=abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have H':=hD (y:=z) (by rw [Real.dist_eq];exact hz'.trans_lt hrδ)
    simp only [Real.norm_eq_abs,smul_eq_mul] at H'
    rw [mul_comm (z-x) d] at H'
    exact H'.trans (mul_le_mul_of_nonneg_left hz' hk.le)
  have hA:=abs_le.mp (hErr (x-r) (by constructor <;> linarith))
  have hB:=abs_le.mp (hErr (x+r) (by constructor <;> linarith))
  have hgA:=rwBranchEnvelope_slope hsu hf (show x-r ≤ x by linarith)
  have hgB:=rwBranchEnvelope_slope hsu hf (show x ≤ x+r by linarith)
  have hEA:=rwBranchEnvelope_le (s:=s) (u:=u) hf (hSub (show x-r∈Icc (x-r) (x+r) by constructor <;> linarith))
  have hEB:=rwBranchEnvelope_le (s:=s) (u:=u) hf (hSub (show x+r∈Icc (x-r) (x+r) by constructor <;> linarith))
  have hs':s*r ≤ f (x+r)-f x:=by rw [hx.2] at hgB; nlinarith only [hgB.1,hEB]
  have hu':f x-u*r ≤ f (x-r):=by rw [hx.2] at hgA; nlinarith only [hgA.2,hEA]
  have hdlo:s-k ≤ d:=by
    by_contra! hh
    have hn:=mul_lt_mul_of_pos_right hh hr
    nlinarith only [hn,hs',hB.2]
  have hdhi:d ≤ u+k:=by
    by_contra! hh
    have hn:=mul_lt_mul_of_pos_right hh hr
    nlinarith only [hn,hu',hA.2]
  let S:=rwBranchSlope f (x-r) (x+r)
  have hS:S*(2*r)=f (x+r)-f (x-r):=by
    unfold S rwBranchSlope
    rw [show x+r-(x-r)=2*r by ring,div_mul_cancel₀ _ (by positivity)]
  have hSDlo:d-k ≤ S:=by
    by_contra! hh
    have hn:=mul_lt_mul_of_pos_right hh (show 0 < 2*r by positivity)
    nlinarith only [hS,hn,hA.2,hB.1]
  have hSDhi:S ≤ d+k:=by
    by_contra! hh
    have hn:=mul_lt_mul_of_pos_right hh (show 0 < 2*r by positivity)
    nlinarith only [hS,hn,hA.1,hB.2]
  refine ⟨hSub,by change s-η ≤ S; linarith,by change S ≤ u+η; linarith,?_⟩
  intro z hz
  have hC:=abs_le.mp (hErr z hz)
  have hZ1:0 ≤ z-(x-r):=sub_nonneg.mpr hz.1
  have hZ2:z-(x-r) ≤ 2*r:=by linarith [hz.2]
  have hP1:=mul_le_mul_of_nonneg_right (show -k ≤ d-S by linarith) hZ1
  have hP2:=mul_le_mul_of_nonneg_right (show d-S ≤ k by linarith) hZ1
  have hP3:=mul_le_mul_of_nonneg_left hZ2 hk.le
  have hP4:=mul_le_mul_of_nonneg_right hke hr.le
  change |f z-f (x-r)-S*(z-(x-r))| ≤ e*(x+r-(x-r))
  apply abs_le.mpr
  constructor <;> nlinarith only [hC.1,hC.2,hA.1,hA.2,hP1,hP2,hP3,hP4]

end
end R532
