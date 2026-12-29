module
public import Mathlib
@[expose] public section
namespace R532
open Set Filter Metric MeasureTheory
open scoped Classical Topology ENNReal NNReal BigOperators
noncomputable section

/-- Two-slope cone. The lower envelope is taken on the actual normalized scale
interval, not over hypothetical affine decompositions. -/
def rwBranchCone (s u z : ℝ) : ℝ := max (s*z) (u*z)

theorem rwBranchCone_right {s u z : ℝ} (h : s ≤ u) (hz : 0 ≤ z) :
    rwBranchCone s u z = u*z :=
  max_eq_right (mul_le_mul_of_nonneg_right h hz)

theorem rwBranchCone_left {s u z : ℝ} (h : s ≤ u) (hz : z ≤ 0) :
    rwBranchCone s u z = s*z :=
  max_eq_left (mul_le_mul_of_nonpos_right h hz)

theorem rwBranchCone_add (s u x y : ℝ) :
    rwBranchCone s u (x+y) ≤ rwBranchCone s u x+rwBranchCone s u y:=by
  unfold rwBranchCone
  apply max_le
  · linarith [le_max_left (s*x) (u*x),le_max_left (s*y) (u*y)]
  · linarith [le_max_right (s*x) (u*x),le_max_right (s*y) (u*y)]

def rwBranchEnvelope (s u : ℝ) (f : ℝ→ℝ) (x : ℝ) : ℝ :=
  sInf ((fun y=>f y+rwBranchCone s u (x-y)) '' Icc (0:ℝ) 1)

theorem rwBranchEnvelope_attained {s u:ℝ}{f:ℝ→ℝ}
    (hf:ContinuousOn f (Icc (0:ℝ) 1)) (x:ℝ) :
    ∃ y∈Icc (0:ℝ) 1,
      rwBranchEnvelope s u f x=f y+rwBranchCone s u (x-y) :=by
  have hc:Continuous (fun y:ℝ=>rwBranchCone s u (x-y)):=by
    unfold rwBranchCone
    fun_prop
  have hK: IsCompact ((fun y=>f y+rwBranchCone s u (x-y)) '' Icc (0:ℝ) 1):=
    isCompact_Icc.image_of_continuousOn (hf.add hc.continuousOn)
  have hN: (((fun y=>f y+rwBranchCone s u (x-y)) '' Icc (0:ℝ) 1):Set ℝ).Nonempty:=
    (Set.nonempty_Icc.mpr (by norm_num: (0:ℝ) ≤ 1)).image _
  rcases hK.sInf_mem hN with ⟨y,hy,hE⟩
  exact ⟨y,hy,hE.symm⟩

theorem rwBranchEnvelope_le_cone {s u:ℝ}{f:ℝ→ℝ}
    (hf:ContinuousOn f (Icc (0:ℝ) 1)) (x:ℝ) {y:ℝ} (hy:y∈Icc (0:ℝ) 1) :
    rwBranchEnvelope s u f x ≤ f y+rwBranchCone s u (x-y):=by
  have hc:Continuous (fun y:ℝ=>rwBranchCone s u (x-y)):=by
    unfold rwBranchCone
    fun_prop
  have hK: IsCompact ((fun y=>f y+rwBranchCone s u (x-y)) '' Icc (0:ℝ) 1):=
    isCompact_Icc.image_of_continuousOn (hf.add hc.continuousOn)
  exact csInf_le hK.bddBelow ⟨y,hy,rfl⟩

theorem rwBranchEnvelope_le {s u:ℝ}{f:ℝ→ℝ}
    (hf:ContinuousOn f (Icc (0:ℝ) 1)) {x:ℝ} (hx:x∈Icc (0:ℝ) 1) :
    rwBranchEnvelope s u f x ≤ f x:=by
  simpa [rwBranchCone] using rwBranchEnvelope_le_cone (s:=s) (u:=u) hf x hx

theorem rwBranchEnvelope_difference {s u:ℝ}{f:ℝ→ℝ}
    (hf:ContinuousOn f (Icc (0:ℝ) 1)) (x y:ℝ) :
    rwBranchEnvelope s u f x-rwBranchEnvelope s u f y ≤ rwBranchCone s u (x-y):=by
  obtain ⟨z,hz,hE⟩:=rwBranchEnvelope_attained (s:=s) (u:=u) hf y
  have H:=rwBranchEnvelope_le_cone (s:=s) (u:=u) hf x hz
  have H':=rwBranchCone_add s u (x-y) (y-z)
  rw [show (x-y)+(y-z)=x-z by ring] at H'
  linarith

theorem rwBranchEnvelope_slope {s u:ℝ}{f:ℝ→ℝ}
    (hsu:s ≤ u)(hf:ContinuousOn f (Icc (0:ℝ) 1)) {x y:ℝ}(hxy:x ≤ y) :
    s*(y-x) ≤ rwBranchEnvelope s u f y-rwBranchEnvelope s u f x ∧
    rwBranchEnvelope s u f y-rwBranchEnvelope s u f x ≤ u*(y-x):=by
  have H:=rwBranchEnvelope_difference (s:=s) (u:=u) hf x y
  have H':=rwBranchEnvelope_difference (s:=s) (u:=u) hf y x
  rw [rwBranchCone_left hsu (sub_nonpos.mpr hxy)] at H
  rw [rwBranchCone_right hsu (sub_nonneg.mpr hxy)] at H'
  constructor <;> linarith

theorem rwBranchEnvelope_lipschitz {s u:ℝ}{f:ℝ→ℝ}
    (hs:0 ≤ s)(hsu:s ≤ u)(hu:u ≤ 2)(hf:ContinuousOn f (Icc (0:ℝ) 1)) :
    LipschitzWith 2 (rwBranchEnvelope s u f):=by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq,Real.dist_eq]
  have H (a b:ℝ)(hab:a ≤ b): |rwBranchEnvelope s u f b-rwBranchEnvelope s u f a| ≤ 2*(b-a):=by
    obtain ⟨h₁,h₂⟩:=rwBranchEnvelope_slope hsu hf hab
    rw [abs_of_nonneg (le_trans (mul_nonneg hs (sub_nonneg.mpr hab)) h₁)]
    exact h₂.trans (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hab))
  change |rwBranchEnvelope s u f x-rwBranchEnvelope s u f y| ≤ 2*|x-y|
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)];exact H y x h
  · rw [abs_sub_comm (rwBranchEnvelope s u f x),abs_of_nonpos (sub_nonpos.mpr h)]
    convert H x y h using 1 <;> ring

/-- Any minimizing anchor is a genuine contact of the lower envelope. -/
theorem rwBranchEnvelope_anchor_contact {s u:ℝ}{f:ℝ→ℝ}
    (hf:ContinuousOn f (Icc (0:ℝ) 1)) {x y:ℝ}(hy:y∈Icc (0:ℝ) 1)
    (hE:rwBranchEnvelope s u f x=f y+rwBranchCone s u (x-y)) :
    rwBranchEnvelope s u f y=f y:=by
  apply le_antisymm (rwBranchEnvelope_le hf hy)
  have H:=rwBranchEnvelope_difference (s:=s) (u:=u) hf x y
  linarith

def rwBranchContacts (s u:ℝ) (f:ℝ→ℝ):Set ℝ :=
  Icc 0 1 ∩ {x | rwBranchEnvelope s u f x=f x}

theorem rwBranchContacts_compact {s u:ℝ}{f:ℝ→ℝ}
    (hs:0 ≤ s)(hsu:s ≤ u)(hu:u ≤ 2)(hf:Continuous f) :
    IsCompact (rwBranchContacts s u f) :=
  isCompact_Icc.inter_right (isClosed_eq
    (rwBranchEnvelope_lipschitz hs hsu hu hf.continuousOn).continuous hf)

theorem rwBranchContacts_nonempty {s u:ℝ}{f:ℝ→ℝ} (hf:ContinuousOn f (Icc (0:ℝ) 1)):
    (rwBranchContacts s u f).Nonempty:=by
  obtain ⟨y,hy,hE⟩:=rwBranchEnvelope_attained (s:=s) (u:=u) hf 0
  exact ⟨y,hy,rwBranchEnvelope_anchor_contact hf hy hE⟩

theorem rwBranchContacts_near_ends {s t u e:ℝ}{f:ℝ→ℝ}
    (hst:s<t)(htu:t<u)(hf:ContinuousOn f (Icc (0:ℝ) 1))
    (h0:f 0=0)(hlo:∀x∈Icc (0:ℝ) 1,t*x-e ≤ f x)(hhi:f 1 ≤ t+e):
    (∃ a∈rwBranchContacts s u f,a ≤ e/(t-s)) ∧
    ∃ b∈rwBranchContacts s u f,1-2*e/(u-t) ≤ b:=by
  obtain ⟨a,ha,hA⟩:=rwBranchEnvelope_attained (s:=s) (u:=u) hf 0
  obtain ⟨b,hb,hB⟩:=rwBranchEnvelope_attained (s:=s) (u:=u) hf 1
  have hC0:=rwBranchEnvelope_le (s:=s) (u:=u) hf (by norm_num : (0:ℝ)∈Icc 0 1)
  have hC1:=rwBranchEnvelope_le (s:=s) (u:=u) hf (by norm_num : (1:ℝ)∈Icc 0 1)
  refine ⟨⟨a,⟨ha,rwBranchEnvelope_anchor_contact hf ha hA⟩,?_⟩,
    ⟨b,⟨hb,rwBranchEnvelope_anchor_contact hf hb hB⟩,?_⟩⟩
  · rw [le_div_iff₀ (sub_pos.mpr hst)]
    rw [hA,rwBranchCone_left (hst.trans htu).le (by linarith [ha.1]),h0] at hC0
    linarith [hlo a ha]
  · have hb':(1-b)*(u-t) ≤ 2*e:=by
      rw [hB,rwBranchCone_right (hst.trans htu).le (sub_nonneg.mpr hb.2)] at hC1
      linarith [hlo b hb]
    have := (le_div_iff₀ (sub_pos.mpr htu)).2 hb'
    linarith

/-- On a contact-free interval bounded by contacts, the actual function
dominates both-slope tent from below (the lower envelope equals the tent). -/
theorem rwBranchContacts_tent {s u:ℝ}{f:ℝ→ℝ}
    (hsu:s ≤ u)(hf:ContinuousOn f (Icc (0:ℝ) 1))
    {a b:ℝ}(ha:a∈rwBranchContacts s u f)(hb:b∈rwBranchContacts s u f)
    (hab:a ≤ b)(hgap:Disjoint (Ioo a b) (rwBranchContacts s u f))
    {x:ℝ}(hx:x∈Icc a b):
    min (f a+u*(x-a)) (f b-s*(b-x)) ≤ f x:=by
  obtain ⟨y,hy,hE⟩:=rwBranchEnvelope_attained (s:=s) (u:=u) hf x
  have hy':y∈rwBranchContacts s u f:=⟨hy,rwBranchEnvelope_anchor_contact hf hy hE⟩
  have hx':x∈Icc (0:ℝ) 1:=⟨ha.1.1.trans hx.1,hx.2.trans hb.1.2⟩
  have hle:=rwBranchEnvelope_le (s:=s) (u:=u) hf hx'
  have hna:¬(a<y∧y<b):=fun h=>Set.disjoint_left.mp hgap h hy'
  rcases le_or_gt y a with hya|hya
  · have hE' :=rwBranchEnvelope_le_cone (s:=s) (u:=u) hf a hy
    rw [ha.2,rwBranchCone_right hsu (sub_nonneg.mpr hya)] at hE'
    rw [hE,rwBranchCone_right hsu (sub_nonneg.mpr (hya.trans hx.1))] at hle
    exact (min_le_left _ _).trans (by linarith)
  · have hby:b ≤ y:=le_of_not_gt (fun h=>hna ⟨hya,h⟩)
    have hE' :=rwBranchEnvelope_le_cone (s:=s) (u:=u) hf b hy
    rw [hb.2,rwBranchCone_left hsu (sub_nonpos.mpr hby)] at hE'
    rw [hE,rwBranchCone_left hsu (sub_nonpos.mpr (hx.2.trans hby))] at hle
    exact (min_le_right _ _).trans (by linarith)

end
end R532
