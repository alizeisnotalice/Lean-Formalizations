module
public import R532.ActualCFJLZDyadicSelection
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Order

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal

/-- A literal tube label contains its actual center and intercept;
the phase slope is attached to its physical frequency center. -/
def tubeCandidates {α:Type*}(key:α→ℕ)(intercept:α→ℝ)(i:ℕ)(x R:ℝ):Set α :=
  {t|key t=i ∧ |x-intercept t|≤R}

theorem tubeCandidates_finite {α:Type*}(key:α→ℕ)(intercept:α→ℝ){s:ℝ}(hs:0<s)
    (hsep:∀t u, key t=key u→t≠u→s≤|intercept t-intercept u|)
    (i:ℕ)(x R:ℝ)(hR:0≤R):
    (tubeCandidates key intercept i x R).Finite := by
  let f:=fun t=>axisKey (x-R) s (intercept t)
  have hmap:MapsTo f (tubeCandidates key intercept i x R) (Set.Icc 0 (axisKey (x-R) s (x+R))):=by
    intro t ht
    have h:=abs_le.mp ht.2
    have h₁:x-R ≤ intercept t:=by linarith
    have h₂:intercept t≤x+R:=by linarith
    refine ⟨?_,axisKey_mono _ hs h₂⟩
    have HH:=axisKey_mono (x-R) hs h₁
    simpa [f,axisKey] using HH
  have hinj:InjOn f (tubeCandidates key intercept i x R):=by
    intro t ht u hu hf
    by_contra hne
    have hh:=hsep t u (ht.1.trans hu.1.symm) hne
    have h1:intercept t∈Ico (x-R+(f t:ℝ)*s) (x-R+(f t:ℝ)*s+s):=
      (axisKey_eq_iff hs _ _ _).mp rfl
    have h2:intercept u∈Ico (x-R+(f t:ℝ)*s) (x-R+(f t:ℝ)*s+s):=
      (axisKey_eq_iff hs _ _ _).mp hf.symm
    have hlt:|intercept t-intercept u|<s:=abs_lt.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
    exact (not_lt_of_ge hh) hlt
  exact (Set.finite_Icc _ _).of_injOn hmap hinj

def tubeCandidateList {α:Type*}(key:α→ℕ)(intercept:α→ℝ){s:ℝ}(hs:0<s)
    (hsep:∀t u,key t=key u→t≠u→s≤|intercept t-intercept u|)
    (i:ℕ)(x R:ℝ)(hR:0≤R):Finset α:=
  (tubeCandidates_finite key intercept hs hsep i x R hR).toFinset

theorem tubeCandidateList_mem {α:Type*}(key:α→ℕ)(intercept:α→ℝ){s:ℝ}(hs:0<s)
    (hsep:∀t u,key t=key u→t≠u→s≤|intercept t-intercept u|)
    (i:ℕ)(x R:ℝ)(hR:0≤R)(t:α):
    t∈tubeCandidateList key intercept hs hsep i x R hR ↔
      key t=i ∧ |x-intercept t|≤R :=
  Set.Finite.mem_toFinset _

theorem tubeCandidateList_card {α:Type*}(key:α→ℕ)(intercept:α→ℝ){s:ℝ}(hs:0<s)
    (hsep:∀t u,key t=key u→t≠u→s≤|intercept t-intercept u|)
    (i:ℕ)(x R:ℝ)(hR:0≤R):
    ((tubeCandidateList key intercept hs hsep i x R hR).card:ℝ) ≤ 2*R/s+1 :=by
  let S:=tubeCandidateList key intercept hs hsep i x R hR
  let f:=fun t=>axisKey (x-R) s (intercept t)
  let D:=Finset.Icc (0:ℤ) (axisKey (x-R) s (x+R))
  have hmap:∀t∈S,f t∈D:=by
    intro t ht
    have h: key t=i ∧ |x-intercept t|≤R:=(tubeCandidateList_mem key intercept hs hsep i x R hR t).mp ht
    have hh:=abs_le.mp h.2
    have h₁:x-R ≤ intercept t:=by linarith
    have h₂:intercept t≤x+R:=by linarith
    apply Finset.mem_Icc.mpr
    refine ⟨?_,axisKey_mono _ hs h₂⟩
    have H:=axisKey_mono (x-R) hs h₁
    simpa [axisKey,f] using H
  have hinj:∀t∈S,∀u∈S,f t=f u→t=u:=by
    intro t ht u hu hf
    by_contra hne
    have ht': key t=i:=(tubeCandidateList_mem key intercept hs hsep i x R hR t).mp ht |>.1
    have hu': key u=i:=(tubeCandidateList_mem key intercept hs hsep i x R hR u).mp hu |>.1
    have hh:=hsep t u (ht'.trans hu'.symm) hne
    have h1:intercept t∈Ico (x-R+(f t:ℝ)*s) (x-R+(f t:ℝ)*s+s):=(axisKey_eq_iff hs _ _ _).mp rfl
    have h2:intercept u∈Ico (x-R+(f t:ℝ)*s) (x-R+(f t:ℝ)*s+s):=(axisKey_eq_iff hs _ _ _).mp hf.symm
    exact (not_lt_of_ge hh) (abs_lt.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩)
  have hCard:S.card≤D.card:=Finset.card_le_card_of_injOn f hmap hinj
  apply (show (S.card:ℝ)≤D.card by exact_mod_cast hCard).trans
  have hF:axisKey (x-R) s (x+R)=⌊2*R/s⌋:=by
    unfold axisKey
    congr 1
    ring
  unfold D
  rw [hF,Int.card_Icc]
  have hFloor: (0:ℤ)≤⌊2*R/s⌋:=Int.floor_nonneg.mpr (by positivity)
  rw [Int.sub_zero,←Int.cast_natCast,Int.toNat_of_nonneg (by omega :0≤⌊2*R/s⌋+1),Int.cast_add,Int.cast_one]
  exact add_le_add (Int.floor_le _) le_rfl

/-- Heaviest tube in the actual finite set of candidates, with the
H^{-20} residual retained explicitly. -/
theorem tube_heaviest {α:Type*}(key:α→ℕ)(intercept p:α→ℝ)
    {s:ℝ}(hs:0<s)(hsep:∀t u,key t=key u→t≠u→s≤|intercept t-intercept u|)
    (hp:∀t,0≤p t)(i:ℕ)(x R:ℝ)(hR:0≤R){a err:ℝ}(ha:err<a)
    (hdom:a≤(∑t∈tubeCandidateList key intercept hs hsep i x R hR,p t)+err):
    ∃t, key t=i ∧ |x-intercept t|≤R ∧
      a-err≤(2*R/s+1)*p t :=by
  let S:=tubeCandidateList key intercept hs hsep i x R hR
  have hNe:S.Nonempty:=by
    by_contra! h
    change S=∅ at h
    change a≤(∑t∈S,p t)+err at hdom
    rw [h,Finset.sum_empty,zero_add] at hdom
    exact (not_le_of_gt ha) hdom
  obtain ⟨t,ht,hmax⟩:=Finset.exists_max_image S p hNe
  have ht':key t=i ∧ |x-intercept t|≤R:=(tubeCandidateList_mem key intercept hs hsep i x R hR t).mp ht
  refine ⟨t,ht'.1,ht'.2,?_⟩
  have hh:∑u∈S,p u ≤ (S.card:ℝ)*p t:=by
    calc
      _≤∑u∈S,p t:=Finset.sum_le_sum hmax
      _=_:=by simp
  have H:=hh.trans (mul_le_mul_of_nonneg_right (tubeCandidateList_card key intercept hs hsep i x R hR) (hp t))
  change a≤(∑u∈S,p u)+err at hdom
  linarith

end R532.CFJLZSelection
