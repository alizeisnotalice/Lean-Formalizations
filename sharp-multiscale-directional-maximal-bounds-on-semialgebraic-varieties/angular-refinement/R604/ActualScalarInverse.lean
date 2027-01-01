module
public import R604.ActualAlgebraicMonotone
public import Mathlib.Analysis.Calculus.Deriv.Inverse

@[expose] public section
namespace R604
open Set Filter
open scoped Topology
noncomputable section

def scalarIntervalInverse (g:ℝ→ℝ)(a c:ℝ)(z:ℝ):ℝ:=by
  classical
  exact if h:z∈g '' Ioo a c then Classical.choose h else 0

theorem scalarIntervalInverse_spec {g:ℝ→ℝ}{a c z:ℝ}(hz:z∈g '' Ioo a c):
    scalarIntervalInverse g a c z∈Ioo a c ∧ g (scalarIntervalInverse g a c z)=z:=by
  unfold scalarIntervalInverse
  rw [dif_pos hz]
  exact Classical.choose_spec hz

theorem scalarIntervalInverse_left {g:ℝ→ℝ}{a c t:ℝ}(hInj:InjOn g (Ioo a c))(ht:t∈Ioo a c):
    scalarIntervalInverse g a c (g t)=t:=
  hInj (scalarIntervalInverse_spec (mem_image_of_mem g ht)).1 ht (scalarIntervalInverse_spec (mem_image_of_mem g ht)).2

/-- Actual open interval range of a continuous strictly monotonic
function, and continuity of its genuine selected inverse. -/
theorem actual_scalar_inverse_geometry {g:ℝ→ℝ}{a c:ℝ}
    (hC:ContinuousOn g (Ioo a c))(hMono:StrictMonoOn g (Ioo a c)∨StrictAntiOn g (Ioo a c)):
    IsOpen (g '' Ioo a c) ∧ IsPreconnected (g '' Ioo a c) ∧
    ∀z∈g '' Ioo a c,ContinuousAt (scalarIntervalInverse g a c) z:=by
  have hInj:InjOn g (Ioo a c):=hMono.elim StrictMonoOn.injOn StrictAntiOn.injOn
  have hLoc:∀t∈Ioo a c,∀ε>0,∃l r:ℝ,l∈Ioo a c∧r∈Ioo a c∧l<t∧t<r∧t-ε<l∧r<t+ε∧
      g t∈Ioo (min (g l) (g r)) (max (g l) (g r))∧
      Ioo (min (g l) (g r)) (max (g l) (g r))⊆g '' Ioo a c:=by
    intro t ht ε hε
    let l:=t-min ((t-a)/2) (ε/2)
    let r:=t+min ((c-t)/2) (ε/2)
    have hl₀:0<min ((t-a)/2) (ε/2):=lt_min (by linarith [ht.1]) (by positivity)
    have hr₀:0<min ((c-t)/2) (ε/2):=lt_min (by linarith [ht.2]) (by positivity)
    have hl:t-ε<l:=by dsimp [l];linarith [min_le_right ((t-a)/2) (ε/2)]
    have hr:r<t+ε:=by dsimp [r];linarith [min_le_right ((c-t)/2) (ε/2)]
    have hlt:l<t:=by dsimp [l];linarith
    have hrt:t<r:=by dsimp [r];linarith
    have hL:l∈Ioo a c:=⟨by dsimp [l];linarith [min_le_left ((t-a)/2) (ε/2),ht.1],hlt.trans ht.2⟩
    have hR:r∈Ioo a c:=⟨ht.1.trans hrt,by dsimp [r];linarith [min_le_left ((c-t)/2) (ε/2),ht.2]⟩
    have hI:Icc l r⊆Ioo a c:=fun u hu=>⟨hL.1.trans_le hu.1,hu.2.trans_lt hR.2⟩
    refine ⟨l,r,hL,hR,hlt,hrt,hl,hr,?_,?_⟩
    · rcases hMono with H|H
      · have h₁:=H hL ht hlt
        have h₂:=H ht hR hrt
        rw [min_eq_left (h₁.trans h₂).le,max_eq_right (h₁.trans h₂).le]
        exact ⟨h₁,h₂⟩
      · have h₁:=H hL ht hlt
        have h₂:=H ht hR hrt
        rw [min_eq_right (h₂.trans h₁).le,max_eq_left (h₂.trans h₁).le]
        exact ⟨h₂,h₁⟩
    · intro z hz
      by_cases h:g l≤g r
      · rw [min_eq_left h,max_eq_right h] at hz
        obtain ⟨u,hu,hEq⟩:=intermediate_value_Icc (hlt.trans hrt).le (hC.mono hI) ⟨hz.1.le,hz.2.le⟩
        exact ⟨u,hI hu,hEq⟩
      · rw [min_eq_right (le_of_not_ge h),max_eq_left (le_of_not_ge h)] at hz
        obtain ⟨u,hu,hEq⟩:=intermediate_value_Icc' (hlt.trans hrt).le (hC.mono hI) ⟨hz.1.le,hz.2.le⟩
        exact ⟨u,hI hu,hEq⟩
  have hOpen:IsOpen (g '' Ioo a c):=by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    obtain ⟨t,ht,rfl⟩:=hz
    obtain ⟨l,r,hL,hR,hlt,hrt,hl,hr,htG,hImg⟩:=hLoc t ht 1 (by norm_num)
    exact mem_of_superset (Ioo_mem_nhds htG.1 htG.2) hImg
  refine ⟨hOpen,isPreconnected_Ioo.image g hC,?_⟩
  intro z hz
  obtain ⟨t,ht,rfl⟩:=hz
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨l,r,hL,hR,hlt,hrt,hl,hr,htG,hImg⟩:=hLoc t ht ε hε
  let δ:=min (g t-min (g l) (g r)) (max (g l) (g r)-g t)
  have hδ:0<δ:=lt_min (sub_pos.mpr htG.1) (sub_pos.mpr htG.2)
  refine ⟨δ,hδ,?_⟩
  intro u hu
  rw [Real.dist_eq] at hu
  have hu':u∈Ioo (min (g l) (g r)) (max (g l) (g r)):=by
    have H:=abs_lt.mp hu
    exact ⟨by dsimp [δ] at H;linarith [min_le_left (g t-min (g l) (g r)) (max (g l) (g r)-g t),H.1],
      by dsimp [δ] at H;linarith [min_le_right (g t-min (g l) (g r)) (max (g l) (g r)-g t),H.2]⟩
  have hInv:=scalarIntervalInverse_spec (hImg hu')
  have hLocInv:scalarIntervalInverse g a c u∈Ioo l r:=by
    rcases hMono with H|H
    · have hLR:=H hL hR (hlt.trans hrt)
      rw [min_eq_left hLR.le,max_eq_right hLR.le] at hu'
      refine ⟨?_,?_⟩
      · by_contra! h';have H':=H.monotoneOn hInv.1 hL h';rw [hInv.2] at H';linarith [hu'.1]
      · by_contra! h';have H':=H.monotoneOn hR hInv.1 h';rw [hInv.2] at H';linarith [hu'.2]
    · have hLR:=H hL hR (hlt.trans hrt)
      rw [min_eq_right hLR.le,max_eq_left hLR.le] at hu'
      refine ⟨?_,?_⟩
      · by_contra! h';have H':=H.antitoneOn hInv.1 hL h';rw [hInv.2] at H';linarith [hu'.2]
      · by_contra! h';have H':=H.antitoneOn hR hInv.1 h';rw [hInv.2] at H';linarith [hu'.1]
  rw [scalarIntervalInverse_left hInj ht,Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith [hLocInv.1],by linarith [hLocInv.2]⟩

theorem actual_scalar_inverse_derivative {g dg:ℝ→ℝ}{a c:ℝ}
    (hg:∀t∈Ioo a c,HasDerivAt g (dg t) t)(hdg:∀t∈Ioo a c,dg t≠0)
    (hMono:StrictMonoOn g (Ioo a c)∨StrictAntiOn g (Ioo a c)):
    ∀z∈g '' Ioo a c,HasDerivAt (scalarIntervalInverse g a c) (dg (scalarIntervalInverse g a c z))⁻¹ z:=by
  have hC:ContinuousOn g (Ioo a c):=fun t ht=>(hg t ht).continuousAt.continuousWithinAt
  obtain ⟨hOpen,_,hInv⟩:=actual_scalar_inverse_geometry hC hMono
  intro z hz
  exact HasDerivAt.of_local_left_inverse (hInv z hz) (hg _ (scalarIntervalInverse_spec hz).1)
    (hdg _ (scalarIntervalInverse_spec hz).1)
    (by filter_upwards [hOpen.mem_nhds hz] with u hu;exact (scalarIntervalInverse_spec hu).2)

end
end R604
