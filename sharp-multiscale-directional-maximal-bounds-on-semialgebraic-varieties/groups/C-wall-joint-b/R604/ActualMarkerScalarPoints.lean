module
public import R604.ActualPreparedCurveLog
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
namespace R604
open Set MeasureTheory Metric
noncomputable section

def markerPointConstant:ℕ→ℝ
  | 0 => 1
  | j+1 => 8*4^j*markerPointConstant j

theorem markerPointConstant_pos (j:ℕ):0<markerPointConstant j:=by
  induction j with
  |zero=>norm_num [markerPointConstant]
  |succ j ih=>rw [markerPointConstant];positivity

/-- Quantitative iterated mean value: instead of the manuscript's
explicit paired grid, recursively split any subinterval into its
first and last quarters. Each derivative order has a genuinely
bounded witness point, separated at the previous order. -/
theorem marker_scalar_bounded_points (b:ℕ) (f w:ℕ→ℝ→ℝ)
    (hC:∀j≤b,ContinuousOn (f j) (Icc (-1:ℝ) 1))
    (hder:∀j<b,∀x∈Ioo (-1:ℝ) 1,HasDerivAt (f j) (w j x*f (j+1) x) x)
    (hW:∀j<b,∀x∈Ioo (-1:ℝ) 1,1/2≤w j x)
    {L R A:ℝ} (hA:0≤A) (hSub:Icc L R⊆Icc (-1:ℝ) 1)
    (hF:∀x∈Icc L R,|f 0 x|≤A):
    ∀j≤b,∀u v:ℝ,u<v→Icc u v⊆Icc L R→
      ∃x∈Icc u v,|f j x|≤markerPointConstant j*A/(v-u)^j:=by
  intro j
  induction j with
  |zero=>
    intro hj u v huv hI
    refine ⟨u,⟨le_rfl,huv.le⟩,?_⟩
    simpa [markerPointConstant] using hF u (hI ⟨le_rfl,huv.le⟩)
  |succ j ih=>
    intro hj u v huv hI
    let l:=u+(v-u)/4
    let r:=v-(v-u)/4
    have hl:u<l:=by dsimp [l];linarith
    have hr:r<v:=by dsimp [r];linarith
    have hlv:l≤v:=by dsimp [l];linarith
    have hru:u≤r:=by dsimp [r];linarith
    obtain ⟨x,hx,hxB⟩:=ih (by omega) u l hl ((Icc_subset_Icc le_rfl hlv).trans hI)
    obtain ⟨y,hy,hyB⟩:=ih (by omega) r v hr ((Icc_subset_Icc hru le_rfl).trans hI)
    have hsep:(v-u)/2≤y-x:=by dsimp [l,r] at hx hy;linarith [hx.2,hy.1]
    have hxy:x<y:=by linarith
    have hI':Icc x y⊆Icc u v:=Icc_subset_Icc hx.1 hy.2
    have hInner:Ioo x y⊆Ioo (-1:ℝ) 1:=by
      have hx':=hSub (hI (hI' ⟨le_rfl,hxy.le⟩))
      have hy':=hSub (hI (hI' ⟨hxy.le,le_rfl⟩))
      exact Ioo_subset_Ioo hx'.1 hy'.2
    obtain ⟨z,hz,hzD⟩:=exists_hasDerivAt_eq_slope (f j) (fun x=>w j x*f (j+1) x) hxy
      ((hC j (by omega)).mono (hI'.trans (hI.trans hSub))) (fun x hx=>hder j (by omega) x (hInner hx))
    refine ⟨z,hI' ⟨hz.1.le,hz.2.le⟩,?_⟩
    have hlEq:l-u=(v-u)/4:=by dsimp [l];ring
    have hrEq:v-r=(v-u)/4:=by dsimp [r];ring
    rw [hlEq] at hxB
    rw [hrEq] at hyB
    have hDw:1/2≤w j z:=hW j (by omega) z (hInner hz)
    have hwpos:0<w j z:=by linarith
    have hDabs:w j z*|f (j+1) z|=|f j y-f j x|/(y-x):=by
      have H:=congrArg abs hzD
      simpa only [abs_mul,abs_of_pos hwpos,abs_div,abs_of_pos (sub_pos.mpr hxy)] using H
    have hB:0≤markerPointConstant j*A/((v-u)/4)^j:=by positivity [markerPointConstant_pos j]
    have H1:|f j y-f j x|≤2*(markerPointConstant j*A/((v-u)/4)^j):=by
      have H:=abs_sub_le (f j y) (0:ℝ) (f j x)
      rw [sub_zero,zero_sub,abs_neg] at H
      exact H.trans (by linarith)
    have H2:|f (j+1) z|≤8*(markerPointConstant j*A/((v-u)/4)^j)/(v-u):=by
      have h1:(1/2:ℝ)*|f (j+1) z|≤w j z*|f (j+1) z|:=mul_le_mul_of_nonneg_right hDw (abs_nonneg _)
      have h2:w j z*|f (j+1) z|≤2*(markerPointConstant j*A/((v-u)/4)^j)/((v-u)/2):=by
        rw [hDabs]
        exact div_le_div₀ (by positivity) H1 (by linarith) hsep
      have h3:2*(markerPointConstant j*A/((v-u)/4)^j)/((v-u)/2)=
        4*(markerPointConstant j*A/((v-u)/4)^j)/(v-u) :=by field_simp <;> ring
      rw [h3] at h2
      rw [show 8*(markerPointConstant j*A/((v-u)/4)^j)/(v-u)=2*(4*(markerPointConstant j*A/((v-u)/4)^j)/(v-u)) by ring]
      linarith only [h1,h2]
    apply H2.trans_eq
    rw [markerPointConstant,pow_succ,div_pow]
    field_simp
    <;> ring

end
end R604
