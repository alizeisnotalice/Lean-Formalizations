module
public import R532.ShortInteriorHighFactorBudget

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorHighCut (u:ℝ):ℝ:=1-glideCutoff u

theorem shortInteriorHighCut_smooth:ContDiff ℝ ∞ shortInteriorHighCut:=contDiff_const.sub glideCutoff_smooth

theorem shortInteriorHighCut_bounds (u:ℝ):0≤shortInteriorHighCut u ∧ shortInteriorHighCut u≤1:=by
  unfold shortInteriorHighCut
  constructor <;> linarith [(glideCutoff_bounds u).1,(glideCutoff_bounds u).2]

theorem shortInteriorHighCut_one {u:ℝ}(hu:2≤u):shortInteriorHighCut u=1:=by
  unfold shortInteriorHighCut
  rw [glideCutoff_zero (hu.trans (le_abs_self _)),sub_zero]

theorem shortInteriorHighCut_zero {u:ℝ}(hu:0≤u)(hu':u≤1):shortInteriorHighCut u=0:=by
  unfold shortInteriorHighCut
  rw [glideCutoff_one (by rwa [abs_of_nonneg hu]),sub_self]

theorem shortInteriorHighCut_deriv_bounds:
    ∃C>0,∀u≥1, |deriv shortInteriorHighCut u|≤C*u⁻¹^2 ∧
      |deriv (deriv shortInteriorHighCut) u|≤C*u⁻¹^3:=by
  let K:=Icc (1:ℝ) 2
  let f:=shortInteriorHighCut
  have hf:ContDiff ℝ ∞ f:=shortInteriorHighCut_smooth
  have hD:ContDiff ℝ ∞ (deriv f):=hf.deriv'
  have hDD:ContDiff ℝ ∞ (deriv (deriv f)):=hD.deriv'
  obtain ⟨C,hC⟩:=isCompact_Icc.bddAbove_image (K:=K) (f:=fun u=>|deriv f u|+|deriv (deriv f) u|)
    ((hD.continuous.abs.add hDD.continuous.abs).continuousOn)
  let D:=max 1 C
  have hD0:0<D:=zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨8*D,by positivity,?_⟩
  intro u hu
  have hu0:0<u:=by linarith
  by_cases h:u≤2
  · have H:|deriv f u|+|deriv (deriv f) u|≤D:=(hC (mem_image_of_mem _ (show u∈K from ⟨hu,h⟩))).trans (le_max_right _ _)
    have h1:|deriv f u|≤D:=by linarith [abs_nonneg (deriv (deriv f) u)]
    have h2:|deriv (deriv f) u|≤D:=by linarith [abs_nonneg (deriv f u)]
    have hu2:(u⁻¹)^2≥(1/2:ℝ)^2:=pow_le_pow_left₀ (by norm_num) (by exact (le_inv_comm₀ (by norm_num:0<(1/2:ℝ)) hu0).2 (by norm_num;exact h)) _
    have hu3:(u⁻¹)^3≥(1/2:ℝ)^3:=pow_le_pow_left₀ (by norm_num) (by exact (le_inv_comm₀ (by norm_num:0<(1/2:ℝ)) hu0).2 (by norm_num;exact h)) _
    change |deriv f u|≤_ ∧ |deriv (deriv f) u|≤_
    constructor
    · exact h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hu2 hD0.le])
    · exact h2.trans (by nlinarith [mul_le_mul_of_nonneg_left hu3 hD0.le])
  · have H:f=ᶠ[𝓝 u] fun _:ℝ=>1:=(eventually_gt_nhds (lt_of_not_ge h)).mono (fun y hy=>shortInteriorHighCut_one hy.le)
    have h1:deriv f u=0:=by rw [H.deriv_eq,deriv_const]
    have H':deriv f=ᶠ[𝓝 u] fun _:ℝ=>0:=(eventually_gt_nhds (lt_of_not_ge h)).mono (fun y hy=>by
      have hh:f=ᶠ[𝓝 y] fun _:ℝ=>1:=(eventually_gt_nhds hy).mono (fun z hz=>shortInteriorHighCut_one hz.le)
      rw [hh.deriv_eq,deriv_const])
    have h2:deriv (deriv f) u=0:=by rw [H'.deriv_eq,deriv_const]
    change |deriv f u|≤_ ∧ |deriv (deriv f) u|≤_
    rw [h1,h2,abs_zero]
    exact ⟨by positivity,by positivity⟩

def shortInteriorHighCorrection (s s₀ A u:ℝ):ℝ:=
    shortInteriorHighCut u*shortInteriorBesselCorrection s s₀ A u

theorem shortInteriorHighCorrection_smooth (s s₀ A:ℝ):ContDiffOn ℝ ∞ (shortInteriorHighCorrection s s₀ A) (Ioi 0):=
  shortInteriorHighCut_smooth.contDiffOn.mul (shortInteriorBesselCorrection_smooth s s₀ A)

theorem shortInteriorHighCorrection_deriv (s s₀ A:ℝ){u:ℝ}(hu:0<u):
    deriv (shortInteriorHighCorrection s s₀ A) u=
      deriv shortInteriorHighCut u*shortInteriorBesselCorrection s s₀ A u+
      shortInteriorHighCut u*deriv (shortInteriorBesselCorrection s s₀ A) u:=by
  have hB:=(((shortInteriorBesselCorrection_smooth s s₀ A).differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  exact ((shortInteriorHighCut_smooth.differentiable (by simp) u).hasDerivAt.mul hB).deriv

theorem shortInteriorHighCorrection_deriv2 (s s₀ A:ℝ){u:ℝ}(hu:0<u):
    deriv (deriv (shortInteriorHighCorrection s s₀ A)) u=
      deriv (deriv shortInteriorHighCut) u*shortInteriorBesselCorrection s s₀ A u+
      2*deriv shortInteriorHighCut u*deriv (shortInteriorBesselCorrection s s₀ A) u+
      shortInteriorHighCut u*deriv (deriv (shortInteriorBesselCorrection s s₀ A)) u:=by
  let f:=shortInteriorHighCut
  let g:=shortInteriorBesselCorrection s s₀ A
  have hG:=shortInteriorBesselCorrection_smooth s s₀ A
  have hf:ContDiff ℝ ∞ f:=shortInteriorHighCut_smooth
  have hf':ContDiff ℝ ∞ (deriv f):=hf.deriv'
  have hg':ContDiffOn ℝ ∞ (deriv g) (Ioi 0):=hG.deriv_of_isOpen isOpen_Ioi (by simp)
  have hDg:HasDerivAt g (deriv g u) u:=((hG.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hDg':HasDerivAt (deriv g) (deriv (deriv g) u) u:=((hg'.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have hE:deriv (shortInteriorHighCorrection s s₀ A)=ᶠ[𝓝 u] fun y=>deriv f y*g y+f y*deriv g y:=
    (eventually_gt_nhds hu).mono (fun y hy=>shortInteriorHighCorrection_deriv s s₀ A hy)
  rw [hE.deriv_eq]
  have H:=(((hf'.differentiable (by simp) u).hasDerivAt.mul hDg).add
    ((hf.differentiable (by simp) u).hasDerivAt.mul hDg')).deriv
  change deriv (fun y=>deriv f y*g y+f y*deriv g y) u=_ at H
  rw [H]
  change _=deriv (deriv f) u*g u+2*deriv f u*deriv g u+f u*deriv (deriv g) u
  ring

theorem shortInteriorHighCorrection_bounds (s s₀:ℝ):
    ∃C>0,∀A≥1,∀u≥1,|shortInteriorHighCorrection s s₀ A u|≤C ∧
      |deriv (shortInteriorHighCorrection s s₀ A) u|≤C*u⁻¹^2 ∧
      |deriv (deriv (shortInteriorHighCorrection s s₀ A)) u|≤C*u⁻¹^3:=by
  obtain ⟨B,hB,hBb⟩:=shortInteriorBesselCorrection_bounds s s₀
  obtain ⟨D,hD,hDb⟩:=shortInteriorHighCut_deriv_bounds
  let C:=3*D*B+3*B+B+1
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro A hA u hu
  have hu0:0<u:=by linarith
  have HB:=hBb A hA u hu
  have HD:=hDb u hu
  have hCut:=shortInteriorHighCut_bounds u
  have hI: u⁻¹^4≤u⁻¹^3:=by rw [show u⁻¹^4=u⁻¹^3*u⁻¹ by ring];exact mul_le_of_le_one_right (by positivity) ((inv_le_one₀ hu0).2 hu)
  have hC1:B≤C:=by unfold C;nlinarith [mul_nonneg hD.le hB.le]
  have hC2:D*B+B≤C:=by unfold C;nlinarith [mul_nonneg hD.le hB.le]
  have hC3:3*D*B+3*B≤C:=by unfold C;linarith
  refine ⟨?_,?_ ,?_⟩
  · rw [shortInteriorHighCorrection,abs_mul,abs_of_nonneg hCut.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hCut.2).trans (HB.1.trans hC1)
  · rw [shortInteriorHighCorrection_deriv _ _ _ hu0]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg hCut.1]
    calc
      _≤(D*u⁻¹^2)*B+1*(B*u⁻¹^2):=add_le_add
        (mul_le_mul HD.1 HB.1 (abs_nonneg _) (by positivity)) (mul_le_mul hCut.2 HB.2.1 (abs_nonneg _) zero_le_one)
      _=(D*B+B)*u⁻¹^2:=by ring
      _≤_:=mul_le_mul_of_nonneg_right hC2 (by positivity)
  · rw [shortInteriorHighCorrection_deriv2 _ _ _ hu0]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    simp only [abs_mul,abs_of_nonneg hCut.1,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    calc
      _≤D*u⁻¹^3*B+2*(D*u⁻¹^2)*(B*u⁻¹^2)+1*(3*B*u⁻¹^3):=add_le_add
        (add_le_add (mul_le_mul HD.2 HB.1 (abs_nonneg _) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left HD.1 (by norm_num)) HB.2.1 (abs_nonneg _) (by positivity)))
        (mul_le_mul hCut.2 HB.2.2 (abs_nonneg _) zero_le_one)
      _=D*B*u⁻¹^3+2*D*B*u⁻¹^4+3*B*u⁻¹^3:=by ring
      _≤D*B*u⁻¹^3+2*D*B*u⁻¹^3+3*B*u⁻¹^3:=by gcongr
      _=(3*D*B+3*B)*u⁻¹^3:=by ring
      _≤_:=mul_le_mul_of_nonneg_right hC3 (by positivity)

end
end R532
