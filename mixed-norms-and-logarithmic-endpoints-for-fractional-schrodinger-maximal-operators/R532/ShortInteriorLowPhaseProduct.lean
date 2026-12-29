module
public import R532.ShortInteriorLowCutoff

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

theorem shortInterior_complex_product_deriv {f g:ℝ→ℂ}(hf:ContDiffOn ℝ ∞ f (Ioi 0))(hg:ContDiffOn ℝ ∞ g (Ioi 0)) {u:ℝ}(hu:0<u):
    deriv (fun y=>f y*g y) u=deriv f u*g u+f u*deriv g u:=
    ((((hf.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt).mul
    (((hg.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt)).deriv

theorem shortInterior_complex_product_deriv2 {f g:ℝ→ℂ}(hf:ContDiffOn ℝ ∞ f (Ioi 0))(hg:ContDiffOn ℝ ∞ g (Ioi 0)) {u:ℝ}(hu:0<u):
    deriv (deriv (fun y=>f y*g y)) u=deriv (deriv f) u*g u+2*deriv f u*deriv g u+f u*deriv (deriv g) u:=by
  have hf':ContDiffOn ℝ ∞ (deriv f) (Ioi 0):=hf.deriv_of_isOpen isOpen_Ioi (by simp)
  have hg':ContDiffOn ℝ ∞ (deriv g) (Ioi 0):=hg.deriv_of_isOpen isOpen_Ioi (by simp)
  have hE:deriv (fun y=>f y*g y)=ᶠ[𝓝 u] fun y=>deriv f y*g y+f y*deriv g y:=(eventually_gt_nhds hu).mono (fun y hy=>shortInterior_complex_product_deriv hf hg hy)
  rw [hE.deriv_eq]
  have h1:HasDerivAt f (deriv f u) u:=((hf.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have h2:HasDerivAt g (deriv g u) u:=((hg.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have h3:HasDerivAt (deriv f) (deriv (deriv f) u) u:=((hf'.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have h4:HasDerivAt (deriv g) (deriv (deriv g) u) u:=((hg'.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt
  have H:=((h3.mul h2).add (h1.mul h4)).deriv
  change deriv (fun y=>deriv f y*g y+f y*deriv g y) u=_ at H
  rw [H];ring

theorem shortInterior_ofReal_deriv {f:ℝ→ℝ}(hf:ContDiffOn ℝ ∞ f (Ioi 0)) {u:ℝ}(hu:0<u):
    deriv (fun y=>(f y:ℂ)) u=((deriv f u:ℝ):ℂ):=
  (((hf.differentiableOn (by simp) u hu).differentiableAt (isOpen_Ioi.mem_nhds hu)).hasDerivAt.ofReal_comp).deriv

theorem shortInterior_ofReal_deriv2 {f:ℝ→ℝ}(hf:ContDiffOn ℝ ∞ f (Ioi 0)) {u:ℝ}(hu:0<u):
    deriv (deriv (fun y=>(f y:ℂ))) u=((deriv (deriv f) u:ℝ):ℂ):=by
  have hd:ContDiffOn ℝ ∞ (deriv f) (Ioi 0):=hf.deriv_of_isOpen isOpen_Ioi (by simp)
  have hE:deriv (fun y=>(f y:ℂ))=ᶠ[𝓝 u] fun y=>((deriv f y:ℝ):ℂ):=(eventually_gt_nhds hu).mono (fun y hy=>shortInterior_ofReal_deriv hf hy)
  rw [hE.deriv_eq,shortInterior_ofReal_deriv hd hu]

def shortInteriorLowPhaseCut (α A t u:ℝ):ℂ:=(shortInteriorLowCutoff A u:ℂ)*shortInteriorLowPhase α t u

theorem shortInteriorLowPhaseCut_smooth (α A t:ℝ):ContDiffOn ℝ ∞ (shortInteriorLowPhaseCut α A t) (Ioi 0):=
  ((Complex.ofRealCLM.contDiff.comp (shortInteriorLowCutoff_smooth A)).contDiffOn).mul (shortInteriorLowPhase_smooth α t)

theorem shortInteriorLowPhaseCut_zero {A u:ℝ}(hA:0<A)(hu:2*A≤u)(α t:ℝ):shortInteriorLowPhaseCut α A t u=0:=by
  unfold shortInteriorLowPhaseCut shortInteriorLowCutoff
  rw [glideCutoff_zero (by rw [abs_of_nonneg (div_nonneg (show 0≤u by nlinarith) hA.le)];exact (le_div_iff₀ hA).2 hu),Complex.ofReal_zero,zero_mul]

theorem shortInteriorLowPhaseCut_jets {α:ℝ}(hα:0<α):∃C>0,∀A>0,∀t,|t|≤A^(-α)→∀u>0,u≤2*A→
    ‖shortInteriorLowPhaseCut α A t u‖≤1 ∧ u*‖deriv (shortInteriorLowPhaseCut α A t) u‖≤C*(u/A)^α ∧
    u^2*‖deriv (deriv (shortInteriorLowPhaseCut α A t)) u‖≤C*(u/A)^α:=by
  obtain ⟨B,hB,hb⟩:=shortInteriorLowCutoff_jets hα
  obtain ⟨C,hC,hc⟩:=shortInteriorLowPhase_jets hα
  let K:=B+C+2*B*C*2^α+1
  have hK:0<K:=by unfold K;positivity
  refine ⟨K,hK,?_⟩
  intro A hA t ht u hu huA
  let f:=shortInteriorLowCutoff A
  let g:=shortInteriorLowPhase α t
  let m:=shortInteriorLowPhaseCut α A t
  let d:=(u/A)^α
  have hd:0<d:=by unfold d;positivity
  have hd2:d≤2^α:=Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hA).2 (by linarith)) hα.le
  have hF:=hb A hA u hu huA
  have hG:=hc A hA t ht u hu huA
  have hgn:‖g u‖=1:=shortInteriorLowPhase_norm _ _ _
  have hfs:ContDiffOn ℝ ∞ f (Ioi 0):=(shortInteriorLowCutoff_smooth _).contDiffOn
  have hf:ContDiffOn ℝ ∞ (fun u=>(f u:ℂ)) (Ioi 0):=Complex.ofRealCLM.contDiff.comp_contDiffOn hfs
  have hg:=shortInteriorLowPhase_smooth α t
  have h1:deriv m u=((deriv f u:ℝ):ℂ)*g u+(f u:ℂ)*deriv g u:=by
    change deriv (fun u=>(f u:ℂ)*g u) u=_
    rw [shortInterior_complex_product_deriv hf hg hu,shortInterior_ofReal_deriv hfs hu]
  have h2:deriv (deriv m) u=((deriv (deriv f) u:ℝ):ℂ)*g u+2*((deriv f u:ℝ):ℂ)*deriv g u+(f u:ℂ)*deriv (deriv g) u:=by
    change deriv (deriv (fun u=>(f u:ℂ)*g u)) u=_
    rw [shortInterior_complex_product_deriv2 hf hg hu,shortInterior_ofReal_deriv hfs hu,shortInterior_ofReal_deriv2 hfs hu]
  refine ⟨?_,?_,?_⟩
  · unfold shortInteriorLowPhaseCut;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,shortInteriorLowPhase_norm,mul_one];exact hF.1
  · change u*‖deriv m u‖≤K*d
    rw [h1]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hu.le).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,hgn,mul_one,mul_add]
    calc
      _=u* |deriv f u|+|f u| *(u*‖deriv g u‖):=by ring
      _≤B*d+1*(C*d):=add_le_add hF.2.1 (mul_le_mul hF.1 hG.1 (by positivity) (by norm_num))
      _≤_:=by unfold K;nlinarith [mul_nonneg (show 0≤2*B*C*2^α by positivity) hd.le]
  · change u^2*‖deriv (deriv m) u‖≤K*d
    rw [h2]
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) (sq_nonneg _)).trans ?_
    rw [norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,hgn,mul_one,Complex.norm_ofNat]
    calc
      _=u^2* |deriv (deriv f) u|+2*(u* |deriv f u|)*(u*‖deriv g u‖)+|f u| *(u^2*‖deriv (deriv g) u‖):=by ring
      _≤B*d+2*(B*d)*(C*d)+1*(C*d):=add_le_add (add_le_add hF.2.2 (mul_le_mul (mul_le_mul_of_nonneg_left hF.2.1 (by norm_num)) hG.1 (by positivity) (by positivity))) (mul_le_mul hF.1 hG.2 (by positivity) (by norm_num))
      _≤_:=by unfold K;nlinarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd2 hd.le) (show 0≤2*B*C by positivity)]

end
end R532
