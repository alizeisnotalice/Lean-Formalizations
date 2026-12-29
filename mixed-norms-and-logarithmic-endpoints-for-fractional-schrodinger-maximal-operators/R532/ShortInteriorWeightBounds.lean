module
public import R532.ShortInteriorWeightJets

@[expose] public section
namespace R532
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology ContDiff
noncomputable section
set_option maxHeartbeats 4000000

def shortInteriorWeightScale (s γ N:ℝ):ℝ:=if 1≤N then N^(-s)*shortInteriorLog N^(-γ) else 1

theorem shortInteriorWeightScale_pos (s γ N:ℝ):0<shortInteriorWeightScale s γ N:=by
  unfold shortInteriorWeightScale;split
  · positivity [shortInteriorLog_pos N,show 0<N by linarith]
  · norm_num

theorem shortInteriorWeightJets_positive (s γ:ℝ):∃C>0,∀N>0,∀y∈Icc (1/2:ℝ) 2,
    |shortInteriorWeight s γ (N*y)|≤C*shortInteriorWeightScale s γ N ∧
    |deriv (fun z=>shortInteriorWeight s γ (N*z)) y|≤C*shortInteriorWeightScale s γ N ∧
    |deriv (deriv (fun z=>shortInteriorWeight s γ (N*z))) y|≤C*shortInteriorWeightScale s γ N:=by
  let f:=shortInteriorWeight s γ
  let D:=|s|+|γ|
  let E:=2* |s|+5* |γ|
  obtain ⟨M,hM⟩:=isCompact_Icc.bddAbove_image (K:=Icc 0 2) (f:=f) (shortInteriorWeight_smooth s γ).continuous.continuousOn
  let B:=max 1 (max M (4^|s|  *4^|γ|))
  have hB:0<B:=zero_lt_one.trans_le (le_max_left _ _)
  let C:=B*(1+2*D+4*(D^2+D+E))
  have hD:0≤D:=by unfold D;positivity
  have hE:0≤E:=by unfold E;positivity
  have hC:0<C:=by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro N hN y hy
  have hy0:0<y:=by have :=hy.1;norm_num at this;linarith
  have hx:0<N*y:=mul_pos hN hy0
  let W:=shortInteriorWeightScale s γ N
  have hW:0<W:=shortInteriorWeightScale_pos _ _ _
  have hf0:0<f (N*y):=shortInteriorWeight_pos _ _ _
  have hfB:f (N*y)≤B*W:=by
    unfold W shortInteriorWeightScale;split
    · rename_i hN1
      have H:=shortInteriorWeight_compare hN1 (x:=N*y) (by rw [abs_of_pos hx];constructor <;> nlinarith [hy.1,hy.2]) s γ
      exact H.2.trans (mul_le_mul_of_nonneg_right ((le_max_right M _).trans (le_max_right 1 _)) (by positivity [actualLogLevel_pos 1 N]))
    · rename_i hN1
      have hh:N*y∈Icc (0:ℝ) 2:=⟨hx.le,by nlinarith [hy.2, show N<1 from lt_of_not_ge hN1]⟩
      simpa only [mul_one] using (hM (mem_image_of_mem _ hh)).trans ((le_max_left M _).trans (le_max_right 1 _))
  have h1 (z:ℝ):deriv (fun z=>f (N*z)) z=N*deriv f (N*z):=by
    have H:=(((shortInteriorWeight_smooth s γ).differentiable (by simp) (N*z)).hasDerivAt.comp z ((hasDerivAt_id z).const_mul N)).deriv
    change deriv (fun z=>f (N*z)) z=_ at H
    simpa [mul_comm] using H
  have h2:deriv (deriv (fun z=>f (N*z))) y=N^2*deriv (deriv f) (N*y):=by
    rw [funext h1]
    have hfd:ContDiff ℝ ∞ (deriv f):=(shortInteriorWeight_smooth s γ).deriv'
    have H:=((hfd.differentiable (by simp) (N*y)).hasDerivAt.comp y ((hasDerivAt_id y).const_mul N)).const_mul N
    have HH:=H.deriv
    change deriv (fun x=>N*deriv f (N*x)) y=_ at HH
    rw [HH];ring
  have hSl:=shortInteriorWeightSlope_bound hx s γ
  have hL1:y*deriv (fun z=>f (N*z)) y=f (N*y)*shortInteriorWeightSlope s γ (N*y):=by
    rw [h1,←mul_assoc,show y*N=N*y by ring]
    exact shortInteriorWeight_deriv hx s γ
  have hL2:y^2*deriv (deriv (fun z=>f (N*z))) y=f (N*y)*((shortInteriorWeightSlope s γ (N*y))^2-shortInteriorWeightSlope s γ (N*y)+N*y*deriv (shortInteriorWeightSlope s γ) (N*y)):=by
    rw [h2,←mul_assoc,show y^2*N^2=(N*y)^2 by ring]
    exact shortInteriorWeight_deriv2 hx s γ
  have hF1:y* |deriv (fun z=>f (N*z)) y|≤B*W*D:=by
    calc
      _=|y*deriv (fun z=>f (N*z)) y|:=by rw [abs_mul,abs_of_pos hy0]
      _≤_:=by rw [hL1,abs_mul,abs_of_pos hf0];exact mul_le_mul hfB hSl.1 (abs_nonneg _) (by positivity)
  have hQ:|(shortInteriorWeightSlope s γ (N*y))^2-shortInteriorWeightSlope s γ (N*y)+N*y*deriv (shortInteriorWeightSlope s γ) (N*y)|≤D^2+D+E:=by
    refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_of_nonneg (sq_nonneg _),abs_mul,abs_of_pos hx]
    have HH:=pow_le_pow_left₀ (abs_nonneg _) hSl.1 2
    rw [sq_abs] at HH
    linarith [hSl.1,hSl.2]
  have hF2:y^2* |deriv (deriv (fun z=>f (N*z))) y|≤B*W*(D^2+D+E):=by
    calc
      _=|y^2*deriv (deriv (fun z=>f (N*z))) y|:=by rw [abs_mul,abs_of_nonneg (sq_nonneg y)]
      _≤_:=by rw [hL2,abs_mul,abs_of_pos hf0];exact mul_le_mul hfB hQ (abs_nonneg _) (by positivity)
  change |f (N*y)|≤C*W ∧ |deriv (fun z=>f (N*z)) y|≤C*W ∧ |deriv (deriv (fun z=>f (N*z))) y|≤C*W
  rw [abs_of_pos hf0]
  have h0: B*W≤C*W:=by unfold C;nlinarith
  have h3:(1/2:ℝ)* |deriv (fun z=>f (N*z)) y|≤B*W*D:=(mul_le_mul_of_nonneg_right hy.1 (abs_nonneg _)).trans hF1
  have h4:(1/4:ℝ)* |deriv (deriv (fun z=>f (N*z))) y|≤B*W*(D^2+D+E):=by
    refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)).trans hF2
    nlinarith [hy.1]
  exact ⟨hfB.trans h0,by unfold C;nlinarith,by unfold C;nlinarith⟩

end
end R532
