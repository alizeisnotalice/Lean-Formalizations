module
public import R587.ActualTracialNormContinuous
@[expose] public section
noncomputable section
namespace R587
open MeasureTheory Set Filter Metric
open scoped CStarAlgebra ComplexOrder Topology
variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
variable {k:ℕ}

def closedCutoff (S:Set Circle)(n:ℕ):C(Circle,ℝ):=
  ⟨fun z=>max 0 (1-(n:ℝ)*infDist z S),continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_infDist_pt S)))⟩

theorem closedCutoff_nonneg (S:Set Circle)(n:ℕ)(z:Circle):0≤closedCutoff S n z:=le_max_left _ _

theorem closedCutoff_le_one (S:Set Circle)(n:ℕ)(z:Circle):closedCutoff S n z≤1:=by
  change max 0 (1-(n:ℝ)*infDist z S)≤1
  exact max_le (by norm_num) (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) infDist_nonneg))

theorem closedCutoff_eventually (S:Set Circle)(hS:IsClosed S)(hne:S.Nonempty)(z:Circle):
    ∀ᶠ n:ℕ in atTop,closedCutoff S n z=S.indicator (fun _=>1) z:=by
  by_cases hz:z∈S
  · exact Eventually.of_forall fun n=>by
      simp [closedCutoff,infDist_zero_of_mem hz,hz]
  have hD:0 < infDist z S:=(hS.notMem_iff_infDist_pos hne).mp hz
  have H:Tendsto (fun n:ℕ=>(n:ℝ)*infDist z S) atTop atTop:=
    tendsto_natCast_atTop_atTop.atTop_mul_const hD
  filter_upwards [H.eventually_ge_atTop 1] with n hn
  rw [indicator_of_notMem hz]
  change max 0 (1-(n:ℝ)*infDist z S)=0
  exact max_eq_left (by linarith)

def cutoffData (S:Set Circle)(n:ℕ)(f:C(Circle,A)):C(Circle,A):=
  ⟨fun z=>closedCutoff S n z•f z,(closedCutoff S n).continuous.smul f.continuous⟩

def toeplitzRestricted (S:Set Circle)(f:C(Circle,A)):CStarMatrix (Fin k) (Fin k) A:=
  ∫ z in S,toeplitzMatrixWeight z*matrixDiag (f z) ∂circleProbability

theorem toeplitzRestricted_apply (S:Set Circle)(hS:MeasurableSet S)(f:C(Circle,A))(i j:Fin k):
    toeplitzRestricted S f i j=∫z in S,circleMode ((j:ℤ)-(i:ℤ)) z•f z ∂circleProbability:=by
  unfold toeplitzRestricted
  have hI:Integrable (fun z=>toeplitzMatrixWeight (k:=k) z*matrixDiag (f z)) circleProbability:=
    continuous_integrable circleProbability _ (toeplitzMatrix_integrand_cont f)
  have H:=((matrixEntryCLM (A:=A) i j).integral_comp_comm (hI.integrableOn (s:=S))).symm
  simp only [matrixEntryCLM_apply] at H
  rw [H]
  apply integral_congr_ae
  exact ae_of_all _ fun z=>by
    dsimp only
    rw [CStarMatrix.mul_apply,Finset.sum_eq_single j]
    · simp [matrixDiag_apply,toeplitzMatrixWeight_apply]
    · intro b hb hbj;simp [matrixDiag_apply,hbj]
    · simp

theorem toeplitzMatrix_cutoff_tendsto (S:Set Circle)(hS:IsClosed S)(hne:S.Nonempty)(f:C(Circle,A)):
    Tendsto (fun n:ℕ=>toeplitzMatrix (k:=k) (cutoffData S n f)) atTop (𝓝 (toeplitzRestricted S f)):=by
  let G:=fun z=>toeplitzMatrixWeight (k:=k) (A:=A) z*matrixDiag (f z)
  have hG:Continuous G:=toeplitzMatrix_integrand_cont f
  obtain ⟨B,hB⟩:∃B:ℝ,∀z,‖G z‖≤B:=⟨‖(⟨G,hG⟩:C(Circle,CStarMatrix (Fin k) (Fin k) A))‖,
    fun z=>ContinuousMap.norm_coe_le_norm (⟨G,hG⟩:C(Circle,CStarMatrix (Fin k) (Fin k) A)) z⟩
  have hB₀:0≤B:=(norm_nonneg _).trans (hB (1:Circle))
  have hf:∀n:ℕ, (fun z=>toeplitzMatrixWeight (k:=k) z*matrixDiag (cutoffData S n f z))=
      fun z=>closedCutoff S n z•G z:=by
    intro n
    funext z
    change toeplitzMatrixWeight z*matrixDiag (closedCutoff S n z•f z)=closedCutoff S n z•G z
    have he:matrixDiag (k:=k) (closedCutoff S n z•f z)=closedCutoff S n z•matrixDiag (f z):=by
      apply CStarMatrix.ext
      intro i j
      simp only [matrixDiag_apply,CStarMatrix.smul_apply]
      split <;> simp
    rw [he,mul_smul_comm]
  simp_rw [toeplitzMatrix,hf]
  unfold toeplitzRestricted
  change Tendsto (fun n:ℕ=>∫z,closedCutoff S n z•G z ∂circleProbability) atTop
    (𝓝 (∫ z in S,G z ∂circleProbability))
  rw [←integral_indicator hS.measurableSet]
  apply tendsto_integral_of_dominated_convergence (fun _=>B)
  · intro n;exact ((closedCutoff S n).continuous.smul hG).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun z=>by
      change ‖((closedCutoff S n z:ℝ):ℂ)•G z‖≤B
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (closedCutoff_nonneg S n z)]
      exact (mul_le_mul_of_nonneg_right (closedCutoff_le_one S n z) (norm_nonneg _)).trans (by simpa using hB z)
  · exact ae_of_all _ fun z=>by
      have H:=closedCutoff_eventually S hS hne z
      apply tendsto_const_nhds.congr'
      filter_upwards [H] with n hn
      rw [hn]
      by_cases hz:z∈S <;> simp [hz]

theorem cutoffData_moment_tendsto (τ:ComplexTracialState A)(S:Set Circle)(hS:IsClosed S)(hne:S.Nonempty)
    (f:C(Circle,A)){p:ℝ}(hp:0<p):
    Tendsto (fun n:ℕ=>∫ z,freeMoment τ.realTrace (star (cutoffData S n f z)*cutoffData S n f z) (p/2) ∂circleProbability)
      atTop (𝓝 (∫ z in S,freeMoment τ.realTrace (star (f z)*f z) (p/2) ∂circleProbability)):=by
  let g:=fun z=>freeMoment τ.realTrace (star (f z)*f z) (p/2)
  have hg:Continuous g:=(freeMoment_square_continuous τ (by positivity:0<p/2)).comp f.continuous
  have hg₀:∀z,0≤g z:=fun z=>freeMoment_nonneg τ.realTrace (star_mul_self_nonneg _) (by positivity)
  obtain ⟨B,hB⟩:∃B:ℝ,∀z,‖g z‖≤B:=⟨‖(⟨g,hg⟩:C(Circle,ℝ))‖,fun z=>ContinuousMap.norm_coe_le_norm (⟨g,hg⟩:C(Circle,ℝ)) z⟩
  have he:∀n z,freeMoment τ.realTrace (star (cutoffData S n f z)*cutoffData S n f z) (p/2)=
      (closedCutoff S n z)^p*g z:=fun n z=>freeMoment_square_smul τ.realTrace (f z) hp (closedCutoff_nonneg S n z)
  simp_rw [he]
  change Tendsto (fun n:ℕ=>∫z,(closedCutoff S n z)^p*g z ∂circleProbability) atTop
    (𝓝 (∫ z in S,g z ∂circleProbability))
  rw [←integral_indicator hS.measurableSet]
  apply tendsto_integral_of_dominated_convergence (fun _=>B)
  · intro n
    exact (((Real.continuous_rpow_const hp.le).comp (closedCutoff S n).continuous).mul hg).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    exact ae_of_all _ fun z=>by
      have h: (closedCutoff S n z)^p≤1:=by
        simpa using Real.rpow_le_rpow (closedCutoff_nonneg S n z) (closedCutoff_le_one S n z) hp.le
      rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (closedCutoff_nonneg S n z) _)]
      exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans (by simpa using hB z)
  · exact ae_of_all _ fun z=>by
      have H:=closedCutoff_eventually S hS hne z
      apply tendsto_const_nhds.congr'
      filter_upwards [H] with n hn
      rw [hn]
      by_cases hz:z∈S <;> simp [hz,Real.zero_rpow hp.ne']

theorem actual_restricted_toeplitz_contraction (τ:ComplexTracialState A)(hk:0<k)
    (S:Set Circle)(hS:IsClosed S)(hne:S.Nonempty)(f:C(Circle,A)){p:ℝ}(hp:1<p):
    freeTracialNorm (matrixTracialState τ hk).realTrace (toeplitzRestricted S f) p≤
      (∫ z in S,freeMoment τ.realTrace (star (f z)*f z) (p/2) ∂circleProbability)^(1/p):=by
  have hp₀:0<p:=by linarith
  have hL:= (freeTracialNorm_continuous (matrixTracialState τ hk) hp₀).tendsto _ |>.comp (toeplitzMatrix_cutoff_tendsto S hS hne f (k:=k))
  have hR:=(Real.continuous_rpow_const (by positivity:0≤1/p)).tendsto _ |>.comp (cutoffData_moment_tendsto τ S hS hne f hp₀)
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun n=>actual_continuous_toeplitz_contraction τ hk (cutoffData S n f) hp)

end R587
