module
public import R587.OriginalScopePhysicalPrerequisites
public import R587.ActualTracialGNSNormTest
@[expose] public section
noncomputable section
namespace R587
open Set Filter UniformSpace Completion CStarMatrix
open scoped Topology CStarAlgebra ComplexOrder ComplexInnerProductSpace
universe u
variable {H:Type u}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]
variable {k:ℕ}
attribute [local instance] originalScopeFactTwo

theorem completed2Entry_on_matrix {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
    (τ:ComplexTracialState A)(hk:0<k)(i j:Fin k)(X:CStarMatrix (Fin k) (Fin k) A):
    completed2Entry τ hk i j ((show Core2 (matrixTracialState τ hk) from X):Complete2 (matrixTracialState τ hk))=
      ((show Core2 τ from X i j):Complete2 τ):=by
  let x:Core2 (matrixTracialState τ hk):=X
  change (core2Entry τ hk i j).completion (x:Complete2 _)=_
  rw [ContinuousLinearMap.completion_apply_coe]
  rfl

/-- Bounded matrices converge in the original concrete von Neumann
algebra, not in an enlarged Hilbert-space representation. Individual
entries use normal trace closure, and the resulting matrix has the
same C* bound by the genuine faithful tracial GNS norm test. -/
theorem normalTracialMatrixBall_seq_limit (M:VonNeumannAlgebra H)
    (τ:ComplexTracialState (VNAlgebraType M))(hN:NormalTracialState M τ)
    (hk:0<k)(X:ℕ→CStarMatrix (Fin k) (Fin k) (VNAlgebraType M))
    (v:Complete2 (matrixTracialState τ hk)){C:ℝ}(hC:0≤C)
    (hB:∀n,‖X n‖≤C)
    (hL:Tendsto (fun n=>((show Core2 (matrixTracialState τ hk) from X n):Complete2 (matrixTracialState τ hk)))
      atTop (𝓝 v)):
    ∃Y:CStarMatrix (Fin k) (Fin k) (VNAlgebraType M),‖Y‖≤C ∧
      ((show Core2 (matrixTracialState τ hk) from Y):Complete2 (matrixTracialState τ hk))=v:=by
  let A:=VNAlgebraType M
  let τM:=matrixTracialState τ hk
  have hEntry (i j:Fin k):Tendsto (fun n=>((show Core2 τ from X n i j):Complete2 τ))
      atTop (𝓝 (completed2Entry τ hk i j v)):=by
    have h:=((completed2Entry τ hk i j).continuous.tendsto v).comp hL
    simpa only [Function.comp_def,completed2Entry_on_matrix] using h
  have hClosed:=normalTracialBall_closed M τ hN hC
  have hExist:∀i j:Fin k,∃a:A,‖a‖≤C ∧ ((show Core2 τ from a):Complete2 τ)=completed2Entry τ hk i j v:=by
    intro i j
    have hc:∀n,((show Core2 τ from X n i j):Complete2 τ)∈tracialBoundedBall τ C:=
      fun n=>⟨X n i j,(norm_entry_le_norm (M:=X n) (i:=i) (j:=j)).trans (hB n),rfl⟩
    exact hClosed.mem_of_tendsto (hEntry i j) (Eventually.of_forall hc)
  choose y hy using hExist
  let Y:CStarMatrix (Fin k) (Fin k) A:=ofMatrix (fun i j=>y i j)
  have hY (i j:Fin k):((show Core2 τ from Y i j):Complete2 τ)=completed2Entry τ hk i j v:=(hy i j).2
  have hSq (n:ℕ):‖(show Core2 τM from X n-Y)‖^2=
      (k:ℝ)⁻¹*∑i:Fin k,∑j:Fin k,‖(show Core2 τ from X n j i-Y j i)‖^2:=by
    let Z:=X n-Y
    change ‖(show Core2 τM from Z)‖^2=(k:ℝ)⁻¹*∑i:Fin k,∑j:Fin k,‖(show Core2 τ from Z j i)‖^2
    rw [core2_square τM Z,←τM.re_eq]
    simp_rw [core2_square]
    exact matrixComplexTrace_square_re τ Z
  have hDiff (i j:Fin k):Tendsto (fun n=>‖(show Core2 τ from X n i j-Y i j)‖^2) atTop (𝓝 0):=by
    have h:= (hEntry i j).sub (tendsto_const_nhds (x:=((show Core2 τ from Y i j):Complete2 τ)))
    rw [hY,sub_self] at h
    have t:=h.norm.pow 2
    simp only [norm_zero,zero_pow (by decide:2≠0)] at t
    apply t.congr'
    filter_upwards with n
    rw [←hY]
    let a:Core2 τ:=X n i j
    let b:Core2 τ:=Y i j
    change ‖(a:Complete2 τ)-(b:Complete2 τ)‖^2=‖a-b‖^2
    rw [←Completion.coe_sub,Completion.norm_coe]
  have hS:Tendsto (fun n=>‖(show Core2 τM from X n-Y)‖^2) atTop (𝓝 0):=by
    simp_rw [hSq]
    have h:=(tendsto_const_nhds (x:=(k:ℝ)⁻¹)).mul (tendsto_finsetSum Finset.univ (fun i _=>tendsto_finsetSum Finset.univ (fun j _=>hDiff j i)))
    simpa using h
  have hNorm:Tendsto (fun n=>‖(show Core2 τM from X n-Y)‖) atTop (𝓝 0):=by
    have h:=Real.continuous_sqrt.continuousAt.tendsto.comp hS
    rw [Real.sqrt_zero] at h
    apply h.congr
    intro n
    exact Real.sqrt_sq (norm_nonneg _)
  have hReal:Tendsto (fun n=>(show Core2 τM from X n)) atTop (𝓝 (show Core2 τM from Y)):=by
    rw [tendsto_iff_dist_tendsto_zero]
    apply hNorm.congr
    intro n
    let a:Core2 τM:=X n
    let b:Core2 τM:=Y
    change ‖a-b‖=dist a b
    exact (dist_eq_norm a b).symm
  have hLe:=actual_opnorm_le_of_core2_tendsto τM X Y hC hB hReal
  have hCnv:Tendsto (fun n=>((show Core2 τM from X n):Complete2 τM)) atTop
      (𝓝 ((show Core2 τM from Y):Complete2 τM)):=
    (Completion.continuous_coe (Core2 τM)).tendsto _ |>.comp hReal
  exact ⟨Y,hLe,tendsto_nhds_unique hCnv hL⟩

end R587
