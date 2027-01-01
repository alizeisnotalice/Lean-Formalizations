module
public import Gap.Paper.ScalarDistributionM15Lift
public import Gap.Selection.DenseJetOperatorTo
public import Gap.Selection.RotationTensorDistributionRescale
public import Gap.Selection.LpFirstComponentScale
public import Gap.Recovery.ObservedVectorLp

@[expose] public noncomputable section
namespace YauGap.Components
open MeasureTheory Filter Set InnerProductSpace Geometry Selection Moving
open scoped ContDiff Topology InnerProductSpace ENNReal

variable {n:ℕ}
def scalarNativeJet (t:ℝ)(F:Amb n→ℝ)(x:Amb n):ValueJet n:=
  WithLp.toLp 2 (Real.sqrt t⁻¹*F x,gradS F x)

theorem scalarNativeJet_continuous (t:ℝ){F:Amb n→ℝ}(hF:ContDiff ℝ ∞ F):
    Continuous (scalarNativeJet t F):=
  (WithLp.prod_continuous_toLp 2 ℝ (Amb n)).comp
    ((hF.continuous.const_mul _).prodMk ((contDiff_gradS hF).continuous))

def scalarNativeJetLp (t:ℝ)(F:SmoothScalarFields n):JetLp n:=
  (memLp_roundSupport (round_support n) (scalarNativeJet_continuous t (smoothScalar F))).toLp (scalarNativeJet t F.val)

theorem scalarNativeJetLp_ae (t:ℝ)(F:SmoothScalarFields n):
    scalarNativeJetLp t F=ᵐ[round n] scalarNativeJet t F.val:=MemLp.coeFn_toLp _

def scalarNativeJetLinear (n:ℕ)(t:ℝ):SmoothScalarFields n→ₗ[ℝ] JetLp n where
  toFun:=scalarNativeJetLp t
  map_add' U V:=by
    apply Lp.ext
    filter_upwards [scalarNativeJetLp_ae t (U+V),scalarNativeJetLp_ae t U,scalarNativeJetLp_ae t V,
      Lp.coeFn_add (scalarNativeJetLp t U) (scalarNativeJetLp t V)] with x hab ha hb hsum
    change scalarNativeJetLp t (U+V) x=(scalarNativeJetLp t U+scalarNativeJetLp t V) x
    rw [hab,hsum]
    change scalarNativeJet t (U.val+V.val) x=scalarNativeJetLp t U x+scalarNativeJetLp t V x
    rw [ha,hb]
    apply (WithLp.equiv 2 _).injective
    change (Real.sqrt t⁻¹*(U.val x+V.val x),gradS (U.val+V.val) x)=
      (Real.sqrt t⁻¹*U.val x+Real.sqrt t⁻¹*V.val x,gradS U.val x+gradS V.val x)
    rw [Moving.gradS_add (smoothScalar U) (smoothScalar V),mul_add]
    rfl
  map_smul' a V:=by
    apply Lp.ext
    filter_upwards [scalarNativeJetLp_ae t (a • V),scalarNativeJetLp_ae t V,
      Lp.coeFn_smul a (scalarNativeJetLp t V)] with x hab hv hsum
    change scalarNativeJetLp t (a • V) x=(a • scalarNativeJetLp t V) x
    rw [hab,hsum]
    change scalarNativeJet t (a • V.val) x=a • scalarNativeJetLp t V x
    rw [hv]
    apply (WithLp.equiv 2 _).injective
    change (Real.sqrt t⁻¹*(a*V.val x),gradS (a • V.val) x)=
      (a*(Real.sqrt t⁻¹*V.val x),a • gradS V.val x)
    rw [Moving.gradS_smul a (smoothScalar V)]
    congr 1 <;> ring

theorem scalarNativeJetLp_norm {t:ℝ}(ht:0≤t)(F:SmoothScalarFields n):
    ‖scalarNativeJetLp t F‖=Real.sqrt (scalarFirstEnergy t F.val):=by
  rw [←Real.sqrt_sq (norm_nonneg (scalarNativeJetLp t F)),Recovery.hilbert_Lp_normSq]
  apply congrArg Real.sqrt
  unfold scalarFirstEnergy
  apply integral_congr_ae
  filter_upwards [scalarNativeJetLp_ae t F] with x hx
  rw [hx,scalarNativeJet,WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sqrt t⁻¹*F.val x‖^2+‖gradS F.val x‖^2 = _
  rw [Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (inv_nonneg.mpr ht)]

def tensorScalarNativeLinear (n:ℕ)(t:ℝ):SmoothTensorFields n→ₗ[ℝ] JetLp n:=
  (scalarNativeJetLinear n t).comp (tensorScalarExtract n)

theorem tensorScalarNativeLinear_eq (n:ℕ)(t:ℝ)(V:SmoothTensorFields n):
    tensorScalarNativeLinear n t V=scalarNativeJetLp t (tensorScalarExtract n V):=rfl

theorem tensorScalarNativeLinear_bound (hn:0<n){t:ℝ}(ht:0<t)(V:SmoothTensorFields n):
    ‖tensorScalarNativeLinear n t V‖≤1*‖tensorSobolevJet n t V‖:=by
  rw [tensorScalarNativeLinear_eq,one_mul,scalarNativeJetLp_norm ht.le,tensorSobolevJet_norm ht.le]
  exact contraction hn ht.le (smoothTensor V)

set_option maxHeartbeats 4000000 in
theorem tensorScalarNativeJet_exists_aux (hn:0<n){t:ℝ}(ht:0<t):
    ∃ P:tensorSobolevSpace n t→L[ℝ] JetLp n,‖P‖≤1 ∧
      ∀ V:SmoothTensorFields n,P (tensorSobolevJet n t V)=tensorScalarNativeLinear n t V:=by
  exact dense_jet_operator_extension_to (D:=SmoothTensorFields n) (H:=tensorSobolevSpace n t)
    (K:=JetLp n) (tensorSobolevJet n t) (tensorSobolevJet_dense n t)
    (tensorScalarNativeLinear n t) zero_le_one (tensorScalarNativeLinear_bound hn ht)

theorem tensorScalarNativeJet_exists (hn:0<n){t:ℝ}(ht:0<t):
    ∃ P:tensorSobolevSpace n t→L[ℝ] JetLp n,‖P‖≤1 ∧
      ∀ V:SmoothTensorFields n,P (tensorSobolevJet n t V)=scalarNativeJetLp t (tensorScalarExtract n V):=by
  obtain ⟨P,hP,hEq⟩:=tensorScalarNativeJet_exists_aux hn ht
  refine ⟨P,hP,?_⟩
  intro V
  rw [hEq,tensorScalarNativeLinear_eq]

/-- Actual native scalar H¹ value and derivative extracted from the true
tensor jet, with operator norm at most one in the physical scaled norms. -/
def tensorScalarNativeJet (hn:0<n){t:ℝ}(ht:0<t):tensorSobolevSpace n t→L[ℝ] JetLp n:=
  (tensorScalarNativeJet_exists hn ht).choose

theorem tensorScalarNativeJet_norm (hn:0<n){t:ℝ}(ht:0<t):
    ‖tensorScalarNativeJet hn ht‖≤1:=(tensorScalarNativeJet_exists hn ht).choose_spec.1

theorem tensorScalarNativeJet_eq (hn:0<n){t:ℝ}(ht:0<t)(V:SmoothTensorFields n):
    tensorScalarNativeJet hn ht (tensorSobolevJet n t V)=scalarNativeJetLp t (tensorScalarExtract n V):=
  (tensorScalarNativeJet_exists hn ht).choose_spec.2 V

theorem tensorScalarNativeJet_graph (hn:0<n)(Y:tensorSobolevSpace n 1):
    tensorScalarNativeJet hn zero_lt_one Y∈graph n:=by
  have hc:IsClosed {x:tensorSobolevSpace n 1|tensorScalarNativeJet hn zero_lt_one x∈graph n}:=
    (Submodule.isClosed_topologicalClosure _).preimage (tensorScalarNativeJet hn zero_lt_one).continuous
  exact (tensorSobolevJet_dense n 1).induction_on Y hc (fun W=>by
    change tensorScalarNativeJet hn zero_lt_one (tensorSobolevJet n 1 W)∈graph n
    rw [tensorScalarNativeJet_eq]
    let Z:=tensorScalarExtract n W
    have h:scalarNativeJet 1 Z.val=valueJet Z.val:=by
      funext x
      unfold scalarNativeJet valueJet
      rw [inv_one,Real.sqrt_one,one_mul]
    have h₁:scalarNativeJetLp 1 Z=(memLp_roundSupport (round_support n)
      (valueJet_cont (smoothScalar Z))).toLp (valueJet Z.val):=by
      apply Lp.ext
      exact (scalarNativeJetLp_ae 1 Z).trans ((EventuallyEq.of_eq h).trans (MemLp.coeFn_toLp _).symm)
    change scalarNativeJetLp 1 Z∈graph n
    rw [h₁]
    exact graph_mem (smoothScalar Z))

theorem scalarNativeJetLp_rescale {t:ℝ}(ht:0<t)(W:SmoothScalarFields n):
    scaleFirstSquare (Real.sqrt t) (scalarNativeJetLp t W)=scalarNativeJetLp 1 W:=by
  apply Lp.ext
  filter_upwards [scaleFirstSquare_ae (Real.sqrt t) (scalarNativeJetLp t W),scalarNativeJetLp_ae t W,
    scalarNativeJetLp_ae 1 W] with x h₁ h₂ h₃
  change scaleFirstSquare (Real.sqrt t) (scalarNativeJetLp t W) x=_
  rw [h₁,h₂,h₃,scaleFirstComponent_apply]
  unfold scalarNativeJet
  apply (WithLp.equiv 2 _).injective
  change (Real.sqrt t*(Real.sqrt t⁻¹*W.val x),gradS W.val x)=
    (Real.sqrt (1:ℝ)⁻¹*W.val x,gradS W.val x)
  rw [←mul_assoc,←Real.sqrt_mul ht.le,mul_inv_cancel₀ ht.ne',inv_one]

theorem tensorScalarNativeJet_rescale (hn:0<n){t:ℝ}(ht:0<t)(Y:tensorSobolevSpace n t):
    tensorScalarNativeJet hn zero_lt_one (tensorRescale n ht Y)=
      scaleFirstSquare (Real.sqrt t) (tensorScalarNativeJet hn ht Y):=by
  let P:=tensorScalarNativeJet hn zero_lt_one
  let R:=tensorRescale n ht
  let Q:=tensorScalarNativeJet hn ht
  let S:JetLp n→L[ℝ] JetLp n:=scaleFirstSquare (Real.sqrt t)
  have hC:IsClosed {y:tensorSobolevSpace n t|P (R y)=S (Q y)}:=
    isClosed_eq (P.continuous.comp R.continuous) (S.continuous.comp Q.continuous)
  exact (tensorSobolevJet_dense n t).induction_on Y hC (fun W=>by
    change tensorScalarNativeJet hn zero_lt_one (tensorRescale n ht (tensorSobolevJet n t W))=
      scaleFirstSquare (Real.sqrt t) (tensorScalarNativeJet hn ht (tensorSobolevJet n t W))
    rw [tensorRescale_eq ht W,tensorScalarNativeJet_eq,tensorScalarNativeJet_eq]
    exact (scalarNativeJetLp_rescale ht (tensorScalarExtract n W)).symm)

theorem tensorScalarNativeJet_unscale (hn:0<n){t:ℝ}(ht:0<t)(Y:tensorSobolevSpace n t):
    tensorScalarNativeJet hn ht Y=
      scaleFirstSquare (Real.sqrt t⁻¹) (tensorScalarNativeJet hn zero_lt_one (tensorRescale n ht Y)):=by
  rw [tensorScalarNativeJet_rescale hn ht Y]
  let W:=tensorScalarNativeJet hn ht Y
  change W=scaleFirstSquare (Real.sqrt t⁻¹) (scaleFirstSquare (Real.sqrt t) W)
  apply Lp.ext
  filter_upwards [scaleFirstSquare_ae (Real.sqrt t⁻¹) (scaleFirstSquare (Real.sqrt t) W),
    scaleFirstSquare_ae (Real.sqrt t) W] with x h₁ h₂
  change W x=scaleFirstSquare (Real.sqrt t⁻¹) (scaleFirstSquare (Real.sqrt t) W) x
  rw [h₁,h₂,scaleFirstComponent_apply,scaleFirstComponent_apply]
  apply (WithLp.equiv 2 _).injective
  change ((W x).fst,(W x).snd)=(Real.sqrt t⁻¹*(Real.sqrt t*(W x).fst),(W x).snd)
  rw [←mul_assoc,mul_comm (Real.sqrt t⁻¹),←Real.sqrt_mul ht.le,mul_inv_cancel₀ ht.ne',Real.sqrt_one,one_mul]
end YauGap.Components
