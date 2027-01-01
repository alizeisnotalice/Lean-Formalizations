module
public import R604.ActualPreparedHigherDimensionalPositive
public import R604.ActualPreparedTwoDimensionalPolynomial

@[expose] public section
namespace R604
open Set MeasureTheory Filter Polynomial
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

def preparedHigherTotalPoly (m n s:ℕ)(b:Fin s→ℕ)(Q pL:ℕ[X])(M:ℕ):ℕ[X]:=
  (samplingAnalyticPoly m n s b Q)^M*
    (3*(pL.comp (samplingGroupComplexityPoly m n s b))*(1+samplingGroupCountPoly m n s b)+2)

/-- Fixed polynomial complexity for the actual prepared higher
dimensional group estimate, when the lower-dimensional induction
bound has a fixed polynomial complexity factor. -/
theorem actual_prepared_higherDimensional_polynomial (n s m:ℕ)(hm:2≤m)
    (b:Fin s→ℕ)(Q pL:ℕ[X])(CL:ℝ≥0∞)(hCL:CL≠⊤)
    (hInd:∀{G:ℕ}(T:Finset (Ambient m)){S:Set (Ambient m)}{W:Ambient m→Fin (s*(n+1))→Ambient (n+1)},
        GroupCarrier G m S W→(∀z∈T,z∈S)→∀g:AmbientL2 (n+1),
        (∫⁻x,(groupMaximal T W g x)^2∂volume)≤
          CL*((pL.eval G:ℕ):ℝ≥0∞)*(T.card:ℝ≥0∞)^(((m:ℝ)-1)/(m:ℝ))*ENNReal.ofReal ‖g‖^2):
    ∃p:ℕ[X],∃C:ℝ≥0∞,C≠⊤∧∀{E:ℕ}{α:Type*}[Fintype α]
      (P:SamplingPreparedCell m (n+1) s E α)(hb:P.b=b)(hQ:P.K≤((Q.eval E:ℕ):ℝ))
      (hN:1≤Fintype.card α)(f:AmbientL2 (n+1)),
      (∫⁻x,(groupMaximal Finset.univ P.original f x)^2∂volume)≤
        C*((p.eval E:ℕ):ℝ≥0∞)*(Fintype.card α:ℝ≥0∞)^((m:ℝ)/(m+1:ℕ))*ENNReal.ofReal ‖f‖^2:=by
  obtain ⟨M,C,hC,H⟩:=actual_prepared_higherDimensional_positive n s m hm
  let c:=ENNReal.ofReal (samplingAnalyticConstant m (n+1) s b)
  let C':ℝ≥0∞:=C*c^M*(CL+1)
  refine ⟨preparedHigherTotalPoly m (n+1) s b Q pL M,C',by dsimp [C',c];finiteness,?_⟩
  intro E α _ P hb hQ hN f
  let a:ℝ≥0∞:=((samplingAnalyticPoly m (n+1) s b Q).eval E:ℕ)
  let p:ℝ≥0∞:=((pL.eval ((samplingGroupComplexityPoly m (n+1) s b).eval E)):ℕ)
  let q:ℝ≥0∞:=((samplingGroupCountPoly m (n+1) s b).eval E:ℕ)
  let L:=CL*p
  have hL:∀(T:Finset (Ambient m)){S:Set (Ambient m)}{W:Ambient m→Fin (s*(n+1))→Ambient (n+1)},
        GroupCarrier ((samplingGroupComplexityPoly m (n+1) s P.b).eval E) m S W→
        (∀z∈T,z∈S)→∀g:AmbientL2 (n+1),
        (∫⁻x,(groupMaximal T W g x)^2∂volume)≤
          L*(T.card:ℝ≥0∞)^(((m:ℝ)-1)/(m:ℝ))*ENNReal.ofReal ‖g‖^2:=by
    intro T S W hT hTS g
    have h:=hInd T hT hTS g
    rw [hb] at h
    exact h
  have hB:ENNReal.ofReal (samplingAnalyticBudget m (n+1) s P.b Q E)=c*a:=by
    rw [hb]
    unfold samplingAnalyticBudget c a
    rw [ENNReal.ofReal_mul ((samplingAnalyticConstant_ge_one m (n+1) s b).trans' zero_le_one),ENNReal.ofReal_natCast]
  have hM:(2:ℝ)≤m:=by exact_mod_cast hm
  have hu:0≤((m:ℝ)-1)/(m:ℝ):=div_nonneg (by linarith) (by positivity)
  have hu':((m:ℝ)-1)/(m:ℝ)≤1:=(div_le_one (by positivity)).mpr (by linarith)
  have hU:q^(1-((m:ℝ)-1)/(m:ℝ))≤1+q:=ennreal_rpow_le_one_add (by linarith) (by linarith)
  have hCost:3*L*q^(1-((m:ℝ)-1)/(m:ℝ))+2≤(CL+1)*(3*p*(1+q)+2):=by
    have h₁:CL≤CL+1:=le_self_add
    have h₂:1≤CL+1:=le_add_self
    have hMain:3*L*q^(1-((m:ℝ)-1)/(m:ℝ))≤(CL+1)*(3*p*(1+q)):=by
      unfold L
      calc
        _≤3*(CL+1)*p*(1+q):=by
          rw [←mul_assoc]
          exact mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl h₁) le_rfl) hU
        _=_:=by ring
    have hTwo:2≤(CL+1)*2:=by simpa using mul_le_mul' h₂ (le_refl (2:ℝ≥0∞))
    exact (add_le_add hMain hTwo).trans_eq (by ring)
  have H':=H P Q hQ hN f L hL
  rw [hB,hb,mul_pow] at H'
  change _≤C*(c^M*a^M)*(3*L*q^(1-((m:ℝ)-1)/(m:ℝ))+2)*
    (Fintype.card α:ℝ≥0∞)^((m:ℝ)/(m+1:ℕ))*ENNReal.ofReal ‖f‖^2 at H'
  apply H'.trans
  apply (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hCost) le_rfl) le_rfl).trans_eq
  unfold C' preparedHigherTotalPoly
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_comp,Polynomial.eval_one,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  ring

end
end R604
