module

public import R529.PolynomialLog
public import R529.Monomial
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.MvPolynomial.Polynomial

@[expose] public section
namespace R529
open Set MeasureTheory Filter Finset intervalIntegral Polynomial MvPolynomial
open scoped Topology NNReal ENNReal BigOperators
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

/-- Normalized Lebesgue law on an interval, and its exact product on a cube. -/
def lineMeasure (a s:ℝ):Measure ℝ := ENNReal.ofReal s⁻¹ • volume.restrict (Ioc a (a+s))

lemma lineMeasure_probability (a:ℝ){s:ℝ}(hs:0<s):IsProbabilityMeasure (lineMeasure a s):=by
  constructor
  simp only [lineMeasure,Measure.smul_apply,Measure.restrict_apply_univ,Real.volume_Ioc,add_sub_cancel_left]
  rw [smul_eq_mul,←ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),inv_mul_cancel₀ hs.ne',ENNReal.ofReal_one]
  
lemma lineMeasure_ae_volume {a s:ℝ}{p:ℝ→Prop}(h:∀ᵐx ∂volume,p x):
    ∀ᵐx ∂lineMeasure a s,p x:=
  (ae_restrict_of_ae h).filter_mono (Measure.ae_smul_measure_le _)

lemma lineMeasure_ae_interval {a s:ℝ}:∀ᵐx ∂lineMeasure a s,x∈Ioc a (a+s):=
  (ae_restrict_mem measurableSet_Ioc).filter_mono (Measure.ae_smul_measure_le _)

def cubeProb {n:ℕ}(a:Fin n→ℝ)(s:ℝ):Measure (Fin n→ℝ):=Measure.pi (fun i=>lineMeasure (a i) s)

lemma cubeProb_probability {n:ℕ}(a:Fin n→ℝ){s:ℝ}(hs:0<s):IsProbabilityMeasure (cubeProb a s):=by
  letI (i:Fin n):IsProbabilityMeasure (lineMeasure (a i) s):=lineMeasure_probability _ hs
  unfold cubeProb
  infer_instance

lemma cubeProb_ae_box {n:ℕ}(a:Fin n→ℝ){s:ℝ}(hs:0<s):
    ∀ᵐ x ∂cubeProb a s,∀i,x i∈Ioc (a i) (a i+s):=by
  letI (i:Fin n):IsProbabilityMeasure (lineMeasure (a i) s):=lineMeasure_probability _ hs
  letI:=cubeProb_probability a hs
  have hMeas:MeasurableSet (Set.pi univ fun i:Fin n=>Ioc (a i) (a i+s)):=
    MeasurableSet.pi finite_univ.countable (fun _ _=>measurableSet_Ioc)
  have hμ:cubeProb a s (Set.pi univ fun i:Fin n=>Ioc (a i) (a i+s))=1:=by
    unfold cubeProb
    rw [Measure.pi_pi]
    simp [lineMeasure,Measure.smul_apply,Measure.restrict_apply measurableSet_Ioc,Real.volume_Ioc,←ENNReal.ofReal_mul (inv_nonneg.mpr hs.le),hs.ne']
  have h:∀ᵐx ∂cubeProb a s,x∈Set.pi univ (fun i=>Ioc (a i) (a i+s)):=(mem_ae_iff_prob_eq_one hMeas).mpr hμ
  exact h.mono (fun x hx i=>hx i (mem_univ _))

lemma cubeProb_succ_preserving {n:ℕ}(a:Fin (n+1)→ℝ){s:ℝ}(hs:0<s):
    MeasurePreserving ((MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0).symm)
      ((lineMeasure (a 0) s).prod (cubeProb (fun i=>a i.succ) s)) (cubeProb a s):=by
  letI (i:Fin (n+1)):IsProbabilityMeasure (lineMeasure (a i) s):=lineMeasure_probability _ hs
  exact (measurePreserving_piFinSuccAbove (fun i=>lineMeasure (a i) s) 0).symm

lemma lineMeasure_integrable {a s:ℝ}(hs:0<s){f:ℝ→ℝ}(h:IntervalIntegrable f volume a (a+s)):
    Integrable f (lineMeasure a s):=by
  unfold lineMeasure
  apply (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mpr
  exact h.1

lemma lineMeasure_integral {a s:ℝ}(hs:0<s)(f:ℝ→ℝ):
    (∫ t,f t ∂lineMeasure a s)=s⁻¹*(∫ t in a..a+s,f t):=by
  rw [lineMeasure,MeasureTheory.integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr hs.le),
    intervalIntegral.integral_of_le (by linarith)]
  rfl

def polyEvalReal {n:ℕ}(p:MvPolynomial (Fin n) ℂ)(x:Fin n→ℝ):ℂ :=
  MvPolynomial.eval (fun i=>(x i:ℂ)) p

lemma polyEvalReal_continuous {n:ℕ}(p:MvPolynomial (Fin n) ℂ):Continuous (polyEvalReal p):=by
  unfold polyEvalReal
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
      have he:(fun x:Fin n→ℝ=>MvPolynomial.eval (fun i=>(x i:ℂ)) (p+q))=
          (fun x:Fin n→ℝ=>MvPolynomial.eval (fun i=>(x i:ℂ)) p)+(fun x:Fin n→ℝ=>MvPolynomial.eval (fun i=>(x i:ℂ)) q):=by
        funext x; simp only [map_add,Pi.add_apply]
      rw [he]; exact hp.add hq
  | monomial m c =>
      simp only [MvPolynomial.eval_monomial,Finsupp.prod_fintype _ _ (fun _=>pow_zero _)]
      exact continuous_const.mul (continuous_finsetProd _ (fun i hi=>
        (Complex.continuous_ofReal.comp (continuous_apply i)).pow _))

lemma polyEvalReal_log_measurable {n:ℕ}(p:MvPolynomial (Fin n) ℂ):
    Measurable (fun x:Fin n→ℝ=>Real.log ‖polyEvalReal p x‖):=
  Real.measurable_log.comp (polyEvalReal_continuous p).norm.measurable

def specializeHead {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℂ)(x:Fin n→ℝ):ℂ[X] :=
  Polynomial.map (MvPolynomial.eval (fun i=>(x i:ℂ))) (MvPolynomial.finSuccEquiv ℂ n p)

lemma specializeHead_eval {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℂ)(x:Fin n→ℝ)(t:ℝ):
    (specializeHead p x).eval (t:ℂ)=polyEvalReal p (Fin.cons t x):=by
  unfold specializeHead polyEvalReal
  rw [← MvPolynomial.eval_eq_eval_mv_eval']
  have he:(Fin.cons (t:ℂ) (fun i=>(x i:ℂ)))=(fun i=>(((Fin.cons t x : Fin (n+1)→ℝ) i):ℂ)):=by
    funext i
    exact Fin.cases rfl (fun j=>rfl) i
  rw [he]

lemma specializeHead_coeff {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℂ)(x:Fin n→ℝ)(i:ℕ):
    (specializeHead p x).coeff i=polyEvalReal ((MvPolynomial.finSuccEquiv ℂ n p).coeff i) x:=by
  simp [specializeHead,polyEvalReal,Polynomial.coeff_map]

lemma specializeHead_degree {n:ℕ}(p:MvPolynomial (Fin (n+1)) ℂ)(x:Fin n→ℝ):
    (specializeHead p x).natDegree≤p.totalDegree:=
  Polynomial.natDegree_map_le.trans (by rw [MvPolynomial.natDegree_finSuccEquiv];exact MvPolynomial.degreeOf_le_totalDegree _ _)

lemma complex_poly_eval_ae_nonzero {p:ℂ[X]}(hp:p≠0):
    ∀ᵐ t:ℝ ∂volume,p.eval (t:ℂ)≠0:=by
  have h:=rootPoly_eval_ae_nonzero (Polynomial.leadingCoeff_ne_zero.mpr hp) p.roots
  rwa [←show p=rootPoly p.leadingCoeff p.roots from (IsAlgClosed.splits p).eq_prod_roots] at h

lemma lineMeasure_polynomial_nonzero {a s:ℝ}{p:ℂ[X]}(hp:p≠0):
    ∀ᵐ t:ℝ ∂lineMeasure a s,p.eval (t:ℂ)≠0:=
  lineMeasure_ae_volume (complex_poly_eval_ae_nonzero hp)

lemma box_polynomial_log_upper {n:ℕ}(p:MvPolynomial (Fin n) ℂ)(a:Fin n→ℝ){s:ℝ}(hs:0<s):
    ∃M:ℝ,0≤M∧∀x:Fin n→ℝ,(∀i,x i∈Icc (a i) (a i+s))→Real.log ‖polyEvalReal p x‖≤M:=by
  let K:Set (Fin n→ℝ):=Set.pi univ (fun i=>Icc (a i) (a i+s))
  have hK:IsCompact K:=isCompact_univ_pi (fun i=>isCompact_Icc)
  have hNon:K.Nonempty:=⟨a,fun i _=>⟨le_rfl,by linarith⟩⟩
  obtain ⟨x,hx,hMx⟩:=hK.exists_isMaxOn hNon (polyEvalReal_continuous p).norm.continuousOn
  let M:=max 1 ‖polyEvalReal p x‖
  refine ⟨M,le_trans zero_le_one (le_max_left _ _),fun y hy=>?_⟩
  apply (Real.log_le_self (norm_nonneg _)).trans
  apply (hMx (show y∈K from fun i _=>hy i)).trans
  exact le_max_right _ _

end
end R529
