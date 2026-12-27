module

public import R543.ActualCurveGroupMeasures

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

/-- Literal curve model for the grouped construction. Chord regularity and
small tangent estimate are separate genuine geometric lemmas, while ν
is the full probability dominating the restricted parameter measure. -/
structure CurveGroupModel (d m:ℕ)(βtan Cline αline:ℝ) where
  a:ℝ
  b:ℝ
  hab:a ≤ b
  g:ℝ→ EVec d
  D:ℝ→ EVec d
  gMeas:Measurable g
  DMeas:Measurable D
  C:ℝ
  K:ℝ
  Cpos:1 ≤ C
  Kpos:0 ≤ K
  Dbound:∀t∈Icc a b,‖D t‖ ≤ C
  chord:chordControl g D a b K (1/(m:ℝ))
  μ:Measure ℝ
  ν:Measure ℝ
  μFinite:IsFiniteMeasure μ
  μMass:μ univ ≤ 1
  μSupport:μ (Icc a b)ᶜ=0
  νProb:IsProbabilityMeasure ν
  dom:μ ≤ ν
  Qt:ℝ
  Qtpos:1 ≤ Qt
  tangent:∀θ:EVec d,‖θ‖=1 →∀s:ℝ,0< s → s ≤ 1 → μ {x| |⟪θ,D x⟫| < s} ≤ ENNReal.ofReal (Qt*s^βtan)
  r₀:ℝ
  r₀pos:0< r₀
  lineDecay:lineWideDecay ν 25 r₀ Cline αline
  R:ℝ
  Rpos:0 ≤ R
  νBound:∀ᵐx∂ν,|x| ≤ R

theorem curveModel_badMass {n m:ℕ}{βtan Cline αline:ℝ}(hβ:0 ≤ βtan)
    (P:CurveGroupModel (n+1) m βtan Cline αline){u:ℝ}(hu:0< u)(hu1:u ≤ 1):
    (badCurveMeasure P.μ P.g P.D P.a P.b u).real univ ≤ ((n+1:ℝ)*P.Qt)*u^(βtan/(n+1:ℝ)) :=by
  letI:=P.μFinite
  let s:=u^(1/(n+1:ℝ))
  have hs:0< s:=Real.rpow_pos_of_pos hu _
  have hs1:s ≤ 1:=Real.rpow_le_one hu.le hu1 (by positivity)
  have he:s^(n+1)=u:=by unfold s;rw [←Real.rpow_natCast,←Real.rpow_mul hu.le,
    show (1/(n+1:ℝ))*((↑(n+1):ℝ))=1 by push_cast;field_simp,Real.rpow_one]
  have hBad:=badCurveMeasure_mass P.μ P.g P.D P.gMeas P.DMeas P.a P.b u P.μSupport
  have hDet:=actual_transverse_determinant_bound P.μ P.μMass P.D P.DMeas hs (P.Qt*s^βtan)
    (fun θ hθ=>P.tangent θ hθ s hs hs1)
  rw [he] at hDet
  have hh:=hBad.trans hDet
  have hN:((n:ℝ≥0∞)+1)≠∞:=ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n,ENNReal.one_ne_top⟩
  have hFin:(n+1:ℝ≥0∞)*ENNReal.ofReal (P.Qt*s^βtan)≠∞:=ENNReal.mul_ne_top hN ENNReal.ofReal_ne_top
  have hreal:=ENNReal.toReal_mono hFin hh
  have hq:0≤P.Qt*s^βtan:=by have:=P.Qtpos;positivity
  simp only [ENNReal.toReal_mul,ENNReal.toReal_add (ENNReal.natCast_ne_top n) ENNReal.one_ne_top,
    ENNReal.toReal_natCast,ENNReal.toReal_one,ENNReal.toReal_ofReal hq] at hreal
  change (badCurveMeasure P.μ P.g P.D P.a P.b u).real univ ≤ _
  have hcast:((n:ℝ≥0∞)+1).toReal=(n:ℝ)+1:=by
    rw [ENNReal.toReal_add (by simp) (by simp),ENNReal.toReal_natCast,ENNReal.toReal_one]
  have hhreal:(badCurveMeasure P.μ P.g P.D P.a P.b u).real univ ≤ ((n:ℝ)+1)*(P.Qt*s^βtan):=by
    simpa only [Measure.real,hcast] using hreal
  refine hhreal.trans_eq ?_
  unfold s
  rw [←Real.rpow_mul hu.le]
  rw [show (1/(n+1:ℝ))*βtan=βtan/(n+1:ℝ) by ring]
  ring

def curveModelQ {d m:ℕ}{βtan Cline αline:ℝ}(P:CurveGroupModel d m βtan Cline αline):ℝ :=
  perturbationSize d / ((d:ℝ)*P.C^(d-1)*P.K+1)

def curveModelCoeffC {d m:ℕ}{βtan Cline αline:ℝ}(P:CurveGroupModel d m βtan Cline αline):ℝ :=
  ((P.b-P.a)*(curveModelQ P)^(-(m:ℝ))+2)^d

def curveModelGroupC {d m:ℕ}{βtan Cline αline:ℝ}(P:CurveGroupModel d m βtan Cline αline):ℝ :=
  max 1 (max ((d:ℝ)*P.Qt) (max ((d:ℝ)*P.C) (curveModelCoeffC P)))

theorem curveModelQ_pos {d m:ℕ}(hd:0< d){βtan Cline αline:ℝ}(P:CurveGroupModel d m βtan Cline αline):
    0< curveModelQ P :=by
  unfold curveModelQ perturbationSize
  have:=P.Cpos
  have:=P.Kpos
  positivity

theorem curveModel_rpow {d m:ℕ}(hm:0< m){βtan Cline αline:ℝ}(P:CurveGroupModel d m βtan Cline αline)
    {u:ℝ}(hu:0< u)(hq:0< curveModelQ P):
    ((curveModelQ P*u)^m)^(1/(m:ℝ))=curveModelQ P*u :=by
  rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),mul_one_div_cancel (by exact_mod_cast hm.ne'),Real.rpow_one]

/-- Actual grouped data with every normalized component satisfying the
same physical ANC and support-radius bound used by the ambient theorem. -/
theorem curveModel_groups {n m:ℕ}(hm:0< m){βtan Cline αline:ℝ}(hβ:0 ≤ βtan)(hCline:0 ≤ Cline)(hαline:0< αline)
    (P:CurveGroupModel (n+1) m βtan Cline αline){u:ℝ}(hu:0< u)(hu1:u< 1):
    ∃X:ActualGroupAt (P.μ.map P.g) (n+1) u (βtan/(n+1:ℝ)) ((n+1:ℝ)*(m:ℝ)) 1 (curveModelGroupC P) 1,
      ∀i,wideEuclideanANC (X.ν i) 51 P.r₀ (productANCModulus (n+1) Cline αline) ∧
        ∃z:EVec (n+1),∀ᵐx∂X.ν i,dist x z ≤ 2*(n+1:ℝ)*P.R :=by
  letI:=P.μFinite
  letI:=P.νProb
  let q:=curveModelQ P
  let r:=(q*u)^m
  have hq:0< q:=curveModelQ_pos (by omega) P
  have hr:0< r:=by unfold r;positivity
  have hC:0 ≤ P.C:=zero_le_one.trans P.Cpos
  have hSmall:((n+1:ℝ)*P.C^n/u)*(P.K*r^(1/(m:ℝ))) ≤ perturbationSize (n+1) :=by
    have he:r^(1/(m:ℝ))=q*u:=curveModel_rpow hm P hu hq
    rw [he]
    have hK:0 ≤ (n+1:ℝ)*P.C^n*P.K:=by have:=P.Kpos;positivity
    have hQ: q*((n+1:ℝ)*P.C^n*P.K+1)=perturbationSize (n+1):=by
      unfold q curveModelQ
      simp only [Nat.add_sub_cancel]
      push_cast
      field_simp [show 0≠(n+1:ℝ)*P.C^n*P.K+1 by linarith]
    have hq0:q*((n+1:ℝ)*P.C^n*P.K) ≤ perturbationSize (n+1):=by linarith
    calc
      _ = q*((n+1:ℝ)*P.C^n*P.K):=by field_simp [hu.ne'] <;> ring
      _ ≤ _:=hq0
  let IType:=Fin (n+1)→ Fin (curveCellCount P.a P.b r)
  let Y(I:IType):PhysicalNormalizedBox P.g P.D P.a P.b r u P.C I :=
    Classical.choice (physical_normalized_box (by omega) P.g P.D hr hu hu1.le hC P.Kpos P.Dbound P.chord (by simpa using hSmall) I)
  let e:=Fintype.equivFin IType
  let cN:=Fintype.card IType
  let Y' (i:Fin cN):=Y (e.symm i)
  let ν' (i:Fin cN):=normalizedBoxLaw P.ν (Y' i)
  have hCard:(cN:ℝ) ≤ curveModelCoeffC P*u^(-((n+1:ℝ)*(m:ℝ))) :=by
    have hc:=curveCellCount_le P.hab hq hu hu1.le m
    have hcc:0 ≤ (P.b-P.a)*q^(-(m:ℝ))+2:=by have:=P.hab;positivity
    have he:cN=curveCellCount P.a P.b r^(n+1):=by simp [cN,IType,Fintype.card_fun]
    rw [he,Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hc _).trans_eq ?_
    unfold curveModelCoeffC q
    rw [mul_pow,←Real.rpow_natCast (u^(-(m:ℝ))) (n+1),←Real.rpow_mul hu.le]
    congr 2
    push_cast
    ring
  have hCoeffUpper:curveModelCoeffC P ≤ curveModelGroupC P:=by
    unfold curveModelGroupC
    exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMassUpper:(n+1:ℝ)*P.Qt ≤ curveModelGroupC P:=by
    unfold curveModelGroupC
    push_cast
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hNormUpper:max 1 ((n+1:ℝ)*P.C) ≤ curveModelGroupC P:=by
    unfold curveModelGroupC
    push_cast
    apply max_le
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hD:=curveGroup_domination (by omega) P.μ P.ν P.dom P.g P.D P.gMeas P.DMeas hr Y
  have hSum: (∑I:IType,affineMeasure (normalizedBoxLaw P.ν (Y I)) (Y I).v (Y I).A)=
      groupedPositiveSum Finset.univ (fun _:Fin cN=>1) (fun i=>affineMeasure (ν' i) (Y' i).v (Y' i).A):=by
    unfold groupedPositiveSum
    simp only [ENNReal.ofReal_one,one_smul]
    calc
      _ = ∑I:IType,affineMeasure (ν' (e I)) (Y' (e I)).v (Y' (e I)).A:=by
        apply Finset.sum_congr rfl
        intro I hI
        have he:e.symm (e I)=I:=e.symm_apply_apply I
        exact (congrArg (fun J:IType=>affineMeasure (normalizedBoxLaw P.ν (Y J)) (Y J).v (Y J).A) he).symm
      _ = _ :=e.sum_comp (fun i=>affineMeasure (ν' i) (Y' i).v (Y' i).A)
  have hDom:=hD.trans_eq hSum
  let X:ActualGroupAt (P.μ.map P.g) (n+1) u (βtan/(n+1:ℝ)) ((n+1:ℝ)*(m:ℝ)) 1 (curveModelGroupC P) 1 :=
    { G := goodCurveMeasure P.μ P.g P.D P.a P.b u
      E := badCurveMeasure P.μ P.g P.D P.a P.b u
      Gfinite:=inferInstance
      Efinite:=inferInstance
      split:=curveGroup_split P.μ P.g P.D P.gMeas P.DMeas P.a P.b u
      errorMass:=(curveModel_badMass hβ P hu hu1.le).trans (mul_le_mul_of_nonneg_right hMassUpper (Real.rpow_nonneg hu.le _))
      n:=cN
      coeff:=fun _=>1
      nonneg:=fun _=>zero_le_one
      coeffBound:=by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
        exact hCard.trans (mul_le_mul_of_nonneg_right hCoeffUpper (Real.rpow_nonneg hu.le _))
      ν:=ν'
      prob:=fun i=>normalizedBoxLaw_probability P.ν _
      A:=fun i=>(Y' i).A
      v:=fun i=>(Y' i).v
      normBound:=fun i=>(Y' i).normBound.trans (by simpa only [Nat.cast_add,Nat.cast_one] using hNormUpper)
      detBound:=fun i=>by simpa using (Y' i).detBound
      domination:=hDom }
  refine ⟨X,?_⟩
  intro i
  exact ⟨actual_perturbed_product_ANC (fun _=>P.ν) P.r₀ Cline αline hCline hαline (fun _=>P.lineDecay) (Y' i).E (Y' i).lip,
    perturbedProduct (Y' i).E 0,
    by
      change ∀ᵐx∂normalizedBoxLaw P.ν (Y' i),dist x (perturbedProduct (Y' i).E 0)≤2*(n+1:ℝ)*P.R
      unfold normalizedBoxLaw
      simpa only [Nat.cast_add,Nat.cast_one] using perturbedProduct_uniform_bounded (by omega) (fun _=>P.ν) P.Rpos (fun _=>P.νBound) (Y' i).E (Y' i).lip⟩

end
end R543.Actual
