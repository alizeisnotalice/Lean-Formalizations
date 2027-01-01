module
public import R587.PublicPaperVocabulary
public import R587.ActualCircleProbability
public import R587.ActualGroupComplexTrace
@[expose] public section
noncomputable section
namespace R587
open Set MeasureTheory
open scoped CStarAlgebra ComplexOrder

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

def unitaryCircleCFC (u:unitary A):C(Circle,ℂ)→⋆ₐ[ℂ] A:=
  cfcHomSuperset (isStarNormal_of_mem_unitary u.property) (spectrum.subset_circle_of_unitary u.property)

theorem unitaryCircleCFC_continuous (u:unitary A):Continuous (unitaryCircleCFC u):=
  cfcHomSuperset_continuous (isStarNormal_of_mem_unitary u.property) _

theorem circleMode_nat (n:ℕ):circleMode (n:ℤ)=circleMode 1^n:=by
  ext z
  simp [circleMode_apply]

theorem unitaryCircleCFC_oneMode (u:unitary A):unitaryCircleCFC u (circleMode 1)=(u:A):=by
  unfold unitaryCircleCFC
  have H:=cfcHomSuperset_id (R:=ℂ) (isStarNormal_of_mem_unitary u.property) (spectrum.subset_circle_of_unitary u.property)
  have he:circleMode 1=ContinuousMap.restrict (Metric.sphere (0:ℂ) 1) (ContinuousMap.id ℂ):=by
    ext z
    rw [circleMode_apply,zpow_one]
    rfl
  rw [he]
  exact H

theorem unitaryCircleCFC_natMode (u:unitary A)(n:ℕ):
    unitaryCircleCFC u (circleMode (n:ℤ))=((u^n:unitary A):A):=by
  rw [circleMode_nat,map_pow,unitaryCircleCFC_oneMode,SubmonoidClass.coe_pow]

theorem unitaryCircleCFC_mode (u:unitary A)(n:ℤ):
    unitaryCircleCFC u (circleMode n)=((u^n:unitary A):A):=by
  cases n with
  | ofNat m=>simpa only [Int.ofNat_eq_coe,zpow_natCast] using unitaryCircleCFC_natMode u m
  | negSucc m=>
    rw [show Int.negSucc m=-((m+1:ℕ):ℤ) by omega,circleMode_neg,map_star,unitaryCircleCFC_natMode,zpow_neg,zpow_natCast]
    rfl

-- R587.TracialHaarUnitary is defined in the literal public mathematical vocabulary.

/-- The actual CFC trace law for every continuous function on the circle
of a Haar unitary, proved by density of the Fourier modes. -/
theorem unitaryCircleCFC_trace (τ:ComplexTracialState A)(u:unitary A)(hu:TracialHaarUnitary τ u)
    (f:C(Circle,ℂ)):
    τ.complexTrace (unitaryCircleCFC u f)=∫z,f z ∂circleProbability:=by
  have H:∀n:ℤ,τ.complexTrace (unitaryCircleCFC u (circleMode n))=circleTraceCLM (circleMode n):=by
    intro n
    rw [unitaryCircleCFC_mode,circleTraceCLM_apply,circleMode_integral]
    by_cases hn:n=0
    · subst n;simp [τ.normalized]
    · exact (hu n hn).trans (ite_eq_right hn).symm
  have hs:∀f∈circleModeSpan,τ.complexTrace (unitaryCircleCFC u f)=circleTraceCLM f:=by
    intro f hf
    change f∈Submodule.span ℂ (range circleMode) at hf
    induction hf using Submodule.span_induction with
    | mem f hf=>obtain ⟨n,rfl⟩:=hf;exact H n
    | zero=>simp
    | add x y hx hy ihx ihy=>simp [ihx,ihy]
    | smul c x hx ih=>simp [ih]
  have hc:IsClosed {f:C(Circle,ℂ)|τ.complexTrace (unitaryCircleCFC u f)=circleTraceCLM f}:=
    isClosed_eq (τ.complexTrace.continuous.comp (unitaryCircleCFC_continuous u)) circleTraceCLM.continuous
  have hf:f∈closure (circleModeSpan:Set C(Circle,ℂ)):=by
    change f∈circleModeSpan.topologicalClosure
    rw [circleModeSpan_dense];trivial
  exact closure_minimal (fun _ hf=>hs _ hf) hc hf

variable {Γ:Type*}[Group Γ][DecidableEq Γ]

-- R587.groupLeftUnitary is defined in the literal public mathematical vocabulary.

def groupLeftUnitaryHom : Γ→*unitary (GroupVNType Γ) where
  toFun:=groupLeftUnitary
  map_one':=by apply Subtype.ext;apply Subtype.ext;exact leftRegular_one
  map_mul' g h:=by apply Subtype.ext;apply Subtype.ext;exact leftRegular_mul g h

theorem groupLeftUnitary_trace (g:Γ):
    (groupVNComplexTrace (Γ:=Γ)).complexTrace (groupLeftUnitary g:GroupVNType Γ)=if g=1 then 1 else 0:=by
  change groupVectorTrace (leftRegular g)=_
  rw [groupVectorTrace_eq_coeff]
  change (deltaIdentity:GroupHilbert Γ) (g⁻¹*1)=_
  rw [mul_one]
  by_cases h:g=1
  · simp [h,deltaIdentity]
  · have hh:g⁻¹≠1:=by simpa using h
    rw [if_neg h]
    exact lp.single_apply_ne _ _ _ hh

theorem groupLeftUnitary_haar (g:Γ)(hg : ∀ n : ℤ, n ≠ 0 → g ^ n ≠ 1):
    TracialHaarUnitary (groupVNComplexTrace (Γ:=Γ)) (groupLeftUnitary g):=by
  intro n hn
  have H:=map_zpow (groupLeftUnitaryHom (Γ:=Γ)) g n
  change groupLeftUnitary (g^n)=groupLeftUnitary g^n at H
  rw [←H,groupLeftUnitary_trace,if_neg (hg n hn)]

end R587
