module
public import R604.ActualOperatorDefinitions
public import Mathlib.Topology.Algebra.MvPolynomial

@[expose] public section
namespace R604
open Set MeasureTheory
noncomputable section

theorem polynomialEvaluation_continuous {n:ℕ} (p:MvPolynomial (Fin n) ℝ) :
    Continuous (fun x:Ambient n => MvPolynomial.eval (fun i=>x i) p) := by
  exact (MvPolynomial.continuous_eval p).comp (PiLp.continuous_ofLp 2 (fun _ : Fin n => ℝ))

/-- Actual quantifier-free semialgebraic sets are Borel. -/
theorem SAExpr.measurable_denotation {n:ℕ} (a:SAExpr n) : MeasurableSet a.denotation := by
  induction a with
  | truth=>exact MeasurableSet.univ
  | falsity=>exact MeasurableSet.empty
  | eqZero p=>exact (isClosed_eq (polynomialEvaluation_continuous p) continuous_const).measurableSet
  | gtZero p=>exact (isOpen_lt continuous_const (polynomialEvaluation_continuous p)).measurableSet
  | conj a b ha hb=>exact ha.inter hb
  | disj a b ha hb=>exact ha.union hb
  | neg a ha=>exact ha.compl

theorem SemialgebraicComplexity.measurableSet {n D:ℕ} {S:Set (Ambient n)}
    (h:SemialgebraicComplexity D S) : MeasurableSet S := by
  obtain ⟨a,_,_,rfl⟩:=h
  exact a.measurable_denotation

theorem hasCoordinateInterior_mono {n k:ℕ} {S T:Set (Ambient n)} (h:S⊆T)
    (hS:hasCoordinateInterior S k) : hasCoordinateInterior T k := by
  obtain ⟨e,p,hp⟩:=hS
  exact ⟨e,p,interior_mono (Set.image_mono h) hp⟩

theorem realDimensionLE_mono {n k:ℕ} {S T:Set (Ambient n)} (h:S⊆T)
    (hT:realDimensionLE T k) : realDimensionLE S k :=
  fun j hj hS=>hT j hj (hasCoordinateInterior_mono h hS)

theorem hasCoordinateInterior_le_ambient {n k:ℕ} {S:Set (Ambient n)}
    (h:hasCoordinateInterior S k) : k≤n := by
  obtain ⟨e,_⟩:=h
  simpa using Fintype.card_le_of_injective e e.injective

theorem realDimensionEq_le_ambient {n k:ℕ} {S:Set (Ambient n)}
    (h:realDimensionEq S k) : k≤n :=
  hasCoordinateInterior_le_ambient h.1

theorem realDimensionLE_ambient (n:ℕ) (S:Set (Ambient n)) : realDimensionLE S n :=
  fun j hj H=>not_le_of_gt hj (hasCoordinateInterior_le_ambient H)

theorem projectiveRep_ne_zero {n:ℕ} {v:Ambient n} (h:IsProjectiveRep v) : v≠0 := by
  obtain ⟨i,hi,_,_⟩:=h
  intro H
  rw [H] at hi
  simpa using hi

/-- Every genuine nonzero direction admits the canonical representative. -/
theorem exists_projective_rep {n:ℕ} (v:Ambient n) (hv:v≠0) :
    ∃c:ℝ,c≠0 ∧ IsProjectiveRep (c • v) := by
  classical
  have he:∃j:Fin n,v j≠0:=by
    by_contra! H
    apply hv
    ext j
    simpa using H j
  obtain ⟨j,hj⟩:=he
  have hu:(Finset.univ:Finset (Fin n)).Nonempty:=⟨j,Finset.mem_univ _⟩
  obtain ⟨i,hi,hmax⟩:=Finset.exists_max_image (Finset.univ:Finset (Fin n)) (fun k=>|v k|) hu
  let S:Finset (Fin n):=Finset.univ.filter (fun k=>|v k|=|v i|)
  have hS:S.Nonempty:=⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  let t:=S.min' hS
  have htmem:t∈S:=Finset.min'_mem S hS
  have ht:|v t|=|v i|:=(Finset.mem_filter.mp htmem).2
  have hm:∀k:Fin n, |v k|≤|v t|:=fun k=> (hmax k (Finset.mem_univ _)).trans_eq ht.symm
  have htpos:0 < |v t| :=(abs_pos.mpr hj).trans_le (hm j)
  have htne:v t≠0:=abs_pos.mp htpos
  refine ⟨(v t)⁻¹,inv_ne_zero htne,t,?_,?_,?_⟩
  · simp [PiLp.smul_apply,inv_mul_cancel₀ htne]
  · intro k
    change |(v t)⁻¹*v k|≤1
    rw [abs_mul,abs_inv,mul_comm,←div_eq_mul_inv]
    exact (div_le_one htpos).mpr (hm k)
  · intro k hk
    have hne:|v k|≠|v t|:=by
      intro h
      have hkm:k∈S:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.trans ht⟩
      exact not_le_of_gt hk (Finset.min'_le S k hkm)
    change |(v t)⁻¹*v k|<1
    rw [abs_mul,abs_inv,mul_comm,←div_eq_mul_inv]
    exact (div_lt_one htpos).mpr (lt_of_le_of_ne (hm k) hne)

/-- The canonical representatives introduce neither multiplicity of
projective directions nor an artificial orientation choice. -/
theorem projective_rep_unique {n:ℕ} {v w:Ambient n} (hv:IsProjectiveRep v)
    (hw:IsProjectiveRep w) (c:ℝ) (h:w=c • v) : v=w := by
  obtain ⟨i,hi,hvmax,hvmin⟩:=hv
  obtain ⟨j,hj,hwmax,hwmin⟩:=hw
  have hmag:∀k:Fin n, |w k|=|c| * |v k|:=by
    intro k
    rw [h]
    change |c*v k|=_
    rw [abs_mul]
  have hc1:|c|≤1:=by simpa [hmag i,hi] using hwmax i
  have hc2:1 ≤ |c|:=by
    have hk:|c| * |v j|=1:=by simpa [hj] using (hmag j).symm
    calc 1=|c| * |v j|:=hk.symm
      _≤|c| * 1:=mul_le_mul_of_nonneg_left (hvmax j) (abs_nonneg _)
      _=|c|:=mul_one _
  have hc:|c|=1:=le_antisymm hc1 hc2
  have hsame:∀k:Fin n, |w k|=|v k|:=by intro k;rw [hmag,hc,one_mul]
  have hij:i=j:=by
    apply le_antisymm
    · by_contra! hlt
      have hp:=hvmin j hlt
      rw [←hsame j,hj,abs_one] at hp
      exact (lt_irrefl (1:ℝ)) hp
    · by_contra! hlt
      have hp:=hwmin i hlt
      rw [hsame i,hi,abs_one] at hp
      exact (lt_irrefl (1:ℝ)) hp
  subst j
  have hc':c=1:=by
    have hcoord: w i=c*v i:=by rw [h];rfl
    rw [hj,hi,mul_one] at hcoord
    exact hcoord.symm
  rw [h,hc',one_smul]

end
end R604
