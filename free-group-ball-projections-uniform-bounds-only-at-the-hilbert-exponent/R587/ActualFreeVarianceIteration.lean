module
public import R587.PublicPaperVocabulary
public import R587.ActualFreeMomentProducts
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder BigOperators
open Set

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

-- R587.freePrefixProduct is defined in the literal public mathematical vocabulary.

-- R587.freePrefixSquare is defined in the literal public mathematical vocabulary.

-- R587.freeVariance is defined in the literal public mathematical vocabulary.

theorem freePrefixSquare_nonneg (V:ℕ→A)(n:ℕ):0 ≤ freePrefixSquare V n:=star_mul_self_nonneg _

theorem freePrefixSquare_succ (V:ℕ→A)(n:ℕ):
    freePrefixSquare V (n+1)=star (V n)*freePrefixSquare V n*V n:=by
  simp only [freePrefixSquare,freePrefixProduct,star_mul]
  noncomm_ring

theorem freeVariance_nonneg (τ:RealTracialState A)(V:ℕ→A)(n:ℕ):0 ≤ freeVariance τ V n:=by
  unfold freeVariance
  let H:=V n*star (V n)-1
  have hself:star H=H:=by unfold H; simp [star_mul]
  exact τ.nonneg (by simpa only [hself,←pow_two] using star_mul_self_nonneg H)

theorem freePrefixSquare_moments (τ:RealTracialState A)(V:ℕ→A)(P Q:ℕ→StarSubalgebra ℂ A)
    (hP:∀i,freePrefixSquare V i∈P i)(hQ:∀i,V i∈Q i)
    (hFree:∀i,CenteredPairRelations τ (P i) (Q i))(hMean:∀i,τ (V i*star (V i))=1):
    ∀n,τ (freePrefixSquare V n)=1 ∧
      τ ((freePrefixSquare V n)^2)=1+∑ i∈Finset.range n,freeVariance τ V i:=by
  intro n
  induction n with
  | zero=>simp [freePrefixSquare,freePrefixProduct,τ.normalized]
  | succ n ih=>
    rw [freePrefixSquare_succ]
    obtain ⟨h₁,h₂⟩:=free_square_moments τ (hFree n) (freePrefixSquare V n) (V n) (hP n) (hQ n) (freePrefixSquare_nonneg V n).isSelfAdjoint (hMean n)
    rw [ih.1] at h₁ h₂
    rw [h₁,h₂,ih.2,Finset.sum_range_succ]
    unfold freeVariance
    simp
    ring

theorem freeRawMoment_one (τ:RealTracialState A){a:ℝ}(ha:a∈Ioo 0 1):
    freeRawMoment τ (1:A) a=(freeMomentConstant a)⁻¹:=by
  have hM:freeMoment τ (1:A) a=1:=by
    unfold freeMoment
    rw [cfc_apply_one]
    simp [τ.normalized]
  have H:freeMoment τ (1:A) a=freeMomentConstant a*freeRawMoment τ 1 a:=
    (freeMoment_integral τ (show 0 ≤ (1:A) from zero_le_one) ha).2
  rw [hM] at H
  have hC:=freeMomentConstant_pos ha
  field_simp [hC.ne']
  linarith

/-- The true free-product fractional moment upper bound (all a∈(0,1)),
with a single constant independent of n, all factors, algebra and trace.
The centered alternating prefix relations are supplied explicitly. -/
theorem freeVariance_small_moment {a K:ℝ}(ha:a∈Ioo 0 1)(hK:1 ≤ K):
    ∃ C:ℝ,0 < C ∧
    ∀ (τ:RealTracialState A)(V:ℕ→A)(P Q:ℕ→StarSubalgebra ℂ A),
      (∀i,IsClosed (P i:Set A))→(∀i,freePrefixSquare V i∈P i)→(∀i,V i∈Q i)→
      (∀i,CenteredPairRelations τ (P i) (Q i))→(∀i,τ (V i*star (V i))=1)→
      (∀i,V i*star (V i) ≤ K•1)→
      ∀n,freeMoment τ (freePrefixSquare V n) a ≤ C*(1+∑i∈Finset.range n,freeVariance τ V i)^(a-1):=by
  obtain ⟨C₀,hC₀,hStep⟩:=freeRawMoment_step (A:=A) ha hK
  let β:ℝ:=1/(1-a)
  have ha':0 < 1-a:=by linarith [ha.2]
  have hβ:1 ≤ β:=(one_le_div ha').mpr (by linarith [ha.1])
  have hβp:0 < β:=by linarith
  let m₀:ℝ:=(freeMomentConstant a)⁻¹
  have hm₀:0 < m₀:=inv_pos.mpr (freeMomentConstant_pos ha)
  let B:ℝ:=min (m₀^(-β)) (β*C₀)
  have hB:0 < B:=lt_min (Real.rpow_pos_of_pos hm₀ _) (mul_pos hβp hC₀)
  let C:ℝ:=freeMomentConstant a*B^(-1/β)
  have hC:0 < C:=mul_pos (freeMomentConstant_pos ha) (Real.rpow_pos_of_pos hB _)
  refine ⟨C,hC,?_⟩
  intro τ V P Q hPc hP hQ hFree hMean hUpper n
  have hMom:=freePrefixSquare_moments τ V P Q hP hQ hFree hMean
  let m:ℕ→ℝ:=fun i=>freeRawMoment τ (freePrefixSquare V i) a
  have hmp:∀i,0 < m i:=fun i=>freeRawMoment_pos τ (freePrefixSquare_nonneg V i) (hMom i).1 ha
  have hzero:m 0=m₀:=by
    change freeRawMoment τ (star (1:A)*1) a=m₀
    rw [star_one,mul_one,freeRawMoment_one τ ha]
  have hRec:∀i,β*C₀*freeVariance τ V i ≤ m (i+1)^(-β)-m i^(-β):=by
    intro i
    have HS:=hStep τ (hPc i) (hFree i) (hP i) ((Q i).mul_mem (hQ i) ((Q i).star_mem' (hQ i)))
      (freePrefixSquare_nonneg V i) (mul_star_self_nonneg _) (hMom i).1 (hMean i) (hUpper i)
    dsimp only at HS
    rw [←freeRawMoment_true_product τ (freePrefixSquare_nonneg V i) (V i) a,←freePrefixSquare_succ] at HS
    exact inverse_moment_increment hβ hC₀.le (freeVariance_nonneg τ V i) (hmp i) (hmp (i+1)) HS
  have hInd:∀j,m₀^(-β)+β*C₀*(∑ i∈Finset.range j,freeVariance τ V i) ≤ m j^(-β):=by
    intro j
    induction j with
    | zero=>simp [hzero]
    | succ j ih=>
      rw [Finset.sum_range_succ,mul_add]
      linarith only [ih,hRec j]
  let S:ℝ:=∑ i∈Finset.range n,freeVariance τ V i
  have hS:0 ≤ S:=Finset.sum_nonneg (fun i _=>freeVariance_nonneg τ V i)
  have hLower:B*(1+S) ≤ m n^(-β):=
    (show B*(1+S) ≤ m₀^(-β)+β*C₀*S by
      have h₁:B ≤ m₀^(-β):=min_le_left ..
      have h₂:B*S ≤ β*C₀*S:=mul_le_mul_of_nonneg_right (min_le_right ..) hS
      linarith).trans (hInd n)
  have hBSp:0 < B*(1+S):=by positivity
  have hup:m n ≤ (B*(1+S))^(-1/β):=by
    apply (Real.rpow_le_rpow_iff_of_neg (Real.rpow_pos_of_pos hBSp _) (hmp n) (show -β<0 by linarith)).mp
    rw [←Real.rpow_mul hBSp.le]
    have he:(-1/β)*(-β)=1:=by field_simp
    rw [he,Real.rpow_one]
    exact hLower
  have hExp:-1/β=a-1:=by unfold β;field_simp [ha'.ne'];ring
  rw [(freeMoment_integral τ (freePrefixSquare_nonneg V n) ha).2]
  change freeMomentConstant a*m n ≤ C*(1+S)^(a-1)
  calc
    _ ≤ freeMomentConstant a*(B*(1+S))^(-1/β):=
      mul_le_mul_of_nonneg_left hup (freeMomentConstant_pos ha).le
    _=_:=by rw [Real.mul_rpow hB.le (by positivity),hExp];dsimp [C];rw [hExp];ring

end R587
