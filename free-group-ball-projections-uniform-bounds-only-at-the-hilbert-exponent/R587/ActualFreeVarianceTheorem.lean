module
public import R587.PublicPaperVocabulary
public import R587.ActualFreeFamilyFinite
public import R587.ActualFreeMomentTwoSided
@[expose] public section
noncomputable section
namespace R587
open Set
open scoped CStarAlgebra ComplexOrder BigOperators

variable {A:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]

-- R587.freeTracialNorm is defined in the literal public mathematical vocabulary.

theorem free_variance_actual_moments (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(V:ℕ→A)(n:ℕ)
    (hf:FreeFamilyPrefix τ F n)(hV:∀i<n,V i∈F i)(hMean:∀i<n,τ.realTrace (V i*star (V i))=1):
    τ.realTrace (freePrefixSquare V n)=1 ∧
      τ.realTrace ((freePrefixSquare V n)^2)=1+∑ i∈Finset.range n,freeVariance τ.realTrace V i:=by
  let G:=padFreeSubalgebras F n
  let U:=padFreeElements V n
  have hF:FreeFamily τ G:=freeFamily_pad τ F n hf
  have hU:∀i,U i∈G i:=by
    intro i;by_cases hi:i<n
    · simpa [U,G,padFreeElements,padFreeSubalgebras,hi] using hV i hi
    · simp [U,G,padFreeElements,padFreeSubalgebras,hi]
  have hM:∀i,τ.realTrace (U i*star (U i))=1:=by
    intro i;by_cases hi:i<n
    · simpa [U,padFreeElements,hi] using hMean i hi
    · simp [U,padFreeElements,hi,τ.realTrace.normalized]
  have H:=freePrefixSquare_moments τ.realTrace U (freeEarlierAlgebra G) G
    (freePrefixSquare_earlier G U hU) hU (freeFamily_centeredPair τ G hF) hM n
  dsimp only [U] at H
  rw [padFreeSquare_eq V n le_rfl,padFreeVariance_sum] at H
  exact H

theorem free_variance_actual_small {a K:ℝ}(ha:a∈Ioo 0 1)(hK:1≤K):
    ∃C:ℝ,0<C∧∀ (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(V:ℕ→A)(n:ℕ),
      FreeFamilyPrefix τ F n→(∀i<n,V i∈F i)→(∀i<n,τ.realTrace (V i*star (V i))=1)→
      (∀i<n,V i*star (V i)≤K•1)→
        freeMoment τ.realTrace (freePrefixSquare V n) a ≤ C*(1+∑i∈Finset.range n,freeVariance τ.realTrace V i)^(a-1):=by
  obtain ⟨C,hC,H⟩:=freeVariance_small_moment (A:=A) ha hK
  refine ⟨C,hC,?_⟩
  intro τ F V n hf hV hMean hUpper
  let G:=padFreeSubalgebras F n
  let U:=padFreeElements V n
  have hF:FreeFamily τ G:=freeFamily_pad τ F n hf
  have hU:∀i,U i∈G i:=by
    intro i;by_cases hi:i<n
    · simpa [U,G,padFreeElements,padFreeSubalgebras,hi] using hV i hi
    · simp [U,G,padFreeElements,padFreeSubalgebras,hi]
  have hM:∀i,τ.realTrace (U i*star (U i))=1:=by
    intro i;by_cases hi:i<n
    · simpa [U,padFreeElements,hi] using hMean i hi
    · simp [U,padFreeElements,hi,τ.realTrace.normalized]
  have hB:∀i,U i*star (U i)≤K•1:=by
    intro i;by_cases hi:i<n
    · simpa [U,padFreeElements,hi] using hUpper i hi
    · simp only [U,padFreeElements,if_neg hi,star_one,mul_one]
      simpa using smul_le_smul_of_nonneg_right hK (show 0≤(1:A) from zero_le_one)
  have HH:=H τ.realTrace U (freeEarlierAlgebra G) G
    (fun i=>StarSubalgebra.isClosed_topologicalClosure _) (freePrefixSquare_earlier G U hU) hU
    (freeFamily_centeredPair τ G hF) hM hB n
  dsimp only [U] at HH
  rw [padFreeSquare_eq V n le_rfl,padFreeVariance_sum] at HH
  exact HH

theorem free_variance_actual_two_sided_moments {a K:ℝ}(ha:0<a)(ha2:a≤2)(hK:1≤K):
    ∃l u:ℝ,0<l∧0<u∧∀ (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(V:ℕ→A)(n:ℕ),
      FreeFamilyPrefix τ F n→(∀i<n,V i∈F i)→(∀i<n,τ.realTrace (V i*star (V i))=1)→
      (∀i<n,V i*star (V i)≤K•1)→
      let R:ℝ:=1+∑i∈Finset.range n,freeVariance τ.realTrace V i
      l*R^(a-1)≤freeMoment τ.realTrace (freePrefixSquare V n) a ∧
        freeMoment τ.realTrace (freePrefixSquare V n) a≤u*R^(a-1):=by
  rcases lt_trichotomy a 1 with ha1|rfl|ha1
  · obtain ⟨C,hC,H⟩:=free_variance_actual_small (A:=A) ⟨ha,ha1⟩ hK
    refine ⟨1,C,by norm_num,hC,?_⟩
    intro τ F V n hf hV hm hB
    dsimp only
    have hR:1≤1+∑i∈Finset.range n,freeVariance τ.realTrace V i:=by
      have :=Finset.sum_nonneg (fun i (_:i∈Finset.range n)=>freeVariance_nonneg τ.realTrace V i)
      linarith
    have hMom:=free_variance_actual_moments τ F V n hf hV hm
    constructor
    · simpa only [one_mul] using (freeMoment_small_lower τ.realTrace (freePrefixSquare_nonneg V n) hMom.1 hR hMom.2 ha ha1)
    · exact H τ F V n hf hV hm hB
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro τ F V n hf hV hm hB
    have hMom:=free_variance_actual_moments τ F V n hf hV hm
    simp [freeMoment_one τ.realTrace (freePrefixSquare_nonneg V n),hMom.1]
  · obtain ⟨C,hC,H⟩:=free_variance_actual_small (A:=A) (show (1/2:ℝ)∈Ioo 0 1 by norm_num) hK
    refine ⟨C^(-2*(a-1)),1,Real.rpow_pos_of_pos hC _,by norm_num,?_⟩
    intro τ F V n hf hV hm hB
    dsimp only
    have hR:1≤1+∑i∈Finset.range n,freeVariance τ.realTrace V i:=by
      have :=Finset.sum_nonneg (fun i (_:i∈Finset.range n)=>freeVariance_nonneg τ.realTrace V i)
      linarith
    have hMom:=free_variance_actual_moments τ F V n hf hV hm
    have hSmall:=H τ F V n hf hV hm hB
    have hExp:(1/2:ℝ)-1=-1/2:=by norm_num
    rw [hExp] at hSmall
    constructor
    · exact freeMoment_large_lower τ.realTrace (freePrefixSquare_nonneg V n) hMom.1 hR hC ha1 hSmall
    · simpa only [one_mul] using (freeMoment_large_upper τ.realTrace (freePrefixSquare_nonneg V n) hMom.1 hMom.2 ha1.le ha2)

/-- The literal free variance law (Lemma 2.1): arbitrary finite free
family, true complex trace-center freeness, every q∈(0,4], K≥1;
constants independent of family and number of factors. -/
theorem actual_free_variance_law {q K:ℝ}(hq:0<q)(hq4:q≤4)(hK:1≤K):
    ∃l u:ℝ,0<l∧0<u∧∀ (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(V:ℕ→A)(n:ℕ),
      FreeFamilyPrefix τ F n→(∀i<n,V i∈F i)→(∀i<n,τ.realTrace (V i*star (V i))=1)→
      (∀i<n,V i*star (V i)≤K•1)→
      let X:=freePrefixProduct V n
      let R:ℝ:=1+∑i∈Finset.range n,freeVariance τ.realTrace V i
      freeTracialNorm τ.realTrace X 2=1 ∧ freeTracialNorm τ.realTrace X 4^(4:ℕ)=R ∧
      l*R^(1/2-1/q)≤freeTracialNorm τ.realTrace X q ∧ freeTracialNorm τ.realTrace X q≤u*R^(1/2-1/q):=by
  obtain ⟨l,u,hl,hu,H⟩:=free_variance_actual_two_sided_moments (A:=A) (show 0<q/2 by positivity)
    (show q/2≤2 by linarith) hK
  refine ⟨l^(1/q),u^(1/q),Real.rpow_pos_of_pos hl _,Real.rpow_pos_of_pos hu _,?_⟩
  intro τ F V n hf hV hm hB
  dsimp only
  let R:ℝ:=1+∑i∈Finset.range n,freeVariance τ.realTrace V i
  have hR:1≤R:=by
    have :=Finset.sum_nonneg (fun i (_:i∈Finset.range n)=>freeVariance_nonneg τ.realTrace V i)
    dsimp [R];linarith
  have hp:0≤R:=by linarith
  have hMom:=free_variance_actual_moments τ F V n hf hV hm
  change τ.realTrace (freePrefixSquare V n)=1 ∧ τ.realTrace ((freePrefixSquare V n)^2)=R at hMom
  have H':=H τ F V n hf hV hm hB
  change l*R^(q/2-1)≤freeMoment τ.realTrace (freePrefixSquare V n) (q/2) ∧
    freeMoment τ.realTrace (freePrefixSquare V n) (q/2)≤u*R^(q/2-1) at H'
  refine ⟨?_,?_,?_,?_⟩
  · unfold freeTracialNorm
    change (freeMoment τ.realTrace (freePrefixSquare V n) (2/2))^(1/2:ℝ)=1
    norm_num [freeMoment_one τ.realTrace (freePrefixSquare_nonneg V n),hMom.1]
  · unfold freeTracialNorm
    change ((freeMoment τ.realTrace (freePrefixSquare V n) (4/2))^(1/4:ℝ))^(4:ℕ)=R
    rw [show (4/2:ℝ)=2 by norm_num,freeMoment_two τ.realTrace (freePrefixSquare_nonneg V n),hMom.2,
      ←Real.rpow_natCast,←Real.rpow_mul hp]
    norm_num
  · have Hlo:=Real.rpow_le_rpow (mul_nonneg hl.le (Real.rpow_nonneg hp _)) H'.1 (one_div_nonneg.mpr hq.le)
    rw [Real.mul_rpow hl.le (Real.rpow_nonneg hp _),←Real.rpow_mul hp] at Hlo
    have he:(q/2-1)*(1/q)=1/2-1/q:=by field_simp <;> ring
    rw [he] at Hlo
    exact Hlo
  · have Hup:=Real.rpow_le_rpow (freeMoment_pos τ.realTrace (freePrefixSquare_nonneg V n) hMom.1 (by positivity:0<q/2)).le
      H'.2 (one_div_nonneg.mpr hq.le)
    rw [Real.mul_rpow hu.le (Real.rpow_nonneg hp _),←Real.rpow_mul hp] at Hup
    have he:(q/2-1)*(1/q)=1/2-1/q:=by field_simp <;> ring
    rw [he] at Hup
    exact Hup

end R587
