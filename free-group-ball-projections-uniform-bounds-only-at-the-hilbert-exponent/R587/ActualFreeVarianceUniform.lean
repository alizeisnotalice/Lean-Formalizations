module
public import R587.ActualFreeVarianceTheorem
@[expose] public section
noncomputable section
namespace R587
open Set MeasureTheory Filter
open scoped CStarAlgebra ComplexOrder BigOperators Topology
universe u

/-! Uniform versions of the exact scalar recurrence; all constants are
chosen before the ambient algebra and its trace, not merely before n. -/

theorem freeRawMoment_step_uniform {a K:ℝ}(ha:a∈Ioo 0 1)(hK:1  ≤  K):
    ∃ C:ℝ,0 < C ∧
    ∀ (A:Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (τ:RealTracialState A){P Q:StarSubalgebra ℂ A}
      (hP:IsClosed (P:Set A))(H:CenteredPairRelations τ P Q)
      {D B:A}(hDP:D∈P)(hBQ:B∈Q)(hD:0  ≤  D)(hB:0  ≤  B)(hm:τ D=1)(hBm:τ B=1)(hBK:B ≤ K•1),
      let E:=freeSqrt D*B*freeSqrt D
      C*τ ((B-1)^2)*(freeRawMoment τ D a)^(1+1/(1-a)) ≤ 
        freeRawMoment τ D a-freeRawMoment τ E a:=by
  obtain ⟨C₀,hC₀,hCauchy⟩:=freeMoment_square_lower ha
  have hk:0 < K:=by linarith
  let C:=a*C₀/(2*K)
  refine ⟨C,div_pos (mul_pos ha.1 hC₀) (by positivity),?_⟩
  intro A _ _ _ τ P Q hP H D B hDP hBQ hD hB hm hBm hBK
  dsimp only
  let E:=freeSqrt D*B*freeSqrt D
  let v:=τ ((B-1)^2)
  have hE:0  ≤  E:=(freeSqrt_sandwich hD hB hBK).1
  have hEm:τ E=1:=(free_sandwich_mean τ H hDP hBQ hD hB hBm).trans hm
  have hV:0  ≤  v:=by
    unfold v
    apply τ.nonneg
    have hstar:star (B-1)=B-1:=by rw [star_sub,show star B=B from hB.isSelfAdjoint,star_one]
    simpa only [hstar,←pow_two] using star_mul_self_nonneg (B-1)
  obtain ⟨hG,hH,hIBP⟩:=freeMoment_ibp τ hD hm ha
  have hDint:IntegrableOn (fun t:ℝ=>t^(a-1)*freeResolventDeficit τ D t) (Ioi 0):=(freeMoment_integral τ hD ha).1
  have hEint:IntegrableOn (fun t:ℝ=>t^(a-1)*freeResolventDeficit τ E t) (Ioi 0):=(freeMoment_integral τ hE ha).1
  have Hsub:∀t∈Ioi (0:ℝ),
     (v/K)*(t^(a-1)*freeResolventDeficit τ D t*(-t*deriv (freeResolventDeficit τ D) t)) ≤ 
       t^(a-1)*freeResolventDeficit τ D t-t^(a-1)*freeResolventDeficit τ E t:=by
    intro t ht
    have HS:=free_resolvent_deficit_step τ hP H hDP hBQ hD hB hBm hK hBK ht
    dsimp only at HS
    have hb:=mul_le_mul_of_nonneg_left HS (Real.rpow_nonneg (le_of_lt ht) (a-1))
    dsimp [v,E]
    nlinarith only [hb]
  have HInt:=setIntegral_mono_on (hH.const_mul (v/K)) (hDint.sub hEint) measurableSet_Ioi Hsub
  have heq:(∫ t in Ioi 0,t^(a-1)*freeResolventDeficit τ D t-t^(a-1)*freeResolventDeficit τ E t)=
      freeRawMoment τ D a-freeRawMoment τ E a:=integral_sub hDint hEint
  change (∫ t in Ioi 0,(v/K)*(t^(a-1)*freeResolventDeficit τ D t*(-t*deriv (freeResolventDeficit τ D) t)))≤
    (∫ t in Ioi 0,t^(a-1)*freeResolventDeficit τ D t-t^(a-1)*freeResolventDeficit τ E t) at HInt
  rw [integral_const_mul,heq,hIBP] at HInt
  have hJ:=hCauchy (freeResolventDeficit τ D)
    (fun t ht=>(freeResolventDeficit_bounds τ hD hm ht).1)
    (fun t ht=>(freeResolventDeficit_bounds τ hD hm ht).2.2)
    hDint hG _ (freeRawMoment_pos τ hD hm ha) rfl
  have hlow:=mul_le_mul_of_nonneg_left hJ (show 0 ≤ (v/K)*(a/2) from mul_nonneg (div_nonneg hV hk.le) (div_nonneg ha.1.le (by norm_num)))
  calc
    _=(v/K)*(a/2)*(C₀*(freeRawMoment τ D a)^(1+1/(1-a))):=by
      dsimp [C,v];ring
    _ ≤ _:=hlow
    _ ≤ _:=by
      change (v/K)*(a/2)*(∫ t in Ioi 0,t^(a-1)*freeResolventDeficit τ D t^2)≤freeRawMoment τ D a-freeRawMoment τ E a
      rw [mul_assoc]
      exact HInt


theorem freeVariance_small_moment_uniform {a K:ℝ}(ha:a∈Ioo 0 1)(hK:1 ≤ K):
    ∃ C:ℝ,0 < C ∧
    ∀ (A:Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (τ:RealTracialState A)(V:ℕ→A)(P Q:ℕ→StarSubalgebra ℂ A),
      (∀i,IsClosed (P i:Set A))→(∀i,freePrefixSquare V i∈P i)→(∀i,V i∈Q i)→
      (∀i,CenteredPairRelations τ (P i) (Q i))→(∀i,τ (V i*star (V i))=1)→
      (∀i,V i*star (V i) ≤ K•1)→
      ∀n,freeMoment τ (freePrefixSquare V n) a ≤ C*(1+∑i∈Finset.range n,freeVariance τ V i)^(a-1):=by
  obtain ⟨C₀,hC₀,hStep⟩:=freeRawMoment_step_uniform ha hK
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
  intro A _ _ _ τ V P Q hPc hP hQ hFree hMean hUpper n
  have hMom:=freePrefixSquare_moments τ V P Q hP hQ hFree hMean
  let m:ℕ→ℝ:=fun i=>freeRawMoment τ (freePrefixSquare V i) a
  have hmp:∀i,0 < m i:=fun i=>freeRawMoment_pos τ (freePrefixSquare_nonneg V i) (hMom i).1 ha
  have hzero:m 0=m₀:=by
    change freeRawMoment τ (star (1:A)*1) a=m₀
    rw [star_one,mul_one,freeRawMoment_one τ ha]
  have hRec:∀i,β*C₀*freeVariance τ V i ≤ m (i+1)^(-β)-m i^(-β):=by
    intro i
    have HS:=hStep A τ (hPc i) (hFree i) (hP i) ((Q i).mul_mem (hQ i) ((Q i).star_mem' (hQ i)))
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


theorem free_variance_actual_small_uniform {a K:ℝ}(ha:a∈Ioo 0 1)(hK:1≤K):
    ∃C:ℝ,0<C∧∀ (A:Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(V:ℕ→A)(n:ℕ),
      FreeFamilyPrefix τ F n→(∀i<n,V i∈F i)→(∀i<n,τ.realTrace (V i*star (V i))=1)→
      (∀i<n,V i*star (V i)≤K•1)→
        freeMoment τ.realTrace (freePrefixSquare V n) a ≤ C*(1+∑i∈Finset.range n,freeVariance τ.realTrace V i)^(a-1):=by
  obtain ⟨C,hC,H⟩:=freeVariance_small_moment_uniform ha hK
  refine ⟨C,hC,?_⟩
  intro A _ _ _ τ F V n hf hV hMean hUpper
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
  have HH:=H A τ.realTrace U (freeEarlierAlgebra G) G
    (fun i=>StarSubalgebra.isClosed_topologicalClosure _) (freePrefixSquare_earlier G U hU) hU
    (freeFamily_centeredPair τ G hF) hM hB n
  dsimp only [U] at HH
  rw [padFreeSquare_eq V n le_rfl,padFreeVariance_sum] at HH
  exact HH


theorem free_variance_actual_two_sided_moments_uniform {a K:ℝ}(ha:0<a)(ha2:a≤2)(hK:1≤K):
    ∃l u:ℝ,0<l∧0<u∧∀ (A:Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(V:ℕ→A)(n:ℕ),
      FreeFamilyPrefix τ F n→(∀i<n,V i∈F i)→(∀i<n,τ.realTrace (V i*star (V i))=1)→
      (∀i<n,V i*star (V i)≤K•1)→
      let R:ℝ:=1+∑i∈Finset.range n,freeVariance τ.realTrace V i
      l*R^(a-1)≤freeMoment τ.realTrace (freePrefixSquare V n) a ∧
        freeMoment τ.realTrace (freePrefixSquare V n) a≤u*R^(a-1):=by
  rcases lt_trichotomy a 1 with ha1|rfl|ha1
  · obtain ⟨C,hC,H⟩:=free_variance_actual_small_uniform ⟨ha,ha1⟩ hK
    refine ⟨1,C,by norm_num,hC,?_⟩
    intro A _ _ _ τ F V n hf hV hm hB
    dsimp only
    have hR:1≤1+∑i∈Finset.range n,freeVariance τ.realTrace V i:=by
      have :=Finset.sum_nonneg (fun i (_:i∈Finset.range n)=>freeVariance_nonneg τ.realTrace V i)
      linarith
    have hMom:=free_variance_actual_moments τ F V n hf hV hm
    constructor
    · simpa only [one_mul] using (freeMoment_small_lower τ.realTrace (freePrefixSquare_nonneg V n) hMom.1 hR hMom.2 ha ha1)
    · exact H A τ F V n hf hV hm hB
  · refine ⟨1,1,by norm_num,by norm_num,?_⟩
    intro A _ _ _ τ F V n hf hV hm hB
    have hMom:=free_variance_actual_moments τ F V n hf hV hm
    simp [freeMoment_one τ.realTrace (freePrefixSquare_nonneg V n),hMom.1]
  · obtain ⟨C,hC,H⟩:=free_variance_actual_small_uniform (show (1/2:ℝ)∈Ioo 0 1 by norm_num) hK
    refine ⟨C^(-2*(a-1)),1,Real.rpow_pos_of_pos hC _,by norm_num,?_⟩
    intro A _ _ _ τ F V n hf hV hm hB
    dsimp only
    have hR:1≤1+∑i∈Finset.range n,freeVariance τ.realTrace V i:=by
      have :=Finset.sum_nonneg (fun i (_:i∈Finset.range n)=>freeVariance_nonneg τ.realTrace V i)
      linarith
    have hMom:=free_variance_actual_moments τ F V n hf hV hm
    have hSmall:=H A τ F V n hf hV hm hB
    have hExp:(1/2:ℝ)-1=-1/2:=by norm_num
    rw [hExp] at hSmall
    constructor
    · exact freeMoment_large_lower τ.realTrace (freePrefixSquare_nonneg V n) hMom.1 hR hC ha1 hSmall
    · simpa only [one_mul] using (freeMoment_large_upper τ.realTrace (freePrefixSquare_nonneg V n) hMom.1 hMom.2 ha1.le ha2)


theorem actual_free_variance_law_uniform {q K:ℝ}(hq:0<q)(hq4:q≤4)(hK:1≤K):
    ∃l u:ℝ,0<l∧0<u∧∀ (A:Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (τ:ComplexTracialState A)(F:ℕ→StarSubalgebra ℂ A)(V:ℕ→A)(n:ℕ),
      FreeFamilyPrefix τ F n→(∀i<n,V i∈F i)→(∀i<n,τ.realTrace (V i*star (V i))=1)→
      (∀i<n,V i*star (V i)≤K•1)→
      let X:=freePrefixProduct V n
      let R:ℝ:=1+∑i∈Finset.range n,freeVariance τ.realTrace V i
      freeTracialNorm τ.realTrace X 2=1 ∧ freeTracialNorm τ.realTrace X 4^(4:ℕ)=R ∧
      l*R^(1/2-1/q)≤freeTracialNorm τ.realTrace X q ∧ freeTracialNorm τ.realTrace X q≤u*R^(1/2-1/q):=by
  obtain ⟨l,u,hl,hu,H⟩:=free_variance_actual_two_sided_moments_uniform (show 0<q/2 by positivity)
    (show q/2≤2 by linarith) hK
  refine ⟨l^(1/q),u^(1/q),Real.rpow_pos_of_pos hl _,Real.rpow_pos_of_pos hu _,?_⟩
  intro A _ _ _ τ F V n hf hV hm hB
  dsimp only
  let R:ℝ:=1+∑i∈Finset.range n,freeVariance τ.realTrace V i
  have hR:1≤R:=by
    have :=Finset.sum_nonneg (fun i (_:i∈Finset.range n)=>freeVariance_nonneg τ.realTrace V i)
    dsimp [R];linarith
  have hp:0≤R:=by linarith
  have hMom:=free_variance_actual_moments τ F V n hf hV hm
  change τ.realTrace (freePrefixSquare V n)=1 ∧ τ.realTrace ((freePrefixSquare V n)^2)=R at hMom
  have H':=H A τ F V n hf hV hm hB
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
