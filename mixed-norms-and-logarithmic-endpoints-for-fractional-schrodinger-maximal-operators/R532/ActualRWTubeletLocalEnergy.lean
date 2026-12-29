module
public import R532.ActualRWTubeletRichness

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem rwTubeletLabel_square_bound {δ w:ℝ}(hδ:0<δ)(hw:0<w){U V K:ℕ}
    (hU:0<U)(hV:0<V)(hUw:(U:ℝ)*w=1)(hW:((V*K:ℕ):ℝ)*((U:ℝ)*δ)=1)
    (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p)(β:ℝ)(Q:ℤ×ℤ)
    (J:Finset ((ℤ×ℤ)×(ℤ×ℤ)))
    (hX:∀a∈J,a.2.1=Q.1)
    (hY:∀a∈J,-15≤(a.2.2:ℝ)∧(a.2.2:ℝ)≤2*(U:ℝ)+15)
    (hB:∀a∈J,|((U:ℝ)*δ)*a.1.1| ≤1):
    let f(a:(ℤ×ℤ)×(ℤ×ℤ)):=rwLocalTubelet U (V*K) Q a.1 a.2
    let N(a:(ℤ×ℤ)×(ℤ×ℤ)):ℕ:=(rwTubeletRichParents δ w U (V*K) V P v β Q a.1 a.2).card
    let L:=rwLocalPointSet (V*K) P Q
    let M(t:ℤ×ℤ):ℕ:=(rwRichCoarseCells L (rwLocalWeight (V*K) Q v) ((U:ℝ)*δ) V β t).card
    (∑a∈J.filter (fun a=>2≤N a),(N a:ℝ)^2)≤
      67*(∑t∈(J.image f).filter (fun t=>2≤M t),(M t:ℝ)^2):=by
  dsimp only
  let f(a:(ℤ×ℤ)×(ℤ×ℤ)):=rwLocalTubelet U (V*K) Q a.1 a.2
  let N(a:(ℤ×ℤ)×(ℤ×ℤ)):ℕ:=(rwTubeletRichParents δ w U (V*K) V P v β Q a.1 a.2).card
  let L:=rwLocalPointSet (V*K) P Q
  let M(t:ℤ×ℤ):ℕ:=(rwRichCoarseCells L (rwLocalWeight (V*K) Q v) ((U:ℝ)*δ) V β t).card
  let A:=J.filter (fun a=>2≤N a)
  let B:=(J.image f).filter (fun t=>2≤M t)
  have hN:∀a∈J,N a≤M (f a):=fun a ha=>rwTubelet_rich_count_le_local hδ hw hU hV hUw hW P v hv β Q a.1 a.2 (hB a ha)
  have hMap:∀a∈A,f a∈B:=fun a ha=>Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp ha).1,(Finset.mem_filter.mp ha).2.trans (hN a (Finset.mem_filter.mp ha).1)⟩
  change (∑a∈A,(N a:ℝ)^2)≤67*(∑t∈B,(M t:ℝ)^2)
  rw [←Finset.sum_fiberwise_of_maps_to hMap,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro t ht
  let F:=A.filter (fun a=>f a=t)
  have hF:(F.card:ℝ)≤67:=by
    have H:=rwTubeletLocal_multiplicity (W:=V*K) hU Q J hX hY t
    have hS:F⊆J.filter (fun a=>f a=t):=Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    exact (by exact_mod_cast Finset.card_le_card hS : (F.card:ℝ)≤_).trans H
  change (∑a∈F,(N a:ℝ)^2)≤67*(M t:ℝ)^2
  calc
    _≤∑a∈F,(M t:ℝ)^2:=by
      apply Finset.sum_le_sum
      intro a ha
      obtain ⟨haA,he⟩:=Finset.mem_filter.mp ha
      have H:=hN a (Finset.mem_filter.mp haA).1
      rw [he] at H
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast H) 2
    _=(F.card:ℝ)*(M t:ℝ)^2:=by simp [nsmul_eq_mul]
    _≤_:=mul_le_mul_of_nonneg_right hF (sq_nonneg _)

theorem rwTubeletLocal_mass_energy {m n:ℕ}(hm:m≤n){δ w:ℝ}(hδ:0<δ)(hw:0<w)
    {U:ℕ}(hU:0<U)(hUw:(U:ℝ)*w=1)(hρ:(U:ℝ)*δ=rwScale 2 n)
    (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p)(Q:ℤ×ℤ)
    {β D:ℝ}(hβ:0<β)(hD:0≤D)
    (J:Finset ((ℤ×ℤ)×(ℤ×ℤ)))
    (hX:∀a∈J,a.2.1=Q.1)
    (hY:∀a∈J,-15≤(a.2.2:ℝ)∧(a.2.2:ℝ)≤2*(U:ℝ)+15)
    (hB:∀a∈J,-1≤rwScale 2 n*a.1.1∧rwScale 2 n*((a.1.1:ℝ)+1)≤1)
    (hSep:rwCoarseSeparated P (rwScale 2 m/(U:ℝ)) (2^(n-m)))
    (hMass:∀k ≤ m,∀r,rwWeightedParentMass P v (2^(n-m)*2^k) r ≤
      D*((2:ℝ)^k*rwScale 2 m)*rwWeightedParentMass P v (2^n) Q):
    let N(a:(ℤ×ℤ)×(ℤ×ℤ)):ℕ:=(rwTubeletRichParents δ w U (2^n) (2^(n-m)) P v β Q a.1 a.2).card
    (∑a∈J.filter (fun a=>2≤N a),(N a:ℝ)^2)≤
      536000000*D*(m+1)*(rwWeightedParentMass P v (2^n) Q/β)^2:=by
  let V:ℕ:=2^(n-m)
  let K:ℕ:=2^m
  let W:ℕ:=2^n
  let L:=rwLocalPointSet W P Q
  let l:=rwLocalWeight W Q v
  let f(a:(ℤ×ℤ)×(ℤ×ℤ)):=rwLocalTubelet U W Q a.1 a.2
  let T:=J.image f
  let N(a:(ℤ×ℤ)×(ℤ×ℤ)):ℕ:=(rwTubeletRichParents δ w U W V P v β Q a.1 a.2).card
  have hVK:V*K=W:=by dsimp[V,K,W];rw [←pow_add];congr 1;omega
  have hV:0<V:=by dsimp[V];positivity
  have hW:0<W:=by dsimp[W];positivity
  have hWρ:(W:ℝ)*rwScale 2 n=1:=by rw [mul_comm];exact rwScale_total_width (show 1≤(2:ℕ) by norm_num) n
  have hW':((V*K:ℕ):ℝ)*((U:ℝ)*δ)=1:=by rw [hVK,hρ];exact hWρ
  have hB':∀a∈J,|((U:ℝ)*δ)*a.1.1| ≤1:=by
    rw [hρ]
    intro a ha
    exact abs_le.mpr ⟨(hB a ha).1,by linarith [(hB a ha).2,rwScale_pos (show 0<2 by norm_num) n]⟩
  have hE:=rwTubeletLabel_square_bound hδ hw hU hV hUw hW' P v hv β Q J hX hY hB'
  rw [hVK,hρ] at hE
  have hLP:∀p∈L,rwCell (rwScale 2 n) p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1:=by
    intro p hp
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
    exact rwLocalPoint_box (rwScale_pos (by norm_num) n) hW hWρ (Finset.mem_filter.mp ha).2
  have hLT:∀t∈T,-1≤rwScale 2 n*t.1∧rwScale 2 n*((t.1:ℝ)+1)≤1:=by
    intro t ht
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp ht
    exact hB a ha
  have hLV:∀p∈L,0≤l p:=by
    intro p hp
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
    exact (by simpa only [l,rwLocalWeight,rwLocalPoint_leftInv] using hv q (Finset.mem_filter.mp hq).1)
  have hU':0<(U:ℝ):=by exact_mod_cast hU
  have hρm:(U:ℝ)*(rwScale 2 m/(U:ℝ))=rwScale 2 m:=by field_simp [hU'.ne']
  have hKρ:(K:ℝ)*((U:ℝ)*(rwScale 2 m/(U:ℝ)))=1:=by rw [hρm,mul_comm];exact rwScale_total_width (show 1≤(2:ℕ) by norm_num) m
  have hLS:=rwLocalPointSet_separated hδ (div_pos (rwScale_pos (by norm_num) m) hU') hU' hV hKρ P Q hSep
  rw [hVK,hρm] at hLS
  have hLM:∀k ≤ m,∀r,rwWeightedParentMass L l (V*2^k) r≤D*((2:ℝ)^k*rwScale 2 m)*rwWeightTotal L l:=by
    intro k hk r
    have hV'':0<V*2^k:=Nat.mul_pos hV (by positivity)
    have hF:(V*2^k)*2^(m-k)=W:=by
      rw [mul_assoc,←pow_add,show k+(m-k)=m by omega,hVK]
    have H:=rwLocalPointSet_parent_mass hV'' (2^(m-k)) P Q r v hv
    rw [hF] at H
    exact H.trans (by rw [rwLocalPointSet_total];exact hMass k hk _)
  have H:=rw_actual_lemma52 hm L T l hLV hD hβ hLP hLT hLS hLM
  dsimp only at H
  rw [Nat.cast_sum] at H
  simp only [Nat.cast_pow] at H
  change (∑a∈J.filter (fun a=>2≤N a),(N a:ℝ)^2)≤_
  apply (hE.trans (mul_le_mul_of_nonneg_left H (by norm_num))).trans_eq
  rw [rwLocalPointSet_total]
  ring

end
end R532
