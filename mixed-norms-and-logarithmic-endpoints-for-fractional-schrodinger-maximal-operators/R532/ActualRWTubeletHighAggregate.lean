module
public import R532.ActualRWTubeletPatch

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem rwTubeletPatch_high_local {m n:ℕ}(hm:m≤n){δ w:ℝ}(hδ:0<δ)(hw:0<w)
    {U:ℕ}(hU:0<U)(hUw:(U:ℝ)*w=1)(hρ:(U:ℝ)*δ=rwScale 2 n)
    (P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p)(Q:ℤ×ℤ)
    {β D:ℝ}(hβ:0<β)(hD:0≤D)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hT:∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    (hSep:rwCoarseSeparated P (rwScale 2 m/(U:ℝ)) (2^(n-m)))
    (hMass:∀k ≤ m,∀r,rwWeightedParentMass P v (2^(n-m)*2^k) r ≤
      D*((2:ℝ)^k*rwScale 2 m)*rwWeightedParentMass P v (2^n) Q):
    let J:=rwTubeletPatchAtQ δ w U (2^n) P T Q
    let N(a:(ℤ×ℤ)×(ℤ×ℤ)):ℕ:=(rwTubeletRichParents δ w U (2^n) (2^(n-m)) P v β Q a.1 a.2).card
    (∑a∈J.filter (fun a=>2≤N a),(N a:ℝ)^2)≤
      536000000*D*(m+1)*(rwWeightedParentMass P v (2^n) Q/β)^2:=by
  let J:=rwTubeletPatchAtQ δ w U (2^n) P T Q
  have hW:0<(2^n:ℕ):=by positivity
  have hWρ:((2^n:ℕ):ℝ)*((U:ℝ)*δ)=1:=by rw [hρ,mul_comm];exact rwScale_total_width (show 1≤(2:ℕ) by norm_num) n
  have hUw':0<(U:ℝ):=by exact_mod_cast hU
  have hScale:((2^n:ℕ):ℝ)*δ=w:=by
    apply mul_right_cancel₀ hUw'.ne'
    calc
      _=((2^n:ℕ):ℝ)*((U:ℝ)*δ):=by ring
      _=1:=hWρ
      _=_:=by rw [mul_comm,hUw]
  have hX:∀a∈J,a.2.1=Q.1:=by
    rintro ⟨B,u⟩ ha
    obtain ⟨p,hp,hpQ,hpu,t,ht,hBt,hFine⟩:=rwTubeletPatchAtQ_mem.mp ha
    exact hpu ▸ (rwTubeletLabel_x hδ hw (U:=U) hW hScale hpQ : (rwTubeletLabel δ w U B p).1=Q.1)
  have hY:∀a∈J,-15≤(a.2.2:ℝ)∧(a.2.2:ℝ)≤2*(U:ℝ)+15:=by
    rintro ⟨B,u⟩ ha
    obtain ⟨p,hp,hpQ,hpu,t,ht,hBt,hFine⟩:=rwTubeletPatchAtQ_mem.mp ha
    have H:=rwTubeletLabel_strip hδ hw hU hUw B (hP p hp)
    rw [hpu] at H
    have hX:0≤w*u.1∧w*u.1≤1:=⟨(H (rwCell_lower_mem hw u)).1.1,(H (rwCell_lower_mem hw u)).1.2.le⟩
    exact rwTubeletLabel_y_bound hw hU hUw hX hFine
  have hB:∀a∈J,-1≤rwScale 2 n*a.1.1∧rwScale 2 n*((a.1.1:ℝ)+1)≤1:=by
    rintro ⟨B,u⟩ ha
    obtain ⟨p,hp,hpQ,hpu,t,ht,hBt,hFine⟩:=rwTubeletPatchAtQ_mem.mp ha
    have H:=rwTubeletParent_slope hδ hU hW hWρ (hT t ht)
    rw [hρ,hBt] at H
    exact H
  exact rwTubeletLocal_mass_energy hm hδ hw hU hUw hρ P v hv Q hβ hD J hX hY hB hSep hMass

theorem rwParentMass_total (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(W:ℕ):
    (∑Q∈P.image (rwParent W),rwWeightedParentMass P v W Q)=rwWeightTotal P v:=by
  unfold rwWeightedParentMass rwWeightTotal
  rw [Finset.sum_fiberwise_of_maps_to (fun p hp=>Finset.mem_image_of_mem (rwParent W) hp)]

theorem rwParentMass_sq_bound (P:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p)
    (W:ℕ){D:ℝ}(hD:0≤D)
    (hMass:∀Q∈P.image (rwParent W),rwWeightedParentMass P v W Q≤
      D*rwWeightTotal P v/(P.image (rwParent W)).card):
    (∑Q∈P.image (rwParent W),(rwWeightedParentMass P v W Q)^2)≤
      D*(rwWeightTotal P v)^2/(P.image (rwParent W)).card:=by
  let J:=P.image (rwParent W)
  let M:=rwWeightTotal P v
  have hM:0≤M:=Finset.sum_nonneg hv
  have hJ:∀Q,0≤rwWeightedParentMass P v W Q:=fun Q=>Finset.sum_nonneg (fun p hp=>hv p (Finset.mem_filter.mp hp).1)
  calc
    _≤∑Q∈J,rwWeightedParentMass P v W Q*(D*M/J.card):=by
      apply Finset.sum_le_sum
      intro Q hQ
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hMass Q hQ) (hJ Q)
    _=M*(D*M/J.card):=by rw [←Finset.sum_mul,rwParentMass_total]
    _=_:=by dsimp[M,J];ring

theorem rwTubeletPatch_high_global {m n:ℕ}(hm:m≤n){δ w:ℝ}(hδ:0<δ)(hw:0<w)
    {U:ℕ}(hU:0<U)(hUw:(U:ℝ)*w=1)(hρ:(U:ℝ)*δ=rwScale 2 n)
    (P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(hv:∀p∈P,0≤v p)
    {β D B:ℝ}(hβ:0<β)(hD:0≤D)(hB:0≤B)
    (hP:∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)
    (hT:∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)
    (hSep:rwCoarseSeparated P (rwScale 2 m/(U:ℝ)) (2^(n-m)))
    (hMass:∀Q∈P.image (rwParent (2^n)),∀k ≤ m,∀r,rwWeightedParentMass P v (2^(n-m)*2^k) r ≤
      D*((2:ℝ)^k*rwScale 2 m)*rwWeightedParentMass P v (2^n) Q)
    (hUniform:∀Q∈P.image (rwParent (2^n)),rwWeightedParentMass P v (2^n) Q≤
      B*rwWeightTotal P v/(P.image (rwParent (2^n))).card):
    let J(Q:ℤ×ℤ):=rwTubeletPatchAtQ δ w U (2^n) P T Q
    let N(Q:ℤ×ℤ)(a:(ℤ×ℤ)×(ℤ×ℤ)):ℕ:=(rwTubeletRichParents δ w U (2^n) (2^(n-m)) P v β Q a.1 a.2).card
    (∑Q∈P.image (rwParent (2^n)),∑a∈(J Q).filter (fun a=>2≤N Q a),(N Q a:ℝ)^2)≤
      536000000*D*B*(m+1)*(rwWeightTotal P v/β)^2/(P.image (rwParent (2^n))).card:=by
  dsimp only
  let W:ℕ:=2^n
  let S:=P.image (rwParent W)
  let A:ℝ:=536000000*D*(m+1)/β^2
  have hA:0≤A:=by dsimp[A];positivity
  calc
    _≤∑Q∈S,A*(rwWeightedParentMass P v W Q)^2:=by
      apply Finset.sum_le_sum
      intro Q hQ
      have H:=rwTubeletPatch_high_local hm hδ hw hU hUw hρ P T v hv Q hβ hD hP hT hSep (hMass Q hQ)
      exact H.trans_eq (by dsimp[A,W];ring)
    _=A*(∑Q∈S,(rwWeightedParentMass P v W Q)^2):=by rw [Finset.mul_sum]
    _≤A*(B*(rwWeightTotal P v)^2/S.card):=mul_le_mul_of_nonneg_left (rwParentMass_sq_bound P v hv W hB hUniform) hA
    _=_:=by dsimp[A,S,W];ring

end
end R532
