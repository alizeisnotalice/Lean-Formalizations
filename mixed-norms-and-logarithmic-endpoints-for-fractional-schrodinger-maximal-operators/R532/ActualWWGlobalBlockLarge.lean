module
public import R532.ActualWWGlobalBlockSmall

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 4500000

/-- Large interval transfer from the actual original fine common
horizontal fibres to the nested physical coarse rows. The fine
bound is on a genuine interval with radius 2(r+δ_n). -/
theorem wwGlobal_nested_large_transfer (n j k K:ℕ){C d₁ e B r₀:ℝ}
    (hC:0 ≤  C)(hK:0<K)(hd₁:0 ≤  d₁)(he:0 ≤  e)(he1:e ≤ 1)(hB:0 ≤  B)
    (p:GridPoint)(F U Q:Finset TubeLabel)(W:TubeLabel → Finset TubeLabel)
    (hF:F⊆U)(hQ:Q⊆F.image (coarseLabel (j+k)))
    (hNear:∀q ∈ Q,incidence (delta n) C p q)
    (hUniform:∀i ∈ wwGlobalParentSlopes (j+k) F,(F.filter (fun T=>(coarseLabel (j+k) T).1=i)).card=K)
    (hP:∀q ∈ Q,∀v ∈ W q,coarseLabel j v=q)(hW:∀q ∈ Q,((W q).card:ℝ) ≤  d₁)
    (hOrig:∀a r:ℝ,r₀ ≤  r → ((U.filter (fun T=>|gridX (delta (n+(j+k))) T-a| ≤  r)).card:ℝ) ≤  B*r^e)
    (a r:ℝ)(hr:delta n ≤  r)(hr₀:r₀ ≤  r):
    (((Q.biUnion W).filter (fun v=>|gridX (delta (n+j)) v-a| ≤  r)).card:ℝ) ≤ 
      (4*d₁*(2*C+1)*B/K)*r^e:=by
  have hr0:0<r:=(delta_pos n).trans_le hr
  have hR:=wwGlobal_nested_window_large (n:=n) Q W hP hW a r
  have hCount:=wwGlobal_coarse_count_full_fibres n (j+k) K hC hK p F Q U hF hQ hNear hUniform a (r+delta n) (by linarith)
  have hBorig:=hOrig a (2*(r+delta n)) (by linarith [delta_pos n])
  have hPow:(2*(r+delta n))^e ≤ 4*r^e:=by
    calc
      _ ≤ (4*r)^e:=Real.rpow_le_rpow (by positivity [delta_pos n]) (by linarith) he
      _ ≤ _:=by
        rw [Real.mul_rpow (by norm_num) hr0.le]
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0.le _)
        have H:=Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ) ≤ 4) he1
        rwa [Real.rpow_one] at H
  have hCoeff:0 ≤ 2*C+1:=by linarith
  have hKp:0<(K:ℝ):=by exact_mod_cast hK
  have hQbound:(K:ℝ)*((Q.filter (fun q=>|gridX (delta n) q-a| ≤  r+delta n)).card:ℝ) ≤ (2*C+1)*(B*(4*r^e)):=
    hCount.trans (mul_le_mul_of_nonneg_left (hBorig.trans (mul_le_mul_of_nonneg_left hPow hB)) hCoeff)
  apply (le_of_mul_le_mul_right ?_ hKp)
  calc
    _ ≤ (d₁*((Q.filter (fun q=>|gridX (delta n) q-a| ≤  r+delta n)).card:ℝ))*K:=mul_le_mul_of_nonneg_right hR hKp.le
    _=d₁*((K:ℝ)*((Q.filter (fun q=>|gridX (delta n) q-a| ≤  r+delta n)).card:ℝ)):=by ring
    _ ≤  d₁*((2*C+1)*(B*(4*r^e))):=mul_le_mul_of_nonneg_left hQbound hd₁
    _=_:=by field_simp [hKp.ne'] <;> ring

/-- Row cardinality of actual retained fine incidences selected over
physical R-cells, independently of their horizontal alignment. -/
theorem wwGlobal_retained_blocks (m K:ℕ)(F Y Q:Finset TubeLabel)(hY:Y⊆F)
    (hCover:∀T ∈ Y,coarseLabel m T ∈ Q)
    (hUniform:∀i ∈ wwGlobalParentSlopes m F,(F.filter (fun T=>(coarseLabel m T).1=i)).card=K):
    Y.card ≤  K*Q.card:=by
  rw [Finset.card_eq_sum_card_image (coarseLabel m) Y]
  have hQ:Y.image (coarseLabel m)⊆Q:=by
    intro T hT
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hT
    exact hCover u hu
  calc
    _ ≤ ∑T ∈ Y.image (coarseLabel m),K:=by
      apply Finset.sum_le_sum
      intro T hT
      obtain ⟨u,hu,he⟩:=Finset.mem_image.mp hT
      have hi:T.1 ∈ wwGlobalParentSlopes m F:=Finset.mem_image.mpr ⟨u,hY hu,congrArg Prod.fst he⟩
      have H:(Y.filter (fun v=>coarseLabel m v=T))⊆F.filter (fun v=>(coarseLabel m v).1=T.1):=by
        intro v hv;obtain ⟨hvY,hvT⟩:=Finset.mem_filter.mp hv
        exact Finset.mem_filter.mpr ⟨hY hvY,congrArg Prod.fst hvT⟩
      exact (Finset.card_le_card H).trans_eq (hUniform T.1 hi)
    _ ≤ ∑T ∈ Q,K:=Finset.sum_le_sum_of_subset_of_nonneg hQ (fun _ _ _=>Nat.zero_le _)
    _=_:=by simp [mul_comm]

end
end R532.OS29
