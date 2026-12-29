module
public import R532.ActualAnnularCubicPartition

@[expose] public section
namespace R532
open Set MeasureTheory Filter Function R532.CFJLZSelection
open scoped ENNReal NNReal BigOperators Classical
noncomputable section

theorem cubic_window_count {L Q:ℝ}(hL:0<L)(hQ:0≤Q)(N:ℕ)(hN:Q+2<(N:ℝ))
    (T:Finset ℤ)(y:ℝ):
    (T.filter (fun l=>y∈actualSpatialWindow (cubicGridCenter L l) (Q*L))).card≤2*N+1:=by
  let v:=2*Real.pi*y/L
  let j:ℤ:=⌊v⌋
  have hs:T.filter (fun l=>y∈actualSpatialWindow (cubicGridCenter L l) (Q*L))⊆
      Finset.Icc (j-N) (j+N):=by
    intro l hl
    have H: y∈actualSpatialWindow (cubicGridCenter L l) (Q*L):=(Finset.mem_filter.mp hl).2
    have H₁:((l:ℝ)+1/2-Q)*L≤2*Real.pi*y:=by
      have h: cubicGridCenter L l-Q*L≤y*(2*Real.pi):=(div_le_iff₀ Real.two_pi_pos).mp H.1
      unfold cubicGridCenter at h
      nlinarith
    have H₂:2*Real.pi*y≤((l:ℝ)+1/2+Q)*L:=by
      have h:y*(2*Real.pi)≤cubicGridCenter L l+Q*L:=(le_div_iff₀ Real.two_pi_pos).mp H.2
      unfold cubicGridCenter at h
      nlinarith
    have h₁:(l:ℝ)+1/2-Q≤v:=(le_div_iff₀ hL).mpr H₁
    have h₂:v≤(l:ℝ)+1/2+Q:=(div_le_iff₀ hL).mpr H₂
    have hj₁:(j:ℝ)≤v:=Int.floor_le _
    have hj₂:v<(j:ℝ)+1:=Int.lt_floor_add_one _
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (j:ℝ)-N≤l by linarith),
      by exact_mod_cast (show (l:ℝ)≤(j:ℝ)+N by linarith)⟩
  have H:=Finset.card_le_card hs
  rw[Int.card_Icc] at H
  have he:(j+(N:ℤ)+1-(j-(N:ℤ))).toNat=2*N+1:=by omega
  rwa[he] at H

theorem cubic_window_overlap {L Q:ℝ}(hL:0<L)(hQ:0≤Q)(N:ℕ)(hN:Q+2<(N:ℝ))
    (T:Finset ℤ)(f:ℝ→ℝ)(hf:Integrable f)(hfn:∀y,0≤f y):
    ∑l∈T,∫y in actualSpatialWindow (cubicGridCenter L l) (Q*L),f y
      ≤(2*(N:ℝ)+1)*(∫y,f y):=by
  have hI(l:ℤ):Integrable ((actualSpatialWindow (cubicGridCenter L l) (Q*L)).indicator f):=
    hf.indicator (actualSpatialWindow_measurable _ _)
  simp_rw[←integral_indicator (actualSpatialWindow_measurable _ _)]
  rw[←integral_finsetSum _ (fun i _=>hI i),←integral_const_mul]
  apply integral_mono
  · exact integrable_finsetSum _ (fun i _=>hI i)
  · exact hf.const_mul _
  intro y
  have he:(∑l∈T, (actualSpatialWindow (cubicGridCenter L l) (Q*L)).indicator f y)=
      ((T.filter (fun l=>y∈actualSpatialWindow (cubicGridCenter L l) (Q*L))).card:ℝ)*f y:=by
    simp only [Set.indicator_apply]
    rw[←Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  dsimp only
  rw[he]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cubic_window_count hL hQ N hN T y) (hfn y)

theorem cubic_piece_window_sum {L Q:ℝ}(hL:0<L)(hQ:0≤Q)(N:ℕ)(hN:Q+2<(N:ℝ))
    (K:ℕ)(P:Finset (ℕ×ℤ))(hP:∀i∈P,i.1<K)
    (f:ℕ→ℝ→ℝ)(hf:∀k<K,Integrable (f k))(hfn:∀k y,0≤f k y):
    ∑i∈P,∫y in actualSpatialWindow (cubicGridCenter L i.2) (Q*L),f i.1 y≤
      (2*(N:ℝ)+1)*(∑k∈Finset.range K,∫y,f k y):=by
  let T:=P.image Prod.snd
  have hSub:P⊆(Finset.range K).product T:=by
    intro i hi
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (hP i hi),Finset.mem_image_of_mem _ hi⟩
  calc
    _≤∑i∈(Finset.range K).product T,∫y in actualSpatialWindow (cubicGridCenter L i.2) (Q*L),f i.1 y:=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun i _ _=>integral_nonneg (hfn i.1))
    _=∑k∈Finset.range K,∑l∈T,∫y in actualSpatialWindow (cubicGridCenter L l) (Q*L),f k y:=by exact Finset.sum_product _ _ _
    _≤∑k∈Finset.range K,(2*(N:ℝ)+1)*(∫y,f k y):=
      Finset.sum_le_sum (fun k hk=>cubic_window_overlap hL hQ N hN T (f k) (hf k (Finset.mem_range.mp hk)) (hfn k))
    _=_:=by rw[Finset.mul_sum]

end
end R532
