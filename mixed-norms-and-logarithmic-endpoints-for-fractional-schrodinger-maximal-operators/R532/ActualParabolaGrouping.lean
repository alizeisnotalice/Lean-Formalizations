module
public import R532.ActualParabolaGridRefinement

@[expose] public section
namespace R532.Decoupling
open MeasureTheory Set FourierTransform Finset
open scoped Classical BigOperators ENNReal NNReal FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

theorem packet_norm_sum_sq {ι:Type*}(s:Finset ι)(f:ι→Packet)(x:Plane):
    ‖(∑i ∈ s,f i) x‖^2 ≤ (s.card:ℝ)*∑i ∈ s,‖f i x‖^2:=by
  simp only [SchwartzMap.sum_apply]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans sq_sum_le_card_mul_sum_sq

theorem packet_norm_sum_four {ι:Type*}(s:Finset ι)(f:ι→Packet)(x:Plane):
    ‖(∑i ∈ s,f i) x‖^4 ≤ (s.card:ℝ)^3*∑i ∈ s,‖f i x‖^4:=by
  have h:=packet_norm_sum_sq s f x
  calc
    _ = (‖(∑i ∈ s,f i) x‖^2)^2:=by ring
    _ ≤ ((s.card:ℝ)*∑i ∈ s,‖f i x‖^2)^2:=pow_le_pow_left₀ (sq_nonneg _) h _
    _ = (s.card:ℝ)^2*(∑i ∈ s,‖f i x‖^2)^2:=by ring
    _ ≤ (s.card:ℝ)^2*((s.card:ℝ)*∑i ∈ s,(‖f i x‖^2)^2):=
      mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq (sq_nonneg _)
    _ = _:=by
      have hsum:(∑i ∈ s,(‖f i x‖^2)^2)=∑i ∈ s,‖f i x‖^4:=by
        apply Finset.sum_congr rfl; intro i hi; ring
      rw [hsum]
      ring

/-- Trivial grouped (2,4) moment with the exact cardinality loss. -/
theorem mixed24_grouping {ι κ:Type*}(s:Finset ι)(t:Finset κ)(f:ι→Packet)(g:κ→Packet):
    mixed24 (∑i ∈ s,f i) (∑j ∈ t,g j) ≤
      ((s.card:ℝ)*(t.card:ℝ)^3)*∑i ∈ s,∑j ∈ t,mixed24 (f i) (g j):=by
  classical
  let c:ℝ:=(s.card:ℝ)*(t.card:ℝ)^3
  have hin:∀i ∈ s,∀j ∈ t,Integrable (fun x=>‖f i x‖^2*‖g j x‖^4) volume:=
    fun i _ j _=>packetTriple_integrable (f i) (g j)
  have hs:∀i ∈ s,Integrable (fun x=>∑j ∈ t,‖f i x‖^2*‖g j x‖^4) volume:=
    fun i hi=>integrable_finsetSum _ (hin i hi)
  have hi:Integrable (fun x=>c*∑i ∈ s,∑j ∈ t,‖f i x‖^2*‖g j x‖^4) volume:=
    (integrable_finsetSum _ hs).const_mul _
  unfold mixed24
  calc
    _ ≤ ∫x,c*∑i ∈ s,∑j ∈ t,‖f i x‖^2*‖g j x‖^4:=by
      apply integral_mono (packetTriple_integrable _ _) hi
      intro x
      have h₁:=packet_norm_sum_sq s f x
      have h₂:=packet_norm_sum_four t g x
      calc
        _ ≤ ((s.card:ℝ)*∑i ∈ s,‖f i x‖^2)*((t.card:ℝ)^3*∑j ∈ t,‖g j x‖^4):=
          mul_le_mul h₁ h₂ (pow_nonneg (norm_nonneg _) _) (by positivity)
        _ = _:=by
          unfold c
          simp only []
          rw [← Finset.sum_mul_sum]
          ring
    _ = _:=by
      rw [integral_const_mul,integral_finsetSum _ hs]
      congr 1
      apply Finset.sum_congr rfl
      intro i hi
      rw [integral_finsetSum _ (hin i hi)]

/-- Exact L6-square decomposition into all L3 products of a finite family. -/
theorem mass6_product_sum {ι:Type*}(s:Finset ι)(f:ι→Packet):
    mass6 (∑i ∈ s,f i) ≤ ∑i ∈ s,∑j ∈ s,packetNorm 3 (packetMul (f i) (f j)):=by
  classical
  have eq:packetMul (∑i ∈ s,f i) (∑j ∈ s,f j)=
      ∑i ∈ s,∑j ∈ s,packetMul (f i) (f j):=by
    ext x
    simp only [packetMul_apply,SchwartzMap.sum_apply]
    rw [Finset.sum_mul_sum]
  rw [← square_L3_mass6,eq]
  apply (packetNorm_sum s (fun i=>∑j ∈ s,packetMul (f i) (f j)) (by norm_num)).trans
  exact Finset.sum_le_sum fun i hi=>packetNorm_sum s _ (by norm_num)

def nearIndex (i j:ℕ):Prop:=j ≤ i+1 ∧ i ≤ j+1
instance nearIndex_decidable (i j:ℕ):Decidable (nearIndex i j):=inferInstanceAs (Decidable (_ ∧ _))

theorem nearIndex_symm (i j:ℕ):nearIndex i j ↔ nearIndex j i:=by
  unfold nearIndex; tauto

theorem nearIndex_card (s:Finset ℕ)(i:ℕ):(s.filter (nearIndex i)).card ≤ 3:=by
  classical
  have hs:(s.filter (nearIndex i))⊆Finset.Icc (i-1) (i+1):=by
    intro j hj
    have hh: nearIndex i j:=(Finset.mem_filter.mp hj).2
    exact Finset.mem_Icc.mpr ⟨by unfold nearIndex at hh; omega,hh.1⟩
  apply (Finset.card_le_card hs).trans
  rw [Nat.card_Icc]
  omega

theorem sqrt_mul_le_average {a b:ℝ}(ha:0 ≤ a)(hb:0 ≤ b):
    Real.sqrt (a*b) ≤ (a+b)/2:=by
  have hn:=mul_nonneg ha hb
  have hh:=Real.sq_sqrt hn
  have hsq:=sq_nonneg (a-b)
  have hs:=Real.sqrt_nonneg (a*b)
  by_contra! hc
  have h₁:=sq_nonneg (Real.sqrt (a*b)-(a+b)/2)
  have h₂:=mul_pos (sub_pos.mpr hc) (show 0 < Real.sqrt (a*b)+(a+b)/2 by linarith)
  nlinarith

theorem nearIndex_sum (s:Finset ℕ)(A:ℕ→ℝ)(hA:∀i ∈ s,0 ≤ A i):
    (∑i ∈ s,∑j ∈ s.filter (nearIndex i),(A i+A j)/2)≤3*∑i ∈ s,A i:=by
  classical
  have h₁:(∑i ∈ s,∑j ∈ s.filter (nearIndex i),A i) ≤ 3*∑i ∈ s,A i:=by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast nearIndex_card s i) (hA i hi)
  have hswap:(∑i ∈ s,∑j ∈ s.filter (nearIndex i),A j) =
      ∑i ∈ s,∑j ∈ s.filter (nearIndex i),A i:=by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h:nearIndex i j
    · simp [h,(nearIndex_symm i j).mp h]
    · have hn:¬nearIndex j i:=fun hh=>h ((nearIndex_symm i j).mpr hh)
      simp [h,hn]
  have he:(∑i ∈ s,∑j ∈ s.filter (nearIndex i),(A i+A j)/2)=
      ((∑i ∈ s,∑j ∈ s.filter (nearIndex i),A i)+
      (∑i ∈ s,∑j ∈ s.filter (nearIndex i),A j))/2:=by
    simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
  rw [he,hswap]
  linarith

theorem farIndex_iff (i j:ℕ):¬nearIndex i j ↔ i+1 < j ∨ j+1 < i:=by
  unfold nearIndex
  omega

/-- Finite narrow/broad decomposition. Adjacent intervals cost only three,
not the number of coarse intervals. Far pairs use the actual bilinear
bound against their original coefficient masses. -/
theorem mass6_coarse_bound (s:Finset ℕ)(f:ℕ→Packet)(A:ℕ→ℝ)
    {D Q:ℝ}(hD:0 ≤ D)(hQ:0 ≤ Q)(hA:∀i ∈ s,0 ≤ A i)
    (hn:∀i ∈ s,mass6 (f i) ≤ D*A i)
    (hfar:∀i ∈ s,∀j ∈ s,¬nearIndex i j →
      packetNorm 3 (packetMul (f i) (f j)) ≤ Q*((A i+A j)/2)):
    mass6 (∑i ∈ s,f i) ≤ (3*D+(s.card:ℝ)*Q)*∑i ∈ s,A i:=by
  classical
  apply (mass6_product_sum s f).trans
  have hnear:∀i ∈ s,∀j ∈ s,nearIndex i j →
      packetNorm 3 (packetMul (f i) (f j)) ≤ D*((A i+A j)/2):=by
    intro i hi j hj _
    apply (product_L3_basic _ _).trans
    apply (sqrt_mul_le_average (mass6_nonneg _) (mass6_nonneg _)).trans
    nlinarith [hn i hi,hn j hj]
  have hsum:(∑i ∈ s,∑j ∈ s,packetNorm 3 (packetMul (f i) (f j))) ≤
      (∑i ∈ s,∑j ∈ s.filter (nearIndex i),D*((A i+A j)/2))+
      (∑i ∈ s,∑j ∈ s.filter (fun j=>¬nearIndex i j),Q*((A i+A j)/2)):=by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i hi
    rw [← Finset.sum_filter_add_sum_filter_not s (nearIndex i) (fun j=>packetNorm 3 (packetMul (f i) (f j)))]
    apply add_le_add <;> apply Finset.sum_le_sum <;> intro j hj
    · exact hnear i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
    · exact hfar i hi j (Finset.mem_filter.mp hj).1 (Finset.mem_filter.mp hj).2
  have hnearSum:(∑i ∈ s,∑j ∈ s.filter (nearIndex i),D*((A i+A j)/2))≤
      D*(3*∑i ∈ s,A i):=by
    simp only [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (nearIndex_sum s A hA) hD
  have hfarSum:(∑i ∈ s,∑j ∈ s.filter (fun j=>¬nearIndex i j),Q*((A i+A j)/2))≤
      Q*((s.card:ℝ)*∑i ∈ s,A i):=by
    simp only [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hQ
    calc
      _ ≤ ∑i ∈ s,∑j ∈ s,(A i+A j)/2:=by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro j hj _
        exact div_nonneg (add_nonneg (hA i hi) (hA j hj)) (by norm_num)
      _ = _:=by
        simp only [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
        rw [← Finset.mul_sum]
        ring
  calc
    _ ≤ _:=hsum
    _ ≤ D*(3*∑i ∈ s,A i)+Q*((s.card:ℝ)*∑i ∈ s,A i):=add_le_add hnearSum hfarSum
    _ = _:=by ring

end
end R532.Decoupling
