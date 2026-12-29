module
public import R532.Gliding.RecurrenceSelected
public import Mathlib.NumberTheory.Harmonic.Bounds

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section

def glideJitterDistance (n i:ℤ)(y:ℝ)(Z:ℤ→ℝ):ℝ:=|y-((i-n:ℤ):ℝ)-Z i|

theorem glideJitterDistance_bounds {n i:ℤ}{y:ℝ}{Z:ℤ→ℝ}
    (hy:y∈Set.Icc (1/4:ℝ) (3/4))(hZ:Z i∈glideJitterInterval):
    3/16≤glideJitterDistance n i y Z ∧
    (((i-n).natAbs:ℝ)+1)/16≤glideJitterDistance n i y Z ∧
    glideJitterDistance n i y Z≤((i-n).natAbs:ℝ)+1:=by
  let l:ℤ:=i-n
  change Z i∈Set.Icc (-1/16:ℝ) (1/16) at hZ
  change 3/16≤|y-(l:ℝ)-Z i| ∧ ((l.natAbs:ℝ)+1)/16≤|y-(l:ℝ)-Z i| ∧ |y-(l:ℝ)-Z i|≤(l.natAbs:ℝ)+1
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  by_cases hl:0≤l
  · by_cases h0:l=0
    · rw [h0,Int.cast_zero,abs_zero,abs_of_nonneg (by linarith [hy.1,hZ.2])]
      exact ⟨by linarith [hy.1,hZ.2],by linarith [hy.1,hZ.2],by linarith [hy.2,hZ.1]⟩
    · have h:1≤(l:ℝ):=by exact_mod_cast (show 1≤l by omega)
      rw [abs_of_nonpos (show y-(l:ℝ)-Z i≤0 by linarith [hy.2,hZ.1]),abs_of_nonneg (show 0≤(l:ℝ) by linarith)]
      exact ⟨by linarith [hy.2,hZ.1],by linarith [hy.2,hZ.1],by linarith [hy.1,hZ.2]⟩
  · have h:(l:ℝ)≤0:=by exact_mod_cast (le_of_not_ge hl)
    rw [abs_of_nonpos h,abs_of_nonneg (by linarith [hy.1,hZ.2])]
    exact ⟨by linarith [hy.1,hZ.2],by linarith [hy.1,hZ.2],by linarith [hy.2,hZ.1]⟩

theorem glideJitterOffsets_iff {n i:ℤ}{m:ℕ}:i∈glideJitterOffsets m n↔(i-n).natAbs≤m:=by
  unfold glideJitterOffsets
  rw [Finset.mem_Icc]
  omega

theorem glideJitterDistance_harmonic_lower {n:ℤ}{m:ℕ}{y:ℝ}{Z:ℤ→ℝ}
    (hy:y∈Set.Icc (1/4:ℝ) (3/4))(hZ:∀i:ℤ,Z i∈glideJitterInterval):
    Real.log ((m:ℝ)+2)≤∑i∈glideJitterOffsets m n,(glideJitterDistance n i y Z)⁻¹:=by
  let f:ℕ→ℤ:=fun k=>n+(k:ℤ)
  have hf:Function.Injective f:=by intro a b h;unfold f at h;omega
  have hSub:(Finset.range (m+1)).image f⊆glideJitterOffsets m n:=by
    intro i hi
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp hi
    rw [glideJitterOffsets_iff]
    unfold f
    simp only [add_sub_cancel_left,Int.natAbs_natCast]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  calc
    _≤(harmonic (m+1):ℝ):=by simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two,Nat.cast_ofNat] using log_add_one_le_harmonic (m+1)
    _=∑k∈Finset.range (m+1),((k:ℝ)+1)⁻¹:=by simp [harmonic]
    _≤∑k∈Finset.range (m+1),(glideJitterDistance n (f k) y Z)⁻¹:=by
      apply Finset.sum_le_sum
      intro k hk
      have H:=glideJitterDistance_bounds (n:=n) (i:=f k) hy (hZ (f k))
      simp only [f,add_sub_cancel_left,Int.natAbs_natCast] at H
      exact inv_anti₀ (by linarith [H.1]) H.2.2
    _=∑i∈(Finset.range (m+1)).image f,(glideJitterDistance n i y Z)⁻¹:=by rw [Finset.sum_image (fun _ _ _ _ h=>hf h)]
    _≤_:=Finset.sum_le_sum_of_subset_of_nonneg hSub (fun i hi _=>inv_nonneg.mpr ((show (0:ℝ)≤3/16 by norm_num).trans (glideJitterDistance_bounds (n:=n) hy (hZ i)).1))

theorem glideJitterDistance_harmonic_upper {n:ℤ}{K:ℕ}{y:ℝ}{Z:ℤ→ℝ}
    (I:Finset ℤ)(hy:y∈Set.Icc (1/4:ℝ) (3/4))(hZ:∀i:ℤ,Z i∈glideJitterInterval)
    (hI:∀i∈I,(i-n).natAbs≤K):
    ∑i∈I,(glideJitterDistance n i y Z)⁻¹≤32*(1+Real.log ((K:ℝ)+1)):=by
  let f:ℤ→ℕ×Bool:=fun i=>((i-n).natAbs,decide (0 ≤ i-n))
  have hf:Function.Injective f:=by
    intro i j h
    have h₁:(i-n).natAbs=(j-n).natAbs:=congrArg Prod.fst h
    have h₂:decide (0 ≤ i-n)=decide (0 ≤ j-n):=congrArg Prod.snd h
    by_cases hi:0 ≤ i-n
    · have hj:0 ≤ j-n:=by have H:decide (0 ≤ j-n)=true:=h₂.symm.trans (decide_eq_true hi);exact of_decide_eq_true H
      omega
    · have hj:¬0 ≤ j-n:=by have H:decide (0 ≤ j-n)=false:=h₂.symm.trans (decide_eq_false hi);exact of_decide_eq_false H
      omega
  have hSub:I.image f⊆(Finset.range (K+1)) ×ˢ (Finset.univ:Finset Bool):=by
    intro p hp
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
    simp only [Finset.mem_product,Finset.mem_range,Finset.mem_univ,and_true,f]
    exact Nat.lt_succ_of_le (hI i hi)
  let g:ℕ×Bool→ℝ:=fun p=>16/((p.1:ℝ)+1)
  have h₁:∑i∈I,(glideJitterDistance n i y Z)⁻¹≤∑i∈I,g (f i):=by
    apply Finset.sum_le_sum
    intro i hi
    have H:=glideJitterDistance_bounds (n:=n) hy (hZ i)
    have hP:0<(((i-n).natAbs:ℝ)+1)/16:=by positivity
    have HH:=inv_anti₀ hP H.2.1
    exact HH.trans_eq (by unfold g f;dsimp;rw [inv_div])
  have h₂:∑p∈(Finset.range (K+1)) ×ˢ (Finset.univ:Finset Bool),g p=32*(harmonic (K+1):ℝ):=by
    rw [Finset.sum_product]
    unfold g
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
    have H:(harmonic (K+1):ℝ)=∑k∈Finset.range (K+1),((k:ℝ)+1)⁻¹:=by simp [harmonic]
    rw [H,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  calc
    _≤∑i∈I,g (f i):=h₁
    _=∑p∈I.image f,g p:=by rw [Finset.sum_image (fun _ _ _ _ h=>hf h)]
    _≤∑p∈(Finset.range (K+1)) ×ˢ (Finset.univ:Finset Bool),g p:=
      Finset.sum_le_sum_of_subset_of_nonneg hSub (fun p _ _=>by unfold g;positivity)
    _=32*(harmonic (K+1):ℝ):=h₂
    _≤_:=mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add,Nat.cast_one] using harmonic_le_one_add_log (K+1)) (by norm_num)

end
end R532
