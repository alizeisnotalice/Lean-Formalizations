module
public import R532.ActualWWPhysicalProfile

@[expose] public section
namespace R532
open Set Finset Filter
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def wwGammaTerm {m N:ℕ}(g:wwBranchProfile (2^m) N)(t:ℝ)(a j:ℕ):ℝ:=
  (2:ℝ)^((m:ℝ)*(wwActualOneProfile g a-wwActualOneProfile g j-t*((a:ℝ)-j)))

def wwDyadicGamma {m N:ℕ}(g:wwBranchProfile (2^m) N)(t:ℝ)(a:ℕ):ℝ:=
  (Finset.range (a+1)).sup' ⟨a,Finset.mem_range.mpr (by omega)⟩ (wwGammaTerm g t a)

theorem wwGammaTerm_le {m N:ℕ}(g:wwBranchProfile (2^m) N)(t:ℝ){a j:ℕ}(hj:j ≤ a):
    wwGammaTerm g t a j ≤ wwDyadicGamma g t a:=
  Finset.le_sup' (wwGammaTerm g t a) (Finset.mem_range.mpr (by omega))

theorem wwDyadicGamma_one {m N:ℕ}(g:wwBranchProfile (2^m) N)(t:ℝ)(a:ℕ):
    1 ≤ wwDyadicGamma g t a:=by
  have H:=wwGammaTerm_le g t (a:=a) (j:=a) le_rfl
  simpa [wwGammaTerm] using H

/-- This gamma term is literally the normalized descendant count
of every occupied ancestor, at the exact actual physical dyadic levels. -/
theorem ww_actual_gamma_term_count {m N:ℕ}(hm:0 < m){S:Finset ℕ}{g:wwBranchProfile (2^m) N}
    (hReg:wwHasProfile (2^m) N S g){a j:ℕ}(hja:j ≤ a)(ha:a ≤ N)
    {q:ℕ}(hq:q∈wwNodeSet (2^m) S (N-j))(t:ℝ):
    wwGammaTerm g t a j=
      (2:ℝ)^(-(m:ℝ)*t*((a:ℝ)-j))*
      (((wwNodeSet (2^m) S (N-a)).filter (fun p=> p/(2^m)^(a-j)=q)).card:ℝ):=by
  rw [ww_actual_coarse_fiber_power hm hReg hja ha hq]
  unfold wwGammaTerm
  rw [←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  congr 1;ring

theorem ww_actual_dyadic_gamma_not_increase {m N:ℕ}(g:wwBranchProfile (2^m) N)(t:ℝ){b:ℕ}(hb:b ≤ N)
    (h:wwActualOneProfile g b-t*b ≤ wwActualOneProfile g N-t*N∨
      ∀j ≤ b,wwActualOneProfile g b-t*b ≤ wwActualOneProfile g j-t*j):
    wwDyadicGamma g t b ≤ wwDyadicGamma g t N:=by
  unfold wwDyadicGamma
  apply Finset.sup'_le
  intro j hj
  have hjb:j ≤ b:=by simpa using hj
  rcases h with h1|h2
  · have hG:wwGammaTerm g t b j ≤ wwGammaTerm g t N j:=by
      unfold wwGammaTerm
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have H:=mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) m)
      nlinarith only [H]
    exact hG.trans (wwGammaTerm_le g t (hjb.trans hb))
  · have hG:wwGammaTerm g t b j ≤ 1:=by
      rw [←Real.rpow_zero (2:ℝ)]
      unfold wwGammaTerm
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have H:=mul_le_mul_of_nonneg_left (h2 j hjb) (Nat.cast_nonneg (α:=ℝ) m)
      nlinarith only [H]
    exact hG.trans (wwDyadicGamma_one g t N)

/-- True local relative dyadic nonconcentration of the selected shade
on each ancestor from the terminal chord lower bound. It is stated
with actual number of fine leaves, not with an artificial slope count. -/
theorem ww_actual_relative_leaf_count {m N:ℕ}(hm:0 < m){S:Finset ℕ}{g:wwBranchProfile (2^m) N}
    (hReg:wwHasProfile (2^m) N S g){b:ℕ}(hb:b < N){η:ℝ}
    (hGood:wwDyadicTailGood N (wwActualOneProfile g) η b)
    {j:ℕ}(hbj:b ≤ j)(hj:j ≤ N){q:ℕ}(hq:q∈wwNodeSet (2^m) S (N-j)):
    ((S.filter (fun i=> i/(2^m)^(N-j)=q)).card:ℝ) ≤ 
      (2:ℝ)^((m:ℝ)*(η*((N:ℝ)-b)-wwDyadicTailSlope N (wwActualOneProfile g) b*((j:ℝ)-b)))*
        (wwLeafProduct g (N-b):ℝ):=by
  rw [wwProfileLeafCard hReg (N-j) (Nat.sub_le _ _) q hq,
    wwLeafProduct_eq_pow,wwLeafProduct_eq_pow,Nat.cast_pow,Nat.cast_pow,
    ←Real.rpow_natCast,←Real.rpow_natCast]
  norm_num only [Nat.cast_ofNat]
  rw [←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hEq:=wwDyadicTailSlope_identity (wwActualOneProfile g) hb
  have H:=hGood j hbj hj
  have hPop:=ww_actual_profile_difference hm g j b
  have hRel:wwDyadicTailSlope N (wwActualOneProfile g) b*((j:ℝ)-b)-η*((N:ℝ)-b) ≤ 
      wwActualOneProfile g j-wwActualOneProfile g b:=by nlinarith only [H,hEq]
  have hReal:=mul_le_mul_of_nonneg_left hRel (Nat.cast_nonneg (α:=ℝ) m)
  nlinarith only [hPop,hReal]

/-- Actual coherent scale choice for a family of truly uniform
one-dimensional dyadic shades. The retained coarse exponent does not
increase the genuine dyadic gamma. Every actual local ancestor has
the physical relative power bound of the terminal slope. -/
theorem ww_actual_selected_dyadic_shading {m N:ℕ}(hm:0 < m)(hN:0 < N)
    (g:wwBranchProfile (2^m) N){η t:ℝ}(hη:0 < η)(hη1:η ≤ 1):
    ∃b < N,η^(⌈1/η⌉₊+1)*(N:ℝ) ≤ (N:ℝ)-b∧
      wwDyadicTailSlope N (wwActualOneProfile g) 0 ≤ wwDyadicTailSlope N (wwActualOneProfile g) b∧
      wwDyadicGamma g t b ≤ wwDyadicGamma g t N∧
      ∀S:Finset ℕ,wwHasProfile (2^m) N S g → ∀j:ℕ,b ≤ j → j ≤ N → ∀q∈wwNodeSet (2^m) S (N-j),
        ((S.filter (fun i=> i/(2^m)^(N-j)=q)).card:ℝ) ≤ 
          (2:ℝ)^((m:ℝ)*(η*((N:ℝ)-b)-wwDyadicTailSlope N (wwActualOneProfile g) b*((j:ℝ)-b)))*
            (wwLeafProduct g (N-b):ℝ):=by
  obtain ⟨b,hb,hLen,hS,hGood,hGamma⟩:=ww_actual_dyadic_tail_gamma (ww_actual_one_profile_steps hm g) hN
    (t:=t) hη hη1
  refine ⟨b,hb,hLen,hS,ww_actual_dyadic_gamma_not_increase g t hb.le hGamma,?_⟩
  intro S hReg j hbj hj q hq
  exact ww_actual_relative_leaf_count hm hReg hb hGood hbj hj hq

end
end R532
