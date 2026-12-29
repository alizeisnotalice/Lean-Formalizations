module
public import R532.ActualWWDiscreteGamma
public import R532.ActualWWUniformFamilyGeometry

@[expose] public section
namespace R532
open Set Finset Filter
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def wwLeafExponent {M N:ℕ}(g:wwBranchProfile M N)(k:ℕ):ℕ:=
  ∑l∈Finset.range k,wwBranchAt g l

theorem wwLeafProduct_eq_pow {M N:ℕ}(g:wwBranchProfile M N)(k:ℕ):
    wwLeafProduct g k=2^(wwLeafExponent g k):=by
  induction k with
  |zero=>simp [wwLeafProduct,wwLeafExponent]
  |succ k ih=>
    unfold wwLeafProduct at ih ⊢
    unfold wwLeafExponent at ih ⊢
    rw [Finset.prod_range_succ,Finset.sum_range_succ,ih,pow_add]

def wwActualOneProfile {m N:ℕ}(g:wwBranchProfile (2^m) N)(j:ℕ):ℝ:=
  ((wwLeafExponent g N:ℝ)-(wwLeafExponent g (N-j):ℝ))/(m:ℝ)

theorem wwBranchAt_width {m N:ℕ}(g:wwBranchProfile (2^m) N)(k:ℕ):
    wwBranchAt g k ≤ m:=by
  unfold wwBranchAt
  split
  · rename_i h
    have H: (g ⟨k,h⟩).val ≤ Nat.log 2 (2^m):=Nat.le_of_lt_succ (g _).isLt
    simpa only [Nat.log_pow (by decide : 1 < 2)] using H
  · omega

theorem ww_actual_one_profile_steps {m N:ℕ}(hm:0 < m)(g:wwBranchProfile (2^m) N):
    WWDyadicSteps N (wwActualOneProfile g):=by
  intro j hj
  have hm':0 < (m:ℝ):=by exact_mod_cast hm
  have hEq:wwActualOneProfile g (j+1)-wwActualOneProfile g j=(wwBranchAt g (N-(j+1)):ℝ)/(m:ℝ):=by
    unfold wwActualOneProfile
    have H:N-j=N-(j+1)+1:=by omega
    have He:wwLeafExponent g (N-j)=wwLeafExponent g (N-(j+1))+wwBranchAt g (N-(j+1)):=by
      conv_lhs=> rw [H,wwLeafExponent,Finset.sum_range_succ]
      rfl
    rw [He,Nat.cast_add]
    ring
  rw [hEq]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hm'.le,(div_le_iff₀ hm').2 (by simp;exact_mod_cast wwBranchAt_width g _)⟩

theorem ww_actual_profile_difference {m N:ℕ}(hm:0 < m)(g:wwBranchProfile (2^m) N)(a j:ℕ):
    (m:ℝ)*(wwActualOneProfile g a-wwActualOneProfile g j)=
      (wwLeafExponent g (N-j):ℝ)-(wwLeafExponent g (N-a):ℝ):=by
  have hm':(m:ℝ)≠0:=by exact_mod_cast hm.ne'
  unfold wwActualOneProfile
  field_simp [hm']
  ring

/-- True coarse-child count at any pair of dyadic levels of the same
one-dimensional reference tree. This is the actual normalized local
cover count, not an assumed branching-profile model. -/
theorem ww_actual_coarse_fiber_count {M N:ℕ}{S:Finset ℕ}{g:wwBranchProfile M N}
    (hM:0 < M)(hReg:wwHasProfile M N S g)
    {a j:ℕ}(hja:j ≤ a)(ha:a ≤ N){q:ℕ}(hq:q∈wwNodeSet M S (N-j)):
    (((wwNodeSet M S (N-a)).filter (fun p=> p/M^(a-j)=q)).card:ℝ)*
        (wwLeafProduct g (N-a):ℝ)=(wwLeafProduct g (N-j):ℝ):=by
  let d:=N-a
  let k:=a-j
  have hdk:d+k=N-j:=by dsimp[d,k];omega
  let R:=S.filter (fun i=> i/M^(N-j)=q)
  let Q:=(wwNodeSet M S d).filter (fun p=> p/M^k=q)
  let v:=fun i:ℕ=> i/M^d
  have hImage:R.image v=Q:=by
    ext p
    constructor
    · intro hp
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨hiS,hiR⟩:=Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hiS,?_⟩
      dsimp[v]
      rw [Nat.div_div_eq_div_mul,←pow_add,hdk]
      exact hiR
    · intro hp
      obtain ⟨hpS,hpq⟩:=Finset.mem_filter.mp hp
      obtain ⟨i,hi,hip⟩:=Finset.mem_image.mp hpS
      refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,?_⟩,hip⟩
      rw [←hdk,pow_add,←Nat.div_div_eq_div_mul,hip]
      exact hpq
  have hFib:∀p∈Q,(R.filter (fun i=> v i=p)).card=wwLeafProduct g d:=by
    intro p hp
    obtain ⟨hpS,hpQ⟩:=Finset.mem_filter.mp hp
    have he:R.filter (fun i=> v i=p)=S.filter (fun i=> v i=p):=by
      ext i
      simp only [Finset.mem_filter,R]
      constructor
      · rintro ⟨⟨h1,_⟩,h2⟩;exact ⟨h1,h2⟩
      · rintro ⟨h1,h2⟩
        refine ⟨⟨h1,?_⟩,h2⟩
        rw [←hdk,pow_add,←Nat.div_div_eq_div_mul]
        change v i/M^k=q
        rwa [h2]
    rw [he]
    exact wwProfileLeafCard hReg d (Nat.sub_le _ _) p hpS
  have hR:R.card=wwLeafProduct g (N-j):=wwProfileLeafCard hReg (N-j) (Nat.sub_le _ _) q hq
  rw [Finset.card_eq_sum_card_image v R,hImage,Finset.sum_const_nat hFib] at hR
  exact_mod_cast hR

theorem ww_actual_coarse_fiber_power {m N:ℕ}(hm:0 < m){S:Finset ℕ}{g:wwBranchProfile (2^m) N}
    (hReg:wwHasProfile (2^m) N S g)
    {a j:ℕ}(hja:j ≤ a)(ha:a ≤ N){q:ℕ}(hq:q∈wwNodeSet (2^m) S (N-j)):
    (((wwNodeSet (2^m) S (N-a)).filter (fun p=> p/(2^m)^(a-j)=q)).card:ℝ)=
      (2:ℝ)^((m:ℝ)*(wwActualOneProfile g a-wwActualOneProfile g j)):=by
  have H:=ww_actual_coarse_fiber_count (by positivity : 0 < 2^m) hReg hja ha hq
  have hp:0 < (wwLeafProduct g (N-a):ℝ):=by exact_mod_cast wwLeafProduct_pos g (N-a)
  -- H is the exact multiplication relation; cancel using positivity.
  apply mul_right_cancel₀ hp.ne'
  calc
    _=(wwLeafProduct g (N-j):ℝ):=H
    _=_:=by
      rw [ww_actual_profile_difference hm g a j,wwLeafProduct_eq_pow,wwLeafProduct_eq_pow]
      push_cast
      rw [←Real.rpow_natCast,←Real.rpow_natCast,←Real.rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring

end
end R532
