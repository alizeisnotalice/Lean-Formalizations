module
public import R532.OS29.CoarsePoints
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

/-- Actual positive weight pigeonhole: one bucket captures at least
1/(J+1) of total mass and weights in that bucket differ by less than 2. -/
theorem weighted_bucket {α:Type*}(U:Finset α)(w:α→ℕ)(J:ℕ)
    (hw:∀u∈U,w u≤2^J)(hW:0<∑u∈U,w u):
    ∃V⊆U,∃b:ℕ,0<b ∧ V.Nonempty ∧
      (∑u∈U,(w u:ℝ))≤(J+1:ℝ)*(∑u∈V,(w u:ℝ)) ∧
      ∀u∈V,b≤w u∧w u<2*b:=by
  let S:=U.filter (fun u=>0<w u)
  let R:=Finset.range (J+1)
  let g:=fun u=>Nat.log 2 (w u)
  have hg:∀u∈S,g u∈R:=by
    intro u hu
    simp only [g,R,Finset.mem_range]
    have hh:=Nat.log_mono_right (b:=2) (hw u (Finset.mem_filter.mp hu).1)
    rw [Nat.log_pow (by norm_num : 1<2)] at hh
    omega
  let W:=fun k=>∑u∈S.filter (fun u=>g u=k),w u
  have hsum:∑u∈U,w u=∑k∈R,W k:=by
    calc
      _ = ∑u∈S,w u:=(Finset.sum_filter_of_ne (fun u hu hn=>Nat.pos_of_ne_zero hn)).symm
      _ = _ := (Finset.sum_fiberwise_of_maps_to hg w).symm
  obtain ⟨k,hk,hmax⟩:=Finset.exists_max_image R W (Finset.nonempty_range_iff.mpr (by omega))
  let V:=S.filter (fun u=>g u=k)
  have hmass:(∑u∈U,w u)≤(J+1)*(∑u∈V,w u):=by
    calc
      _ = ∑k∈R,W k:=hsum
      _ ≤ ∑_k∈R,W k:=Finset.sum_le_sum hmax
      _ = _:=by simp [R,W,V]
  have hV:V.Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hmass
    have hz:∑u∈V,w u=0:=by rw [Finset.not_nonempty_iff_eq_empty.mp h]; simp
    -- hmass was rewritten above; its RHS is zero.
    simp only [Finset.sum_empty,mul_zero] at hmass
    exact (not_lt_of_ge hmass) hW
  refine ⟨V,(Finset.filter_subset _ _).trans (Finset.filter_subset _ _),2^k,by positivity,hV,?_,?_⟩
  · exact_mod_cast hmass
  · intro u hu
    obtain ⟨hu',hk'⟩:=Finset.mem_filter.mp hu
    have hn:0<w u:=(Finset.mem_filter.mp hu').2
    have h₁:=Nat.pow_log_le_self 2 hn.ne'
    have h₂:=Nat.lt_pow_succ_log_self (show 1<2 by norm_num) (w u)
    change Nat.log 2 (w u)=k at hk'
    rw [hk'] at h₁ h₂
    exact ⟨h₁,by simpa [pow_succ,Nat.mul_comm] using h₂⟩

theorem bucket_rel_growth {α:Type*}(U V:Finset α)(w:α→ℕ)
    (hsub:V⊆U){J b:ℕ}(hb:0<b)
    (hMass:∑u∈U,(w u:ℝ)≤(J+1:ℝ)*(∑u∈V,(w u:ℝ)))
    (hRange:∀u∈V,b≤w u∧w u<2*b)(R:α→Prop){B:ℝ}(hB:0≤B)
    (hNC:∑u∈U.filter R,(w u:ℝ)≤B*(∑u∈U,(w u:ℝ))):
    ((V.filter R).card:ℝ)≤2*(J+1:ℝ)*B*V.card:=by
  have hl:(V.filter R).card*(b:ℝ)≤∑u∈V.filter R,(w u:ℝ):=by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s:=V.filter R) (f:=fun _=>(b:ℝ))
      (g:=fun u=>(w u:ℝ)) (fun u hu=>by exact_mod_cast (hRange u (Finset.mem_filter.mp hu).1).1))
  have hsub':V.filter R⊆U.filter R:=by intro u hu; exact Finset.mem_filter.mpr ⟨hsub (Finset.mem_filter.mp hu).1,(Finset.mem_filter.mp hu).2⟩
  have hm:∑u∈V.filter R,(w u:ℝ)≤B*(∑u∈U,(w u:ℝ)):=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun u hu _=>by positivity)).trans hNC
  have hupper:∑u∈V,(w u:ℝ)≤(V.card:ℝ)*(2*b):=by
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s:=V) (f:=fun u=>(w u:ℝ))
      (g:=fun _=>(2:ℝ)*b) (fun u hu=>by exact_mod_cast (hRange u hu).2.le))
  apply (mul_le_mul_iff_left₀ (show (0:ℝ)<b by exact_mod_cast hb)).mp
  calc
    _ ≤ B*(∑u∈U,(w u:ℝ)):=hl.trans hm
    _ ≤ B*((J+1:ℝ)*(∑u∈V,(w u:ℝ))):=mul_le_mul_of_nonneg_left hMass hB
    _ ≤ B*((J+1:ℝ)*((V.card:ℝ)*(2*b))):=mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hupper (by positivity)) hB
    _ = _:=by ring

end
end R532.OS29
