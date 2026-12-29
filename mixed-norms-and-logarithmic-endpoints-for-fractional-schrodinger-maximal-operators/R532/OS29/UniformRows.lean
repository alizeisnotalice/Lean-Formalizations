module
public import R532.OS29.CoarseRows

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1600000

theorem uniform_cardinality_bucket {α:Type*}(P:Finset α)(hP:P.Nonempty)(w:α→ℕ)(J:ℕ)
    (hw:∀p∈P,0<w p∧w p≤2^J):
    ∃Q⊆P, Q.Nonempty ∧ (P.card:ℝ)≤(J+1:ℝ)*Q.card ∧
      ∃m:ℕ,0<m∧∀p∈Q,m≤w p∧w p<2*m:=by
  let R:=Finset.range (J+1)
  let g(p:α):ℕ:=Nat.log 2 (w p)
  have hg:∀p∈P,g p∈R:=by
    intro p hp
    have hh:=Nat.log_mono_right (b:=2) (hw p hp).2
    rw [Nat.log_pow (by norm_num : 1<2)] at hh
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hh)
  let W(k:ℕ):ℕ:=(P.filter (fun p=>g p=k)).card
  have hsum:∑k∈R,W k=P.card:=by
    have h:=Finset.sum_fiberwise_of_maps_to hg (fun _=>(1:ℕ))
    simpa [W] using h
  obtain ⟨k,hk,hmax⟩:=Finset.exists_max_image R W (Finset.nonempty_range_iff.mpr (by omega))
  let Q:=P.filter (fun p=>g p=k)
  have hmass:P.card≤(J+1)*Q.card:=by
    calc
      _ = ∑k∈R,W k:=hsum.symm
      _ ≤ ∑_k∈R,W k:=Finset.sum_le_sum hmax
      _ = _:=by simp [R,W,Q]
  have hQ:Q.Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,mul_zero] at hmass
    exact (not_lt_of_ge hmass) hP.card_pos
  refine ⟨Q,Finset.filter_subset _ _,hQ,by exact_mod_cast hmass,2^k,by positivity,?_⟩
  intro p hp
  have hp0:0<w p:=(hw p (Finset.mem_filter.mp hp).1).1
  have h₁:=Nat.pow_log_le_self 2 hp0.ne'
  have h₂:=Nat.lt_pow_succ_log_self (show 1<2 by norm_num) (w p)
  have hlog:Nat.log 2 (w p)=k:=(Finset.mem_filter.mp hp).2
  rw [hlog] at h₁ h₂
  exact ⟨h₁,by simpa [pow_succ,Nat.mul_comm] using h₂⟩

/-- Uniformize actual coarse rows and derive their upper count, rather
than assuming G3. -/
theorem actual_uniform_coarse_rows (n J:ℕ){s t A B C m₀:ℝ}
    (hs:0≤s)(hst:s≤t)(hA:1≤A)(hB:0≤B)(hC:1≤C)(hm₀:0<m₀)
    (P:Finset GridPoint)(hP0:P.Nonempty)(U:Finset TubeLabel)(rows:GridPoint→Finset TubeLabel)
    (hP:pointNC (delta n) t B P)(hD:∀p∈P,∀q∈P,gridDist (delta n) p q≤1)
    (hsub:∀p∈P,rows p⊆U)(hNC:∀p∈P,slopeNC (delta n) s A (rows p))
    (hrow:∀p∈P,m₀≤(rows p).card ∧ (rows p).card≤2^J)
    (hinc:∀p∈P,∀T∈rows p,incidence (delta n) C p T∧|gridX (delta n) T|≤1):
    ∃Q⊆P,Q.Nonempty∧(P.card:ℝ)≤(J+1:ℝ)*Q.card∧
      pointNC (delta n) t (B*(J+1:ℝ)) Q ∧
      ∀p∈Q,m₀≤(rows p).card ∧
        ((rows p).card:ℝ)≤4*(U.card:ℝ)*A*(8*C*delta n)^s*((n+1:ℝ)*(B*(J+1:ℝ))*2^s):=by
  obtain ⟨Q,hQP,hQ0,hcard,m,hm,hrows⟩:=uniform_cardinality_bucket P hP0 (fun p=>(rows p).card) J
    (fun p hp=>⟨by exact_mod_cast hm₀.trans_le (hrow p hp).1,(hrow p hp).2⟩)
  have hQNC:=pointNC_subset hQP hB (fun r hr=>(delta_pos n).le.trans hr) hcard hP
  have hmp:0<(m:ℝ):=by exact_mod_cast hm
  have hh:=actual_A5 n hs hst hA (by positivity : 0≤B*(J+1:ℝ)) hC
    (show 0≤(2:ℝ)*m by positivity) hmp.le Q hQ0 U rows hQNC (fun p hp q hq=>hD p (hQP hp) q (hQP hq))
    (fun p hp=>hsub p (hQP hp)) (fun p hp=>hNC p (hQP hp))
    (fun p hp=>⟨by exact_mod_cast (hrows p hp).1,by exact_mod_cast (hrows p hp).2.le⟩)
    (fun p hp=>hinc p (hQP hp))
  let M:=2*(U.card:ℝ)*A*(8*C*delta n)^s*((n+1:ℝ)*(B*(J+1:ℝ))*2^s)
  have hmM:(m:ℝ)≤M:=by
    apply (mul_le_mul_iff_left₀ hmp).mp
    dsimp [M]
    nlinarith
  refine ⟨Q,hQP,hQ0,hcard,hQNC,?_⟩
  intro p hp
  refine ⟨(hrow p (hQP hp)).1,?_⟩
  have h:(rows p).card≤2*(m:ℝ):=by exact_mod_cast (hrows p hp).2.le
  have h':(2:ℝ)*m≤2*M:=by linarith
  exact h.trans (h'.trans_eq (by dsimp [M]; ring))

end
end R532.OS29
