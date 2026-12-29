module
public import R532.OS29.ScaleBuckets

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2600000

theorem integer_interval_count (d:ℝ)(hd:0<d)(u r:ℝ)(hr:0≤r)(S:Finset ℤ)
    (hS:∀z∈S,|d*(z:ℝ)-u|≤r):
    (S.card:ℝ)≤2*r/d+1:=by
  by_cases h:S.Nonempty
  · let a:=S.min' h; let b:=S.max' h
    have ha:=Finset.min'_mem S h
    have hb:=Finset.max'_mem S h
    have hab:a≤b:=Finset.min'_le S b hb
    have hsub:S⊆Finset.Icc a b:=fun x hx=>Finset.mem_Icc.mpr ⟨Finset.min'_le S x hx,Finset.le_max' S x hx⟩
    have hcd:(S.card:ℝ)≤((Finset.Icc a b).card:ℝ):=by exact_mod_cast Finset.card_le_card hsub
    rw [Int.card_Icc] at hcd
    have h0:0≤b+1-a:=by omega
    have hcast:(((b+1-a).toNat:ℕ):ℝ)=(b:ℝ)+1-a:=by rw [show (((b+1-a).toNat:ℕ):ℝ)=((b+1-a:ℤ):ℝ) by exact_mod_cast Int.toNat_of_nonneg h0]; push_cast; ring
    rw [hcast] at hcd
    have hdif:((b:ℝ)-(a:ℝ))≤2*r/d:=by
      apply (le_div_iff₀ hd).2
      linarith [(abs_le.mp (hS a ha)).1,(abs_le.mp (hS b hb)).2]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,Nat.cast_zero]; positivity

theorem tube_intercept_count {d C:ℝ}(hd:0<d)(hC:0≤C)(p:GridPoint)(a:ℤ)(S:Finset TubeLabel)
    (hinc:∀T∈S,incidence d C p T):
    (((S.filter fun T=>T.1=a).card:ℝ))≤2*C+1:=by
  let R:=S.filter fun T=>T.1=a
  let B:=R.image Prod.snd
  have hcard:B.card=R.card:=Finset.card_image_of_injOn (fun t ht u hu he=>Prod.ext
    ((Finset.mem_filter.mp ht).2.trans (Finset.mem_filter.mp hu).2.symm) he)
  have hB:∀b∈B,|(b:ℝ)-(gridX d p-gridX d (a,0)*gridY d p)/d|≤C:=by
    intro b hb
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hb
    have h:=hinc T (Finset.mem_filter.mp hT).1
    have heq:T.1=a:=(Finset.mem_filter.mp hT).2
    unfold incidence gridY gridX at h
    unfold gridY gridX
    simp only at *
    rw [heq] at h
    have he:d*((T.2:ℝ)-(d*(p.1:ℝ)-d*(a:ℝ)*(d*(p.2:ℝ)))/d)=
      d*(a:ℝ)*(d*(p.2:ℝ))+d*(T.2:ℝ)-d*(p.1:ℝ):=by field_simp [ne_of_gt hd]; ring
    rw [←he,abs_mul,abs_of_pos hd] at h
    apply (mul_le_mul_iff_right₀ hd).mp
    linarith
  have hh:=integer_interval_count 1 (by norm_num) ((gridX d p-gridX d (a,0)*gridY d p)/d) C hC B
    (fun b hb=>by simpa using hB b hb)
  rw [hcard] at hh
  simpa [R] using hh

theorem tube_card_from_slopes {d C:ℝ}(hd:0<d)(hC:0≤C)(p:GridPoint)(S:Finset TubeLabel)
    (hinc:∀T∈S,incidence d C p T):
    (S.card:ℝ)≤(2*C+1)*((S.image Prod.fst).card:ℝ):=by
  have h:(S.card:ℝ)=∑a∈S.image Prod.fst,(((S.filter fun T=>T.1=a).card:ℝ)):=by
    exact_mod_cast Finset.card_eq_sum_card_image Prod.fst S
  rw [h]
  calc
    _ ≤ ∑a∈S.image Prod.fst,(2*C+1):=Finset.sum_le_sum fun a ha=>tube_intercept_count hd hC p a S hinc
    _ = _:=by simp [nsmul_eq_mul,mul_comm]; ring

/-- Absolute, rather than relative, lattice overlap count. The true
tube intercept multiplicity is accounted for, not assumed injective. -/
theorem pair_count_absolute {d C:ℝ}(hd:0<d)(hd1:d≤1)(hC:1≤C)
    {p q:GridPoint}(hD:gridDist d p q≤1)
    (S:Finset TubeLabel)(hp:∀T∈S,incidence d C p T∧|gridX d T|≤1)
    (hq:∀T∈S,incidence d C q T):
    (S.card:ℝ)≤((2*C+1)*(16*C+1))/(max d (gridDist d p q)):=by
  let D:=max d (gridDist d p q)
  have hDp:0<D:=hd.trans_le (le_max_left _ _)
  have hD1:D≤1:=max_le hd1 hD
  have hslopes:((S.image Prod.fst).card:ℝ)≤(16*C+1)/D:=by
    by_cases hnear:D≤8*C*d
    · have hB:=integer_interval_count d hd 0 1 (by norm_num) (S.image Prod.fst) (fun x hx=>by
        obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hx
        simpa [gridX] using (hp T hT).2)
      apply hB.trans
      apply (le_div_iff₀ hDp).2
      have h1:2/d*D≤16*C:=by
        have hh:=mul_le_mul_of_nonneg_left hnear (show 0≤2/d by positivity)
        calc
          _ ≤ 2/d*(8*C*d):=hh
          _ = _:=by field_simp; ring
      nlinarith
    · by_cases hS:S.Nonempty
      · obtain ⟨T₀,hT₀⟩:=hS
        have hfar:8*C*d<D:=lt_of_not_ge hnear
        have hv:=incidence_horizontal (hp T₀ hT₀).1 (hq T₀ hT₀) (hp T₀ hT₀).2
        have hdy:D/2≤|gridY d p-gridY d q|:=by
          dsimp [D,gridDist] at *
          rcases le_total d (max |gridX d p-gridX d q| |gridY d p-gridY d q|) with h|h
          · rw [max_eq_right h] at hfar ⊢
            rcases le_total |gridX d p-gridX d q| |gridY d p-gridY d q| with h'|h'
            · rw [max_eq_right h'] at *; linarith [abs_nonneg (gridY d p-gridY d q)]
            · rw [max_eq_left h'] at hfar ⊢; nlinarith
          · rw [max_eq_left h] at hfar; nlinarith
        have hAll:∀x∈S.image Prod.fst,|d*(x:ℝ)-gridX d T₀|≤8*C*d/D:=by
          intro x hx
          obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hx
          change |gridX d T-gridX d T₀|≤8*C*d/D
          apply (le_div_iff₀ hDp).2
          have hh:=incidence_slope_difference (hp T hT).1 (hq T hT) (hp T₀ hT₀).1 (hq T₀ hT₀)
          nlinarith [mul_le_mul_of_nonneg_left hdy (abs_nonneg (gridX d T-gridX d T₀))]
        have hCount:=integer_interval_count d hd (gridX d T₀) (8*C*d/D) (by positivity) (S.image Prod.fst) hAll
        apply hCount.trans
        apply (le_div_iff₀ hDp).2
        have he:2*(8*C*d/D)/d*D=16*C:=by field_simp; norm_num
        nlinarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.image_empty,Finset.card_empty,Nat.cast_zero]
        positivity
  calc
    _ ≤ (2*C+1)*(S.image Prod.fst).card:=tube_card_from_slopes hd (by linarith) p S (fun T hT=>(hp T hT).1)
    _ ≤ (2*C+1)*((16*C+1)/D):=mul_le_mul_of_nonneg_left hslopes (by positivity)
    _ = _:=by ring

end
end R532.OS29
