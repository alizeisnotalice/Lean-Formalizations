module
public import R532.OS29.CoarseIncidence

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

theorem slopeNC_card_lower {d s A:ℝ}(hd:0<d)(hA:0<A)
    {T:Finset TubeLabel}(hT:T.Nonempty)(hNC:slopeNC d s A T):
    d^(-s)/A≤T.card:=by
  obtain ⟨t,ht⟩:=hT
  have hmem:t∈T.filter (fun t'=>|gridX d t'-gridX d t|≤d):=Finset.mem_filter.mpr ⟨ht,by simp [hd.le]⟩
  have hcard:1≤((T.filter fun t'=>|gridX d t'-gridX d t|≤d).card:ℝ):=by
    exact_mod_cast (Finset.card_pos.mpr ⟨t,hmem⟩)
  have h:=hcard.trans (hNC _ d le_rfl)
  rw [Real.rpow_neg hd.le,inv_eq_one_div,div_div]
  apply (div_le_iff₀ (by positivity : 0<d^s*A)).2
  linarith

theorem slopeNC_subset {d s A B:ℝ}{T V:Finset TubeLabel}(hV:V⊆T)
    (hA:0≤A)(hN:∀r≥d,0≤r)(hCard:(T.card:ℝ)≤B*V.card)(hNC:slopeNC d s A T):
    slopeNC d s (A*B) V:=by
  intro u r hr
  have hsub:V.filter (fun t=>|gridX d t-u|≤r)⊆T.filter (fun t=>|gridX d t-u|≤r):=by
    intro t ht; exact Finset.mem_filter.mpr ⟨hV (Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2⟩
  calc
    _ ≤ ((T.filter fun t=>|gridX d t-u|≤r).card:ℝ):=by exact_mod_cast Finset.card_le_card hsub
    _ ≤ A*r^s*T.card:=hNC u r hr
    _ ≤ A*r^s*(B*V.card):=mul_le_mul_of_nonneg_left hCard (by positivity [Real.rpow_nonneg (hN r hr) s])
    _ = _:=by ring

theorem pointNC_subset {d t A B:ℝ}{P Q:Finset GridPoint}(hQ:Q⊆P)
    (hA:0≤A)(hN:∀r≥d,0≤r)(hCard:(P.card:ℝ)≤B*Q.card)(hNC:pointNC d t A P):
    pointNC d t (A*B) Q:=by
  intro u r hr
  have hsub:Q.filter (fun q=>gridDist d u q≤r)⊆P.filter (fun q=>gridDist d u q≤r):=by
    intro q hq; exact Finset.mem_filter.mpr ⟨hQ (Finset.mem_filter.mp hq).1,(Finset.mem_filter.mp hq).2⟩
  calc
    _ ≤ ((P.filter fun q=>gridDist d u q≤r).card:ℝ):=by exact_mod_cast Finset.card_le_card hsub
    _ ≤ A*r^t*P.card:=hNC u r hr
    _ ≤ A*r^t*(B*Q.card):=mul_le_mul_of_nonneg_left hCard (by positivity [Real.rpow_nonneg (hN r hr) t])
    _ = _:=by ring

/-- H1–H2 of A.3: actual weighted coarse tube rows. Each retained
coarse tube has incidence mass at least a fixed fraction of the average
fine incidence mass in its selected row. -/
theorem actual_coarse_row (n J:ℕ){s A C m:ℝ}(hs:0≤s)(hA:1≤A)(hC:0≤C)(hm:0<m)
    (P:Finset GridPoint)(Q:GridPoint)(hQ:Q∈P.image (coarseLabel n))
    (U:Finset TubeLabel)(rows:GridPoint→Finset TubeLabel)
    (hsub:∀p∈P,rows p⊆U)(hPbox:∀p∈P,inBox (2*n) p)
    (hNC:∀p∈P,slopeNC (delta (2*n)) s A (rows p))
    (hrow:∀p∈P,m≤(rows p).card)
    (hinc:∀p∈P,∀T∈rows p,incidence (delta (2*n)) C p T ∧ |gridX (delta (2*n)) T|≤1)
    (hMax:∀T∈U.image (coarseLabel n),coarseWeight n P Q rows T≤2^J):
    ∃V⊆U.image (coarseLabel n),V.Nonempty ∧
      slopeNC (delta n) s (2*(J+1:ℝ)*A*2^s) V ∧
      (delta n)^(-s)/(2*(J+1:ℝ)*A*2^s)≤V.card ∧
      ∀T∈V,incidence (delta n) (C+4) Q T ∧ |gridX (delta n) T|≤1 ∧
        (m*(pointFiber n P Q).card)≤(2*(J+1:ℝ)*V.card)*(coarseWeight n P Q rows T):=by
  let S:=U.image (coarseLabel n)
  let w:=coarseWeight n P Q rows
  have hQp:0<((pointFiber n P Q).card:ℝ):=by exact_mod_cast (pointFiber_nonempty n hQ).card_pos
  have hTotal:m*(pointFiber n P Q).card≤∑T∈S,(w T:ℝ):=by
    rw [coarseWeight_total n P Q U rows hsub]
    simpa [nsmul_eq_mul,mul_comm] using (Finset.sum_le_sum (s:=pointFiber n P Q)
      (f:=fun _=>m) (g:=fun p=>((rows p).card:ℝ)) (fun p hp=>hrow p (Finset.mem_filter.mp hp).1))
  have hW:0<∑T∈S,w T:=by
    have hh:0<∑T∈S,(w T:ℝ):=(mul_pos hm hQp).trans_le hTotal
    exact_mod_cast hh
  obtain ⟨V,hVS,b,hb,hV0,hMass,hRange⟩:=weighted_bucket S w J hMax hW
  have hVnc:slopeNC (delta n) s (2*(J+1:ℝ)*A*2^s) V:=by
    intro u r hr
    have hh:=bucket_rel_growth S V w hVS hb hMass hRange (fun T=>|gridX (delta n) T-u|≤r)
      (show 0≤A*2^s*r^s by positivity [(delta_pos n).trans_le hr])
      (coarseWeight_slopeNC n hs (by linarith) P Q U rows hsub hNC hr)
    convert hh using 1 <;> ring
  refine ⟨V,hVS,hV0,hVnc,slopeNC_card_lower (delta_pos n) (by positivity) hV0 hVnc,?_⟩
  intro T hT
  have hbw:0<w T:=hb.trans_le (hRange T hT).1
  obtain ⟨p,hp,t,ht,hct⟩:=coarseWeight_positive_witness n P Q rows hbw
  have hpP:=Finset.mem_filter.mp hp
  have hh:=hinc p hpP.1 t ht
  refine ⟨?_,?_,?_⟩
  · simpa only [hpP.2,hct] using coarse_incidence n hC (hPbox p hpP.1) hh.2 hh.1
  · simpa only [hct] using coarse_slope_bound n hh.2
  have hB:∑T'∈V,(w T':ℝ)≤(V.card:ℝ)*(2*b):=by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=V) (f:=fun T'=>(w T':ℝ)) (g:=fun _=>2*(b:ℝ))
      (fun T' hT'=>by exact_mod_cast (hRange T' hT').2.le)
  have hbt:(b:ℝ)≤w T:=by exact_mod_cast (hRange T hT).1
  calc
    _ ≤ (J+1:ℝ)*(∑T'∈V,(w T':ℝ)):=hTotal.trans hMass
    _ ≤ (J+1:ℝ)*((V.card:ℝ)*(2*b)):=mul_le_mul_of_nonneg_left hB (by positivity)
    _ ≤ (J+1:ℝ)*((V.card:ℝ)*(2*w T)):=by gcongr
    _ = _:=by ring

theorem fine_row_coarse_fiber_bound (n:ℕ){s A:ℝ}(hs:0≤s)(hA:0≤A)
    (row:Finset TubeLabel)(hNC:slopeNC (delta (2*n)) s A row)(T:TubeLabel):
    (((row.filter fun t=>coarseLabel n t=T).card:ℝ))≤A*(delta n)^s*row.card:=by
  have hsub:row.filter (fun t=>coarseLabel n t=T)⊆row.filter (fun t=>|gridX (delta (2*n)) t-gridX (delta n) T|≤delta n):=by
    intro t ht
    obtain ⟨ht',hct⟩:=Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨ht',?_⟩
    have ⟨h1,h2,_,_⟩:=coarse_offsets n t
    rw [hct] at h1 h2
    rw [abs_of_nonneg h1]
    exact h2.le
  have hd:delta (2*n)≤delta n:=by rw [delta_double]; nlinarith [delta_pos n,delta_le_one n]
  exact (by exact_mod_cast Finset.card_le_card hsub : (((row.filter fun t=>coarseLabel n t=T).card:ℝ))≤_).trans (hNC _ _ hd)

end
end R532.OS29
