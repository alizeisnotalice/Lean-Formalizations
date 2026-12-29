module
public import R532.OS29.ScaleChart

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2100000

theorem coarseWeight_slopeNC_general (n m:ℕ){s A:ℝ}(hs:0≤s)(hA:0≤A)
    (P:Finset GridPoint)(Q:GridPoint)(U:Finset TubeLabel)(rows:GridPoint→Finset TubeLabel)
    (hsub:∀p∈P,rows p⊆U)(hNC:∀p∈P,slopeNC (delta (n+m)) s A (rows p))
    {u r:ℝ}(hr:delta n≤r):
    ∑T∈(U.image (coarseLabel m)).filter (fun T=>|gridX (delta n) T-u|≤r),(coarseWeight m P Q rows T:ℝ)
      ≤ A*2^s*r^s*(∑T∈U.image (coarseLabel m),(coarseWeight m P Q rows T:ℝ)):=by
  have hrp:0<r:=(delta_pos n).trans_le hr
  rw [coarseWeight_sum m P Q U rows hsub,coarseWeight_total m P Q U rows hsub,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hpP: p∈P:=(Finset.mem_filter.mp hp).1
  have hlocal:(rows p).filter (fun t=>|gridX (delta n) (coarseLabel m t)-u|≤r)
    ⊆ (rows p).filter (fun t=>|gridX (delta (n+m)) t-u|≤2*r):=by
    intro T hT
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1,?_⟩
    have h:=abs_sub_le (gridX (delta (n+m)) T) (gridX (delta n) (coarseLabel m T)) u
    rw [abs_of_nonneg (offsets_general n m T).1] at h
    linarith [(offsets_general n m T).2.1,(Finset.mem_filter.mp hT).2]
  have hd:delta (n+m)≤2*r:=(delta_add_le_left n m).trans (by linarith)
  have hh:=hNC p hpP u (2*r) hd
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hrp.le] at hh
  have hc:((((rows p).filter fun t=>|gridX (delta n) (coarseLabel m t)-u|≤r).card:ℝ))≤
      (((rows p).filter fun t=>|gridX (delta (n+m)) t-u|≤2*r).card:ℝ):=by
    exact_mod_cast Finset.card_le_card hlocal
  exact hc.trans (by simpa [mul_assoc] using hh)

theorem actual_coarse_row_general (n m J:ℕ){s A C M:ℝ}(hs:0≤s)(hA:1≤A)(hC:0≤C)(hm:0<M)
    (P:Finset GridPoint)(Q:GridPoint)(hQ:Q∈P.image (coarseLabel m))
    (U:Finset TubeLabel)(rows:GridPoint→Finset TubeLabel)
    (hsub:∀p∈P,rows p⊆U)(hPbox:∀p∈P,inBox (n+m) p)
    (hNC:∀p∈P,slopeNC (delta (n+m)) s A (rows p))
    (hrow:∀p∈P,M≤(rows p).card)
    (hinc:∀p∈P,∀T∈rows p,incidence (delta (n+m)) C p T ∧ |gridX (delta (n+m)) T|≤1)
    (hMax:∀T∈U.image (coarseLabel m),coarseWeight m P Q rows T≤2^J):
    ∃V⊆U.image (coarseLabel m),V.Nonempty ∧
      slopeNC (delta n) s (2*(J+1:ℝ)*A*2^s) V ∧
      ∀T∈V,incidence (delta n) (C+4) Q T ∧ |gridX (delta n) T|≤1 ∧
        (M*(pointFiber m P Q).card)≤(2*(J+1:ℝ)*V.card)*(coarseWeight m P Q rows T):=by
  let S:=U.image (coarseLabel m)
  let w:=coarseWeight m P Q rows
  have hQp:0<((pointFiber m P Q).card:ℝ):=by exact_mod_cast (pointFiber_nonempty m hQ).card_pos
  have hTotal:M*(pointFiber m P Q).card≤∑T∈S,(w T:ℝ):=by
    rw [coarseWeight_total m P Q U rows hsub]
    simpa [nsmul_eq_mul,mul_comm] using (Finset.sum_le_sum (s:=pointFiber m P Q)
      (f:=fun _=>M) (g:=fun p=>((rows p).card:ℝ)) (fun p hp=>hrow p (Finset.mem_filter.mp hp).1))
  have hW:0<∑T∈S,w T:=by
    have hh:0<∑T∈S,(w T:ℝ):=(mul_pos hm hQp).trans_le hTotal
    exact_mod_cast hh
  obtain ⟨V,hVS,b,hb,hV0,hMass,hRange⟩:=weighted_bucket S w J hMax hW
  have hVnc:slopeNC (delta n) s (2*(J+1:ℝ)*A*2^s) V:=by
    intro u r hr
    have hh:=bucket_rel_growth S V w hVS hb hMass hRange (fun T=>|gridX (delta n) T-u|≤r)
      (show 0≤A*2^s*r^s by positivity [(delta_pos n).trans_le hr])
      (coarseWeight_slopeNC_general n m hs (by linarith) P Q U rows hsub hNC hr)
    convert hh using 1 <;> ring
  refine ⟨V,hVS,hV0,hVnc,?_⟩
  intro T hT
  have hbw:0<w T:=hb.trans_le (hRange T hT).1
  obtain ⟨p,hp,t,ht,hct⟩:=coarseWeight_positive_witness m P Q rows hbw
  have hpP:=Finset.mem_filter.mp hp
  have hh:=hinc p hpP.1 t ht
  refine ⟨?_,?_,?_⟩
  · simpa only [hpP.2,hct] using coarse_incidence_general n m hC (hPbox p hpP.1) hh.2 hh.1
  · simpa only [hct] using coarse_slope_general n m hh.2
  have hB:∑T'∈V,(w T':ℝ)≤(V.card:ℝ)*(2*b):=by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=V) (f:=fun T'=>(w T':ℝ)) (g:=fun _=>2*(b:ℝ))
      (fun T' hT'=>by exact_mod_cast (hRange T' hT').2.le)
  have hbt:(b:ℝ)≤w T:=by exact_mod_cast (hRange T hT).1
  calc
    _ ≤ (J+1:ℝ)*(∑T'∈V,(w T':ℝ)):=hTotal.trans hMass
    _ ≤ (J+1:ℝ)*((V.card:ℝ)*(2*b)):=mul_le_mul_of_nonneg_left hB (by positivity)
    _ ≤ (J+1:ℝ)*((V.card:ℝ)*(2*w T)):=by gcongr
    _ = _:=by ring

/-- General weighted class pigeonhole, allowing the class to depend on
different data from the quantity being maximized. -/
theorem weighted_class {α:Type*}(P:Finset α)(g:α→ℕ)(J:ℕ)(w:α→ℕ)
    (hg:∀a∈P,g a≤J):
    ∃k≤J,(∑a∈P,w a)≤(J+1)*(∑a∈P.filter (fun a=>g a=k),w a):=by
  let R:=Finset.range (J+1)
  let W k:=∑a∈P.filter (fun a=>g a=k),w a
  have hsum:∑k∈R,W k=∑a∈P,w a:=Finset.sum_fiberwise_of_maps_to (fun a ha=>Finset.mem_range.mpr (Nat.lt_succ_of_le (hg a ha))) w
  obtain ⟨k,hk,hmax⟩:=Finset.exists_max_image R W (Finset.nonempty_range_iff.mpr (by omega))
  refine ⟨k,Nat.le_of_lt_succ (Finset.mem_range.mp hk),?_⟩
  calc
    _ = ∑k∈R,W k:=hsum.symm
    _ ≤ ∑_k∈R,W k:=Finset.sum_le_sum hmax
    _ = _:=by simp [R,W]

/-- Actual local tube packet selection by exact fibers of a single
fixed chart map. The retained fine slopes have precisely the retained
local ancestor slopes, and every local tube has a heavy packet. -/
theorem local_packet_select (n m J:ℕ){s A:ℝ}(hs:0≤s)(hA:1≤A)
    (Q:GridPoint)(P:Finset TubeLabel)(hP:P.Nonempty)(hCard:P.card≤2^J)
    (hNC:slopeNC (delta (n+m)) s A P):
    ∃V⊆P.image (localTube n m Q),V.Nonempty∧
      slopeNC (delta m) s (2*(J+1:ℝ)*A*2^s) V∧
      ∃W⊆P,W.image (localTube n m Q)=V∧
        (P.card:ℝ)≤(J+1:ℝ)*W.card∧
        ∀t∈V,(P.card:ℝ)≤(2*(J+1:ℝ)*V.card)*((W.filter fun u=>localTube n m Q u=t).card:ℝ):=by
  let f:=localTube n m Q
  let S:=P.image f
  let w:=fun t=>((P.filter fun u=>f u=t).card)
  have hMass:(∑t∈S,w t)=P.card:=by exact (Finset.card_eq_sum_card_image f P).symm
  have hW:0<∑t∈S,w t:=by rw [hMass]; exact hP.card_pos
  have hMax:∀t∈S,w t≤2^J:=fun _ _=>(Finset.card_filter_le _ _).trans hCard
  obtain ⟨V,hVS,b,hb,hV,hMassV,hRange⟩:=weighted_bucket S w J hMax hW
  let W:=P.filter fun t=>f t∈V
  have hWV:W.image f=V:=by
    ext t
    simp only [W,Finset.mem_image,Finset.mem_filter]
    exact ⟨fun ⟨u,h,uEq⟩=>uEq ▸ h.2,fun ht=>by
      obtain ⟨u,hu,he⟩:=Finset.mem_image.mp (hVS ht)
      exact ⟨u,⟨hu,he.symm ▸ ht⟩,he⟩⟩
  have hFiber:∀t∈V,W.filter (fun u=>f u=t)=P.filter (fun u=>f u=t):=by
    intro t ht; ext u; simp only [W,Finset.mem_filter]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,h.2.symm ▸ ht⟩,h.2⟩⟩
  have hMassW:(∑t∈V,(w t:ℝ))=W.card:=by
    have h: (W.card:ℝ)=∑t∈W.image f,((W.filter fun u=>f u=t).card:ℝ):=by
      exact_mod_cast Finset.card_eq_sum_card_image f W
    rw [hWV] at h
    rw [h]
    exact Finset.sum_congr rfl (fun t ht=>by rw [hFiber t ht])
  have hMassP:(∑t∈S,(w t:ℝ))=P.card:=by exact_mod_cast hMass
  have hVNC:slopeNC (delta m) s (2*(J+1:ℝ)*A*2^s) V:=by
    intro u r hr
    have hrp:0<r:=(delta_pos m).trans_le hr
    have hWNC:∑T∈S.filter (fun T=>|gridX (delta m) T-u|≤r),(w T:ℝ)
        ≤(A*2^s*r^s)*(∑T∈S,(w T:ℝ)):=by
      rw [hMassP]
      have he:∑T∈S.filter (fun T=>|gridX (delta m) T-u|≤r),(w T:ℝ)
        =((P.filter fun T=>|gridX (delta m) (f T)-u|≤r).card:ℝ):=by
        convert weighted_image_count P f (fun T=>|gridX (delta m) T-u|≤r) using 1
        apply Finset.sum_congr
        · ext T; simp [S]
        · intro T hT; simp only [w]; apply congrArg (fun F:Finset TubeLabel=>(F.card:ℝ)); ext a; simp
      rw [he]
      have hsub:P.filter (fun T=>|gridX (delta m) (f T)-u|≤r)⊆
          P.filter (fun T=>|gridX (delta (n+m)) T-u|≤2*r):=by
        intro T hT
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1,?_⟩
        have h:=abs_sub_le (gridX (delta (n+m)) T) (gridX (delta m) (f T)) u
        rw [abs_of_nonneg (localTube_slope_round n m Q T).1] at h
        linarith [(localTube_slope_round n m Q T).2,(Finset.mem_filter.mp hT).2]
      have hd:delta (n+m)≤2*r:=(delta_add_le_right n m).trans (by linarith)
      have hh:=hNC u (2*r) hd
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hrp.le] at hh
      have hc:(((P.filter fun T=>|gridX (delta m) (f T)-u|≤r).card:ℝ))≤
          (((P.filter fun T=>|gridX (delta (n+m)) T-u|≤2*r).card:ℝ)):=by exact_mod_cast Finset.card_le_card hsub
      exact hc.trans (by simpa [mul_assoc] using hh)
    have hh:=bucket_rel_growth S V w hVS hb hMassV hRange (fun T=>|gridX (delta m) T-u|≤r)
      (show 0≤A*2^s*r^s by positivity) hWNC
    convert hh using 1 <;> ring
  refine ⟨V,hVS,hV,hVNC,W,Finset.filter_subset _ _,hWV,?_,?_⟩
  · rwa [hMassP,hMassW] at hMassV
  · intro t ht
    have hB:∑T∈V,(w T:ℝ)≤(V.card:ℝ)*(2*b):=by
      simpa [nsmul_eq_mul] using Finset.sum_le_sum (s:=V) (f:=fun T=>(w T:ℝ)) (g:=fun _=>2*(b:ℝ))
        (fun T hT=>by exact_mod_cast (hRange T hT).2.le)
    have hb':(b:ℝ)≤w t:=by exact_mod_cast (hRange t ht).1
    rw [hMassP] at hMassV
    rw [hFiber t ht]
    calc
      _ ≤ (J+1:ℝ)*(∑T∈V,(w T:ℝ)):=hMassV
      _ ≤ (J+1:ℝ)*((V.card:ℝ)*(2*b)):=mul_le_mul_of_nonneg_left hB (by positivity)
      _ ≤ (J+1:ℝ)*((V.card:ℝ)*(2*w t)):=by gcongr
      _ = _:=by dsimp [w]; ring

end
end R532.OS29
