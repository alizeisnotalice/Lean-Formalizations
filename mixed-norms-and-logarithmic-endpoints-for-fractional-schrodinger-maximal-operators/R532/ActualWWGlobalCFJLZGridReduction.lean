module
public import R532.ActualWWGlobalCFJLZCommonScale

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6500000

theorem wwCFJLZ_grid_reduction (N J:ℕ)(P U:Finset GridPoint)
    {δ η t γ Γ u K C e c:ℝ}
    (hδ:0<δ)(hδ1:δ ≤ 1)(hη:0<η)(ht:0<t)(ht2:t<2)(hγ:0 ≤ γ)(hγ1:γ ≤ 1)
    (hGap:γ<η-η^2)(hu:0<u)(hC:0<C)(hΓ:1 ≤ Γ)(hK:1 ≤ K)
    (he:0 ≤ e)(he1:e ≤ 1)(hc:0<c)(hWW:WWCFJLZGridGain t γ e c)
    (hSmall:C*δ^(η*(η-γ)-η^3)<1)(hMesh:4*delta N ≤ δ^η)
    (hP:P.Nonempty)(hBox:∀p ∈ P,inBox N p)
    (hKT:∀q:GridPoint,∀r:ℝ,delta N ≤ r → ((P.filter (fun p=>gridDist (delta N) q p ≤ r)).card:ℝ)
      ≤ K*(r/delta N)^t)
    (Y:GridPoint → Finset TubeLabel)(hYU:∀p ∈ P,Y p⊆U)
    (hY:∀p ∈ P,u ≤ ((Y p).card:ℝ))(hJ:∀p ∈ P,(Y p).card ≤ 2^J)
    (hI:∀p ∈ P,∀T ∈ Y p,incidence (delta N) 4 p T∧|gridX (delta N) T| ≤ 1)
    (hAbs:∀p ∈ P,∀a r:ℝ,delta N ≤ r → ((wwGlobalHorizontalWindow (delta N) (Y p) a r).card:ℝ) ≤ Γ*(r/delta N)^(min t (2-t)))
    (hRel:∀p ∈ P,∀a r:ℝ,delta N ≤ r → ((wwGlobalHorizontalWindow (delta N) (Y p) a r).card:ℝ)
      ≤ C*(Y p).card*δ^(-η^3)*r^η):
    c*(delta N)^e*wwGlobalQuantity (delta N) t Γ u P.card ≤
       ((8*10^9:ℝ)*(N+1)*(J+1)*K*δ^(-η*(t+3*γ)/2))*U.card:=by
  let R (p:GridPoint)(hp:p ∈ P):WWCFJLZSelectedRow N J δ η γ (min t (2-t)) Γ u p U:=
    Classical.choice (wwCFJLZ_selected_row N J hδ hδ1 hη hγ hγ1 hGap hu hC hSmall p (hBox p hp) U (Y p)
      (hYU p hp) (hY p hp) (hJ p hp) (hI p hp) (hAbs p hp) (hRel p hp))
  let f(p:GridPoint):ℕ:=if hp:p ∈ P then (R p hp).n else 0
  let Q(p:GridPoint):TubeLabel:=if hp:p ∈ P then (R p hp).Q else (0,0)
  let V(p:GridPoint):Finset TubeLabel:=if hp:p ∈ P then (R p hp).row else ∅
  have hf:∀p (hp:p ∈ P), f p=(R p hp).n:=by intro p hp;unfold f;rw [dif_pos hp]
  have hQ':∀p (hp:p ∈ P),Q p=(R p hp).Q:=by intro p hp;unfold Q;rw [dif_pos hp]
  have hV':∀p (hp:p ∈ P),V p=(R p hp).row:=by intro p hp;unfold V;rw [dif_pos hp]
  have hMap:∀p ∈ P,f p ∈ Finset.range (N+1):=by intro p hp;rw [hf p hp];exact Finset.mem_range.mpr (Nat.lt_succ_of_le (R p hp).n_le)
  let S(n:ℕ):Finset GridPoint:=P.filter (fun p=>f p=n)
  have hSum:P.card=∑n∈Finset.range (N+1),(S n).card:=Finset.card_eq_sum_card_fiberwise hMap
  obtain ⟨n,hn,hMax⟩:=Finset.exists_max_image (Finset.range (N+1)) (fun n=>(S n).card) (Finset.nonempty_range_iff.mpr (by omega))
  have hnN:n ≤ N:=Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  have hMass:P.card ≤ (N+1)*(S n).card:=by
    rw [hSum];exact (Finset.sum_le_sum hMax).trans_eq (by simp)
  have hS:(S n).Nonempty:=by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.card_empty,mul_zero] at hMass
    exact (not_lt_of_ge hMass) hP.card_pos
  let m:=N-n
  have hNm:n+m=N:=by omega
  have hSP:(S n)⊆P:=Finset.filter_subset _ _
  have hRn:∀p (hp:p ∈ S n),(R p (hSP hp)).n=n:=by
    intro p hp;rw [←hf p (hSP hp)];exact (Finset.mem_filter.mp hp).2
  obtain ⟨p0,hp0⟩:=hS
  have hRadius:δ^η ≤ delta n:=by simpa [hRn p0 hp0] using (R p0 (hSP hp0)).radius
  have hSmall':4*delta m ≤ 1:=by
    have H:4*delta N ≤ delta n:=hMesh.trans hRadius
    rw [←hNm,delta_add] at H
    exact (le_of_mul_le_mul_left (show delta n*(4*delta m) ≤ delta n*1 by linarith only [H]) (delta_pos n))
  have hRadiusPow:(delta n)^(-(t+3*γ)/2) ≤ δ^(-η*(t+3*γ)/2):=by
    have hPow:=Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hδ _) hRadius (show -(t+3*γ)/2 ≤ 0 by linarith)
    rw [←Real.rpow_mul hδ.le] at hPow
    convert hPow using 1 <;> ring
  have hBox':∀p ∈ S n,inBox (n+m) p:=by rw [hNm];exact fun p hp=>hBox p (hSP hp)
  have hKT':∀q:GridPoint,∀r:ℝ,delta (n+m) ≤ r → (((S n).filter (fun p=>gridDist (delta (n+m)) q p ≤ r)).card:ℝ) ≤ K*(r/delta (n+m))^t:=by
    rw [hNm]
    intro q r hr
    exact (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hSP) : (_:ℝ) ≤ _).trans (hKT q r hr)
  have hQg:∀p ∈ S n,Q p ∈ U.image (coarseLabel m) ∧ |gridX (delta n) (Q p)| ≤ 1:=by
    intro p hp
    rw [hQ' p (hSP hp)]
    exact ⟨by simpa [m,hRn p hp] using (R p (hSP hp)).Q_mem,by simpa [hRn p hp] using (R p (hSP hp)).Q_slope⟩
  have hSub:∀p ∈ S n,V p⊆tubeFiber m U (Q p):=by
    intro p hp
    rw [hV' p (hSP hp),hQ' p (hSP hp)]
    simpa [m,hRn p hp] using (R p (hSP hp)).sub
  have hSize:∀p ∈ S n,u*(delta n)^γ/65 ≤ (V p).card ∧ (V p).card ≤ 2^J:=by
    intro p hp
    rw [hV' p (hSP hp)]
    simpa [hRn p hp] using (R p (hSP hp)).card
  have hInc:∀p ∈ S n,∀T ∈ V p,incidence (delta (n+m)) 4 p T:=by
    rw [hNm]
    intro p hp T hT
    rw [hV' p (hSP hp)] at hT
    exact (R p (hSP hp)).inc T hT
  have hAbs':∀p ∈ S n,∀a r:ℝ,delta (n+m) ≤ r → ((wwGlobalHorizontalWindow (delta (n+m)) (V p) a r).card:ℝ)
      ≤ Γ*(r/delta (n+m))^(min t (2-t)):=by
    rw [hNm]
    intro p hp
    rw [hV' p (hSP hp)]
    exact (R p (hSP hp)).absCount
  have hRel':∀p ∈ S n,∀a r:ℝ,delta (n+m) ≤ r → ((wwGlobalHorizontalWindow (delta (n+m)) (V p) a r).card:ℝ)
      ≤ 260*(r/delta n)^γ*(V p).card:=by
    rw [hNm]
    intro p hp a r hr
    rw [hV' p (hSP hp)]
    simpa [hRn p hp] using (R p (hSP hp)).relCount a r hr
  have H:=wwCFJLZ_common_scale_gain n m J (S n) U ht ht2 hγ hγ1 hΓ hu hK he he1 hc hWW hSmall' ⟨p0,hp0⟩ hBox' hKT' Q V hQg hSub hSize hInc hAbs' hRel'
  rw [hNm] at H
  have hM:(P.card:ℝ) ≤ (N+1:ℝ)*(S n).card:=by exact_mod_cast hMass
  have hQuant:wwGlobalQuantity (delta N) t Γ u P.card ≤ (N+1:ℝ)*wwGlobalQuantity (delta N) t Γ u (S n).card:=by
    unfold wwGlobalQuantity
    exact (mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg _)).trans_eq (by ring)
  have h0:0<delta N:=delta_pos _
  calc
    _ ≤ (c*(delta N)^e)*((N+1:ℝ)*wwGlobalQuantity (delta N) t Γ u (S n).card):=mul_le_mul_of_nonneg_left hQuant (by positivity)
    _=(N+1:ℝ)*(c*(delta N)^e*wwGlobalQuantity (delta N) t Γ u (S n).card):=by ring
    _ ≤ (N+1:ℝ)*(((8*10^9:ℝ)*(J+1)*K*(delta n)^(-(t+3*γ)/2))*U.card):=mul_le_mul_of_nonneg_left H (by positivity)
    _ ≤ _:=by
      calc
        _=((8*10^9:ℝ)*(N+1)*(J+1)*K*U.card)*(delta n)^(-(t+3*γ)/2):=by ring
        _ ≤ ((8*10^9:ℝ)*(N+1)*(J+1)*K*U.card)*δ^(-η*(t+3*γ)/2):=mul_le_mul_of_nonneg_left hRadiusPow (by positivity [show 0 ≤ K by linarith])
        _=_:=by ring

end
end R532.OS29
