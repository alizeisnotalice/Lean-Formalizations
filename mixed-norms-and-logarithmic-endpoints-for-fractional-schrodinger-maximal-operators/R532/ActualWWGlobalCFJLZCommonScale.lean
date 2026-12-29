module
public import R532.ActualWWGlobalCFJLZSelectedRow

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 6500000

theorem wwCFJLZ_common_scale_gain (n m J:ℕ)(P U:Finset GridPoint){t γ Γ u K e c:ℝ}
    (ht:0<t)(ht2:t<2)(hγ:0 ≤ γ)(hγ1:γ ≤ 1)(hΓ:1 ≤ Γ)(hu:0<u)(hK:1 ≤ K)
    (he:0 ≤ e)(he1:e ≤ 1)(hc:0<c)(hWW:WWCFJLZGridGain t γ e c)
    (hSmall:4*delta m ≤ 1)(hP:P.Nonempty)
    (hBox:∀p ∈ P,inBox (n+m) p)
    (hKT:∀q:GridPoint,∀r:ℝ,delta (n+m) ≤ r → ((P.filter (fun p=>gridDist (delta (n+m)) q p ≤ r)).card:ℝ)
      ≤ K*(r/delta (n+m))^t)
    (Q:GridPoint → TubeLabel)(V:GridPoint → Finset TubeLabel)
    (hQ:∀p ∈ P,Q p ∈ U.image (coarseLabel m) ∧ |gridX (delta n) (Q p)| ≤ 1)
    (hSub:∀p ∈ P,V p⊆tubeFiber m U (Q p))
    (hSize:∀p ∈ P,u*(delta n)^γ/65 ≤ (V p).card ∧ (V p).card ≤ 2^J)
    (hInc:∀p ∈ P,∀T ∈ V p,incidence (delta (n+m)) 4 p T)
    (hAbs:∀p ∈ P,∀a r:ℝ,delta (n+m) ≤ r → ((wwGlobalHorizontalWindow (delta (n+m)) (V p) a r).card:ℝ)
      ≤ Γ*(r/delta (n+m))^(min t (2-t)))
    (hRel:∀p ∈ P,∀a r:ℝ,delta (n+m) ≤ r → ((wwGlobalHorizontalWindow (delta (n+m)) (V p) a r).card:ℝ)
      ≤ 260*(r/delta n)^γ*(V p).card):
    c*(delta (n+m))^e*wwGlobalQuantity (delta (n+m)) t Γ u P.card ≤
       ((8*10^9:ℝ)*(J+1)*K*(delta n)^(-(t+3*γ)/2))*U.card:=by
  let A:=P.image Q
  let F(q:TubeLabel):Finset GridPoint:=P.filter (fun p=>Q p=q)
  let Z:ℝ:=(8*10^9)*(J+1)*K*(delta n)^(-(t+3*γ)/2)
  have hZ:0 ≤ Z:=by unfold Z;positivity [show 0 ≤ K by linarith,delta_pos n]
  have hFib:∀q ∈ A,c*(delta (n+m))^e*wwGlobalQuantity (delta (n+m)) t Γ u (F q).card ≤ Z*(tubeFiber m U q).card:=by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    let S:=F (Q p)
    have hS:S⊆P:=Finset.filter_subset _ _
    have hS0:S.Nonempty:=⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
    have hSS:∀w ∈ S,Q w=Q p:=fun w hw=>(Finset.mem_filter.mp hw).2
    let R:WWCFJLZLocalRows n m J (min t (2-t)) γ Γ 260 (u*(delta n)^γ/65) (Q p) S U:=
      ⟨V,fun w hw=>by rw [←hSS w hw];exact hSub w (hS hw),
         fun w hw=>hSize w (hS hw),fun w hw=>hInc w (hS hw),fun w hw=>hAbs w (hS hw),fun w hw=>hRel w (hS hw)⟩
    exact wwCFJLZ_local_gain n m J (Q p) S U ht ht2 hγ hγ1 hΓ hu hK he he1 hc hWW (hQ p hp).2 hSmall hS0
      (fun w hw=>hBox w (hS hw))
      (fun q r hr=>(by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hS) : (_:ℝ) ≤ _).trans (hKT q r hr)) R
  have hSum:∑q∈A,(F q).card=P.card:=(Finset.card_eq_sum_card_image Q P).symm
  have hA:A⊆U.image (coarseLabel m):=by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact (hQ p hp).1
  have hUC:=tubeFiber_count_sum m U A hA
  change c*(delta (n+m))^e*wwGlobalQuantity (delta (n+m)) t Γ u P.card ≤ Z*U.card
  calc
    _ = ∑q∈A,c*(delta (n+m))^e*wwGlobalQuantity (delta (n+m)) t Γ u (F q).card:=by
      unfold wwGlobalQuantity
      simp_rw [←mul_assoc]
      rw [←Finset.mul_sum]
      congr 1
      exact_mod_cast hSum.symm
    _ ≤ ∑q∈A,Z*((tubeFiber m U q).card:ℝ):=Finset.sum_le_sum hFib
    _ = Z*(∑q∈A,((tubeFiber m U q).card:ℝ)):=by rw [Finset.mul_sum]
    _ ≤ Z*U.card:=mul_le_mul_of_nonneg_left (by exact_mod_cast hUC) hZ

end
end R532.OS29
