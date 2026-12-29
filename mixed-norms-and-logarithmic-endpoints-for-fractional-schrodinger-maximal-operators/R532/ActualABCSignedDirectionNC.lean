module
public import R532.ActualABCSignedCompressNC
@[expose] public section
namespace R532.OS29
open Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 800000

theorem abc_normalDirection_injective {s m:ℤ}(hm:0  <  m)(hs:s=1∨s= -1):
    Function.Injective (fun y:ℤ=>m*s*y):=by
  have hms:m*s≠0:=mul_ne_zero hm.ne' (by rcases hs with rfl|rfl <;> norm_num)
  intro x y h
  exact mul_left_cancel₀ hms h

theorem abc_normalDirection_nc (n:ℕ){s m:ℤ}(hm:0  <  m)(hs:s=1∨s= -1)
    (Y Y':Finset ℤ)(hY':Y'⊆Y)(hCard:(Y.card:ℝ)/(4*(n+1:ℝ)) ≤ Y'.card)
    {γ H:ℝ}(hγ:0 ≤ γ)(hH:0 ≤ H)
    (hNC:abcSlopeNC (delta n) γ H Y (fun y=>delta n*(y:ℝ))):
    abcSlopeNC (delta n) γ (4*(n+1:ℝ)*H) (Y'.image (fun y:ℤ=>m*s*y))
      (fun y=>delta n*(y:ℝ)):=by
  let d:=delta n
  let Y₁:Finset ℤ:=Y'.image (fun y:ℤ=>m*s*y)
  have hd:=delta_pos n
  have hinj:=abc_normalDirection_injective hm hs
  have hYc:Y₁.card=Y'.card:=Finset.card_image_of_injective _ hinj
  have hms:|((m*s:ℤ):ℝ)|≥1:=by
    rw[Int.cast_mul,abs_mul,abs_of_pos (show 0 < (m:ℝ) by exact_mod_cast hm)]
    rcases hs with rfl|rfl <;> simp <;> exact_mod_cast Int.add_one_le_of_lt hm
  have hne:((m*s:ℤ):ℝ)≠0:=by intro h;rw[h,abs_zero] at hms;norm_num at hms
  intro u r hr
  have hR:0 < r:=hd.trans_le hr
  let w:=u/((m*s:ℤ):ℝ)
  have hS:∀y∈Y',|d*((m*s*y:ℤ):ℝ)-u| ≤ r→|d*(y:ℝ)-w| ≤ r:=by
    intro y hy h
    have he:d*((m*s*y:ℤ):ℝ)-u=((m*s:ℤ):ℝ)*(d*(y:ℝ)-w):=by
      dsimp[w];push_cast;field_simp [show (s:ℝ)≠0 by rcases hs with rfl|rfl <;> norm_num]
    rw[he,abs_mul] at h
    exact (le_mul_of_one_le_left (abs_nonneg _) hms).trans h
  have hF:((Y₁.filter (fun y:ℤ=>|d*(y:ℝ)-u| ≤ r)).card:ℝ) ≤ 
       ((Y.filter (fun y:ℤ=>|d*(y:ℝ)-w| ≤ r)).card:ℝ):=by
    have hSub:Y₁.filter (fun y:ℤ=>|d*(y:ℝ)-u| ≤ r)⊆(Y.filter (fun y:ℤ=>|d*(y:ℝ)-w| ≤ r)).image (fun y:ℤ=>m*s*y):=by
      intro z hz
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp (Finset.mem_filter.mp hz).1
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hY' hy,hS y hy (Finset.mem_filter.mp hz).2⟩,rfl⟩
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
  have hUp:(Y.card:ℝ) ≤ 4*(n+1:ℝ)*Y₁.card:=by
    rw[hYc]
    have H:0 < 4*(n+1:ℝ):=by positivity
    have HH:=(div_le_iff₀ H).mp hCard
    nlinarith only[HH]
  change ((Y₁.filter (fun y:ℤ=>|d*(y:ℝ)-u| ≤ r)).card:ℝ) ≤ _
  refine hF.trans ((hNC w r hr).trans ?_)
  have HH:=mul_le_mul_of_nonneg_left hUp (show 0 ≤ H*r^γ by positivity)
  nlinarith only[HH]
end
end R532.OS29
