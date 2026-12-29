module
public import R532.ActualABCPopularDifference

@[expose] public section
namespace R532
open Finset
open scoped Classical Pointwise BigOperators
noncomputable section
set_option maxHeartbeats 1000000

/-- Translation followed by physical δ-nearness costs only nine
quantizer bins, uniformly in the real translation. -/
theorem abc_near_translate_bound_two {d a:ℝ}(hd:0<d)(Z Y:Finset ℝ)
    (hNear:∀z∈Z,∃y∈Y,|z+a-y|≤2*d):
    spN d Z≤9*spN d Y := by
  let S:Finset ℤ := (spGrid d Y).image (fun j=>j-spFloor d a)
  let I:Finset ℤ := Finset.Icc (-4) 4
  have hSub:spGrid d Z⊆S+I:=by
    intro q hq
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hq
    obtain ⟨y,hy,he⟩:=hNear z hz
    have hClose:=spFloor_close hd (by positivity :0≤2*d) he
    rw [mul_div_cancel_right₀ _ hd.ne'] at hClose
    have hMem:spFloor d y-spFloor d a∈S:=
      Finset.mem_image.mpr ⟨_,Finset.mem_image_of_mem _ hy,rfl⟩
    let t:=spFloor d z-(spFloor d y-spFloor d a)
    have hT : t∈I:=by
      rw [Finset.mem_Icc]
      have hu: |(t:ℝ)|≤4:=by
        rcases spFloor_add d z a with h|h <;> rw [h] at hClose <;>
          push_cast at hClose ⊢ <;> dsimp[t] <;> push_cast <;>
          rw [abs_le] at hClose ⊢ <;> constructor <;> linarith
      have huv:=abs_le.mp hu
      exact ⟨by exact_mod_cast huv.1,by exact_mod_cast huv.2⟩
    exact Finset.mem_add.mpr ⟨_,hMem,t,hT,by dsimp[t]; ring⟩
  have hI : I.card=9 := by simp [I,Int.card_Icc]
  have hS : S.card≤(spGrid d Y).card := Finset.card_image_le
  have hN: (spGrid d Z).card≤9*(spGrid d Y).card:=by
    calc
      _≤(S+I).card:=Finset.card_le_card hSub
      _≤S.card*I.card:=Finset.card_add_le
      _≤_:=by rw [hI];omega
  unfold spN
  exact_mod_cast hN

end
end R532
