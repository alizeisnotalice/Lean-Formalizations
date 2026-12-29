module
public import R532.OS23.ProjectionGainUniform

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

def directionGrid (n:ℕ)(E:Finset ℝ):Finset GridPoint:=
    E.image (fun θ=>(⌊θ/delta n⌋,0))

theorem directionGrid_horizontal (n:ℕ)(E:Finset ℝ):horizontalGrid (directionGrid n E):=by
  intro x hx;obtain ⟨θ,hθ,rfl⟩:=Finset.mem_image.mp hx;rfl

theorem directionGrid_box {n:ℕ}{E:Finset ℝ}(hE:∀θ∈E,0 ≤ θ ∧ θ < 1):∀x∈directionGrid n E,inBox n x:=by
  intro x hx
  obtain ⟨θ,hθ,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨hθ0,hθ1⟩:=hE θ hθ
  have hh:θ/delta n < (gridBase n:ℝ):=(div_lt_iff₀ (delta_pos _)).mpr (by rw [mul_comm,delta_mul_base];exact hθ1)
  exact ⟨Int.floor_nonneg.mpr (div_nonneg hθ0 (delta_pos _).le),Int.floor_lt.mpr hh,le_rfl,gridBase_pos _⟩

theorem directionGrid_recover {n:ℕ}{E:Finset ℝ}(hGrid:onGrid (delta n) E):
    physicalDirections n (directionGrid n E)=E:=by
  unfold physicalDirections directionGrid
  rw [Finset.image_image]
  have he:∀θ∈E,gridX (delta n) (⌊θ/delta n⌋,0)=θ:=by
    intro θ hθ
    obtain ⟨k,rfl⟩:=hGrid θ hθ
    unfold gridX
    rw [show delta n*(k:ℝ)/delta n=(k:ℝ) by field_simp [(delta_pos _).ne'],Int.floor_intCast]
  rw [show E.image (gridX (delta n) ∘ fun θ:ℝ=>(⌊θ/delta n⌋,0))=E.image id by apply Finset.image_congr;exact he]
  simp

theorem branch_uniform_cost {ε:ℝ}(hε:0 < ε):
    ∃w:ℕ,0 < w ∧ ∀m:ℕ,(((2*(2*w+1):ℕ):ℝ)^m) ≤ (delta (w*m))^(-ε):=by
  obtain ⟨W,hW⟩:=dyadic_poly_eventual hε 4 (by norm_num) 1
  let w:=max W 1
  have hw:0 < w:=lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hC:((2*(2*w+1):ℕ):ℝ) ≤ (delta w)^(-ε):=by
    apply le_trans _ (hW w (le_max_left _ _))
    push_cast;norm_num;linarith
  refine ⟨w,hw,fun m=>?_⟩
  calc
    _  ≤  ((delta w)^(-ε))^m:=pow_le_pow_left₀ (by positivity) hC _
    _ = _:=by rw [delta_rpow_nat_pow,delta_rpow,delta_rpow];push_cast;congr 1;ring

/-- Actual finite direction uniformization and gain at every multiple
of one fixed block width. The block width is chosen from ε, not W. -/
theorem actual_projection_gain_multiples {s t σ ζ ζdir α β γ χ:ℝ}
    (hs:0 < s)(hs1:s ≤ 1)(ht:0 ≤ t)(ht2:t ≤ 2)(hσ:0 ≤ σ)(hσ1:σ ≤ 1)
    (hζ:0 < ζ)(hζ1:ζ ≤ 1)(hDir:0 < ζdir)(hDirs:ζdir ≤ s)
    (hβ:0 ≤ β)(hβσ:β ≤ σ)(hγ:γ=s-ζdir)(hχ:40*ζ ≤ χ)(hα:t-σ+6*ζ ≤ α)
    (hABC:∃N:ℕ,∀m ≥ N,StrongABCAt m α β γ χ)(hOld:ProjectionProperty s t σ):
    ∃e:ℝ,0 < e ∧ ∃w:ℕ,0 < w ∧ ∀W:ℝ,1 ≤ W → ∃M:ℕ,∀m ≥ M,
      ProjectionAt (w*m) s t (σ-ζ*ζdir/48) e W:=by
  obtain ⟨ε,hε,hMain⟩:=actual_projection_gain_uniform hs hs1 ht ht2 hσ hσ1 hζ hζ1 hDir hDirs
    hβ hβσ hγ hχ hα hABC hOld
  obtain ⟨w,hw,hCost⟩:=branch_uniform_cost (show 0 < ε/2 by positivity)
  refine ⟨ε/2,by positivity,w,hw,?_⟩
  intro W hW
  obtain ⟨M,hM⟩:=hMain w hw W hW
  refine ⟨M,?_⟩
  intro m hm P hP hBox hReg E hE hEbox hGrid hNC
  let n:=w*m
  let D:=directionGrid n E
  have hD:horizontalGrid D:=directionGrid_horizontal _ _
  have hD0:D.Nonempty:=hE.image _
  have hDbox:=directionGrid_box (n:=n) hEbox
  have hErec:physicalDirections n D=E:=directionGrid_recover hGrid
  obtain ⟨Q,hQ,hQ0,hQmass,hQU⟩:=actual_branch_uniform_tree w m D hD0
  have hQH:horizontalGrid Q:=fun x hx=>hD x (hQ hx)
  have hQbox:∀x∈Q,inBox n x:=fun x hx=>hDbox x (hQ hx)
  have hMass:(E.card:ℝ) ≤ (delta n)^(-(ε/2))*(physicalDirections n Q).card:=by
    rw [←hErec,physicalDirections_card hD,physicalDirections_card hQH]
    have hh:(D.card:ℝ) ≤ (((2*(2*w+1):ℕ):ℝ)^m)*Q.card:=by exact_mod_cast hQmass
    exact hh.trans (mul_le_mul_of_nonneg_right (hCost m) (by positivity))
  have hQsub:physicalDirections n Q ⊆ E:=by rw [←hErec];exact Finset.image_subset_image hQ
  have hNC':lineNC (delta n) s ((delta n)^(-ε)) (physicalDirections n Q):=by
    have h:=lineNC_subset_real (delta_pos n) (Real.rpow_nonneg (delta_pos n).le _) hQsub hMass hNC
    rw [←Real.rpow_add (delta_pos n),show -(ε/2)+-(ε/2)=-ε by ring] at h
    exact h
  have hDpow:(delta n)^(-(ε/2)) ≤ (delta n)^(-ε):=Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith)
  obtain ⟨x,hx,hX⟩:=hM m hm P hP hBox (regular_cover_enlarge hDpow hReg) Q hQ0 hQH hQbox hQU hNC'
  refine ⟨gridX (delta n) x,hQsub (Finset.mem_image_of_mem _ hx),?_⟩
  have he:(-σ+ζ*ζdir/48)=-(σ-ζ*ζdir/48):=by ring
  rw [he] at hX
  exact hX.trans_le (Real.rpow_le_rpow_of_exponent_ge (delta_pos _) (delta_le_one _) (by linarith))

end
end R532.OS23
