module
public import R532.ActualWWGlobalChartLine
public import R532.ActualWWGlobalHereditaryTubes

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- The real local Case C carrier is pruned in its exact padded chart,
then aligned to the original coarse grid. Every restored cell retains
the genuine fine occupancy bound; the lower cardinality, upper
cardinality and all local horizontal NC are quantitative. -/
theorem wwGlobal_localC_restore (n m a k:ℕ)(hk:k ≤  m){C A M θ b:ℝ}
    (hC:0 ≤ C)(hA:0<A)(hM:0<M)(hθ:0 ≤ θ)(hθ1:θ ≤ 1)
    (Q:TubeLabel)(p:GridPoint)(hp:inBox (n+m) p)(U E K₁:Finset TubeLabel)
    (hSlope:∀T ∈ U,|gridX (delta (n+m)) T| ≤ 1)
    (hE:E⊆(tubeFiber m U Q).image (wwGlobalChartFine m a))
    (hK₁:K₁⊆E.image (coarseLabel (k+a)))
    (hNear:∀v ∈ K₁,incidence (delta (m+3-k)) C (coarseLabel (k+a) (wwGlobalPaddedLine n m a Q p)) v)
    (hDense:∀v ∈ K₁,b ≤ ((tubeFiber (k+a) E v).card:ℝ))
    (hFloor:1 ≤ A*M*(delta (m+3-k))^θ)
    (hHer:∀I:List (ℝ×ℝ),(∀z ∈ I,delta (m+3-k) ≤ z.2∧z.2 ≤ 1) → 
      (I.map (fun z=>z.2^θ)).sum ≤ 1/A → 
      M ≤ ((K₁.filter (fun T=>∀z ∈ I,z.2< |gridX (delta (m+3-k)) T-z.1|)).card:ℝ)):
    ∃W:Finset TubeLabel,
      M/(8*(2*C+1)) ≤ (W.card:ℝ)∧(W.card:ℝ) ≤ M/(2*C+1)+1∧
      (∀v ∈ W,coarseLabel (m-k) v=Q)∧
      (∀v ∈ W,incidence (delta (n+(m-k))) (C+7) (coarseLabel k p) v∧|gridX (delta (n+(m-k))) v| ≤ 1)∧
      (∀v ∈ W,b ≤ ((tubeFiber k U v).card:ℝ))∧
      ∀x r:ℝ,delta (n+(m-k)) ≤ r → 
        ((W.filter (fun v=>|gridX (delta (n+(m-k))) v-x| ≤ r)).card:ℝ) ≤ 56*A*M*(r/delta n)^θ:=by
  let h:=delta (m+3-k)
  let R:=delta n
  let D:=delta (n+(m-k))
  have hh:0<h:=delta_pos _
  have hR:0<R:=delta_pos _
  have hD:0<D:=delta_pos _
  have hScale:8*R*h=D:=wwGlobal_chart_scale n m k hk
  let pc:=coarseLabel (k+a) (wwGlobalPaddedLine n m a Q p)
  have hBox:∀v ∈ K₁,inBox (m+3-k) v:=by
    intro v hv
    exact wwGlobal_chart_parent_box m a k hk (fun T hT=>by
      obtain ⟨u,hu,he⟩:=Finset.mem_image.mp (hE hT)
      exact ⟨u,he.symm⟩) (hK₁ hv)
  obtain ⟨V,hV,hVlo,hVhi,hInj,hKT⟩:=wwGlobal_hereditary_tubes (m+3-k) hC hA hM hθ hθ1
    pc K₁ (fun v hv=>⟨(hBox v hv).1,(hBox v hv).2.1⟩) hNear hFloor hHer
  let W:=V.image (wwGlobalChartSquare m k Q)
  have hL:0<2*C+1:=by linarith
  have hCard:(V.card:ℝ) ≤ 8*W.card:=by exact_mod_cast wwGlobal_chart_square_count m k Q V
  refine ⟨W,?_,?_,?_,?_,?_,?_⟩
  · apply (div_le_iff₀ (show 0<8*(2*C+1) by positivity)).mpr
    have H: M ≤ (V.card:ℝ)*(2*C+1):=(div_le_iff₀ hL).mp hVlo
    exact H.trans ((mul_le_mul_of_nonneg_right hCard hL.le).trans_eq (by ring))
  · exact (by exact_mod_cast Finset.card_image_le : (W.card:ℝ) ≤ (V.card:ℝ)).trans hVhi
  · intro v hv
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
    exact wwGlobal_chart_square_parent m a k hk hE (hK₁ (hV hw))
  · intro v hv
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
    have hS:=wwGlobal_chart_parent_physical_slope n m a k hk Q w U E hSlope hE (hK₁ (hV hw))
    have hX:=box_coordinates (hBox w (hV hw))
    have hW:|gridX h w| ≤ 1:=by rw [abs_of_nonneg hX.1];exact hX.2.1.le
    have hErr:=wwGlobal_chart_line_error n m a k hk Q p
    exact ⟨wwGlobal_chart_square_near n m k hk hC Q w p pc hp hW (hNear w (hV hw)) hErr.1 hErr.2 hS,hS⟩
  · intro v hv
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
    exact (hDense w (hV hw)).trans (by exact_mod_cast wwGlobal_chart_fiber_transfer m a k hk Q U E hE w)
  · intro x r hr
    have hr0:0<r:=hD.trans_le hr
    let S:=W.filter (fun v=>|gridX D v-x| ≤ r)
    let T:=V.filter (fun v=>|gridX h v-(x-gridX R Q)/R| ≤ 2*r/R)
    have hSub:S⊆T.image (wwGlobalChartSquare m k Q):=by
      intro w hw
      obtain ⟨hwW,hwX⟩:=Finset.mem_filter.mp hw
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hwW
      obtain ⟨h0,h1,_⟩:=wwGlobal_chart_square_coords n m k hk Q v
      have hx:|gridX R Q+R*gridX h v-x| ≤ 2*r:=by
        apply abs_le.mpr
        exact ⟨by linarith [(abs_le.mp hwX).1,h0],by linarith [(abs_le.mp hwX).2,h1]⟩
      refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hv,?_⟩)
      have hEq:R*(gridX h v-(x-gridX R Q)/R)=gridX R Q+R*gridX h v-x:=by field_simp [hR.ne'];ring
      rw [←hEq,abs_mul,abs_of_pos hR] at hx
      exact (le_div_iff₀ hR).mpr (by simpa [mul_comm] using hx)
    have hr':h ≤ 2*r/R:=by
      apply (le_div_iff₀ hR).mpr
      nlinarith [hScale,show 0<R*h by positivity]
    have HT:=hKT ((x-gridX R Q)/R) (2*r/R) hr'
    have hPow:(2*r/R)^θ ≤ 2*(r/R)^θ:=by
      rw [mul_div_assoc,Real.mul_rpow (by norm_num) (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
      have H:=Real.rpow_le_rpow_of_exponent_le (by norm_num:(1:ℝ) ≤ 2) hθ1
      rwa [Real.rpow_one] at H
    calc
      (S.card:ℝ) ≤ (T.card:ℝ):=by exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
      _ ≤ 28*A*M*(2*r/R)^θ:=HT
      _ ≤ 28*A*M*(2*(r/R)^θ):=mul_le_mul_of_nonneg_left hPow (by positivity)
      _=_:=by ring

end
end R532.OS29
