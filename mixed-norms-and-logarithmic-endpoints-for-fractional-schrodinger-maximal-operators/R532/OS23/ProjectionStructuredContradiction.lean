module
public import R532.OS23.ProjectionStructured

@[expose] public section
namespace R532.OS23
open Set Filter Finset
open R532.OS29
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 8000000

/-- Quantitative structured case of the OS23 induction. The projection
and mass bounds are derived from the actual regular set and actual
high/local tube counts. Only the known strong ABC conclusion is an
explicit callback, to be discharged by its independent theorem. -/
theorem actual_structured_projection_contradiction {m:ℕ}
    {α β γ χ t σ W K M H R L η Bcoef Dcoef:ℝ}
    (hABC:StrongABCAt m α β γ χ)(hχ:0 ≤ χ)(hβ:0 ≤ β)(hβσ:β ≤ σ)
    (hW:1 ≤ W)(hK:0 < K)(hM:0 < M)(hH:0 < H)(hR:0 < R)(hL:0 < L)(hη:0 < η)
    (hBc:0 ≤ Bcoef)(hDc:0 ≤ Dcoef)
    (P:Finset GridPoint)(hP:P.Nonempty)(hBox:∀p∈P,inBox (2*m) p)
    (hReg:regularCover (2*m) t K P)
    (E:Finset ℝ)(hE:E.Nonempty)(hEbox:∀θ∈E,|θ|≤1)(hGrid:onGrid (delta (2*m)) E)
    (hShort:∀θ₀∈E,∀θ∈E,|θ-θ₀|≤delta m)
    (hDirNC:∀θ₀∈E,lineNC (delta m) γ Dcoef (normalizedDirections m θ₀ E))
    (F:ℝ→Finset GridPoint)(hF:∀θ∈E,F θ⊆projectionHigh (2*m) θ W M P)
    (hMass:∀θ∈E,η*P.card ≤ (F θ).card)
    (hLocal:∀θ∈E,∀p∈F θ,((localTubeNear (2*m) θ 1 (2*delta m) P p).card:ℝ) ≤ R)
    (hCoarse:∀θ∈E,∀p∈F θ,((coarseTubeStrip m θ (W+4) P p).card:ℝ) ≤ H)
    (hRange:∀θ∈E,∀p∈F θ,∀r ≥ delta m,
      ((coarseTubeRange m θ (W+4) (3*r) P p).card:ℝ) ≤ Bcoef*(r/delta m)^σ)
    (hLight:6*K*(delta m)^(-t)*L ≤ (η^2/2)*P.card/2)
    (Aglobal Alocal U mass dir blo:ℝ)
    (hAg:Aglobal=(2*W+3)*P.card/M)
    (hU:U=H*K*(delta m)^(-t))
    (hAl:Alocal=(2*W+3)*U/M)
    (hMassDef:mass=(η^2/2)*P.card*L/(4*Aglobal*R))
    (hDirDef:dir=(η^2/2)*mass/U)
    (hBloDef:blo=mass/(7*K*(delta m)^(-t)))
    (hAlpha:Alocal ≤ (delta m)^(-α))
    (hGraph:(delta m)^χ*Alocal*H ≤ mass/R)
    (hProj:7*Alocal ≤ (delta m)^(-χ)*(mass/(R*H)))
    (hBNC:Bcoef*((delta m)^(-σ)/blo) ≤ (delta m)^(-χ))
    (hCNC:Dcoef*(1/dir) ≤ (delta m)^(-χ)):
    False:=by
  have hPp:0 < (P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hW0:0 ≤ W:=by linarith
  have hδ:=delta_pos m
  have hAgp:0 < Aglobal:=by rw [hAg];positivity
  have hUp:0 < U:=by rw [hU];positivity [Real.rpow_pos_of_pos hδ (-t)]
  have hAlp:0 < Alocal:=by rw [hAl];positivity
  have hmassp:0 < mass:=by rw [hMassDef];positivity
  have hdirp:0 < dir:=by rw [hDirDef];positivity
  have hblop:0 < blo:=by rw [hBloDef];positivity [Real.rpow_pos_of_pos hδ (-t)]
  have hFP:∀θ∈E,F θ⊆P:=fun θ hθ=>(hF θ hθ).trans (Finset.filter_subset _ _)
  obtain ⟨θ₀,hθ₀,E₁,hE₁,hE₁0,hE₁mass,hOverlap⟩:=dense_overlap_actual E P F hE hP hη hFP hMass
  let F₀:=F θ₀
  let G:=fun θ=>F₀∩F θ
  have hG:∀θ∈E₁,G θ⊆F₀:=fun _ _=>Finset.inter_subset_left
  have hGmass:∀θ∈E₁,η^2/2*P.card ≤ (G θ).card:=hOverlap
  have hCells:((F₀.image (heavyCellKey m θ₀)).card:ℝ) ≤ 6*K*(delta m)^(-t):=by
    have hR':regularCover m t K (P.image (coarseLabel m)):=regular_cover_coarse (by simpa [two_mul] using hReg)
    have hB:∀p∈P.image (coarseLabel m),inBox m p:=by
      intro p hp;obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp;exact coarseLabel_box m (hBox q hq)
    have hCount:=regular_cover_root_count hB hR'
    calc
      _ ≤ 6*((F₀.image (coarseLabel m)).card:ℝ):=heavy_cell_count (hEbox θ₀ hθ₀) F₀
      _ ≤ 6*((P.image (coarseLabel m)).card:ℝ):=mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (Finset.image_subset_image (hFP θ₀ hθ₀))) (by norm_num)
      _ ≤ _:= (mul_le_mul_of_nonneg_left hCount (by norm_num)).trans_eq (by ring)
  have hAgbound:((projectionCells (2*m) θ₀ F₀).card:ℝ) ≤ Aglobal:=by
    rw [hAg]
    exact (by exact_mod_cast Finset.card_le_card (Finset.image_subset_image (hF θ₀ hθ₀)) :
      ((projectionCells (2*m) θ₀ F₀).card:ℝ) ≤ (projectionCells (2*m) θ₀ (projectionHigh (2*m) θ₀ W M P)).card).trans (high_projection_upper hW0 hM P)
  have hFstrip:∀a:ℤ,((stripPoints (2*m) m θ₀ a F₀).card:ℝ) ≤ U:=by
    intro a;rw [hU]
    exact strip_points_mass_from_coarse (hFP θ₀ hθ₀) hReg hK.le
      (strip_points_coarse_count (hFP θ₀ hθ₀) hBox hW0 hH.le (hEbox θ₀ hθ₀) (hCoarse θ₀ hθ₀))
  obtain ⟨J,hJ,a,E₂,hE₂,hE₂0,hE₂mass,hG₂mass⟩:=actual_heavy_strip hL hR hAgp (show 0 < η^2/2 by positivity)
    P F₀ (hFP θ₀ hθ₀) hP E₁ hE₁0 G hG hGmass (hLocal θ₀ hθ₀) hCells hLight hAgbound hUp hFstrip
  have hE₂E:E₂⊆E:=hE₂.trans hE₁
  let Q:=stripPoints (2*m) m θ₀ a F₀
  let Qθ:=fun θ=>stripPoints (2*m) m θ₀ a ((G θ).filter (fun p=>heavyCellKey m θ₀ p∈J))
  have hQθ:∀θ∈E₂,Qθ θ⊆Q:=by
    intro θ hθ
    exact Finset.filter_subset_filter _ ((Finset.filter_subset _ _).trans (hG θ (hE₂ hθ)))
  have hQθF:∀θ∈E₂,Qθ θ⊆F θ:=by
    intro θ hθ; exact (Finset.filter_subset _ _).trans ((Finset.filter_subset _ _).trans Finset.inter_subset_right)
  have hQθP:∀θ∈E₂,Qθ θ⊆P:=fun θ hθ=>(hQθF θ hθ).trans (hFP θ (hE₂E hθ))
  have hQmass:∀θ∈E₂,mass ≤ (Qθ θ).card:=by
    intro θ hθ
    rw [hMassDef]
    exact hG₂mass θ hθ
  have hQ0:Q.Nonempty:=by
    obtain ⟨θ,hθ⟩:=hE₂0
    have hp:0 < ((Qθ θ).card:ℝ):=hmassp.trans_le (hQmass θ hθ)
    exact (Finset.card_pos.mp (by exact_mod_cast hp)).mono (hQθ θ hθ)
  let A:=abcChartA m θ₀ a Q
  let B:=abcChartB m θ₀ a Q
  let C:=normalizedDirections m θ₀ E₂
  have hA0:A.Nonempty:=(hQ0.image _).image _
  have hB0:B.Nonempty:=(hQ0.image _).image _
  have hC0:C.Nonempty:=hE₂0.image _
  have hAgrid:=abcChartA_onGrid m θ₀ a Q (fun p hp=>(Finset.mem_filter.mp hp).2)
  have hBgrid:=abcChartB_onGrid m θ₀ a Q (fun p hp=>hBox p (hFP θ₀ hθ₀ (Finset.mem_filter.mp hp).1))
  have hCgrid':onGrid (delta m) C:=by
    intro c hc
    have hc':c∈normalizedDirections m θ₀ E:=Finset.image_subset_image hE₂E hc
    exact normalizedDirections_grid hGrid hθ₀ c hc'
  have hCbox:=normalizedDirections_box (fun θ ht=>hShort θ₀ hθ₀ θ (hE₂E ht))
  have hAlbound:(A.card:ℝ) ≤ Alocal:=by
    rw [abcChartA_card,hAl,hU]
    have hQHigh:Q⊆projectionHigh (2*m) θ₀ W M P:=(Finset.filter_subset _ _).trans (hF θ₀ hθ₀)
    have hh:=projection_strip_upper (a:=a) hW0 hM hK.le hH.le (hEbox θ₀ hθ₀) (by simpa using hδ.le)
      hBox hReg (Finset.filter_subset_filter _ (hFP θ₀ hθ₀)) hQHigh
      (fun p hp=>hCoarse θ₀ hθ₀ p (Finset.mem_filter.mp hp).1)
    exact hh.trans_eq (by ring)
  have hBbound:(B.card:ℝ) ≤ H:=by
    have hh: (B.card:ℝ)≤(Q.image (coarseLabel m)).card:=by
      change ((abcChartB m θ₀ a Q).card:ℝ)≤_
      rw [abcChartB_image]
      exact_mod_cast Finset.card_image_le
    exact hh.trans
       (strip_points_coarse_count (hFP θ₀ hθ₀) hBox hW0 hH.le (hEbox θ₀ hθ₀) (hCoarse θ₀ hθ₀))
  have hBLo:blo ≤ B.card:=by
    obtain ⟨θ,hθ⟩:=hE₂0
    have hq:mass ≤ Q.card:=(hQmass θ hθ).trans (by exact_mod_cast Finset.card_le_card (hQθ θ hθ))
    rw [hBloDef]
    exact (div_le_div_of_nonneg_right hq (by positivity [Real.rpow_nonneg hδ.le (-t)])).trans
      (strip_B_mass_lower (hFP θ₀ hθ₀) hReg hK (hEbox θ₀ hθ₀))
  have hBmass:(delta m)^(-σ)/((delta m)^(-σ)/blo) ≤ B.card:=by
    rw [div_div_eq_mul_div]
    have h:(delta m)^(-σ)≠0:=(Real.rpow_pos_of_pos hδ _).ne'
    exact (show (delta m)^(-σ)*blo/(delta m)^(-σ)=blo by field_simp [h]).le.trans hBLo
  have hBnc0:=abcChartB_relative_NC (hFP θ₀ hθ₀) hBox hW0 (hEbox θ₀ hθ₀) hBc
    (show 0 < (delta m)^(-σ)/blo by positivity [Real.rpow_pos_of_pos hδ (-σ)]) hBmass
    (fun p hp r hr=>hRange θ₀ hθ₀ p (Finset.mem_filter.mp hp).1 r hr)
  have hBnc1:lineNC (delta m) σ ((delta m)^(-χ)) B:=lineNC_enlarge hδ hBNC hBnc0
  have hBnc:lineNC (delta m) β ((delta m)^(-χ)) B:=
    lineNC_lower_exp hδ hβ hβσ (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ (delta_le_one m) (by linarith)) hBnc1
  have hDirMass:dir*E.card ≤ E₂.card:=by
    have h0:mass/U*E₁.card ≤ E₂.card:=by rw [hMassDef];convert hE₂mass using 1;ring
    rw [hDirDef]
    calc
      _ = (mass/U)*(η^2/2*E.card):=by ring
      _ ≤ (mass/U)*E₁.card:=mul_le_mul_of_nonneg_left hE₁mass (by positivity)
      _ ≤ _:=h0
  have hCN:lineNC (delta m) γ ((delta m)^(-χ)) C:=by
    have hSub:C⊆normalizedDirections m θ₀ E:=Finset.image_subset_image hE₂E
    have hCards:((normalizedDirections m θ₀ E).card:ℝ) ≤ (1/dir)*C.card:=by
      rw [normalizedDirections_card,show C.card=E₂.card from normalizedDirections_card m θ₀ E₂]
      apply (mul_le_mul_iff_left₀ hdirp).mp
      calc
        _ = dir*E.card:=by ring
        _ ≤ E₂.card:=hDirMass
        _ = _:=by field_simp [hdirp.ne'] <;> ring
    exact lineNC_enlarge hδ hCNC (lineNC_subset_real hδ hDc hSub hCards (hDirNC θ₀ hθ₀))
  obtain ⟨c,hc,hStrong⟩:=hABC A hA0 (hAlbound.trans hAlpha) (onGrid_separated hδ hAgrid.1)
    B C hB0 hC0 hBgrid.1 hCgrid' hBgrid.2 hCbox hBnc hCN
  obtain ⟨θ,hθ,rfl⟩:=Finset.mem_image.mp hc
  let Graph:=abcChartG m θ₀ a (Qθ θ)
  have hGraphSub:Graph⊆A.product B:=abcChartG_subset_product (hQθ θ hθ)
  have hGraphLo:mass/R ≤ Graph.card:=by
    exact (div_le_div_of_nonneg_right (hQmass θ hθ) hR.le).trans
      (abcChart_card_lower (hEbox θ₀ hθ₀) (hQθP θ hθ) hR
        (fun p hp=>hLocal θ₀ hθ₀ p (Finset.mem_filter.mp (hQθ θ hθ hp)).1))
  have hDense:(delta m)^χ*A.card*B.card ≤ Graph.card:=by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hAlbound (Real.rpow_nonneg hδ.le _)) hBbound (by positivity) (by positivity [Real.rpow_nonneg hδ.le χ])).trans
      (hGraph.trans hGraphLo)
  have hALo:mass/(R*H) ≤ A.card:=by
    have hh:mass/R ≤ (A.card:ℝ)*B.card:=hGraphLo.trans (by exact_mod_cast (Finset.card_le_card hGraphSub).trans_eq (Finset.card_product _ _))
    have hh':mass/R ≤ (A.card:ℝ)*H:=hh.trans (mul_le_mul_of_nonneg_left hBbound (by positivity))
    rw [←div_div]
    exact (div_le_iff₀ hH).mpr hh'
  have hUpper:((projectionCells (2*m) θ (Qθ θ)).card:ℝ) ≤ Alocal:=by
    rw [hAl,hU]
    have hh:=projection_strip_upper (a:=a) hW0 hM hK.le hH.le (hEbox θ (hE₂E hθ)) (hShort θ₀ hθ₀ θ (hE₂E hθ))
      hBox hReg ((hQθ θ hθ).trans (Finset.filter_subset_filter _ (hFP θ₀ hθ₀)))
      ((hQθF θ hθ).trans (hF θ (hE₂E hθ))) (fun p hp=>hCoarse θ (hE₂E hθ) p (hQθF θ hθ hp))
    exact hh.trans_eq (by ring)
  have hProjUp:R532.spN (delta m) (Graph.image (fun z=>z.1+((θ-θ₀)/delta m)*z.2)) ≤ 7*Alocal:=
    (abcChart_projection_upper (hShort θ₀ hθ₀ θ (hE₂E hθ)) (Qθ θ)).trans (mul_le_mul_of_nonneg_left hUpper (by norm_num))
  exact (not_lt_of_ge (hProjUp.trans (hProj.trans (mul_le_mul_of_nonneg_left hALo (Real.rpow_nonneg hδ.le _))))) (hStrong Graph hGraphSub hDense)

end
end R532.OS23
