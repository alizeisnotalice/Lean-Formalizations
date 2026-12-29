module
public import R532.ActualCFJLZPairSlope
public import R532.ActualCFJLZProjectionSlopePowers

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem selected_pair_slope_controls (L₀ β d κ θ η η' δ₀ c a₀ C₀ CLog nLog:ℝ)
    (hL₀:1≤L₀)(hβ:0≤β)(hβ₁:β≤1)(hβd:β≤min d (2-d))
    (hη:0<η)(hη':0<η')(hηle:η'≤η)(hηa:η'≤a₀*η)
    (hδ:0<δ₀)(hδ1:δ₀≤1)(hc:0<c)(hSep₀:10*δ₀≤88*c/12)
    (hθ:0≤θ)(hθgap:θ<a₀*η'^3)(hC₀:0<C₀)(hCLog:0<CLog):
    ∃D:ℝ,0<D∧∀ᶠK:ℝ in atTop,∀(T:BetaFrequencyTree)(hL:T.branching≤L₀)
      (F:Finset FrequencyNode)(B:Set Plane)(G:Plane → Finset FrequencyNode)(code:FrequencyNode → Plane → ℕ)(n:ℕ)
      (P:Finset (FrequencyNode×ℕ))(hP:P⊆selectedPairRoster F n)(μ:Measure Plane)(φ:ℝ → ℝ)(C:ℕ → ℝ)
      (hφ:ActualCFJLZPhaseClass C c φ)(hν:∀p∈P,|T.plusMidpoint n p| ≤ 2)
      (level:ℕ)(hLevel:level≤T.depth)(hG:∀z∈B,∀I∈G z,T.validNode I∧I.1=level)
      (g:ℕ)(hMod:∀z∈B,∀I∈G z,I.2%25=g)
      (H A S U D₂:ℝ)(hH:0<H)(hA:A=T.scale level)(hA₀:K^a₀ ≤ A)
      (hAS:A≤12*S)(hSK:S≤K)(hU:0<U)(hD₂:0<D₂)(hLoss:2*D₂ ≤ CLog*(Real.log K)^nLog)
      (hCap₁:∀z∈B,∀J,T.validNode J→level≤J.1→
        ((G z).filter (fun I=>T.ancestor I J)).card ≤ C₀*H^κ*(A/T.scale J.1)^β)
      (hCap₂:∀z∈B,∀J,T.validNode J→level≤J.1→
        ((G z).filter (fun I=>T.ancestor I J)).card ≤ (2*U)*K^θ*(1/T.scale J.1)^η)
      (r b:ℝ)(z:Plane),
      let v:=fun p=>deriv φ (T.plusMidpoint n p)
      let R:=projectionBadPairs P μ (selectedPairSets B G code n) v S r b z
      (∀i∈R,∀j∈R,i≠j→10*(δ₀/S)≤|v i-v j|) ∧
      (∀d'∈({1,d}:Set ℝ),∀x y,δ₀/S≤y-x→y-x≤1→
        ((R.filter (fun i=>-v i∈Icc x y)).card:ℝ) ≤ D*H^κ*((y-x)/(δ₀/S))^(min d' (2-d'))) ∧
      (U/(2*D₂)≤(R.card:ℝ)→∀x y,δ₀/S≤y-x→y-x≤1→
        ((R.filter (fun i=>-v i∈Icc x y)).card:ℝ) ≤ (R.card:ℝ)*(δ₀/S)^(-η'^3)*(y-x)^η'):=by
  let Cg:=L₀*(12+1/c)
  have hCg:0<Cg:=mul_pos (by linarith) (by positivity)
  let D:=2*C₀*Cg^β*(max (12*δ₀) 1)^β
  have hD:0<D:=by unfold D;positivity
  let E:=4*Cg^η*δ₀^(-η')*CLog
  have hE:0≤E:=by unfold E;positivity
  have hAbs:=projection_slope_ends_absorb E nLog θ a₀ η' δ₀ hE hθ hη' hδ hθgap
  refine ⟨D,hD,?_⟩
  filter_upwards [hAbs,eventually_ge_atTop (1:ℝ)] with K hAbs hK T hL F B G code n P hP μ φ C hφ hν level hLevel hG g hMod H A S U D₂ hH hA hA₀ hAS hSK hU hD₂ hLoss hCap₁ hCap₂ r b z
  dsimp
  let v:=fun p=>deriv φ (T.plusMidpoint n p)
  let R:=projectionBadPairs P μ (selectedPairSets B G code n) v S r b z
  have hA0:0<A:=by rw [hA];exact T.scale_pos _
  have hS:0<S:=by linarith
  have hK0:0<K:=by linarith
  have hSub:R⊆P:=Finset.filter_subset _ _
  have hMembers:=projection_pair_bad_members F B G code n P hP μ v S r b z
  by_cases hz:z∈B
  · have hNear:∀p∈R,|T.plusMidpoint n p-T.center level p.1.2|≤6/T.scale level:=by
      intro p hp
      rw [←(hG z hz p.1 (hMembers.1 p hp).1).2]
      exact T.plusMidpoint_near n p (hMembers.1 p hp).2
    have hCurv:∀p∈R,∀q∈R,c*|T.plusMidpoint n p-T.plusMidpoint n q|≤|v p-v q|:=
      fun p hp q hq=>phase_class_slope_lower hφ hc (hν p (hSub hp)) (hν q (hSub hq))
    refine ⟨?_,?_,?_⟩
    · apply projection_slope_separated T R Prod.fst (T.plusMidpoint n) v hc hS
      · simpa [hA] using hAS
      · have H:=div_le_div_of_nonneg_right hSep₀ hS.le
        convert H using 1 <;> ring
      · exact fun p hp=>(hG z hz p.1 (hMembers.1 p hp).1).2
      · exact fun p hp q hq=>(hMod z hz p.1 (hMembers.1 p hp).1).trans (hMod z hz q.1 (hMembers.1 q hq).1).symm
      · exact hMembers.2
      · exact hNear
      · exact hCurv
    · intro d' hd' x y hδr hR
      let ρ:=y-x
      have hρ:0<ρ:=(div_pos hδ hS).trans_le hδr
      have hβ':β≤min d' (2-d'):=by
        have hd'':d'=1∨d'=d:=by simpa using hd'
        rcases hd'' with rfl|rfl
        · norm_num;exact hβ₁
        · exact hβd
      have hΛ:0≤C₀*H^κ*A^β:=by positivity
      have hCap:∀z∈B,∀J,T.validNode J→level≤J.1→
          ((G z).filter (fun I=>T.ancestor I J)).card ≤ (C₀*H^κ*A^β)*(1/T.scale J.1)^β:=by
        intro z hz J hJ hJL
        have H:=hCap₁ z hz J hJ hJL
        rw [show A/T.scale J.1=A*(1/T.scale J.1) by ring,
          Real.mul_rpow hA0.le (by positivity [T.scale_pos J.1])] at H
        convert H using 1 <;> ring
      have HH:=projection_pair_bad_count T F B G code n P hP μ φ C c hc hφ hν hLevel hG hβ hΛ hCap S r b z hz x y (sub_pos.mp hρ)
      have hCg':(T.branching:ℝ)*(12+1/c) ≤ Cg:=mul_le_mul_of_nonneg_right hL (by positivity)
      have HB:((R.filter (fun p=>-v p∈Icc x y)).card:ℝ) ≤ 
          (2*C₀*Cg^β)*H^κ*(A*max ρ (1/A))^β:=by
        apply HH.trans
        rw [←hA]
        calc
          _ ≤ 2*(C₀*H^κ*A^β)*(Cg*max ρ (1/A))^β:=by gcongr
          _=_:=by
            rw [Real.mul_rpow hCg.le (by positivity),Real.mul_rpow hA0.le (by positivity)]
            ring
      have hh:=projection_slope_first_power hA0 hS hδ hδr hAS hβ hβ' (Real.rpow_nonneg hH.le _) (by positivity) HB
      convert hh using 1 <;> unfold D <;> ring
    · intro hCount x y hδr hR
      let ρ:=y-x
      have hρ:0<ρ:=(div_pos hδ hS).trans_le hδr
      have hρK:δ₀/K≤ρ:=(div_le_div_of_nonneg_left hδ.le hS hSK).trans hδr
      have hΛ:0≤(2*U)*K^θ:=by positivity
      have HH:=projection_pair_bad_count T F B G code n P hP μ φ C c hc hφ hν hLevel hG hη.le hΛ hCap₂ S r b z hz x y (sub_pos.mp hρ)
      have hCg':(T.branching:ℝ)*(12+1/c) ≤ Cg:=mul_le_mul_of_nonneg_right hL (by positivity)
      have HB:((R.filter (fun p=>-v p∈Icc x y)).card:ℝ) ≤ 
          4*U*K^θ*Cg^η*δ₀^(-η')*ρ^η':=by
        apply HH.trans
        rw [←hA]
        calc
          _ ≤ 2*((2*U)*K^θ)*(Cg*max ρ (1/A))^η:=by gcongr
          _=4*U*K^θ*Cg^η*(max ρ (1/A))^η:=by rw [Real.mul_rpow hCg.le (by positivity)];ring
          _≤_:=mul_le_mul_of_nonneg_left
            (projection_slope_second_power hK hA₀ hδ hδ1 hρK hR hη.le hη'.le hηle hηa) (by positivity)
            |>.trans_eq (by ring)
      have hU':U ≤ (2*D₂)*(R.card:ℝ):=by
        have hh:=(div_le_iff₀ (by positivity:0<2*D₂)).mp hCount
        linarith only [hh]
      have hAbs':E*(Real.log K)^nLog*K^θ ≤ (δ₀/S)^(-η'^3):=hAbs S (by
        apply (div_le_iff₀ (by norm_num:0<(12:ℝ))).mpr
        simpa [mul_comm] using hA₀.trans hAS)
      calc
        _ ≤ 4*U*K^θ*Cg^η*δ₀^(-η')*ρ^η':=HB
        _ ≤ 4*((2*D₂)*(R.card:ℝ))*K^θ*Cg^η*δ₀^(-η')*ρ^η':=by gcongr
        _ ≤ 4*(CLog*(Real.log K)^nLog*(R.card:ℝ))*K^θ*Cg^η*δ₀^(-η')*ρ^η':=by gcongr
        _=(R.card:ℝ)*(E*(Real.log K)^nLog*K^θ)*ρ^η':=by unfold E;ring
        _≤_:=by gcongr
  · have hEmpty:R=∅:=by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      exact hz ((Finset.mem_filter.mp hp).2.1.1)
    change (∀i∈R,∀j∈R,i≠j→10*(δ₀/S)≤|v i-v j|) ∧
      (∀d'∈({1,d}:Set ℝ),∀x y,δ₀/S≤y-x→y-x≤1→
        ((R.filter (fun i=>-v i∈Icc x y)).card:ℝ) ≤ D*H^κ*((y-x)/(δ₀/S))^(min d' (2-d'))) ∧
      (U/(2*D₂)≤(R.card:ℝ)→∀x y,δ₀/S≤y-x→y-x≤1→
        ((R.filter (fun i=>-v i∈Icc x y)).card:ℝ) ≤ (R.card:ℝ)*(δ₀/S)^(-η'^3)*(y-x)^η')
    rw [hEmpty]
    refine ⟨fun i hi=>by simp at hi,?_,?_⟩
    · intro d' hd' x y hDxy hxy
      simp only [Finset.filter_empty,Finset.card_empty,Nat.cast_zero]
      exact mul_nonneg (mul_nonneg hD.le (Real.rpow_nonneg hH.le _))
        (Real.rpow_nonneg (div_nonneg ((div_pos hδ hS).le.trans hDxy) (by positivity)) _)
    · intro h
      have hh:U/(2*D₂)≤0:=by simpa using h
      exact (not_le_of_gt (div_pos hU (by positivity)) hh).elim

end R532.CFJLZSelection
