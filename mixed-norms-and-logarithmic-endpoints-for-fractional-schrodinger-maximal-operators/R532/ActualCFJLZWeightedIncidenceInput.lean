module
public import R532.ActualCFJLZTubeIncidenceInputs

@[expose] public section
noncomputable section
namespace R532.CFJLZSelection
open Set Finset Filter MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology

theorem cfjlzWeightedMass_dominance (T:BetaFrequencyTree)(h:ℝ→ℂ)(hh:Measurable h)(hLp:MemLp h 2 volume)
    {W:ℝ}(hW:0<W)(φ:ℝ→ℝ)(N:ℕ)(i:ℕ)(hi:i∈T.freqKeys)(z:Plane)
    {ω₀ B:ℝ}(hω:0≤ω₀)(hN:20≤ω₀*N)(hH:1≤T.H)
    (hB:0≤B)(hEn:(∫ξ,‖h ξ‖^2)≤B^2):
    cfjlzWeightedMass T h W φ N i z≤
      (∑t∈tubeCandidateList (@selectionTubeKey T) (selectionTubeIntercept W) hW (selectionTube_separated hW) i
        (z.1-z.2*(-deriv φ (T.freq i))) (T.H^ω₀*W)
        (by positivity [T.H_pos]),selectionTubeMass T h W t)+B^2*T.H^(-20:ℝ):=by
  let v:=deriv φ (T.freq i)
  let F:=cfjlzRetainedGroup W v (T.H^ω₀) z
  let p:=cfjlzTubeMass T h W i
  let w:=fun l=>cfjlzTubeWeight W v N l z
  let ε:=T.H^(-20:ℝ)
  have hε:0≤ε:=Real.rpow_nonneg T.H_pos.le _
  have hp:Summable p:=(cfjlzTubeMass_hasSum T h hh hLp W hW i).summable
  have hPoint:∀l,p l*w l≤(if l∈F then p l else 0)+ε*p l:=by
    intro l
    have hp0:0≤p l:=cfjlzTubeMass_nonneg T h W i l
    by_cases hl:l∈F
    · rw [if_pos hl]
      have H:p l*w l≤p l:=by simpa [w] using mul_le_mul_of_nonneg_left (cfjlzTubeWeight_le_one hW N l z (v:=v)) hp0
      exact H.trans (le_add_of_nonneg_right (mul_nonneg hε hp0))
    · rw [if_neg hl,zero_add,mul_comm ε]
      apply mul_le_mul_of_nonneg_left _ hp0
      have H:T.H^ω₀<cfjlzTubeRelDistance W v l z:=by
        unfold F at hl
        rw [cfjlzRetainedGroup_mem hW] at hl
        exact lt_of_not_ge hl
      have hPow:(T.H^ω₀)^N≤(1+cfjlzTubeRelDistance W v l z)^N:=pow_le_pow_left₀ (by positivity [T.H_pos]) (by linarith) _
      have h1:1/(1+cfjlzTubeRelDistance W v l z)^N≤1/(T.H^ω₀)^N:=
        one_div_le_one_div_of_le (by positivity [T.H_pos]) hPow
      apply h1.trans
      rw [←Real.rpow_mul_natCast T.H_pos.le,one_div,←Real.rpow_neg T.H_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hH (by linarith)
  have hfin:Summable (fun l:ℤ=>if l∈F then p l else 0):=summable_of_ne_finset_zero (s:=F) (by intro l hl;simp [hl])
  have hS:= (cfjlzWeightedMass_summable T h hh hLp hW φ N i z).tsum_le_tsum hPoint (hfin.add (hp.mul_left ε))
  have hfEq:(∑'l:ℤ,if l∈F then p l else 0)=∑l∈F,p l:=by
    rw [tsum_eq_sum (s:=F) (by intro l hl;simp [hl])]
    exact Finset.sum_congr rfl (fun l hl=>if_pos hl)
  rw [hfin.tsum_add (hp.mul_left ε),tsum_mul_left,hfEq] at hS
  have hMass:∑'l:ℤ,p l≤B^2:=cfjlzTube_total_row_le T h hh hLp W hW i hi hEn
  let f:ℤ↪SelectionTubeIndex T:=⟨fun l=>(⟨i,hi⟩,l),fun a b H=>congrArg Prod.snd H⟩
  let G:=tubeCandidateList (@selectionTubeKey T) (selectionTubeIntercept W) hW (selectionTube_separated hW) i
    (z.1-z.2*(-v)) (T.H^ω₀*W) (by positivity [T.H_pos])
  have hsub:F.map f⊆G:=by
    intro t ht
    obtain ⟨l,hl,rfl⟩:=Finset.mem_map.mp ht
    unfold G
    rw [tubeCandidateList_mem]
    refine ⟨rfl,?_⟩
    have H:cfjlzTubeRelDistance W v l z≤T.H^ω₀:=(cfjlzRetainedGroup_mem hW _ _ _ _).mp hl
    unfold cfjlzTubeRelDistance at H
    have HH:|z.1+z.2*v-(l:ℝ)*W|≤T.H^ω₀*W:=(div_le_iff₀ hW).mp H
    convert HH using 1
    change |z.1-z.2*(-v)-(l:ℝ)*W|=_
    congr 1
    ring
  have hF:∑l∈F,p l≤∑t∈G,selectionTubeMass T h W t:=by
    have he:∑l∈F,p l=∑t∈F.map f,selectionTubeMass T h W t:=by rw [Finset.sum_map];rfl
    rw [he]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun t _ _=>cfjlzTubeMass_nonneg T h W t.1.val t.2)
  change _≤(∑t∈G,selectionTubeMass T h W t)+B^2*ε
  exact hS.trans (add_le_add hF ((mul_le_mul_of_nonneg_left hMass hε).trans_eq (by ring)))

end R532.CFJLZSelection
