module
public import R532.ActualABCScaledEntropy

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1500000

theorem abc_scaled_projection_robust (n:ℕ){s t A B κ:ℝ}(hs:0 ≤ s) (hst:s ≤ t) (hA:1 ≤ A) (hB:0 ≤ B)
    (hκ:0 < κ) {ρ:ℝ}(hρ:0<ρ)(hρ1:ρ≤1) (P:Finset GridPoint) (hP:pointNC (delta n) t B P) (hD:∀p∈P,∀q∈P,gridDist (delta n) p q≤1)
    {ι:Type*}(S:Finset ι) (a:ι→ℝ) (hS:abcSlopeNC (delta n) s A S a) (ha:∀i∈S,|a i|≤1):
    ∃G⊆S,((S\G).card:ℝ)≤κ*S.card∧
      ∀i∈G,∀Q⊆P,∀lam:ℝ,ρ≤|lam|→(Q.card:ℝ)^2≤
        R532.spN (delta n) (Q.image (fun p=>lam*project (delta n) (a i) p))*(delta n/ρ)^s*
          ((((n+1:ℝ)^2)*A*B*32^s)*(P.card:ℝ)^2/κ):=by
  let E:=(((n+1:ℝ)^2)*A*B*32^s)*(P.card:ℝ)^2
  let G:=S.filter (fun i=>abcProjectionEnergy (delta n) s P (a i)≤E/κ)
  let F:=S\G
  have hE:0 ≤ E:=by dsimp[E];positivity
  have hAv:=abc_projection_average n hs hst hA hB P hP hD S a hS ha
  have hF:(F.card:ℝ)≤κ*S.card:=by
    by_cases h0:E=0
    · have H:∀i∈S,abcProjectionEnergy (delta n) s P (a i)=0:=by
        intro i hi
        have H':abcProjectionEnergy (delta n) s P (a i)≤∑i∈S,abcProjectionEnergy (delta n) s P (a i):=
          Finset.single_le_sum (fun j hj=>abcProjectionEnergy_nonneg (delta_pos n) s P (a j)) hi
        change _ ≤ E*S.card at hAv
        exact le_antisymm (H'.trans (by simpa [h0] using hAv)) (abcProjectionEnergy_nonneg (delta_pos n) s P (a i))
      have hG:G=S:=by
        ext i; simp only [G,Finset.mem_filter];exact ⟨And.left,fun hi=>⟨hi,by rw [H i hi,h0,zero_div]⟩⟩
      simp [F,hG]
      positivity
    · have hE':0 < E:=lt_of_le_of_ne hE (Ne.symm h0)
      by_cases hFn:F.Nonempty
      · have hSum:∑i∈F,E/κ<∑i∈F,abcProjectionEnergy (delta n) s P (a i):=
          Finset.sum_lt_sum_of_nonempty hFn (fun i hi=>lt_of_not_ge (fun h=> (Finset.mem_sdiff.mp hi).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,h⟩)))
        have hBnd:∑i∈F,abcProjectionEnergy (delta n) s P (a i)≤E*S.card:=
          (Finset.sum_le_sum_of_subset_of_nonneg (show F ⊆ S from Finset.sdiff_subset) (fun i hi _=>abcProjectionEnergy_nonneg (delta_pos n) s P (a i))).trans hAv
        simp only [Finset.sum_const,nsmul_eq_mul] at hSum
        apply (mul_le_mul_iff_of_pos_right (div_pos hE' hκ)).mp
        exact (hSum.trans_le hBnd).le.trans_eq (by field_simp [hκ.ne'])
      · simp [Finset.not_nonempty_iff_eq_empty.mp hFn]
        positivity
  refine ⟨G,Finset.filter_subset _ _,hF,?_⟩
  intro i hi Q hQ lam hlam
  have hLo:=abcProjection_scaled_entropy (delta_pos n) hs hρ hρ1 hlam Q (a i)
  have hUp:= (abcProjectionEnergy_mono (delta_pos n) s hQ (a i)).trans (Finset.mem_filter.mp hi).2
  exact hLo.trans (mul_le_mul_of_nonneg_left hUp (mul_nonneg (by unfold R532.spN; positivity) (Real.rpow_nonneg (div_nonneg (delta_pos n).le hρ.le) _)))

end
end R532.OS29
