module
public import R532.LargeDiagonalBinWeight

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset
open scoped Classical ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem largeDiagonal_twoPower_local {β A m X:ℝ}(hβ:0 < β)(hA:1 ≤ A)(hm:0 < m)(hX:0 ≤ X)
    (hB:X ≤ A*m*min (m^β) (m^(-β))):
    X^(1-largeDiagonalEpsilon β)+X^(1+largeDiagonalEpsilon β) ≤ (2*A^2*((2:ℝ)^(β/2)))*((2:ℝ)^(-β/2))^(largeDiagonalBin m).natAbs*m:=by
  let ε:=largeDiagonalEpsilon β
  obtain ⟨hε,hε1,hεβ⟩:=largeDiagonalEpsilon_bounds hβ
  have hL:=largeDiagonal_power_one hβ hA hm hX hB (t:=1-ε) ⟨le_rfl,by unfold ε;linarith⟩
  have hR:=largeDiagonal_power_one hβ hA hm hX hB (t:=1+ε) ⟨by unfold ε;linarith,le_rfl⟩
  obtain ⟨hlo,hhi⟩:=largeDiagonalBin_bounds hm
  have H:=largeDiagonalBin_min_power hm (show 0 < β/2 by positivity) hlo hhi
  simp only [←neg_div] at H
  calc
    _ ≤ A^2*m*min (m^(β/2)) (m^(-β/2))+A^2*m*min (m^(β/2)) (m^(-β/2)):=add_le_add hL hR
    _=2*A^2*m*min (m^(β/2)) (m^(-β/2)):=by ring
    _ ≤ 2*A^2*m*((2:ℝ)^(β/2)*((2:ℝ)^(-β/2))^(largeDiagonalBin m).natAbs):=mul_le_mul_of_nonneg_left H (by positivity)
    _=_:=by ring

/-- Exact finite two-power sum (3.1), from the actual (3.13) numerical
bound on the local row X. This scale-stopping proof uses physical
dyadic cells, not an abstract independent summability assumption. -/
theorem largeDiagonal_twoPower_stopping {α β A:ℝ}(hα:0 < α)(hα1:α < 1)(hβ:0 < β)(hA:1 ≤ A):
    ∃ε∈Ioo (0:ℝ) 1,∃C>0,
      ∀(ν:Measure ℝ)[IsFiniteMeasure ν](K n:ℕ)(F:Finset LargeDiagonalIndex)(hn:∀a∈F,a.1 < n)
        (X:LargeDiagonalIndex → ℝ)(hX:∀a∈F,0 ≤ X a)
        (hB:∀a∈F,X a ≤ A*largeDiagonalMass ν K α a*
          min ((largeDiagonalMass ν K α a)^β) ((largeDiagonalMass ν K α a)^(-β))),
      ∑a∈F,((2:ℝ)^a.1)⁻¹*(X a^(1-ε)+X a^(1+ε)) ≤ C*ν.real univ:=by
  let ε:=largeDiagonalEpsilon β
  obtain ⟨hε,hε1,hεβ⟩:=largeDiagonalEpsilon_bounds hβ
  let B:=2*A^2*((2:ℝ)^(β/2))
  let ρ:ℝ:=(2:ℝ)^(-β/2)
  obtain ⟨hδ,hδ1⟩:=largeDiagonalDecay_bounds hα
  have hρ:0 < ρ:=by unfold ρ;positivity
  have hρ1:ρ < 1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let C:=B*(4*(1-largeDiagonalDecay α)⁻¹)*(2*(1-ρ)⁻¹)
  have hB0:0 < B:=by unfold B;positivity
  have hC:0 < C:=by unfold C;positivity
  refine ⟨ε,⟨hε,by unfold ε;linarith⟩,C,hC,?_⟩
  intro ν _ K n F hn X hX hB
  let m:=largeDiagonalMass ν K α
  let G:=F.filter (fun a=>0 < m a)
  let bin:=fun a=>largeDiagonalBin (m a)
  let I:=G.image bin
  have hEq:(∑a∈G,((2:ℝ)^a.1)⁻¹*(X a^(1-ε)+X a^(1+ε)))=
      ∑a∈F,((2:ℝ)^a.1)⁻¹*(X a^(1-ε)+X a^(1+ε)):=by
    apply Finset.sum_filter_of_ne
    intro a ha hn'
    by_contra! h
    have hm0:m a=0:=le_antisymm h (largeDiagonalMass_nonneg _ _ _ _)
    have H:=hB a ha
    change X a ≤ A*m a*min (m a^β) (m a^(-β)) at H
    rw [hm0] at H
    simp only [mul_zero,zero_mul] at H
    have h0:X a=0:=le_antisymm H (hX a ha)
    apply hn'
    rw [h0,Real.zero_rpow (by unfold ε;linarith),Real.zero_rpow (by unfold ε;linarith),zero_add,mul_zero]
  have hPoint:∀a∈G,((2:ℝ)^a.1)⁻¹*(X a^(1-ε)+X a^(1+ε)) ≤ B*ρ^(bin a).natAbs*ν.real (largeDiagonalCell K α a):=by
    intro a ha
    obtain ⟨haF,ham⟩:=Finset.mem_filter.mp ha
    have H:=largeDiagonal_twoPower_local hβ hA ham (hX a haF) (hB a haF)
    change X a^(1-ε)+X a^(1+ε) ≤ B*ρ^(bin a).natAbs*m a at H
    refine (mul_le_mul_of_nonneg_left H (by positivity)).trans_eq ?_
    unfold m largeDiagonalMass
    field_simp
  have hBinBound(i:ℤ):
      (∑a∈G.filter (fun a=>bin a=i),ν.real (largeDiagonalCell K α a)) ≤ 4*(1-largeDiagonalDecay α)⁻¹*ν.real univ:=by
    let G' :=G.filter (fun a=>bin a=i)
    let d:ℝ:=2^(i:ℝ)
    have hd:0 < d:=by unfold d;positivity
    have hG'j:∀a∈G',a.1 < n:=fun a ha=>hn a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1
    have hG'bin:∀a∈G',d ≤ largeDiagonalMass ν K α a ∧ largeDiagonalMass ν K α a < 2*d:=by
      intro a ha
      obtain ⟨hG,he⟩:=Finset.mem_filter.mp ha
      have hm:0 < m a:=(Finset.mem_filter.mp hG).2
      have H:=largeDiagonalBin_bounds hm
      change largeDiagonalBin (m a)=i at he
      rw [he] at H
      rw [Real.rpow_add (by norm_num:0 < (2:ℝ)),Real.rpow_one,mul_comm] at H
      exact H
    exact largeDiagonal_bin_stopping hα hα1 ν K n G' hG'j hd hG'bin
  rw [←hEq]
  refine (Finset.sum_le_sum hPoint).trans ?_
  have hGrouping:(∑a∈G,B*ρ^(bin a).natAbs*ν.real (largeDiagonalCell K α a))=
      ∑i∈I,B*ρ^i.natAbs*(∑a∈G.filter (fun a=>bin a=i),ν.real (largeDiagonalCell K α a)):=by
    have H:=Finset.sum_fiberwise_of_maps_to (t:=I)
      (fun a ha=>Finset.mem_image.mpr ⟨a,ha,rfl⟩) (fun a=>B*ρ^(bin a).natAbs*ν.real (largeDiagonalCell K α a))
    rw [←H]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  rw [hGrouping]
  calc
    _ ≤ ∑i∈I,B*ρ^i.natAbs*(4*(1-largeDiagonalDecay α)⁻¹*ν.real univ):=
      Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (hBinBound i) (by positivity))
    _=B*(4*(1-largeDiagonalDecay α)⁻¹)*(ν.real univ)*(∑i∈I,ρ^i.natAbs):=by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ ≤ _:= (mul_le_mul_of_nonneg_left (largeDiagonal_int_geometric hρ.le hρ1 I) (by positivity)).trans_eq (by unfold C;ring)

end
end R532
