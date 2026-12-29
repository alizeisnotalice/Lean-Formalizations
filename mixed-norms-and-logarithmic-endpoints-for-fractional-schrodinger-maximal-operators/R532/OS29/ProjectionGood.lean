module
public import R532.OS29.Projection

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000

def directionEnergy (d s:ℝ)(P:Finset GridPoint)(T:TubeLabel):ℝ:=
    ∑p∈P,∑q∈P,positiveWeight d s (projectedDist d (gridX d T) p q)

theorem directionEnergy_nonneg {d:ℝ}(hd:0<d)(s:ℝ)(P:Finset GridPoint)(T:TubeLabel):
    0≤directionEnergy d s P T:=Finset.sum_nonneg fun p hp=>Finset.sum_nonneg fun q hq=>positiveWeight_nonneg hd _ _

theorem directionEnergy_mono {d:ℝ}(hd:0<d)(s:ℝ){P Q:Finset GridPoint}(h:Q⊆P)(T:TubeLabel):
    directionEnergy d s Q T≤directionEnergy d s P T:=by
  unfold directionEnergy
  exact (Finset.sum_le_sum fun p hp=>Finset.sum_le_sum_of_subset_of_nonneg h
    (fun q hq _=>positiveWeight_nonneg hd _ _)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg h (fun p hp _=>Finset.sum_nonneg fun q hq=>positiveWeight_nonneg hd _ _))

theorem projection_energy_average (n:ℕ){s t A B:ℝ}(hs:0≤s)(hst:s≤t)(hA:1≤A)(hB:0≤B)
    (P:Finset GridPoint)(hP:pointNC (delta n) t B P)(hD:∀p∈P,∀q∈P,gridDist (delta n) p q≤1)
    (S:Finset TubeLabel)(hS:slopeNC (delta n) s A S)(ha:∀T∈S,|gridX (delta n) T|≤1):
    ∑T∈S,directionEnergy (delta n) s P T ≤
      (((n+1:ℝ)^2)*A*B*32^s)*(P.card:ℝ)^2*S.card:=by
  unfold directionEnergy
  rw [Finset.sum_comm]
  have hEq:(∑p∈P,∑T∈S,∑q∈P,positiveWeight (delta n) s (projectedDist (delta n) (gridX (delta n) T) p q))
       =∑p∈P,∑q∈P,∑T∈S,positiveWeight (delta n) s (projectedDist (delta n) (gridX (delta n) T) p q):=by
    apply Finset.sum_congr rfl; intro p hp; rw [Finset.sum_comm]
  rw [hEq]
  let F:=((n+1:ℝ)*A*16^s)*S.card
  have hF:0≤F:=by dsimp [F]; positivity
  calc
    _ ≤ ∑p∈P,∑q∈P,F*positiveWeight (delta n) s (gridDist (delta n) p q):=
      Finset.sum_le_sum fun p hp=>Finset.sum_le_sum fun q hq=>projection_pair_energy n hs hA p q (hD p hp q hq) S hS ha
    _ = ∑p∈P,F*(∑q∈P,positiveWeight (delta n) s (gridDist (delta n) p q)):=by simp [Finset.mul_sum]
    _ ≤ ∑p∈P,F*((n+1:ℝ)*B*2^s*P.card):=Finset.sum_le_sum fun p hp=>
      mul_le_mul_of_nonneg_left (actual_dyadic_energy_row P (gridDist (delta n) p) n hs hst hB (hD p hp) (hP p)) hF
    _ = _:=by
      simp only [Finset.sum_const,nsmul_eq_mul,F]
      rw [show (32:ℝ)^s=16^s*2^s by rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤16) (by norm_num : (0:ℝ)≤2)]; norm_num]
      ring

theorem finset_half_good {α:Type*}(S:Finset α)(f:α→ℝ){E:ℝ}
    (hE:0≤E)(hf:∀a∈S,0≤f a)(havg:∑a∈S,f a≤E*S.card):
    (S.card:ℝ)/2≤((S.filter fun a=>f a≤2*E).card:ℝ):=by
  let G:=S.filter (fun a=>f a≤2*E)
  let B:=S.filter (fun a=>¬f a≤2*E)
  have hB:(B.card:ℝ)≤S.card/2:=by
    by_cases h:B.Nonempty
    · have hh:∑a∈B,2*E<∑a∈B,f a:=Finset.sum_lt_sum_of_nonempty h
        (fun a ha=>lt_of_not_ge (Finset.mem_filter.mp ha).2)
      have hb:∑a∈B,f a≤E*S.card:=(Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.filter_subset _ _) (fun a ha _=>hf a ha)).trans havg
      simp only [Finset.sum_const,nsmul_eq_mul] at hh
      nlinarith [hh.trans_le hb]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]; positivity
  have hEq:(G.card:ℝ)+B.card=S.card:=by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s:=S) (fun a=>f a≤2*E)
  linarith

/-- At least half the actual coarse directions have low projected energy,
simultaneously for all subsets of the fine row. -/
theorem actual_A6_good_directions (n:ℕ){s t A B:ℝ}(hs:0≤s)(hst:s≤t)(hA:1≤A)(hB:0≤B)
    (P:Finset GridPoint)(hP:pointNC (delta n) t B P)(hD:∀p∈P,∀q∈P,gridDist (delta n) p q≤1)
    (S:Finset TubeLabel)(hS:slopeNC (delta n) s A S)(ha:∀T∈S,|gridX (delta n) T|≤1):
    ∃S'⊆S,(S.card:ℝ)/2≤S'.card ∧
      ∀T∈S',∀P'⊆P,directionEnergy (delta n) s P' T≤
        2*((n+1:ℝ)^2*A*B*32^s)*(P.card:ℝ)^2:=by
  let E:=((n+1:ℝ)^2*A*B*32^s)*(P.card:ℝ)^2
  let G:=S.filter (fun T=>directionEnergy (delta n) s P T≤2*E)
  refine ⟨G,Finset.filter_subset _ _,finset_half_good _ _ (by dsimp [E]; positivity)
      (fun T hT=>directionEnergy_nonneg (delta_pos n) s P T)
      (projection_energy_average n hs hst hA hB P hP hD S hS ha),?_⟩
  intro T hT P' hP'
  exact (directionEnergy_mono (delta_pos n) s hP' T).trans (by simpa [E,mul_assoc] using (Finset.mem_filter.mp hT).2)

end
end R532.OS29
