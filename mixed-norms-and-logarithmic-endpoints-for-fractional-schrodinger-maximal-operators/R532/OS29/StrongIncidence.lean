module
public import R532.OS29.IncidenceAbsolute

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2400000

/-- Interpolate the regularized energy with a larger exponent to retain
the strict positive gain from a small physical radius. -/
theorem near_energy_bound (n:ℕ){s t A R:ℝ}(hs:0≤s)(hst:s≤t)(hA:0≤A)(hR:delta n≤R)
    (P:Finset GridPoint)(p:GridPoint)(hD:∀q∈P,gridDist (delta n) p q≤1)
    (hNC:pointNC (delta n) t A P):
    ∑q∈P.filter (fun q=>gridDist (delta n) p q≤R),positiveWeight (delta n) s (gridDist (delta n) p q)
      ≤ R^((t-s)/2)*((n+1:ℝ)*A*2^((s+t)/2)*P.card):=by
  let a:=(s+t)/2
  let d:=delta n
  have hd:=delta_pos n
  have hr:0<R:=hd.trans_le hR
  have ha:0≤a:=by dsimp [a]; linarith
  have hsa:s≤a:=by dsimp [a]; linarith
  have hat:a≤t:=by dsimp [a]; linarith
  let S:=P.filter (fun q=>gridDist d p q≤R)
  have hterm:∀q∈S,positiveWeight d s (gridDist d p q)≤R^(a-s)*positiveWeight d a (gridDist d p q):=by
    intro q hq
    let x:=max d (gridDist d p q)
    have hx:0<x:=hd.trans_le (le_max_left _ _)
    have hxR:x≤R:=max_le hR (Finset.mem_filter.mp hq).2
    have he:positiveWeight d s (gridDist d p q)=x^(a-s)*positiveWeight d a (gridDist d p q):=by
      unfold positiveWeight
      change x^(-s)=x^(a-s)*x^(-a)
      rw [←Real.rpow_add hx]; congr 1; ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le hxR (sub_nonneg.mpr hsa)) (positiveWeight_nonneg hd _ _)
  calc
    _ ≤ ∑q∈S,R^(a-s)*positiveWeight d a (gridDist d p q):=Finset.sum_le_sum hterm
    _ = R^(a-s)*(∑q∈S,positiveWeight d a (gridDist d p q)):=by rw [Finset.mul_sum]
    _ ≤ R^(a-s)*(∑q∈P,positiveWeight d a (gridDist d p q)):=mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun q hq _=>positiveWeight_nonneg hd _ _)) (by positivity)
    _ ≤ R^(a-s)*((n+1:ℝ)*A*2^a*P.card):=mul_le_mul_of_nonneg_left
      (actual_dyadic_energy_row P (gridDist d p) n ha hat hA hD (hNC p)) (by positivity)
    _ = _:=by rw [show a-s=(t-s)/2 by dsimp [a]; ring]

/-- Refined A.5 with an actual near/far physical cutoff. This is the
strictly stronger incidence estimate used in OS29 6.2 when the coarse
row multiplicity is unusually large. -/
theorem actual_A5_refined (n:ℕ){s t A B C M m R:ℝ}
    (hs:0≤s)(hst:s≤t)(hA:1≤A)(hB:0≤B)(hC:1≤C)(hM:0≤M)(hm:0≤m)(hR:delta n≤R)
    (P:Finset GridPoint)(hP0:P.Nonempty)(U:Finset TubeLabel)(rows:GridPoint→Finset TubeLabel)
    (hP:pointNC (delta n) t B P)(hD:∀p∈P,∀q∈P,gridDist (delta n) p q≤1)
    (hsub:∀p∈P,rows p⊆U)(hNC:∀p∈P,slopeNC (delta n) s A (rows p))
    (hrow:∀p∈P,m≤(rows p).card∧(rows p).card≤M)
    (hinc:∀p∈P,∀T∈rows p,incidence (delta n) C p T∧|gridX (delta n) T|≤1):
    m^2≤(U.card:ℝ)*(A*(8*C*delta n)^s*M*((n+1:ℝ)*B*2^((s+t)/2))*R^((t-s)/2)+
      ((2*C+1)*(16*C+1))/R):=by
  let d:=delta n
  let F:=A*(8*C*d)^s*M
  let G:=((2*C+1)*(16*C+1))/R
  let E:=F*((n+1:ℝ)*B*2^((s+t)/2))*R^((t-s)/2)+G
  have hd:=delta_pos n
  have hRp:=hd.trans_le hR
  have hF:0≤F:=by dsimp [F,d]; positivity [delta_pos n]
  have hG:0≤G:=by dsimp [G]; positivity
  have hE:0≤E:=by dsimp [E]; positivity
  have hPair:∀p∈P,∀q∈P,((rows p∩rows q).card:ℝ)≤
      (if gridDist d p q≤R then F*positiveWeight d s (gridDist d p q) else G):=by
    intro p hp q hq
    by_cases h:gridDist d p q≤R
    · rw [if_pos h]
      have hh:=incidence_pair_bound hd (delta_le_one n) hC hs hA (hD p hp q hq) (rows p) (rows q)
        (hNC p hp) (hinc p hp) (fun T hT=>(hinc q hq T hT).1)
      calc
        _ ≤ A*(8*C*d)^s*positiveWeight d s (gridDist d p q)*(rows p).card:=hh
        _ ≤ A*(8*C*d)^s*positiveWeight d s (gridDist d p q)*M:=mul_le_mul_of_nonneg_left (hrow p hp).2
          (by positivity [positiveWeight_nonneg hd s (gridDist d p q)])
        _ = _:=by dsimp [F]; ring
    · rw [if_neg h]
      have habs:=pair_count_absolute hd (delta_le_one n) hC (hD p hp q hq) (rows p∩rows q)
        (fun T hT=>hinc p hp T (Finset.mem_inter.mp hT).1)
        (fun T hT=>(hinc q hq T (Finset.mem_inter.mp hT).2).1)
      apply habs.trans
      exact div_le_div_of_nonneg_left (by positivity) hRp (le_max_of_le_right (le_of_not_ge h))
  have hsum:∑p∈P,∑q∈P,((rows p∩rows q).card:ℝ)≤E*(P.card:ℝ)^2:=by
    calc
      _ ≤ ∑p∈P,∑q∈P,((if gridDist d p q≤R then F*positiveWeight d s (gridDist d p q) else G)):=Finset.sum_le_sum fun p hp=>Finset.sum_le_sum fun q hq=>hPair p hp q hq
      _ ≤ ∑p∈P,∑q∈P,((if gridDist d p q≤R then F*positiveWeight d s (gridDist d p q) else 0)+G):=by
        apply Finset.sum_le_sum
        intro p hp
        apply Finset.sum_le_sum
        intro q hq
        split_ifs <;> linarith
      _ = ∑p∈P, (F*(∑q∈P.filter (fun q=>gridDist d p q≤R),positiveWeight d s (gridDist d p q))+(P.card:ℝ)*G):=by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.mul_sum]
        simp [nsmul_eq_mul]
      _ ≤ ∑p∈P,(F*(R^((t-s)/2)*((n+1:ℝ)*B*2^((s+t)/2)*P.card))+(P.card:ℝ)*G):=by
        apply Finset.sum_le_sum
        intro p hp
        exact add_le_add_left (mul_le_mul_of_nonneg_left (near_energy_bound n hs hst hB hR P p (hD p hp) hP) hF) _
      _ = _:=by simp [nsmul_eq_mul,E]; ring
  have hSumSq:∑T∈U,((fiber P rows T).card:ℝ)^2≤E*(P.card:ℝ)^2:=by
    rw [fiber_square_sum P U rows hsub]
    convert hsum using 1
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    apply congrArg (fun X:Finset TubeLabel=>(X.card:ℝ))
    ext T; simp
  have hL:(P.card:ℝ)*m≤∑T∈U,((fiber P rows T).card:ℝ):=by
    rw [fiber_card_sum P U rows hsub]
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s:=P) (f:=fun _=>m) (g:=fun p=>(rows p).card) (fun p hp=>(hrow p hp).1))
  have hCS:=sq_sum_le_card_mul_sum_sq (s:=U) (f:=fun T=>((fiber P rows T).card:ℝ))
  have hPpos:0<(P.card:ℝ):=by exact_mod_cast hP0.card_pos
  have hSq:(P.card:ℝ)^2*m^2≤(U.card:ℝ)*E*((P.card:ℝ)^2):=by
    calc
      _ = ((P.card:ℝ)*m)^2:=by ring
      _ ≤ (∑T∈U,((fiber P rows T).card:ℝ))^2:=by gcongr
      _ ≤ _:=hCS
      _ ≤ (U.card:ℝ)*(E*(P.card:ℝ)^2):=mul_le_mul_of_nonneg_left hSumSq (by positivity)
      _ = _:=by ring
  change m^2≤(U.card:ℝ)*E
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hPpos)).mp
  simpa [mul_comm,mul_left_comm,mul_assoc] using hSq

end
end R532.OS29
