module
public import R532.OS29.Incidence

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000

def fiber {α β:Type*}(P:Finset α)(rows:α→Finset β)(T:β):Finset α:=
    P.filter (fun p=>T∈rows p)

theorem fiber_card_sum {α β:Type*}(P:Finset α)(U:Finset β)(rows:α→Finset β)
    (hsub:∀p∈P,rows p⊆U):
    (∑T∈U,((fiber P rows T).card:ℝ))=∑p∈P,((rows p).card:ℝ):=by
  have hf:∀T,((fiber P rows T).card:ℝ)=∑p∈P,if T∈rows p then 1 else 0:=by
    intro T; rw [←Finset.sum_filter]; simp [fiber]
  simp only [hf]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  rw [←Finset.sum_filter,show U.filter (fun T=>T∈rows p)=rows p by ext T; simp only [Finset.mem_filter]; exact ⟨And.right,fun h=>⟨hsub p hp h,h⟩⟩]
  simp

theorem fiber_weight_sum {α β:Type*}(P:Finset α)(U:Finset β)(rows:α→Finset β)
    (hsub:∀p∈P,rows p⊆U)(w:α→α→ℝ):
    (∑T∈U,∑p∈fiber P rows T,∑q∈fiber P rows T,w p q)=
      ∑p∈P,∑q∈P,((rows p∩rows q).card:ℝ)*w p q:=by
  classical
  calc
    _ = ∑T∈U,∑p∈P,∑q∈P,if T∈rows p ∧ T∈rows q then w p q else 0:=by
      apply Finset.sum_congr rfl
      intro T hT
      simp only [fiber,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p hp
      by_cases h:T∈rows p <;> simp [h]
    _ = ∑p∈P,∑q∈P,∑T∈U,if T∈rows p ∧ T∈rows q then w p q else 0:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.sum_comm]
    _ = _:=by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro q hq
      rw [←Finset.sum_filter,show U.filter (fun T=>T∈rows p ∧ T∈rows q)=rows p∩rows q by
        ext T; simp only [Finset.mem_filter,Finset.mem_inter]; exact ⟨And.right,fun h=>⟨hsub p hp h.1,h⟩⟩]
      simp [nsmul_eq_mul]

theorem fiber_square_sum {α β:Type*}(P:Finset α)(U:Finset β)(rows:α→Finset β)
    (hsub:∀p∈P,rows p⊆U):
    (∑T∈U,((fiber P rows T).card:ℝ)^2)=∑p∈P,∑q∈P,((rows p∩rows q).card:ℝ):=by
  simpa [Finset.sum_const,nsmul_eq_mul,pow_two] using fiber_weight_sum P U rows hsub (fun _ _=>1)

theorem positiveWeight_mul {d x s τ:ℝ}(hd:0<d):
    positiveWeight d s x*positiveWeight d τ x=positiveWeight d (s+τ) x:=by
  unfold positiveWeight
  rw [←Real.rpow_add (hd.trans_le (le_max_left _ _))]
  congr 1; ring

/-- Genuine weighted incidence energy, (A.18) including diagonal.
The case τ=0 also yields the complete A.5 Cauchy estimate. -/
theorem actual_fiber_energy (n:ℕ){s τ t A B C M:ℝ}
    (hs:0≤s)(hτ:0≤τ)(hst:s+τ≤t)(hA:1≤A)(hB:0≤B)(hC:1≤C)(hM:0≤M)
    (P:Finset GridPoint)(U:Finset TubeLabel)(rows:GridPoint→Finset TubeLabel)
    (hP:pointNC (delta n) t B P)(hD:∀p∈P,∀q∈P,gridDist (delta n) p q≤1)
    (hsub:∀p∈P,rows p⊆U)(hNC:∀p∈P,slopeNC (delta n) s A (rows p))
    (hrow:∀p∈P,(rows p).card≤M)
    (hinc:∀p∈P,∀T∈rows p,incidence (delta n) C p T ∧ |gridX (delta n) T|≤1):
    ∑T∈U,∑p∈fiber P rows T,∑q∈fiber P rows T,positiveWeight (delta n) τ (gridDist (delta n) p q)
    ≤ A*(8*C*delta n)^s*M*((n+1:ℝ)*B*2^(s+τ))*((P.card:ℝ)^2):=by
  rw [fiber_weight_sum P U rows hsub]
  let D:=delta n
  let F:=A*(8*C*D)^s*M
  have hF:0≤F:=by dsimp [F,D]; positivity [delta_pos n]
  calc
    _ ≤ ∑p∈P,∑q∈P,F*positiveWeight D (s+τ) (gridDist D p q):=by
      apply Finset.sum_le_sum
      intro p hp
      apply Finset.sum_le_sum
      intro q hq
      have hh:=incidence_pair_bound (delta_pos n) (delta_le_one n) hC hs hA (hD p hp q hq)
        (rows p) (rows q) (hNC p hp) (hinc p hp) (fun T hT=>(hinc q hq T hT).1)
      have hw:=positiveWeight_nonneg (delta_pos n) τ (gridDist D p q)
      have hfirst : (((@min (Finset TubeLabel) (@Finset.instMin TubeLabel (Classical.decEq _)) (rows p) (rows q)).card:ℝ)) ≤
          A*(8*C*D)^s*positiveWeight D s (gridDist D p q)*(rows p).card:=by
        have hi:(@min (Finset TubeLabel) (@Finset.instMin TubeLabel (Classical.decEq _)) (rows p) (rows q)) = rows p∩rows q:=by
          ext T
          simp only [Finset.mem_inter]
        rw [hi]
        exact hh
      calc
        _ ≤ (A*(8*C*D)^s*positiveWeight D s (gridDist D p q)*(rows p).card)*
            positiveWeight D τ (gridDist D p q):=mul_le_mul_of_nonneg_right hfirst hw
        _ ≤ (A*(8*C*D)^s*positiveWeight D s (gridDist D p q)*M)*
            positiveWeight D τ (gridDist D p q):=mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hrow p hp) (by positivity [positiveWeight_nonneg (delta_pos n) s (gridDist D p q),delta_pos n])) hw
        _ = _:=by dsimp [F]; rw [←positiveWeight_mul (delta_pos n)]; change _ = A*(8*C*D)^s*M*(positiveWeight D s (gridDist D p q)*positiveWeight D τ (gridDist D p q)); ring
    _ = ∑p∈P,F*(∑q∈P,positiveWeight D (s+τ) (gridDist D p q)):=by simp [Finset.mul_sum]
    _ ≤ ∑p∈P,F*((n+1:ℝ)*B*2^(s+τ)*P.card):=by
      apply Finset.sum_le_sum
      intro p hp
      exact mul_le_mul_of_nonneg_left (actual_dyadic_energy_row P (gridDist D p) n (add_nonneg hs hτ)
        hst hB (hD p hp) (hP p)) hF
    _ = _:=by simp [nsmul_eq_mul,F,D]; ring

/-- The actual finite A.5 count, without uniform exact cardinality:
lower m and upper M may differ. -/
theorem actual_A5 (n:ℕ){s t A B C M m:ℝ}
    (hs:0≤s)(hst:s≤t)(hA:1≤A)(hB:0≤B)(hC:1≤C)(hM:0≤M)(hm:0≤m)
    (P:Finset GridPoint)(hP0:P.Nonempty)(U:Finset TubeLabel)(rows:GridPoint→Finset TubeLabel)
    (hP:pointNC (delta n) t B P)(hD:∀p∈P,∀q∈P,gridDist (delta n) p q≤1)
    (hsub:∀p∈P,rows p⊆U)(hNC:∀p∈P,slopeNC (delta n) s A (rows p))
    (hrow:∀p∈P,m≤(rows p).card ∧ (rows p).card≤M)
    (hinc:∀p∈P,∀T∈rows p,incidence (delta n) C p T ∧ |gridX (delta n) T|≤1):
    m^2≤(U.card:ℝ)*(A*(8*C*delta n)^s*M*((n+1:ℝ)*B*2^s)):=by
  have hE:=actual_fiber_energy n hs (le_refl (0:ℝ))
    (show s+0≤t by simpa using hst) hA hB hC hM P U rows hP hD hsub hNC (fun p hp=>(hrow p hp).2) hinc
  have hz:∀x,positiveWeight (delta n) 0 x=1:=by intro x; simp [positiveWeight]
  simp only [hz,add_zero,Finset.sum_const,nsmul_eq_mul] at hE
  have hL:(P.card:ℝ)*m≤∑T∈U,((fiber P rows T).card:ℝ):=by
    rw [fiber_card_sum P U rows hsub]
    simpa [nsmul_eq_mul] using (Finset.sum_le_sum (s:=P) (f:=fun _=>m) (g:=fun p=>(rows p).card) (fun p hp=>(hrow p hp).1))
  have hCS:=sq_sum_le_card_mul_sum_sq (s:=U) (f:=fun T=>((fiber P rows T).card:ℝ))
  have hPpos:0<(P.card:ℝ):=by exact_mod_cast hP0.card_pos
  have hsquare:(P.card:ℝ)^2*m^2≤(U.card:ℝ)*(A*(8*C*delta n)^s*M*((n+1:ℝ)*B*2^s))*((P.card:ℝ)^2):=by
    calc
      _ = ((P.card:ℝ)*m)^2:=by ring
      _ ≤ (∑T∈U,((fiber P rows T).card:ℝ))^2:=by gcongr
      _ ≤ _:=hCS
      _ ≤ (U.card:ℝ)*(A*(8*C*delta n)^s*M*((n+1:ℝ)*B*2^s)*((P.card:ℝ)^2)):=by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa [pow_two] using hE
      _ = _:=by ring
  exact le_of_mul_le_mul_left (by simpa only [mul_comm ((P.card:ℝ)^2)] using hsquare) (sq_pos_of_pos hPpos)

end
end R532.OS29
