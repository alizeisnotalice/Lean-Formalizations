module
public import R532.OS29.IncidenceSum

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 2200000

def project (d a:ℝ)(p:GridPoint):ℝ:=gridX d p-a*gridY d p

def projectedDist (d a:ℝ)(p q:GridPoint):ℝ:=|project d a p-project d a q|

theorem projectedDist_le {d a:ℝ}{p q:GridPoint}(ha:|a|≤1):
    projectedDist d a p q≤2*gridDist d p q:=by
  unfold projectedDist project
  rw [show gridX d p-a*gridY d p-(gridX d q-a*gridY d q)=
    (gridX d p-gridX d q)-a*(gridY d p-gridY d q) by ring]
  have h:=abs_sub_le (gridX d p-gridX d q) 0 (a*(gridY d p-gridY d q))
  simp only [sub_zero,zero_sub,abs_neg,abs_mul] at h
  have hv:=le_max_right |gridX d p-gridX d q| |gridY d p-gridY d q|
  have hh:=le_max_left |gridX d p-gridX d q| |gridY d p-gridY d q|
  unfold gridDist
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (abs_nonneg (gridY d p-gridY d q))]

/-- The probability of a small projected difference is controlled by actual
slope non-concentration. Radius is normalized by 2*the pair distance. -/
theorem projection_small_count {d s A:ℝ}(hd:0<d)(hd1:d≤1)(hs:0≤s)(hA:1≤A)
    (p q:GridPoint)(hD:d<gridDist d p q)
    (S:Finset TubeLabel)(hS:slopeNC d s A S)(ha:∀T∈S,|gridX d T|≤1)
    {r:ℝ}(hr:d≤r):
    ((S.filter fun T=>projectedDist d (gridX d T) p q/(2*gridDist d p q)≤r).card:ℝ)
      ≤ (A*8^s)*r^s*S.card:=by
  let D:=gridDist d p q
  have hDp:0<D:=hd.trans hD
  have hrp:0<r:=hd.trans_le hr
  have hEq:(A*8^s)*r^s=A*(8*r)^s:=by rw [Real.mul_rpow (by norm_num : (0:ℝ)≤8) hrp.le]; ring
  rw [hEq]
  by_cases hb:1≤8*r
  · have hcard:((S.filter fun T=>projectedDist d (gridX d T) p q/(2*D)≤r).card:ℝ)≤S.card:=by exact_mod_cast Finset.card_filter_le _ _
    have hB:1≤A*(8*r)^s := one_le_mul_of_one_le_of_one_le hA (Real.one_le_rpow hb hs)
    exact hcard.trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right hB (show (0:ℝ)≤S.card by positivity))
  · let R:=S.filter (fun T=>projectedDist d (gridX d T) p q/(2*D)≤r)
    by_cases hR:R.Nonempty
    · obtain ⟨T₀,hT⟩:=hR
      have hT₀:=Finset.mem_filter.mp hT
      have hv₀:projectedDist d (gridX d T₀) p q≤2*D*r:=by
        have h:projectedDist d (gridX d T₀) p q≤r*(2*D):=(div_le_iff₀ (by positivity : 0<2*D)).1 hT₀.2
        linarith
      let x:=gridX d p-gridX d q
      let y:=gridY d p-gridY d q
      have he:∀a:ℝ,projectedDist d a p q=|x-a*y|:=by intro a; unfold projectedDist project; congr 1; dsimp [x,y]; ring
      have hDy:D/2≤|y|:=by
        have h1:|x|≤|x-gridX d T₀*y|+|gridX d T₀*y|:=by
          have hh:=abs_sub_le x (gridX d T₀*y) 0
          simpa only [sub_zero] using hh
        rw [he] at hv₀
        rw [abs_mul] at h1
        have h2:|gridX d T₀| * |y|≤|y|:=mul_le_of_le_one_left (abs_nonneg _) (ha T₀ hT₀.1)
        change max |x| |y|/2≤|y|
        change 0<D at hDp
        have hDxy:D=max |x| |y|:=rfl
        obtain h|h:=le_total |x| |y|
        · rw [max_eq_right h]; linarith [abs_nonneg y]
        · rw [max_eq_left h] at hDxy ⊢
          have hh:2*D*r≤D/4:=by nlinarith [mul_nonneg (show 0≤D by positivity) (show 0≤1-8*r by linarith)]
          linarith
      have hsub:R⊆S.filter (fun T=>|gridX d T-gridX d T₀|≤8*r):=by
        intro T hT
        obtain ⟨hTS,hTv⟩:=Finset.mem_filter.mp hT
        have hv:projectedDist d (gridX d T) p q≤2*D*r:=by
          have h:projectedDist d (gridX d T) p q≤r*(2*D):=(div_le_iff₀ (by positivity : 0<2*D)).1 hTv
          linarith
        rw [he] at hv
        refine Finset.mem_filter.mpr ⟨hTS,?_⟩
        have hpair:|gridX d T-gridX d T₀| * |y|≤4*D*r:=by
          rw [←abs_mul,show (gridX d T-gridX d T₀)*y=(x-gridX d T₀*y)-(x-gridX d T*y) by ring]
          have h:=abs_sub_le (x-gridX d T₀*y) 0 (x-gridX d T*y)
          simp only [sub_zero,zero_sub,abs_neg] at h
          rw [he] at hv₀
          linarith
        have hh:=mul_le_mul_of_nonneg_left hDy (abs_nonneg (gridX d T-gridX d T₀))
        by_contra hn
        have hi:8*r < |gridX d T-gridX d T₀|:=lt_of_not_ge hn
        nlinarith [mul_pos (sub_pos.mpr hi) hDp]
      have hrad:d≤8*r:=by linarith
      exact (by exact_mod_cast Finset.card_le_card hsub : (R.card:ℝ)≤_).trans (hS _ _ hrad)
    · change (R.card:ℝ)≤_
      simp [Finset.not_nonempty_iff_eq_empty.mp hR]
      positivity

/-- Pairwise averaged projected regularized energy, the genuine Kaufman
step in A.6. -/
theorem projection_pair_energy (n:ℕ){s A:ℝ}(hs:0≤s)(hA:1≤A)
    (p q:GridPoint)(hdist:gridDist (delta n) p q≤1)
    (S:Finset TubeLabel)(hS:slopeNC (delta n) s A S)(ha:∀T∈S,|gridX (delta n) T|≤1):
    ∑T∈S,positiveWeight (delta n) s (projectedDist (delta n) (gridX (delta n) T) p q)
      ≤ ((n+1:ℝ)*A*16^s)*S.card*positiveWeight (delta n) s (gridDist (delta n) p q):=by
  let d:=delta n
  have hd:0<d:=delta_pos n
  have hd1:d≤1:=delta_le_one n
  by_cases hnear:gridDist d p q≤d
  · have hpot:positiveWeight d s (gridDist d p q)=d^(-s):=by unfold positiveWeight; rw [max_eq_left hnear]
    rw [hpot]
    calc
      _ ≤ ∑T∈S,d^(-s):=by
        apply Finset.sum_le_sum
        intro T hT
        exact Real.rpow_le_rpow_of_nonpos hd (le_max_left _ _) (by linarith)
      _ = (S.card:ℝ)*d^(-s):=by simp [nsmul_eq_mul]
      _ ≤ _:=by
        have hh:1≤(n+1:ℝ)*A*16^s:=one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hA) (Real.one_le_rpow (by norm_num) hs)
        have h:=mul_le_mul_of_nonneg_right hh (show (0:ℝ)≤(S.card:ℝ)*d^(-s) by positivity [hd])
        nlinarith
  · let D:=gridDist d p q
    have hfar:d<D:=lt_of_not_ge hnear
    have hD:0<D:=hd.trans hfar
    have hpot:positiveWeight d s (gridDist d p q)=D^(-s):=by unfold positiveWeight; rw [max_eq_right hfar.le]
    have hd' : ∀T∈S,projectedDist d (gridX d T) p q/(2*D)≤1:=by
      intro T hT
      apply (div_le_iff₀ (by positivity : 0<2*D)).2
      simpa using projectedDist_le (p:=p) (q:=q) (ha T hT)
    have hN:=actual_dyadic_energy_row S (fun T=>projectedDist d (gridX d T) p q/(2*D)) n hs (le_refl s)
      (show 0≤A*8^s by positivity) hd' (fun r hr=>projection_small_count hd hd1 hs hA p q hfar S hS ha hr)
    have hterm:∀T∈S,positiveWeight d s (projectedDist d (gridX d T) p q)≤
      D^(-s)*positiveWeight d s (projectedDist d (gridX d T) p q/(2*D)):=by
      intro T hT
      unfold positiveWeight
      rw [←Real.mul_rpow hD.le (hd.trans_le (le_max_left _ _)).le]
      apply Real.rpow_le_rpow_of_nonpos (by positivity [hd,hD]) _ (by linarith)
      rw [mul_max_of_nonneg _ _ hD.le]
      apply max_le
      · exact (mul_le_of_le_one_left hd.le hdist).trans (le_max_left _ _)
      · have he:D*(projectedDist d (gridX d T) p q/(2*D))=projectedDist d (gridX d T) p q/2:=by field_simp
        rw [he]
        have h:0≤projectedDist d (gridX d T) p q:=by unfold projectedDist; positivity
        exact (show projectedDist d (gridX d T) p q/2≤projectedDist d (gridX d T) p q by linarith).trans (le_max_right _ _)
    calc
      _ ≤ ∑T∈S,D^(-s)*positiveWeight d s (projectedDist d (gridX d T) p q/(2*D)):=Finset.sum_le_sum hterm
      _ = D^(-s)*(∑T∈S,positiveWeight d s (projectedDist d (gridX d T) p q/(2*D))):=by rw [Finset.mul_sum]
      _ ≤ D^(-s)*((n+1:ℝ)*(A*8^s)*2^s*S.card):=mul_le_mul_of_nonneg_left hN (by positivity)
      _ = _:=by rw [hpot,show (16:ℝ)^s=8^s*2^s by rw [←Real.mul_rpow (by norm_num : (0:ℝ)≤8) (by norm_num : (0:ℝ)≤2)]; norm_num]; ring

end
end R532.OS29
