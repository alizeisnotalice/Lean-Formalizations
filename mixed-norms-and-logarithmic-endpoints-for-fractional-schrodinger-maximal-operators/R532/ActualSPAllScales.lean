module
public import R532.ActualSPScaleRefine
@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000

theorem spNC_refined_factor {n m:ℕ}(hnm:n ≤ m){ε κ:ℝ}(hε:0 < ε)(hκ:0 < κ)
    (hBudget:κ*(m-n:ℕ) ≤ ε*(m:ℝ)/2)
    {r:ℝ}(hr:spPowDelta m ≤ r):
    (spPowDelta n)^(-(ε/2))*(max r (spPowDelta n))^κ ≤ 
      (spPowDelta m)^(-ε)*r^κ:=by
  have hr0:0 < r:=(spPowDelta_pos _).trans_le hr
  have hq:1 ≤ (2:ℝ)^(m-n):=one_le_pow₀ (by norm_num)
  have hrmax:max r (spPowDelta n) ≤ (2:ℝ)^(m-n)*r:=by
    apply max_le
    · simpa using mul_le_mul_of_nonneg_right hq hr0.le
    · rw [spPowDelta_refine hnm]
      gcongr
  calc
    _ ≤ (spPowDelta n)^(-(ε/2))*((2:ℝ)^(m-n)*r)^κ:=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity:0 ≤ max r (spPowDelta n)) hrmax hκ.le)
        (Real.rpow_nonneg (spPowDelta_pos _).le _)
    _=( (2:ℝ)^((n:ℝ)*(ε/2)+(m-n:ℕ)*κ))*r^κ:=by
      rw [Real.mul_rpow (by positivity) hr0.le,←Real.rpow_natCast,←Real.rpow_mul (by norm_num),spPowDelta_rpow,←mul_assoc,←Real.rpow_add (by norm_num)]
      congr 2
      ring
    _ ≤  (spPowDelta m)^(-ε)*r^κ:=by
      rw [spPowDelta_rpow]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hr0.le _)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      have hn : (n:ℝ)  ≤  m:=by exact_mod_cast hnm
      have H:=mul_le_mul_of_nonneg_right hn (show 0 ≤ ε/2 by positivity)
      nlinarith only [H,hBudget]

theorem spSlopeNC_refine {n m:ℕ}(hnm:n ≤ m){ε κ:ℝ}(hε:0 < ε)(hκ:0 < κ)
    (hBudget:κ*(m-n:ℕ) ≤ ε*(m:ℝ)/2){C:Finset ℝ}
    (hNC:spSlopeNC (spPowDelta n) (ε/2) κ C):
    spSlopeNC (spPowDelta m) ε κ C:=by
  intro r hr x hx
  have hSub: (C.filter (fun y=>|x-y| ≤ r))⊆ C.filter (fun y=>|x-y| ≤ max r (spPowDelta n)) :=by
    intro y hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2.trans (le_max_left _ _)⟩
  have hCard:((C.filter (fun y=>|x-y| ≤ r)).card:ℝ) ≤ (C.filter (fun y=>|x-y| ≤ max r (spPowDelta n))).card:=by exact_mod_cast Finset.card_le_card hSub
  exact hCard.trans ((hNC _ (le_max_right _ _) x hx).trans (mul_le_mul_of_nonneg_right
    (spNC_refined_factor hnm hε hκ hBudget hr) (by positivity)))

theorem spDiscreteNC_refine {n m:ℕ}(hnm:n ≤ m){ε κ:ℝ}(hε:0 < ε)(hκ:0 < κ)
    (hBudget:κ*(m-n:ℕ) ≤ ε*(m:ℝ)/2){A:Finset ℕ}
    (hNC:spDiscreteNC (spPowDelta n) (ε/2) κ A):
    spDiscreteNC (spPowDelta m) ε κ (spRefinedNat (2^(m-n)) A):=by
  let q:ℕ:=2^(m-n)
  have hq:0 < q:=by dsimp[q];positivity
  have hScale:spPowDelta n=q*spPowDelta m:=by dsimp[q];push_cast;exact spPowDelta_refine hnm
  intro r hr x hx
  change x∈spRefinedNat q A at hx
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
  have hSub:(A.filter (fun y:ℕ=>|spPowDelta n*(a:ℝ)-spPowDelta n*(y:ℝ)| ≤ r)) ⊆
      A.filter (fun y:ℕ=>|spPowDelta n*(a:ℝ)-spPowDelta n*(y:ℝ)| ≤ max r (spPowDelta n)):=by
    intro y hy
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1,(Finset.mem_filter.mp hy).2.trans (le_max_left _ _)⟩
  rw [spRefinedNat_filter_count hq hScale,spRefinedNat_count hq]
  have hCard:((A.filter (fun y:ℕ=>|spPowDelta n*(a:ℝ)-spPowDelta n*(y:ℝ)| ≤ r)).card:ℝ) ≤ 
      (A.filter (fun y:ℕ=>|spPowDelta n*(a:ℝ)-spPowDelta n*(y:ℝ)| ≤ max r (spPowDelta n))).card:=by exact_mod_cast Finset.card_le_card hSub
  exact hCard.trans ((hNC _ (le_max_right _ _) a ha).trans (mul_le_mul_of_nonneg_right
    (spNC_refined_factor hnm hε hκ hBudget hr) (by positivity)))

theorem spAllDyadic_actual {σ κ:ℝ}(hσ0:0 ≤ σ)(hσ:σ < 1)(hκ:0 < κ):
    ∃ε:ℝ,0 < ε∧∃n₀:ℕ,∀ n≥n₀,
      ∀ A:Finset ℕ,∀ C:Finset ℝ,A.Nonempty→C.Nonempty→
      A⊆Finset.range (2^n)→(∀c∈C,c∈Icc (0:ℝ) 1)→
      (A.card:ℝ) ≤ (2:ℝ)^(σ*(n:ℝ))→
      ((A+A).card:ℝ) ≤ (2:ℝ)^(ε*(n:ℝ))*A.card→
      spDiscreteNC (spPowDelta n) ε κ A→
      spSlopeNC (spPowDelta n) ε κ C→
      ∃c∈C,(2:ℝ)^(ε*(n:ℝ))*(A.card:ℝ)  < 
      spN (spPowDelta n) (spPhysicalGrid (spPowDelta n) A +
        spDil c (spPhysicalGrid (spPowDelta n) A)):=by
  obtain ⟨T,hT,e,he,N₀,hAligned⟩:=spAlignedScale_actual hσ0 hσ hκ
  obtain ⟨z,hz⟩:=exists_nat_gt (2*(κ+1)*T/e)
  refine ⟨e/2,by positivity,T*(N₀+1)+z,?_⟩
  intro n hn A C hA hC hBox hCBox hSize hDub hNCA hNCC
  let N:=n/T+1
  let m:=T*N
  let q:=2^(m-n)
  have hmLow:n ≤ m:=by
    have H:=Nat.mod_add_div n T
    have HH:=Nat.mod_lt n hT
    dsimp[m,N]
    nlinarith only [H,HH]
  have hmHigh:m ≤ n+T:=by
    have H:=Nat.mod_add_div n T
    dsimp[m,N]
    nlinarith only [H,Nat.zero_le (n%T)]
  have hN:N₀ ≤ N:=by
    have h1 : T*(N₀+1) ≤ n:=by omega
    have h2: N₀+1 ≤ n/T:=(Nat.le_div_iff_mul_le hT).2 (by simpa only [Nat.mul_comm] using h1)
    dsimp[N];omega
  have hBudget:(κ+1)*(m-n:ℕ) ≤ e*(m:ℝ)/2:=by
    have hT':((m-n:ℕ):ℝ) ≤ T:=by exact_mod_cast (show m-n ≤ T by omega)
    have hz':(2*(κ+1)*T/e) < (m:ℝ):=hz.trans_le (by exact_mod_cast (show z ≤ m by omega))
    have H0:2*(κ+1)*T  <  (m:ℝ)*e:=(div_lt_iff₀ he).1 hz'
    have H1:=mul_le_mul_of_nonneg_left hT' (show 0 ≤ κ+1 by positivity)
    linarith
  have hNCBudget:κ*(m-n:ℕ) ≤ e*(m:ℝ)/2:=by
    have H:(0:ℝ) ≤ (m-n:ℕ):=by positivity
    linarith
  have hGainBudget:((m-n:ℕ):ℝ)+(e/2)*(n:ℝ) ≤ e*(m:ℝ):=by
    have H:=mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ m by exact_mod_cast hmLow) (show 0 ≤ e/2 by positivity)
    have H2:0 ≤ κ*(m-n:ℕ):=by positivity
    linarith
  have hq:0 < q:=by dsimp[q];positivity
  let B:=spRefinedNat q A
  have hB:B.Nonempty:=hA.image _
  have hCount:B.card=A.card:=spRefinedNat_count hq A
  have hAdd:(B+B).card=(A+A).card:=by dsimp[B];rw [spRefinedNat_add,spRefinedNat_count hq]
  have hScale:spPowDelta n=q*spPowDelta m:=by dsimp[q];push_cast;exact spPowDelta_refine hmLow
  have hBbox:B⊆Finset.range ((2^T)^N):=by
    rw [←pow_mul]
    exact spRefinedNat_box hmLow hBox
  have hBSize:(B.card:ℝ) ≤ (2:ℝ)^(σ*(T:ℝ)*N):=by
    rw [hCount]
    apply hSize.trans
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have H : (n:ℝ) ≤ (T:ℝ)*N:=by exact_mod_cast hmLow
    nlinarith only [mul_le_mul_of_nonneg_left H hσ0]
  have hBDub:((B+B).card:ℝ) ≤ (2:ℝ)^(e*(T:ℝ)*N)*B.card:=by
    rw [hAdd,hCount]
    apply hDub.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have H : ((n:ℕ):ℝ) ≤ (T:ℝ)*N:=by exact_mod_cast hmLow
    have H2:=mul_le_mul_of_nonneg_left H he.le
    nlinarith only [H2,show 0 ≤ e*(n:ℝ) by positivity]
  have hBNCA:spDiscreteNC (spPowDelta m) e κ B:=
    spDiscreteNC_refine hmLow he hκ hNCBudget hNCA
  have hBNCC:spSlopeNC (spPowDelta m) e κ C:=
    spSlopeNC_refine hmLow he hκ hNCBudget hNCC
  obtain ⟨c,hc,hGrow⟩:=hAligned N hN B C hB hC hBbox hCBox hBSize hBDub hBNCA hBNCC
  have hPhysical:spPhysicalGrid (spPowDelta m) B=spPhysicalGrid (spPowDelta n) A:=
    spRefinedNat_physical hScale A
  change (2:ℝ)^(e*(T:ℝ)*N)*(B.card:ℝ) < spN (spPowDelta m)
    (spPhysicalGrid (spPowDelta m) B+spDil c (spPhysicalGrid (spPowDelta m) B)) at hGrow
  rw [hPhysical,hCount] at hGrow
  have hGrid:=spGrid_refinement_upper (spPowDelta_pos m) hq hScale
    (spPhysicalGrid (spPowDelta n) A+spDil c (spPhysicalGrid (spPowDelta n) A))
  have hPow:(q:ℝ)*(2:ℝ)^((e/2)*(n:ℝ)) ≤ (2:ℝ)^(e*(T:ℝ)*N):=by
    dsimp[q]
    push_cast
    rw [←Real.rpow_natCast,←Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    simpa only [m,Nat.cast_mul,mul_assoc,←mul_assoc] using hGainBudget
  have hP:(q:ℝ)>0:=by exact_mod_cast hq
  refine ⟨c,hc,?_⟩
  apply (lt_of_mul_lt_mul_left _ hP.le)
  calc
    _=(q:ℝ)*(2:ℝ)^((e/2)*(n:ℝ))*(A.card:ℝ):=by ring
    _ ≤ (2:ℝ)^(e*(T:ℝ)*N)*(A.card:ℝ):=mul_le_mul_of_nonneg_right hPow (by positivity)
    _ < _:=hGrow.trans_le hGrid

end
end R532
