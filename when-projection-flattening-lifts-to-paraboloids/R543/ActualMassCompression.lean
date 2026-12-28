module

public import R543.ActualCommonAllDyadic

@[expose] public section

namespace R543.Actual
open R339.Actual R339.CSWZ Finset Filter MeasureTheory Set
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000
local instance (priority := 5000) paramDecEq (d:ℕ) : DecidableEq (Param d) := Classical.decEq _

/-- Two physical weight classes in the exact finite law. -/
theorem finiteConv_threshold_split {G:Type*}[AddCommGroup G]
    (A B:Finset G)(u v:G → ℝ)(t:ℝ) :
    finiteConv A B u v = finiteConv (A.filter (fun x=>t  ≤  u x)) B u v +
      finiteConv (A.filter (fun x=>u x < t)) B u v := by
  funext z
  simp only [Pi.add_apply,finiteConv,←Finset.sum_add_distrib,Finset.mem_filter]
  apply Finset.sum_congr rfl
  intro b hb
  by_cases ha : z-b∈A <;> by_cases ht : t  ≤  u (z-b) <;> simp [ha,ht,lt_of_not_ge]

theorem finiteConv_scale_first {G:Type*}[AddCommGroup G]
    (A B:Finset G)(u v:G → ℝ)(c:ℝ) :
    finiteConv A B (fun x=>c*u x) v = fun z=>c*finiteConv A B u v z := by
  funext z
  simp only [finiteConv,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  split <;> simp [mul_assoc]

/-- If weights sum to one, the L² norm is at most one. -/
theorem probability_finiteL2_le_one {G:Type*} (A:Finset G) (u:G → ℝ)
    (hu:∀x∈A,0 ≤ u x) (hm:∑x∈A,u x=1) : finiteL2 A u  ≤  1 := by
  have h := finiteL2_tail_bound A u hu hm A (by simp) 1 (by norm_num)
    (fun x hx => (Finset.single_le_sum (f := u) hu hx).trans_eq hm)
  simpa using h

/-- Uniform single-step compression: high weights have a genuinely small
carrier; arbitrary light weights are paid through the 2,1 Young estimate. -/
theorem common_flattening_mass_compression {d:ℕ}
    (R j:ℕ) (α β κ ε:ℝ)
    (hα:0 ≤ α) (hε:0 < ε)
    (H:∀A B:Finset (Param d),A.Nonempty → B.Nonempty → 
      GridPoints (dyScale j) A → GridPoints (dyScale j) B → 
      (∀x∈A,∀i,|x i| ≤ (R:ℝ)) → (∀x∈B,∀i,|x i| ≤ (R:ℝ)) → 
      (A.card:ℝ) ≤ (dyScale j)^(-α) → 
      ∀u v:Param d → ℝ,(∀x∈A,0 ≤ u x) → (∀x∈B,0 ≤ v x) → 
      (∑x∈A,u x=1) → (∑x∈B,v x=1) → 
      commonSpread B v j β κ ((dyScale j)^(-2*ε)) → 
      finiteL2 (A+B) (finiteConv A B u v) < (dyScale j)^ε*finiteL2 A u)
    (A B:Finset (Param d)) (hA:A.Nonempty) (hB:B.Nonempty)
    (hAg:GridPoints (dyScale j) A) (hBg:GridPoints (dyScale j) B)
    (hAB:∀x∈A,∀i,|x i| ≤ (R:ℝ)) (hBB:∀x∈B,∀i,|x i| ≤ (R:ℝ))
    (u v:Param d → ℝ) (hu:∀x∈A,0 ≤ u x) (hv:∀x∈B,0 ≤ v x)
    (hmu:∑x∈A,u x=1) (hmv:∑x∈B,v x=1)
    (hSpread:commonSpread B v j β κ ((dyScale j)^(-2*ε))) :
    finiteL2 (A+B) (finiteConv A B u v)  ≤ 
      (dyScale j)^ε*finiteL2 A u+(dyScale j)^(α/2) := by
  let δ := dyScale j
  let t := δ^α
  let P := A.filter fun x=>t  ≤  u x
  let Q := A.filter fun x=>u x < t
  have hδ:0 < δ:=dyScale_pos _
  have ht:0 < t:=Real.rpow_pos_of_pos hδ _
  have hPA:P ⊆ A:=Finset.filter_subset _ _
  have hQA:Q ⊆ A:=Finset.filter_subset _ _
  have hPmass : ∑x∈P,u x  ≤  1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hPA (fun x hx _=>hu x hx)).trans_eq hmu
  have hPc : (P.card:ℝ) ≤ δ^(-α) := by
    have h : (P.card:ℝ)*t  ≤  1 := calc
      _ = ∑x∈P,t := by simp
      _  ≤  ∑x∈P,u x := Finset.sum_le_sum fun x hx=>(Finset.mem_filter.mp hx).2
      _  ≤  1 := hPmass
    rw [Real.rpow_neg hδ.le, ←one_div]
    exact (le_div_iff₀ ht).mpr h
  have hHigh : finiteL2 (P+B) (finiteConv P B u v)  ≤  δ^ε*finiteL2 A u := by
    rcases P.eq_empty_or_nonempty with he|hne
    · simp [he,finiteL2,finiteL2Square]
      positivity
    let m := ∑x∈P,u x
    have hm : 0 < m := by
      obtain ⟨x,hx⟩:=hne
      have hx' : t  ≤  u x := (Finset.mem_filter.mp hx).2
      exact (ht.trans_le hx').trans_le (Finset.single_le_sum (fun y hy=>hu y (hPA hy)) hx)
    let w := fun x=>m⁻¹*u x
    have hw : ∀x∈P,0 ≤ w x := fun x hx=>mul_nonneg (inv_nonneg.mpr hm.le) (hu x (hPA hx))
    have hwm : ∑x∈P,w x=1 := by
      unfold w
      rw [←Finset.mul_sum,inv_mul_cancel₀ hm.ne']
    have hflat := H P B hne hB (gridPoint_subset hAg hPA) hBg
      (fun x hx=>hAB x (hPA hx)) hBB hPc w v hw hv hwm hmv hSpread
    rw [show w=(fun x=>m⁻¹*u x) from rfl,finiteConv_scale_first,
      finiteL2_const_mul _ _ _ (inv_nonneg.mpr hm.le),
      finiteL2_const_mul _ _ _ (inv_nonneg.mpr hm.le)] at hflat
    have hflat' : finiteL2 (P+B) (finiteConv P B u v) < δ^ε*finiteL2 P u := by
      apply (mul_lt_mul_iff_right₀ (inv_pos.mpr hm)).mp
      convert hflat using 1 <;> ring
    exact hflat'.le.trans (mul_le_mul_of_nonneg_left (finiteL2_subset_le hPA _) (Real.rpow_nonneg hδ.le _))
  have hLow : finiteL2 (Q+B) (finiteConv Q B u v)  ≤  δ^(α/2) := by
    have hy := finite_young_21 Q B u v hv
    rw [hmv,mul_one] at hy
    refine hy.trans ((finiteL2_tail_bound A u hu hmu Q hQA t ht.le
      (fun x hx=>(Finset.mem_filter.mp hx).2.le)).trans_eq ?_)
    unfold t
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hδ.le]
    congr 1
    ring
  rw [finiteConv_threshold_split A B u v t]
  have hPsub := Finset.add_subset_add hPA (show B ⊆ B from Finset.Subset.rfl)
  have hQsub := Finset.add_subset_add hQA (show B ⊆ B from Finset.Subset.rfl)
  refine (finiteL2_triangle (A+B) _ _).trans ?_
  rw [finiteL2_support_eq hPsub _ (fun x hx hn=>finiteConv_unsupported _ _ _ _ hn),
      finiteL2_support_eq hQsub _ (fun x hx hn=>finiteConv_unsupported _ _ _ _ hn)]
  exact add_le_add hHigh hLow

/-- All iterates are actual finite convolution powers (no abstract decay
hypothesis between artificially chosen distributions). -/
def powerCarrier {G:Type*}[AddCommGroup G] (B:Finset G) : ℕ → Finset G
  | 0 => {0}
  | n+1 => powerCarrier B n + B

def powerWeight {G:Type*}[AddCommGroup G] (B:Finset G) (v:G → ℝ) : ℕ → G → ℝ
  | 0 => fun x=>if x=0 then 1 else 0
  | n+1 => finiteConv (powerCarrier B n) B (powerWeight B v n) v

theorem powerWeight_nonneg {G:Type*}[AddCommGroup G](B:Finset G)(v:G → ℝ)
    (hv:∀x∈B,0 ≤ v x) : ∀n x,0 ≤ powerWeight B v n x := by
  intro n
  induction n with
  | zero =>
    intro x
    simp only [powerWeight]
    split <;> norm_num
  | succ n ih =>
    intro x
    exact finiteConv_nonneg _ _ _ _ (fun y _=>ih y) hv x

theorem powerWeight_mass {G:Type*}[AddCommGroup G](B:Finset G)(v:G → ℝ)
    (hm:∑x∈B,v x=1) : ∀n,∑x∈powerCarrier B n,powerWeight B v n x=1 := by
  intro n
  induction n with
  | zero => simp [powerCarrier,powerWeight]
  | succ n ih =>
    change ∑x∈powerCarrier B n+B,finiteConv (powerCarrier B n) B (powerWeight B v n) v x=1
    rw [finiteConv_sum_eq,ih,hm,one_mul]

theorem powerCarrier_nonempty {G:Type*}[AddCommGroup G](B:Finset G)(hB:B.Nonempty) :
    ∀n,(powerCarrier B n).Nonempty := by
  intro n
  induction n with
  | zero => simp [powerCarrier]
  | succ n ih =>
    obtain ⟨x,hx⟩:=ih
    obtain ⟨y,hy⟩:=hB
    exact ⟨x+y,Finset.mem_add.mpr ⟨x,hx,y,hy,rfl⟩⟩

theorem powerCarrier_grid {d:ℕ}(B:Finset (Param d)) (j:ℕ)
    (hB:GridPoints (dyScale j) B) : ∀n,GridPoints (dyScale j) (powerCarrier B n) := by
  classical
  intro n
  induction n with
  | zero =>
    intro x hx
    have hx' : x=0 := Finset.mem_singleton.mp hx
    subst x
    refine ⟨0,?_⟩
    ext i
    simp [gridCenter]
  | succ n ih =>
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hx
    obtain ⟨p,rfl⟩:=ih a ha
    obtain ⟨q,rfl⟩:=hB b hb
    refine ⟨p+q,?_⟩
    ext i
    simp [gridCenter,add_mul]

theorem powerCarrier_box {d:ℕ}(B:Finset (Param d)) (R:ℕ)
    (hB:∀x∈B,∀i,|x i| ≤ (R:ℝ)) : ∀n,∀x∈powerCarrier B n,∀i,|x i| ≤ ((n*R:ℕ):ℝ) := by
  classical
  intro n
  induction n with
  | zero =>
    intro x hx i
    have hx' : x=0 := Finset.mem_singleton.mp hx
    subst x
    simp
  | succ n ih =>
    intro x hx i
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hx
    calc
      |(a+b) i|  ≤  |a i|+|b i| := abs_add_le _ _
      _  ≤  ((n*R:ℕ):ℝ)+(R:ℝ) := add_le_add (ih a ha i) (hB b hb i)
      _ = _ := by push_cast;ring

end
end R543.Actual
