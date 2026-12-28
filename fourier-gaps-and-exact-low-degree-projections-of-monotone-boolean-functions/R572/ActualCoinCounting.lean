module
public import R572.ActualSplitEnergy
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem coinWeight_outside_false {n:ℕ} (A:Finset (Cube n)) (H:Cube n→ℝ)
    {ω:Cube n→Bool} (hω:0<coinWeight A H ω) {x:Cube n} (hx:x∉A) : ω x=false := by
  by_contra! h
  have ht:ω x=true := by cases e:ω x <;> simp_all
  have hz:bitWeight (coinProbability A H x) (ω x)=0 := by simp [coinProbability,bitWeight,hx,ht]
  have hzero:coinWeight A H ω=0:=Finset.prod_eq_zero (Finset.mem_univ x) hz
  linarith

theorem coinWeight_max_atom {n:ℕ} (A:Finset (Cube n)) {H:Cube n→ℝ} {a:ℝ}
    (ha:0≤a) (ha1:a≤1) (hH:∀x∈A,a≤H x ∧ H x≤1-a) (ω:Cube n→Bool) :
    coinWeight A H ω≤(1-a)^A.card := by
  have hR (x:Cube n) : coinProbability A H x∈Icc (0:ℝ) 1 :=
    coinProbability_range A (fun y hy=>⟨ha.trans (hH y hy).1,by linarith [(hH y hy).2]⟩) x
  unfold coinWeight productWeight
  calc
    _ ≤ ∏ x:Cube n,if x∈A then 1-a else 1 := by
      apply Finset.prod_le_prod₀
      · intro x _
        exact (bitWeight_probability (hR x)).1 _
      · intro x _
        by_cases hx:x∈A
        · have h:=hH x hx
          cases hω:ω x <;> simp [coinProbability,bitWeight,hx,hω] <;> linarith
        · cases hω:ω x <;> simp [coinProbability,bitWeight,hx,hω]
    _ = _ := by rw [←Finset.prod_filter];simp

def coinGood {n:ℕ} (k:ℕ) (A:Finset (Cube n)) (H:Cube n→ℝ) (ε:ℝ) : Finset (Cube n→Bool) :=
  Finset.univ.filter (fun ω=>0<coinWeight A H ω ∧ cubeL2 (project k (coinIncrement A H ω))≤ε)

theorem coinGood_mass {n k:ℕ} (A:Finset (Cube n)) {H:Cube n→ℝ} (hH:∀x∈A,H x∈Icc (0:ℝ) 1)
    {ε:ℝ} (hε:0<ε) (hV:((lowIndex n k).card:ℝ)/(2:ℝ)^n≤ε^2/2) :
    1/2≤∑ ω∈coinGood k A H ε,coinWeight A H ω := by
  let w:=coinWeight A H
  let f (ω:Cube n→Bool):ℝ:=cubeL2 (project k (coinIncrement A H ω))
  let G:=coinGood k A H ε
  have hw:=coinWeight_probability A hH
  have hF:= (independent_coin_projection_variance (k:=k) A hH).trans hV
  have hbad: (∑ ω∈Finset.univ\G,w ω)*ε^2 ≤ finiteExpectation w (fun ω=>f ω^2) := by
    rw [Finset.sum_mul,finiteExpectation]
    calc
      _ ≤ ∑ ω∈Finset.univ\G,w ω*f ω^2 := by
        apply Finset.sum_le_sum
        intro ω hω
        by_cases hw0:0<w ω
        · have hNot:¬ f ω≤ε := by
            intro h
            exact (Finset.mem_sdiff.mp hω).2 (by simp [G,coinGood,w,f,hw0,h])
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le (le_of_lt (lt_of_not_ge hNot)) 2) hw0.le
        · have he:w ω=0:=le_antisymm (le_of_not_gt hw0) (hw.1 _)
          rw [he,zero_mul,zero_mul]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun ω _ _=>mul_nonneg (hw.1 _) (sq_nonneg _))
  have hbad2:(∑ ω∈Finset.univ\G,w ω)≤1/2 := by
    apply (le_of_mul_le_mul_right ?_ (sq_pos_of_pos hε))
    exact hbad.trans (hF.trans_eq (by ring))
  have hsum:=Finset.sum_sdiff (s₁:=G) (s₂:=Finset.univ) (f:=w) (Finset.subset_univ G)
  rw [hw.2] at hsum
  linarith

theorem coinGood_card {n k:ℕ} (A:Finset (Cube n)) {H:Cube n→ℝ} {a:ℝ}
    (ha:0<a) (ha1:a<1) (hH:∀x∈A,a≤H x ∧ H x≤1-a)
    {ε:ℝ} (hε:0<ε) (hV:((lowIndex n k).card:ℝ)/(2:ℝ)^n≤ε^2/2) :
    (1/2:ℝ)/(1-a)^A.card≤(coinGood k A H ε).card := by
  have hR:∀x∈A,H x∈Icc (0:ℝ) 1:=fun x hx=>⟨ha.le.trans (hH x hx).1,by linarith [(hH x hx).2]⟩
  have hMass:=coinGood_mass (k:=k) A hR hε hV
  apply (div_le_iff₀ (by positivity : 0<(1-a)^A.card)).mpr
  calc _ ≤ _ := hMass
    _ ≤ ∑ ω∈coinGood k A H ε,(1-a)^A.card :=
      Finset.sum_le_sum fun ω _=>coinWeight_max_atom A ha.le ha1.le hH ω
    _=_ := by simp

theorem coinGood_exponential_card {n k:ℕ} (A:Finset (Cube n)) {H:Cube n→ℝ} {a:ℝ}
    (ha:0<a) (ha1:a<1) (hH:∀x∈A,a≤H x ∧ H x≤1-a)
    {ε:ℝ} (hε:0<ε) (hV:((lowIndex n k).card:ℝ)/(2:ℝ)^n≤ε^2/2)
    {B:ℝ} (hB:0≤B) (hBA:B≤(A.card:ℝ)) (hLog:2*Real.log 2≤a*B) :
    Real.exp ((a/2)*B)≤(coinGood k A H ε).card := by
  have hL:Real.log (1-a)≤ -a := by
    have h:=Real.log_le_sub_one_of_pos (show 0<1-a by linarith)
    linarith
  have hPow: (1-a)^A.card≤Real.exp (-a*(A.card:ℝ)) := by
    rw [←Real.exp_log (show 0<1-a by linarith),←Real.exp_natCast_mul]
    apply Real.exp_le_exp.mpr
    have h:=mul_le_mul_of_nonneg_left hL (show 0≤(A.card:ℝ) by positivity)
    linarith
  have hP:0<(1-a)^A.card := by positivity
  calc
    _ ≤ (1/2:ℝ)/Real.exp (-a*(A.card:ℝ)) := by
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      rw [←Real.exp_add]
      rw [show (1/2:ℝ)=Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num)];norm_num]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hBA ha.le]
    _ ≤ (1/2:ℝ)/(1-a)^A.card := div_le_div_of_nonneg_left (by norm_num) hP hPow
    _ ≤ _ := coinGood_card A ha ha1 hH hε hV

end R572
