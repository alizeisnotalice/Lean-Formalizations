module
public import R572.ActualEntropyCoding
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem shortCode_good_probability {n:ℕ} {p:ℝ} (hp:p∈Icc (0:ℝ) 1) (f:BoolFunction n)
    {B:ℝ} (hB:0<B) (K:ℕ) (hK:2*B≤(K:ℝ))
    (hCost:finiteExpectation (sampleLaw n p) (fun ω=>(sampleCost (sampleVertices ω) f:ℝ))≤B) :
    1/2≤finiteExpectation (sampleLaw n p) (fun ω=>if sampleCost (sampleVertices ω) f≤K then (1:ℝ) else 0) := by
  let w:=sampleLaw n p
  have hw:=sampleLaw_probability n hp
  have h : ∀ω:Cube n→Bool, B≤B*(if sampleCost (sampleVertices ω) f≤K then (1:ℝ) else 0)+
      (1/2:ℝ)*(sampleCost (sampleVertices ω) f:ℝ) := by
    intro ω;split_ifs with h
    · linarith [show 0≤(sampleCost (sampleVertices ω) f:ℝ) by positivity]
    · have hR:(K:ℝ)<(sampleCost (sampleVertices ω) f:ℝ):=by exact_mod_cast lt_of_not_ge h
      linarith
  have H:=finiteExpectation_mono hw h
  rw [finiteExpectation_const hw,finiteExpectation_add,finiteExpectation_smul,finiteExpectation_smul] at H
  apply (le_of_mul_le_mul_left ?_ hB)
  linarith

theorem exists_shortCode_many {n:ℕ} (F:Finset (BoolFunction n)) {p:ℝ} (hp:p∈Icc (0:ℝ) 1)
    {B:ℝ} (hB:0<B) (K:ℕ) (hK:2*B≤(K:ℝ))
    (hCost:∀f∈F,finiteExpectation (sampleLaw n p) (fun ω=>(sampleCost (sampleVertices ω) f:ℝ))≤B) :
    ∃ U:Finset (Cube n), (F.card:ℝ)/2≤(shortCodeFunctions F U K).card := by
  let w:=sampleLaw n p
  have hw:=sampleLaw_probability n hp
  let G (ω:Cube n→Bool):ℝ:=(shortCodeFunctions F (sampleVertices ω) K).card
  have he:G=fun ω=>∑ f∈F,if sampleCost (sampleVertices ω) f≤K then (1:ℝ) else 0 := by
    funext ω
    unfold G shortCodeFunctions
    rw [Finset.sum_ite]
    simp
  have hMean: (F.card:ℝ)/2≤finiteExpectation w G := by
    rw [he,finiteExpectation_finset_sum]
    calc
      _ = ∑ f∈F,(1/2:ℝ) := by simp [div_eq_mul_inv,mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun f hf=>shortCode_good_probability hp f hB K hK (hCost f hf)
  obtain ⟨ω,hω⟩:=finiteExpectation_exists_le hw (fun ω=> -G ω)
  have hN:(fun ω=> -G ω)=fun ω=>(-1:ℝ)*G ω:=by funext ω;ring
  rw [hN,finiteExpectation_smul] at hω
  have hG:finiteExpectation w G≤G ω:=by linarith
  exact ⟨sampleVertices ω,hMean.trans hG⟩

theorem sampleCost_expected {n:ℕ} {p:ℝ} (hn:0<n) (hp:p∈Icc (0:ℝ) 1)
    (f:BoolFunction n) :
    finiteExpectation (sampleLaw n p) (fun ω=>(sampleCost (sampleVertices ω) f:ℝ))≤
      (p+2*Real.exp (-(n:ℝ)/8)+8/(n:ℝ)*totalInfluence f+Real.exp (-p*(n:ℝ)/8))*(2:ℝ)^n := by
  unfold sampleCost
  simp only [Nat.cast_add]
  rw [finiteExpectation_add,sampleVertices_expected_card hp]
  have h:=undecided_expected_card hn hp f
  linarith

theorem entropy_by_expected_cost {n:ℕ} (F:Finset (BoolFunction n)) (hF:∀f∈F,Monotone f)
    {p:ℝ} (hp:p∈Icc (0:ℝ) 1) {B:ℝ} (hB:1≤B)
    (hCost:∀f∈F,finiteExpectation (sampleLaw n p) (fun ω=>(sampleCost (sampleVertices ω) f:ℝ))≤B) :
    Real.log (F.card:ℝ)≤4*Real.log 2*B := by
  let K:=⌈2*B⌉₊
  have hK:2*B≤(K:ℝ):=Nat.le_ceil _
  have hKhi:(K:ℝ)<2*B+1:=Nat.ceil_lt_add_one (by linarith)
  obtain ⟨U,hU⟩:=exists_shortCode_many F hp (by linarith :0<B) K hK hCost
  have hCount: (F.card:ℝ)≤(2:ℝ)^(K+1) := by
    have hC:((shortCodeFunctions F U K).card:ℝ)≤(2:ℝ)^K:=by exact_mod_cast shortCodeFunctions_card F hF U K
    rw [pow_succ]
    linarith
  by_cases hF0:F.card=0
  · rw [hF0,Nat.cast_zero,Real.log_zero]
    positivity [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
  · have hPos:0<(F.card:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero hF0
    calc
      _ ≤ Real.log ((2:ℝ)^(K+1)) := Real.log_le_log hPos hCount
      _ = ((K:ℝ)+1)*Real.log 2 := by rw [Real.log_pow];push_cast;ring
      _ ≤ _ := by
        have hL:0≤Real.log 2:=Real.log_nonneg (by norm_num)
        nlinarith [mul_nonneg (show 0≤2*B-2 by linarith) hL,mul_nonneg (show 0≤2*B+1-(K:ℝ) by linarith) hL]

end R572
