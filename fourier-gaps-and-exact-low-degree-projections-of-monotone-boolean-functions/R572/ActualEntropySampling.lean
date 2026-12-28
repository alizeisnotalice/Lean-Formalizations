module
public import R572.ActualEntropyNeighbors
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def sampleVertices {n:ℕ} (ω:Cube n→Bool):Finset (Cube n):=Finset.univ.filter (fun x=>ω x=true)
def sampleLaw (n:ℕ) (p:ℝ):(Cube n→Bool)→ℝ:=productWeight (fun _=>bitWeight p)

theorem sampleLaw_probability (n:ℕ) {p:ℝ} (hp:p∈Icc (0:ℝ) 1):probabilityWeight (sampleLaw n p):=
  productWeight_probability _ (fun _=>bitWeight_probability hp)

theorem sample_card_sum {n:ℕ} (U:Finset (Cube n)) :
    (U.card:ℝ)=∑ x:Cube n,if x∈U then (1:ℝ) else 0 := by rw [Finset.sum_ite];simp

theorem sampleVertices_expected_card {n:ℕ} {p:ℝ} (hp:p∈Icc (0:ℝ) 1) :
    finiteExpectation (sampleLaw n p) (fun ω=>(sampleVertices ω).card) = p*(2:ℝ)^n := by
  simp_rw [sample_card_sum,finiteExpectation_finset_sum, sampleVertices,Finset.mem_filter,Finset.mem_univ,true_and]
  have h (x:Cube n):
      finiteExpectation (sampleLaw n p) (fun ω=>if ω x=true then (1:ℝ) else 0)=p := by
    unfold sampleLaw
    rw [product_single_expectation _ (fun _=>hp) x (fun b=>if b=true then 1 else 0)]
    unfold finiteExpectation
    rw [Fintype.sum_bool];simp [bitWeight]
  simp_rw [h]
  simp [Fintype.card_fun,Fintype.card_bool,mul_comm]

theorem undecided_probability_le_one {n:ℕ} {p:ℝ} (hp:p∈Icc (0:ℝ) 1)
    (f:BoolFunction n) (x:Cube n) :
    finiteExpectation (sampleLaw n p) (fun ω=>if x∈undecided (sampleVertices ω) f then (1:ℝ) else 0)≤1 := by
  calc
    _ ≤ finiteExpectation (sampleLaw n p) (fun _=>1) :=
      finiteExpectation_mono (sampleLaw_probability n hp) (fun ω=>by split_ifs <;> norm_num)
    _ = _ := finiteExpectation_const (sampleLaw_probability n hp) 1

theorem undecided_probability_avoidance {n:ℕ} {p:ℝ} (hp:p∈Icc (0:ℝ) 1)
    (f:BoolFunction n) (x:Cube n) :
    finiteExpectation (sampleLaw n p) (fun ω=>if x∈undecided (sampleVertices ω) f then (1:ℝ) else 0)
      ≤(1-p)^(inferenceNeighbors f x).card := by
  have hA:finiteExpectation (sampleLaw n p) (avoidance (inferenceNeighbors f x))=(1-p)^(inferenceNeighbors f x).card := by
    unfold sampleLaw
    rw [avoidance_expectation _ (fun _=>hp)]
    simp
  rw [←hA]
  apply finiteExpectation_mono (sampleLaw_probability n hp)
  intro ω
  by_cases hx:x∈undecided (sampleVertices ω) f
  · have h:=undecided_no_inference (sampleVertices ω) f hx
    have hAll:∀ y∈inferenceNeighbors f x,ω y=false := by
      intro y hy
      have hh:=h y hy
      cases he:ω y
      · rfl
      · exfalso;apply hh;simp [sampleVertices,he]
    rw [if_pos hx]
    unfold avoidance
    rw [if_pos hAll]
  · rw [if_neg hx]
    unfold avoidance
    split_ifs <;> norm_num

theorem undecided_probability_bound {n:ℕ} {p:ℝ} (hn:0<n) (hp:p∈Icc (0:ℝ) 1)
    (f:BoolFunction n) (x:Cube n) :
    finiteExpectation (sampleLaw n p) (fun ω=>if x∈undecided (sampleVertices ω) f then (1:ℝ) else 0)
      ≤ (if (n:ℝ)/4 < |centeredWeight x| then 1 else 0)+8/(n:ℝ)*(disagreementCoords f x).card+
           Real.exp (-p*(n:ℝ)/8) := by
  have hN:0<(n:ℝ):=by positivity
  have hp0:=hp.1
  have hp1:=hp.2
  have hProb:=undecided_probability_le_one hp f x
  by_cases hRare:(n:ℝ)/4 < |centeredWeight x|
  · rw [if_pos hRare]
    exact hProb.trans (by linarith [show 0≤8/(n:ℝ)*(disagreementCoords f x).card by positivity,Real.exp_nonneg (-p*(n:ℝ)/8)])
  · rw [if_neg hRare,zero_add]
    have hWeight:=abs_le.mp (le_of_not_gt hRare)
    have hW1:(n:ℝ)/4≤weight x := by unfold centeredWeight at hWeight;linarith [hWeight.1]
    have hW2:(weight x:ℝ)≤3*(n:ℝ)/4 := by unfold centeredWeight at hWeight;linarith [hWeight.2]
    by_cases hDis:(n:ℝ)/8≤((disagreementCoords f x).card:ℝ)
    · have H:1≤8/(n:ℝ)*(disagreementCoords f x).card := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ hN).mpr
        linarith
      exact hProb.trans (H.trans (le_add_of_nonneg_right (Real.exp_nonneg _)))
    · have hGood:=inferenceNeighbors_count f x hW1 hW2 (le_of_not_ge hDis)
      have hExp:1-p≤Real.exp (-p):=by linarith [Real.add_one_le_exp (-p)]
      calc
        _ ≤ (1-p)^(inferenceNeighbors f x).card := undecided_probability_avoidance hp f x
        _ ≤ (Real.exp (-p))^(inferenceNeighbors f x).card := pow_le_pow_left₀ (sub_nonneg.mpr hp1) hExp _
        _ = Real.exp (-p*((inferenceNeighbors f x).card:ℝ)) := by rw [←Real.exp_natCast_mul];ring_nf
        _ ≤ Real.exp (-p*(n:ℝ)/8) := by
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_left hGood hp0]
        _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem undecided_expected_card {n:ℕ} {p:ℝ} (hn:0<n) (hp:p∈Icc (0:ℝ) 1)
    (f:BoolFunction n) :
    finiteExpectation (sampleLaw n p) (fun ω=>((undecided (sampleVertices ω) f).card:ℝ))≤
    (2*Real.exp (-(n:ℝ)/8)+8/(n:ℝ)*totalInfluence f+Real.exp (-p*(n:ℝ)/8))*(2:ℝ)^n := by
  simp_rw [sample_card_sum,finiteExpectation_finset_sum]
  have h1:=Finset.sum_le_sum (s:=(Finset.univ:Finset (Cube n))) (fun x _=>undecided_probability_bound hn hp f x)
  have hN:0<(n:ℝ):=by positivity
  have hRare:=actual_Hoeffding hn ((n:ℝ)/4) (by positivity)
  have he:-(2:ℝ)*((n:ℝ)/4)^2/n=-(n:ℝ)/8:=by field_simp <;> ring
  rw [he] at hRare
  unfold cubeMean at hRare
  have hR: (∑ x:Cube n,if (n:ℝ)/4 < |centeredWeight x| then (1:ℝ) else 0)≤2*Real.exp (-(n:ℝ)/8)*(2:ℝ)^n :=
    (div_le_iff₀ (by positivity)).mp hRare
  have hD:=disagreement_mean f
  unfold cubeMean at hD
  have hDE:(∑ x:Cube n,((disagreementCoords f x).card:ℝ))=totalInfluence f*(2:ℝ)^n :=
    (div_eq_iff (by positivity)).mp hD
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,hDE,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h1
  push_cast at h1
  nlinarith only [h1,hR]

end R572
