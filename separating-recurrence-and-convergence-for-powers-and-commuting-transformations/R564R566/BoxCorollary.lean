module
public import R564R566.BoxAbsorb
@[expose] public section
noncomputable section
open scoped BigOperators Topology
open Finset Filter
namespace PTZ.R564R566

def boxGamma (B : ParameterBoxes) (u : ℝ) (i : ℕ) : IntWeights :=
  ∏j∈range (B.count i),scaledLaw (B.coeff i j) (uniformIntLaw (B.H u i))

def boxRho (B : ParameterBoxes) (u : ℝ) (i : ℕ) : IntWeights :=
  boxGamma B u i * scaledLaw (B.orderCoeff i) (uniformIntLaw (B.J u i))

def boxTerminals (B : ParameterBoxes) (i : ℕ) : Finset ℤ :=
  (Icc (1:ℤ) (B.orderMax i:ℤ)).image (fun s=>B.orderCoeff i*s)

def finiteSigma (ρ γ : ℕ→IntWeights) (r N : ℕ) (t : ℤ) : IntWeights :=
  (∏i∈Ico r N,ρ i) * γ N * intDirac t

theorem scaledLaw_dirac (c t : ℤ) : scaledLaw c (intDirac t)=intDirac (c*t) := by
  rw [scaledLaw_def,intDirac,AddMonoidAlgebra.mapDomain_single]; rfl

theorem boxCoords_prod {A:Type*} [CommMonoid A] (B : ParameterBoxes) (m N : ℕ) (f : ℕ×ℕ→A) :
    (∏ q∈boxCoords B m N,f q)=∏ i∈Icc m N,∏ j∈range (B.count i+1), f (i,j) := by
  classical
  rw [boxCoords,prod_biUnion]
  · apply prod_congr rfl; intro i hi
    exact prod_image (fun x hx y hy h=>congrArg Prod.snd h)
  · intro i hi j hj hn
    change Disjoint ((range (B.count i+1)).image (Prod.mk i)) ((range (B.count j+1)).image (Prod.mk j))
    rw [Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨k,hk,hr⟩:=mem_image.mp hq
    obtain ⟨l,hl,hs⟩:=mem_image.mp hq'
    exact hn (by simpa using congrArg Prod.fst (hr.trans hs.symm))

theorem box_block_product (B : ParameterBoxes) (u : ℝ) (i N : ℕ) (t : ℤ) :
    (∏j∈range (B.count i+1),scaledLaw (boxCoeff B (i,j)) (boxLowerLaw B u N t (i,j))) =
      if i=N then boxGamma B u i*intDirac (B.orderCoeff i*t) else boxRho B u i := by
  classical
  rw [prod_range_succ']
  simp only [boxCoeff,boxLowerLaw,boxLength,Prod.mk.injEq,Nat.succ_ne_zero,and_false,if_false,
    Nat.add_sub_cancel,ite_true]
  by_cases h : i=N
  · simp only [h,true_and,ite_true,boxGamma,scaledLaw_dirac]
  · simp only [h,false_and,ite_false,boxRho,boxGamma]

theorem boxSigma_literal (B : ParameterBoxes) (u : ℝ) {r N : ℕ} (hr : r≤N) (t : ℤ) :
    boxSigma B u r N t = finiteSigma (boxRho B u) (boxGamma B u) r N (B.orderCoeff N*t) := by
  classical
  rw [boxSigma,boxCoords_prod,←insert_right_Ico hr,prod_insert (by simp)]
  simp_rw [box_block_product]
  rw [ite_true]
  have h : (∏i∈Ico r N,if i=N then boxGamma B u i*intDirac (B.orderCoeff i*t) else boxRho B u i)=∏i∈Ico r N,boxRho B u i := by
    apply prod_congr rfl
    intro i hi; rw [if_neg (ne_of_lt (mem_Ico.mp hi).2)]
  rw [h,finiteSigma]; ring

/-- Uniform, literal epsilon version of the absorption criterion (20) in the manuscript. -/
def Absorbs (ρ γ : ℝ→ℕ→IntWeights) (C : ℕ→Finset ℤ) : Prop :=
  ∀ u v : ℝ, 0 < u → u < v → v < 1 → ∀ ε > 0, ∃ K : ℕ,
    ∀ (r m N M : ℕ), K ≤ m → r ≤ m → m ≤ N → N < M →
      ∀ t∈C N,∀ z∈C M,∀ h : ℤ,(finiteSigma (ρ u) (γ u) m N t).coeff h≠0 →
        lawL1 (lawTranslate h (finiteSigma (ρ v) (γ v) r M z)-finiteSigma (ρ v) (γ v) r M z)<ε

theorem sum_Icc_summable_small (f : ℕ→ℝ) (hf : Summable f) {ε:ℝ} (hε:0<ε) :
    ∃ K:ℕ,∀ m N : ℕ,K ≤ m → m ≤ N →(∑i∈Icc m N,f i)<ε := by
  have ht := hf.hasSum.tendsto_sum_nat
  have he := (Metric.tendsto_atTop.mp ht) (ε/2) (by positivity)
  obtain ⟨K,hK⟩:=he
  refine ⟨K,?_⟩
  intro m N hm hN
  have h1:=hK m hm
  have h2:=hK (N+1) (by omega)
  rw [Real.dist_eq] at h1 h2
  have hi : Icc m N=Ico m (N+1) := by ext i; simp only [mem_Icc,mem_Ico]; omega
  rw [hi,sum_Ico_eq_sub _ (by omega)]
  linarith [(abs_lt.mp h1).1,(abs_lt.mp h2).2]

theorem corollary_boxes_actual (B : ParameterBoxes)
    (hSum:∀ u v : ℝ,0 < u → u < v → v < 1 →Summable (boxBudget B u v)) :
    Absorbs (boxRho B) (boxGamma B) (boxTerminals B) := by
  intro u v hu huv hv ε hε
  obtain ⟨K,hK⟩:=sum_Icc_summable_small (fun i=>2*boxBudget B u v i) ((hSum u v hu huv hv).mul_left 2) hε
  refine ⟨K,?_⟩
  intro r m N M hm hr hmn hNM t ht z hz h hh
  obtain ⟨t',ht',rfl⟩:=mem_image.mp ht
  obtain ⟨z',hz',rfl⟩:=mem_image.mp hz
  rw [←boxSigma_literal B u hmn] at hh
  rw [←boxSigma_literal B v (show r≤M by omega)]
  exact (box_absorption_bound B u v r m N M hr hmn hNM t' z' h (mem_Icc.mp ht') hh).trans_lt (hK m N hm hmn)

end PTZ.R564R566
