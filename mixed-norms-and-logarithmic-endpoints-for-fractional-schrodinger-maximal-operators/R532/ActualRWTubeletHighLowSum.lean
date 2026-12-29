module
public import R532.ActualRWTubeletEnergySwap
public import R532.ActualRWLowTail

@[expose] public section
namespace R532
open MeasureTheory Set Filter Finset Metric
open scoped Classical ENNReal NNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

def rwTubeletTotalIncidence (δ w:ℝ)(U W V:ℕ)(P T:Finset (ℤ×ℤ))(v:ℤ×ℤ→ℝ)(β L:ℝ):ℝ:=
  ∑B∈T.image (rwParent U),rwTubeletIncidence (rwTubeletActive δ w U W V P T v β B) (rwTubeletT U T B)
    (fun a=>(rwTubeletRichParents δ w U W V P v β a.1 B a.2).card) w L

theorem rwTubelet_highlow_sum:
    ∃A B:ℝ,0<A∧0<B∧∀δ>0,∀w>0,∀U W V S:ℕ,0<U→0<W→0<S→
      (U:ℝ)*w=1→(W:ℝ)*δ=w→∀P T:Finset (ℤ×ℤ),∀v:ℤ×ℤ→ℝ,∀β:ℝ,
      (∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)→
      (∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)→
      let N(Q C u:ℤ×ℤ):ℕ:=(rwTubeletRichParents δ w U W V P v β Q C u).card
      let J(Q:ℤ×ℤ):=rwTubeletPatchAtQ δ w U W P T Q
      let E:=∑Q∈P.image (rwParent W),∑a∈(J Q).filter (fun a=>2≤N Q a.1 a.2),(N Q a.1 a.2:ℝ)^2
      rwTubeletTotalIncidence δ w U W V P T v β 15 ≤
        A*Real.sqrt (((S:ℝ)/w)*T.card*E) + B/(S:ℝ)*rwTubeletTotalIncidence δ w U W V P T v β ((S:ℝ)+2):=by
  obtain ⟨A,B,hA,hB,H⟩:=rwTubelet_highlow_single
  refine ⟨A,B,hA,hB,?_⟩
  intro δ hδ w hw U W V S hU hW hS hUw hScale P T v β hP hT
  dsimp only
  let N(Q C u:ℤ×ℤ):ℕ:=(rwTubeletRichParents δ w U W V P v β Q C u).card
  let J(C:ℤ×ℤ):=rwTubeletActive δ w U W V P T v β C
  let T'(C:ℤ×ℤ):=rwTubeletT U T C
  let E(C:ℤ×ℤ):ℝ:=∑a∈J C,(N a.1 C a.2:ℝ)^2
  let Cs:=T.image (rwParent U)
  have hWρ:(W:ℝ)*((U:ℝ)*δ)=1:=by calc
    _=(U:ℝ)*((W:ℝ)*δ):=by ring
    _=1:=by rw [hScale,hUw]
  have hC:∀C∈Cs,|((U:ℝ)*δ)*C.1| ≤1:=by
    intro C hC
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hC
    obtain ⟨hL,hR⟩:=rwTubeletParent_slope hδ hU hW hWρ (hT t ht)
    exact abs_le.mpr ⟨hL,by linarith only [hR,show 0<(U:ℝ)*δ by positivity]⟩
  have hHL(C:ℤ×ℤ)(hC':C∈Cs):
      rwTubeletIncidence (J C) (T' C) (fun a=>(N a.1 C a.2:ℝ)) w 15 ≤
      A*Real.sqrt (((S:ℝ)/w)*(T' C).card*E C)+
        B/(S:ℝ)*rwTubeletIncidence (J C) (T' C) (fun a=>(N a.1 C a.2:ℝ)) w ((S:ℝ)+2):=
    H δ hδ w hw U W V S hU hW hS hUw hScale P T v β C hP (hC C hC')
  have hSum:=Finset.sum_le_sum hHL
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at hSum
  have hE:∀C,0≤E C:=fun C=>Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hK:0≤(S:ℝ)/w:=by positivity
  have hId(C:ℤ×ℤ):Real.sqrt (((S:ℝ)/w)*(T' C).card*E C)=
        Real.sqrt ((S:ℝ)/w)*(Real.sqrt ((T' C).card:ℝ)*Real.sqrt (E C)):=by
    rw [mul_assoc,Real.sqrt_mul hK,Real.sqrt_mul (Nat.cast_nonneg _)]
  simp_rw [hId] at hSum
  rw [←Finset.mul_sum] at hSum
  have hCS:=Real.sum_sqrt_mul_sqrt_le Cs (f:=fun C=>((T' C).card:ℝ)) (g:=E)
    (fun C=>Nat.cast_nonneg _) hE
  have hTot:(∑C∈Cs,((T' C).card:ℝ))=T.card:=by rw [←Nat.cast_sum,rwTubeletT_total U T]
  rw [hTot] at hCS
  have hM:=mul_le_mul_of_nonneg_left hCS (Real.sqrt_nonneg ((S:ℝ)/w))
  have hE' :=rwTubelet_energy_swap δ w U W V P T v β
  change (∑C∈Cs,E C)=_ at hE'
  rw [hE'] at hM
  have hSq:Real.sqrt ((S:ℝ)/w)*(Real.sqrt (T.card:ℝ)*Real.sqrt
      (∑Q∈P.image (rwParent W),∑a∈(rwTubeletPatchAtQ δ w U W P T Q).filter (fun a=>2≤N Q a.1 a.2),(N Q a.1 a.2:ℝ)^2))=
      Real.sqrt (((S:ℝ)/w)*T.card*(∑Q∈P.image (rwParent W),∑a∈
        (rwTubeletPatchAtQ δ w U W P T Q).filter (fun a=>2≤N Q a.1 a.2),(N Q a.1 a.2:ℝ)^2)):=by
    rw [mul_assoc,Real.sqrt_mul hK,Real.sqrt_mul (Nat.cast_nonneg _)]
  change _≤A*_+B/(S:ℝ)*_ 
  exact hSum.trans (add_le_add (mul_le_mul_of_nonneg_left (hM.trans_eq hSq) hA.le) le_rfl)

theorem rwTubelet_highlow_actual:
    ∃A B:ℝ,0<A∧0<B∧∀m n:ℕ,m≤n→∀δ>0,∀w>0,∀U S:ℕ,0<U→0<S→
      (U:ℝ)*w=1→(U:ℝ)*δ=rwScale 2 n→∀P T:Finset (ℤ×ℤ),∀v:ℤ×ℤ→ℝ,∀β D C:ℝ,
      0<β→0≤D→0≤C→(∀p∈P,0≤v p)→
      (∀p∈P,rwCell δ p⊆Ico (0:ℝ) 1 ×ˢ Ico (0:ℝ) 1)→
      (∀t∈T,-1≤δ*t.1∧δ*((t.1:ℝ)+1)≤1)→
      rwCoarseSeparated P (rwScale 2 m/(U:ℝ)) (2^(n-m))→
      (∀Q∈P.image (rwParent (2^n)),∀k ≤ m,∀r,rwWeightedParentMass P v (2^(n-m)*2^k) r ≤
        D*((2:ℝ)^k*rwScale 2 m)*rwWeightedParentMass P v (2^n) Q)→
      (∀Q∈P.image (rwParent (2^n)),rwWeightedParentMass P v (2^n) Q≤C*rwWeightTotal P v/(P.image (rwParent (2^n))).card)→
      rwTubeletTotalIncidence δ w U (2^n) (2^(n-m)) P T v β 15 ≤
        A*Real.sqrt (((S:ℝ)/w)*T.card*(536000000*D*C*(m+1)*(rwWeightTotal P v/β)^2/(P.image (rwParent (2^n))).card)) +
        B/(S:ℝ)*rwTubeletTotalIncidence δ w U (2^n) (2^(n-m)) P T v β ((S:ℝ)+2):=by
  obtain ⟨A,B,hA,hB,H⟩:=rwTubelet_highlow_sum
  refine ⟨A,B,hA,hB,?_⟩
  intro m n hm δ hδ w hw U S hU hS hUw hρ P T v β D C hβ hD hC hv hP hT hSep hMass hUniform
  have hWρ:((2^n:ℕ):ℝ)*rwScale 2 n=1:=by rw [mul_comm];exact rwScale_total_width (show 1≤(2:ℕ) by norm_num) n
  have hU':0<(U:ℝ):=by exact_mod_cast hU
  have hScale:((2^n:ℕ):ℝ)*δ=w:=by
    apply mul_right_cancel₀ hU'.ne'
    calc
      _=((2^n:ℕ):ℝ)*((U:ℝ)*δ):=by ring
      _=1:=by rw [hρ,hWρ]
      _=_:=by rw [mul_comm,hUw]
  have hJ:=H δ hδ w hw U (2^n) (2^(n-m)) S hU (by positivity) hS hUw hScale P T v β hP hT
  dsimp only at hJ
  have hE:=rwTubeletPatch_high_global hm hδ hw hU hUw hρ P T v hv hβ hD hC hP hT hSep hMass hUniform
  dsimp only at hE
  exact hJ.trans (add_le_add (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hE (by positivity))) hA.le) le_rfl)

end
end R532
