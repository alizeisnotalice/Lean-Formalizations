module
public import R572.ActualFractionalCompletion
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem fractional_radius_small {n d:ℕ} {J:ℝ} (hn:0<n) (hJ:0<J) (hs1:realizeScale n J≤1) :
    fractionalError*realizeRadius n d J*(3:ℝ)^d≤realizeScale n J/512 := by
  let s:=realizeScale n J
  have hs:0<s:=by unfold s realizeScale;positivity
  have hS:Real.sqrt s≤1:=(Real.sqrt_le_iff).mpr ⟨by norm_num,by simpa using hs1⟩
  unfold realizeRadius
  change fractionalError*(s*Real.sqrt s/(3:ℝ)^d)*(3:ℝ)^d ≤ s/512
  have he:fractionalError*(s*Real.sqrt s/(3:ℝ)^d)*(3:ℝ)^d=fractionalError*(s*Real.sqrt s):=by field_simp
  rw [he]
  calc
    _ ≤ (1/512:ℝ)*(s*1) := mul_le_mul fractionalError_small (mul_le_mul_of_nonneg_left hS hs.le) (by positivity) (by norm_num)
    _=_ := by ring

theorem actual_fractional_many :
    ∃ C:ℝ,32≤C ∧ ∃ N:ℕ,256≤N ∧ ∀ n≥N,∀ d:ℕ,1≤d→∀ J:ℝ,0<J→feasible C n d J →
    ∀ b∈Icc (1/3:ℝ) (2/3),∀ P:Finset (Cube n),isAntichain P →
      regionFraction (comparableRegion P)≤Real.exp (-(Real.log 2/4)*n) →
    ∀ p:Cube n→Bool,∀ Q:Cube n→ℝ,degreeLE d Q→
      cubeL2 (fun x=>Q x-affine b (realizeScale n J) x)≤fractionalError*realizeRadius n d J →
    ∃ A1 A2:Finset (Cube n),isAntichain A2 ∧ incomparableFamilies A2 P ∧ Disjoint A1 A2 ∧ Disjoint A1 P ∧
      ∃ G:Finset (Cube n→Bool),
      Real.exp (fractionalCountConstant*realizeScale n J*(2:ℝ)^n)≤(G.card:ℝ) ∧
      (∀ω∈G,∀ x∉A1,ω x=false) ∧
      ∀ω∈G,Nonempty (FractionalCompletion (d:=d) P p Q A1 A2 ω) := by
  obtain ⟨C,hC,N1,hN1,hPart⟩:=actual_partial_realization fractionalError fractionalError_pos
  obtain ⟨N2,hN2,hParams⟩:=uniform_fractional_parameters
  refine ⟨C,hC,max N1 N2,hN1.trans (le_max_left _ _),?_⟩
  intro n hn d hd J hJ hF b hb P hP hReg p Q hQ hClose
  let s:=realizeScale n J
  let ε:=fractionalError*realizeRadius n d J
  have hn1:256≤n:=hN1.trans ((le_max_left _ _).trans hn)
  obtain ⟨hs,hs1,hsL,_,_,_,_,_,_⟩:=feasible_scale_bounds hC hn1 hd hJ hF
  have hD3:=feasible_cube_bound (by linarith : 1≤C) (by omega : 1≤n) hd hJ hF
  obtain ⟨D⟩:=hPart n ((le_max_left _ _).trans hn) d hd J hJ hF b hb
  obtain ⟨hResAll,hV,hMass⟩:=hParams n ((le_max_right _ _).trans hn) d hd hD3 J hJ hsL hs1
  have hRes:=hResAll P hReg
  have hε:0<ε:=mul_pos fractionalError_pos (realizeRadius_pos (by omega : 0<n) hJ)
  have hSmall:=fractional_radius_small (d:=d) (by omega : 0<n) hJ hs1
  have hSmall1:Real.sqrt (regionFraction (comparableRegion P))*(3:ℝ)^d ≤ s/128 := by
    have h:= (mul_le_mul_of_nonneg_right hRes (show 0≤(3:ℝ)^d by positivity)).trans hSmall
    linarith
  let A:=D.A\comparableRegion P
  have hEA:=freeEnergy_remove (A:=D.A) (P:=P) hs D.free_energy hSmall1
  have hV2:Real.sqrt ((lowIndex n (2*d)).card/(2:ℝ)^n)≤ε := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨hε.le,hV.trans (by nlinarith [sq_nonneg ε])⟩
  have hVsmall:Real.sqrt ((lowIndex n (2*d)).card/(2:ℝ)^n)*(3:ℝ)^d ≤ s/512 :=
    (mul_le_mul_of_nonneg_right hV2 (by positivity)).trans hSmall
  obtain ⟨A1,A2,hA,hDisj,hEA1,hEA2⟩:=split_free_energy A hs hEA hVsmall
  have hA1:A1⊆A:=fun x hx=>hA ▸ Finset.mem_union_left A2 hx
  have hA2:A2⊆A:=fun x hx=>hA ▸ Finset.mem_union_right A1 hx
  have hIncomp:=reserveFree_incomparable P D.A
  have hAA2:isAntichain A2:=fun x hx y hy hxy=>D.antichain x (Finset.mem_sdiff.mp (hA2 hx)).1 y (Finset.mem_sdiff.mp (hA2 hy)).1 hxy
  have hIncomp2:incomparableFamilies A2 P:=fun x hx y hy=>hIncomp x (hA2 hx) y hy
  have hIncomp1:Disjoint A1 P:=Finset.disjoint_left.mpr (fun x hx hy=>(hIncomp x (hA1 hx) x hy).1 le_rfl)
  let R:=reserveOverwrite P p D.H
  have hM (x:Cube n) (hx:x∈A1):fillingMargin≤R x ∧ R x≤1-fillingMargin := by
    unfold R
    rw [reserveOverwrite_outside P p D.H (Finset.mem_sdiff.mp (hA1 hx)).2]
    exact D.margin x (Finset.mem_sdiff.mp (hA1 hx)).1
  have hVd:((lowIndex n d).card:ℝ)/(2:ℝ)^n≤ε^2/2 := by
    have he:((lowIndex n d).card:ℝ)≤(lowIndex n (2*d)).card := by exact_mod_cast Finset.card_le_card (lowIndex_mono (by omega : d≤2*d))
    exact (div_le_div_of_nonneg_right he (by positivity)).trans hV
  have hMargin1:fillingMargin<1:=lt_of_le_of_lt fillingMargin_half (by norm_num)
  let G:=coinGood d A1 R ε
  have hCount:=coinGood_exponential_card A1 fillingMargin_pos hMargin1 hM hε hVd
    (B:=s/512*(2:ℝ)^n) (by positivity) (freeEnergy_card_lower A1 hEA1) hMass
  have hCeq:(fillingMargin/2)*(s/512*(2:ℝ)^n)=fractionalCountConstant*s*(2:ℝ)^n:=by unfold fractionalCountConstant;ring
  rw [hCeq] at hCount
  refine ⟨A1,A2,hAA2,hIncomp2,hDisj,hIncomp1,G,hCount,?_,?_⟩
  · intro ω hω x hx
    have hW:0<coinWeight A1 R ω:=(Finset.mem_filter.mp hω).2.1
    exact coinWeight_outside_false A1 R hW hx
  · intro ω hω
    have hCloseω:cubeL2 (project d (coinIncrement A1 R ω))≤ε:=(Finset.mem_filter.mp hω).2.2
    have he:4*ε≤fillingMargin*((s/512)*Real.sqrt (s/512)/(3:ℝ)^d) := by
      rw [←fractionalBall_identity (d:=d) (by omega : 0<n) hJ]
      change 4*(fractionalError*realizeRadius n d J)≤_
      have h:=mul_le_mul_of_nonneg_right fractionalError_ball (realizeRadius_pos (d:=d) (by omega : 0<n) hJ).le
      linarith
    exact fractional_completion_one hs D P p hP A1 A2 hA hDisj hEA2 Q hQ hClose hRes ω hCloseω he

end R572
