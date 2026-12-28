module
public import R572.ActualFractionalParameters
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem cubeL2_sub_comm {n:ℕ} (f g:Cube n→ℝ) :
    cubeL2 (fun x=>f x-g x)=cubeL2 (fun x=>g x-f x) := by
  have he:(fun x=>f x-g x)=fun x=> -(g x-f x) := by funext x;ring
  rw [he,cubeL2_neg]

theorem degree_sub {n d:ℕ} {f g:Cube n→ℝ} (hf:degreeLE d f) (hg:degreeLE d g) :
    degreeLE d (fun x=>f x-g x) := by unfold degreeLE at *;rw [project_sub,hf,hg]

theorem freeEnergy_card_lower {n d:ℕ} (A:Finset (Cube n)) {s:ℝ}
    (hE:∀f:Cube n→ℝ,degreeLE d f→s/512*cubeMean (fun x=>f x^2)≤freeEnergy A f) :
    s/512*(2:ℝ)^n≤(A.card:ℝ) := by
  have h:=hE (fun _=>1) (degree_const 1)
  simp only [one_pow,mean_const, mul_one,freeEnergy_const,regionFraction] at h
  exact (le_div_iff₀ (by positivity : (0:ℝ)<2^n)).mp h

structure FractionalCompletion {n d:ℕ} (P:Finset (Cube n)) (p:Cube n→Bool) (Q:Cube n→ℝ)
    (A1 A2:Finset (Cube n)) (ω:Cube n→Bool) where
  F : Cube n→ℝ
  projection : project d F=Q
  monotone : Monotone F
  range : ∀x,F x∈Icc (0:ℝ) 1
  preset : ∀x∈P,F x=boolVal (p x)
  lower : ∀x,∀y∈P,x<y→F x=0
  upper : ∀x,∀y∈P,y<x→F x=1
  fixed : ∀x∈A1,F x=boolVal (ω x)
  boolean_outside : ∀x∉A2∪P,F x=0∨F x=1
  fillable : freelyFillable F A2

theorem fractional_completion_one {n d:ℕ} {b s ε:ℝ}
    (hs:0<s) (hD:PartialRealizationData n d b s ε)
    (P:Finset (Cube n)) (p:Cube n→Bool) (hP:isAntichain P)
    (A1 A2:Finset (Cube n)) (hA:A1∪A2=hD.A\comparableRegion P) (hDisj:Disjoint A1 A2)
    (hEnergy:∀f:Cube n→ℝ,degreeLE d f→s/512*cubeMean (fun x=>f x^2)≤freeEnergy A2 f)
    (Q:Cube n→ℝ) (hQ:degreeLE d Q) (hClose:cubeL2 (fun x=>Q x-affine b s x)≤ε)
    (hRes:Real.sqrt (regionFraction (comparableRegion P))≤ε)
    (ω:Cube n→Bool) (hω:cubeL2 (project d (coinIncrement A1 (reserveOverwrite P p hD.H) ω))≤ε)
    (hε:4*ε≤fillingMargin*((s/512)*Real.sqrt (s/512)/(3:ℝ)^d)) :
    Nonempty (FractionalCompletion (d:=d) P p Q A1 A2 ω) := by
  let A:=hD.A\comparableRegion P
  have hAu:A1∪A2=A:=hA
  let R:=reserveOverwrite P p hD.H
  let E:=coinIncrement A1 R ω
  let B:=fun x=>R x+E x
  have hA1:A1⊆A:=fun x hx=>by rw [←hAu];exact Finset.mem_union_left _ hx
  have hA2:A2⊆A:=fun x hx=>by rw [←hAu];exact Finset.mem_union_right _ hx
  have hOutside (x:Cube n) (hx:x∈comparableRegion P): x∉A1 ∧ x∉A2 :=
    ⟨fun h=>(Finset.mem_sdiff.mp (hA1 h)).2 hx,fun h=>(Finset.mem_sdiff.mp (hA2 h)).2 hx⟩
  have hRangeR:∀x,R x∈Icc (0:ℝ) 1:=reserveOverwrite_range P p hD.range
  have hMargin (x:Cube n) (hx:x∈A):fillingMargin≤R x∧R x≤1-fillingMargin := by
    unfold R
    rw [reserveOverwrite_outside P p hD.H (Finset.mem_sdiff.mp hx).2]
    exact hD.margin x (Finset.mem_sdiff.mp hx).1
  have hFill:=reserveOverwrite_fillable hP p hD.range hD.fillable
  have hBR (x:Cube n) (hx:x∉A1):B x=R x := by simp [B,E,coinIncrement,hx]
  have hB1 (x:Cube n) (hx:x∈A1):B x=boolVal (ω x) := by unfold B E coinIncrement;rw [if_pos hx];ring
  have hB2 (x:Cube n) (hx:x∈A2):B x=R x:=hBR x (fun h=>(Finset.disjoint_left.mp hDisj h hx))
  have hQErr:cubeL2 (fun x=>Q x-project d B x)≤4*ε := by
    have hProj:project d B=fun x=>project d R x+project d E x:=project_add R E
    have hRerr:= (projection_L2_contraction (d:=d) (fun x=>R x-hD.H x)).trans ((reserveOverwrite_L2 P p hD.range).trans hRes)
    rw [project_sub] at hRerr
    have hRerr':cubeL2 (fun x=>project d hD.H x-project d R x)≤ε := by rw [cubeL2_sub_comm];exact hRerr
    have hHerr':cubeL2 (fun x=>affine b s x-project d hD.H x)≤ε := by rw [cubeL2_sub_comm];exact hD.approximation
    rw [hProj]
    let u1:=fun x=>Q x-affine b s x
    let u2:=fun x=>affine b s x-project d hD.H x
    let u3:=fun x=>project d hD.H x-project d R x
    let u4:=fun x=> -project d E x
    have he:(fun x=>Q x-(project d R x+project d E x))=fun x=>((u1 x+u2 x)+u3 x)+u4 x := by
      funext x;unfold u1 u2 u3 u4;ring
    rw [he]
    have h4:cubeL2 u4≤ε := by unfold u4;rw [cubeL2_neg];exact hω
    have hT1:=cubeL2_triangle u1 u2
    have hT2:=cubeL2_triangle (fun x=>u1 x+u2 x) u3
    have hT3:=cubeL2_triangle (fun x=>u1 x+u2 x+u3 x) u4
    change cubeL2 u1≤ε at hClose
    change cubeL2 u2≤ε at hHerr'
    change cubeL2 u3≤ε at hRerr'
    linarith
  let v:=fun x=>Q x-project d B x
  have hv:degreeLE d v:=degree_sub hQ (degree_project d B)
  obtain ⟨u,hu,hProj⟩:=convex_projection_ball A2 fillingMargin_pos hs hEnergy v hv (hQErr.trans hε)
  obtain ⟨hU,hU0⟩:=(freeBox_mem A2 fillingMargin u).mp hu
  let F:=fun x=>B x+u x
  have hOutside2 (x:Cube n) (hx:x∉A2):F x=B x := by simp [F,hU0 x hx]
  have hF1 (x:Cube n) (hx:x∈A1):F x=boolVal (ω x) := by
    rw [hOutside2 x (fun h=>Finset.disjoint_left.mp hDisj hx h),hB1 x hx]
  have hFout (x:Cube n) (hx:x∉A):F x=R x:=by
    rw [hOutside2 x (fun h=>hx (hA2 h)),hBR x (fun h=>hx (hA1 h))]
  have hFR:∀x,F x∈Icc (0:ℝ) 1 := by
    intro x
    by_cases hx:x∈A
    · have hx':x∈A1∨x∈A2:=Finset.mem_union.mp (hA.symm ▸ hx)
      rcases hx' with h|h
      · rw [hF1 x h];cases ω x <;> norm_num [boolVal]
      · unfold F
        rw [hB2 x h]
        have hM:=hMargin x hx
        have h:=abs_le.mp (hU x h)
        constructor <;> linarith
    · rw [hFout x hx];exact hRangeR x
  have hMono:Monotone F := hFill F (fun x _=>hFR x) hFout
  have hFF:freelyFillable F A2 := by
    intro G hG hGout
    apply hFill G
    · intro x hx
      by_cases h:x∈A2
      · exact hG x h
      · rw [hGout x h];exact hFR x
    · intro x hx
      rw [hGout x (fun h=>hx (hA2 h)),hFout x hx]
  have hPres (x:Cube n) (hx:x∈comparableRegion P):F x=R x := hFout x (fun h=>(Finset.mem_sdiff.mp h).2 hx)
  refine ⟨⟨F,?_,hMono,hFR,?_,?_,?_,hF1,?_,hFF⟩⟩
  · change project d (B+u)=Q
    rw [project_add,hProj]
    funext x;unfold v;change project d B x+(Q x-project d B x)=Q x;ring
  · intro x hx
    rw [hPres x ((mem_comparableRegion P x).mpr ⟨x,hx,Or.inl le_rfl⟩)]
    exact reserveOverwrite_preset P p hD.H hx
  · intro x y hy h
    rw [hPres x ((mem_comparableRegion P x).mpr ⟨y,hy,Or.inl h.le⟩)]
    exact reserveOverwrite_lower hP p hD.H hy h
  · intro x y hy h
    rw [hPres x ((mem_comparableRegion P x).mpr ⟨y,hy,Or.inr h.le⟩)]
    exact reserveOverwrite_upper hP p hD.H hy h
  · intro x hx
    have h2:x∉A2:=fun h=>hx (Finset.mem_union_left _ h)
    by_cases h1:x∈A1
    · rw [hF1 x h1];cases ω x <;> simp [boolVal]
    · have h:x∉A := by rw [←hAu];exact fun h=>(Finset.mem_union.mp h).elim h1 h2
      rw [hFout x h]
      exact reserveOverwrite_boolean_outside p hD.boolean_outside h

end R572
