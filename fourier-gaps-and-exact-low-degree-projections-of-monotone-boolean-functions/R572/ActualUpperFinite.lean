module
public import R572.ActualBiasDual
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem project_lower_of_eq {n d k:ℕ} {f G:Cube n→ℝ} (hk:k ≤ d) (h:project d f=G)
    (hG:degreeLE k G) : project k f=G := by
  apply coeff_unique
  intro S
  rw [coeff_project]
  by_cases hs:S.card ≤ k
  · have he:=coeff_project d f S
    rw [h,if_pos (hs.trans hk)] at he
    simp [hs,←he]
  · simp [hs,(degreeLE_iff_coeff _).mp hG S (by omega)]

theorem prefix_fin_card {n m:ℕ} (hm:m ≤ n) :
    (Finset.univ.filter (fun i:Fin n=>i.val < m)).card=m := by
  by_cases he:m=n
  · subst m;simp [Fin.isLt]
  · let i:Fin n:=⟨m,by omega⟩
    have h : Finset.univ.filter (fun j:Fin n=>j.val < m)=Finset.Iio i := by
      ext j;simp [i,Fin.lt_def]
    rw [h];simp [i]

theorem prefix_tail_sums {n m:ℕ} (a:Fin (n+1)→ℝ) (hm:0 < m) (hmn:m ≤ n+1) :
    (∑ i∈Finset.univ.filter (fun i:Fin (n+1)=>i.val < m),a i)
      =a 0+∑ i∈Finset.univ.filter (fun i:Fin n=>i.val+1 < m),a i.succ := by
  rw [Finset.sum_filter,Fin.sum_univ_succ,Finset.sum_filter]
  simp [hm]

theorem head_energy_split {n m:ℕ} (a:Fin (n+1)→ℝ) :
    (∑ i:Fin (n+1),a i^2)=a 0^2+
      (∑ i∈Finset.univ.filter (fun i:Fin n=>i.val+1 < m),a i.succ^2)+
      (∑ i∈Finset.univ.filter (fun i:Fin n=>m ≤ i.val+1),a i.succ^2) := by
  rw [Fin.sum_univ_succ,Finset.sum_filter,Finset.sum_filter]
  have h : (∑ i:Fin n,a i.succ^2)=
      (∑ i:Fin n,if i.val+1 < m then a i.succ^2 else 0)+
      (∑ i:Fin n,if m ≤ i.val+1 then a i.succ^2 else 0) := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi;by_cases hh:i.val+1 < m <;> simp [hh,show m ≤ i.val+1 ↔ ¬i.val+1 < m by omega]
  linarith

theorem omit_zero_sum {n:ℕ} (a:Fin (n+1)→ℝ) :
    (∑ i∈Finset.univ.erase 0,a i)=∑ j:Fin n,a j.succ := by
  have h:=Fin.sum_univ_succ a
  have h' := Finset.sum_erase_add (s:=Finset.univ) a (Finset.mem_univ (0:Fin (n+1)))
  linarith

theorem actual_upper_sorted {n d m:ℕ} (hn:0 < n) (hd:5 ≤ d) (hdn:d < n+1)
    (hm:m=(d-1)/2) {f:BoolFunction (n+1)} (hf:Monotone f) (hAll:dependsAll f)
    (hg:gap f d) (hOrd:Antitone (influence f)) (hBias:0 ≤ cubeMean (signReal f))
    (h:ℕ) (hh:1 ≤ h) (hhm:h ≤ m) :
    (d:ℝ)*(1-1/(m:ℝ))  ≤  (n:ℝ)*(h+1)/
       (2*h*Real.sqrt (((m-h+1:ℕ):ℝ)*((n-m+1:ℕ):ℝ))) := by
  let a:=influence f
  let b:=cubeMean (signReal f)
  let e:=1-b-a 0
  let g:Cube n→ℝ:=fun x=>signReal f (Fin.cons true x)
  have hm2:2 ≤ m := by omega
  have hmn:m ≤ n := by omega
  have hmd:2*m ≤ d-1 := by omega
  have ha:∀ i,0 < a i := (dependsAll_iff_pos f).mp hAll
  have hsg:∀ x, |g x|  ≤  1 := fun x=> (signReal_abs f _).le
  have hProj' : project (d-1) g=fun x=>b+a 0+linearWalsh (fun i:Fin n=>a i.succ) x :=
    affine_headPositive hf (by omega) hg
  have hProj : project (2*m) g=fun x=>b+a 0+linearWalsh (fun i:Fin n=>a i.succ) x :=
    project_lower_of_eq hmd hProj' (degree_mono (by omega) (degree_affineWalsh _ _))
  have hAS:Antitone (fun i:Fin n=>a i.succ) := fun i j hij=>hOrd (Fin.succ_le_succ_iff.mpr hij)
  obtain ⟨hTail,hTotal⟩:=actual_lemma_squares n m (by omega) hmn g hsg (b+a 0) _ (fun i=>ha i.succ) hAS hProj
  have hAbs : |b+a 0|=b+a 0 := abs_of_nonneg (by linarith [hBias,(ha 0).le])
  rw [hAbs] at hTail hTotal
  have hbnd : b+a 0 ≤ 1 := by
    have hBnd:=bounded_conditional_sum hf hg ({0}:Finset (Fin (n+1))) (by simp;omega)
    simpa [a,b] using hBnd
  have he0:0 ≤ e := by unfold e;linarith
  have he1:e ≤ 1 := by unfold e b a;linarith [hBias,(ha 0).le]
  have hsum:0 < ∑ i:Fin n,a i.succ := by
    have hi:Fin n:=⟨0,hn⟩
    exact (ha hi.succ).trans_le (Finset.single_le_sum (s:=Finset.univ) (fun i _=>(ha i.succ).le) (Finset.mem_univ hi))
  have hepos:0 < e := by
    by_contra! hE
    have hE0:e=0:=le_antisymm hE he0
    have H:=hTotal h hh hhm
    have he':1-(b+a 0)=e := by unfold e;ring
    rw [he',hE0] at H
    simp at H
    linarith
  have hp:=bounded_conditional_sum hf hg (Finset.univ.filter (fun i:Fin (n+1)=>i.val < m))
    (by rw [prefix_fin_card (by omega)];omega)
  change b+_ ≤ 1 at hp
  rw [prefix_tail_sums a (by omega) (by omega)] at hp
  have hMiddle : (∑ i∈Finset.univ.filter (fun i:Fin n=>i.val+1 < m),a i.succ^2) ≤ a 0*e := by
    have hbound : (∑ i∈Finset.univ.filter (fun i:Fin n=>i.val+1 < m),a i.succ) ≤ e := by unfold e;linarith
    calc _ ≤ ∑ i∈Finset.univ.filter (fun i:Fin n=>i.val+1 < m),a 0*a i.succ := by
          apply Finset.sum_le_sum
          intro i hi
          have hle:a i.succ ≤ a 0 := hOrd (Fin.zero_le _)
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right hle (ha _).le
      _=a 0*(∑ i∈Finset.univ.filter (fun i:Fin n=>i.val+1 < m),a i.succ) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hbound (ha 0).le
  have hHi:=highMass_eq hf (by omega : 1 ≤ d) hg
  change highMass f d=1-b^2-∑ i:Fin (n+1),a i^2 at hHi
  rw [head_energy_split (m:=m)] at hHi
  have he':1-(b+a 0)=e := by unfold e;ring
  rw [he'] at hTail hTotal
  have hV : e*(1-1/(m:ℝ)) ≤ highMass f d := by
    have hmul : 0 ≤ e*b := mul_nonneg he0 hBias
    have hmul' : 0 ≤ b*a 0 := mul_nonneg hBias (ha 0).le
    have hErr : e^2/(m:ℝ) ≤ e/m := div_le_div_of_nonneg_right (by nlinarith [mul_nonneg he0 (sub_nonneg.mpr he1)]) (by positivity)
    have hAlgebra : 1-b^2-a 0^2-a 0*e-e^2/(m:ℝ)=e*(1+b)+2*b*a 0-e^2/m := by
      unfold e;ring
    calc e*(1-1/(m:ℝ)) = e-e/m := by ring
      _ ≤ e*(1+b)+2*b*a 0-e^2/m := by nlinarith only [hmul,hmul',hErr]
      _ ≤ highMass f d := by rw [←hAlgebra];linarith
  have hVd:=highMass_influence_omit (f:=f) (d:=d) (0:Fin (n+1))
  rw [omit_zero_sum] at hVd
  have HU:=hTotal h hh hhm
  have hD : 0 <  (2:ℝ)*h*Real.sqrt (((m-h+1:ℕ):ℝ)*((n-m+1:ℕ):ℝ)) := by
    have : 0 < (h:ℝ) := by exact_mod_cast (show 0 < h by omega)
    positivity
  have hChain : e*((d:ℝ)*(1-1/(m:ℝ))) ≤ e*((n:ℝ)*(h+1)/
       (2*h*Real.sqrt (((m-h+1:ℕ):ℝ)*((n-m+1:ℕ):ℝ)))) := by
    calc _=(d:ℝ)*(e*(1-1/(m:ℝ))) := by ring
      _ ≤ (d:ℝ)*highMass f d := mul_le_mul_of_nonneg_left hV (by positivity)
      _ ≤ ∑ i:Fin n,a i.succ := hVd
      _ ≤ _ := by convert HU using 1;ring
  exact le_of_mul_le_mul_left hChain hepos

theorem actual_gap_finite_upper {n d:ℕ} (hn:0 < n) (hd:5 ≤ d) (hw:gapWitness (n+1) d)
    (h:ℕ) (hh:1 ≤ h) (hhm:h ≤ (d-1)/2) :
    (d:ℝ)*(1-1/(((d-1)/2:ℕ):ℝ))  ≤  (n:ℝ)*(h+1)/
      (2*h*Real.sqrt (((((d-1)/2)-h+1:ℕ):ℝ)*((n-(d-1)/2+1:ℕ):ℝ))) := by
  obtain ⟨f,hf,hAll,hg,hOrd,hBias⟩:=exists_sorted_nonnegative_bias hw
  exact actual_upper_sorted hn hd (gap_lt_dim (by omega) hf hAll hg) rfl hf hAll hg hOrd hBias h hh hhm
end R572
