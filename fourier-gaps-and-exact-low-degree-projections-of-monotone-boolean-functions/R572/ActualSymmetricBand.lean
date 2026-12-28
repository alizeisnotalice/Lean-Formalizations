module
public import R572.ActualSymmetricLevels
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def symBand {n:ℕ} (l h:ℕ) (x:Cube n) : ℝ:=∑ j∈Finset.range (h+1),symLevel (l+j) x

theorem symBand_degree {n l h m:ℕ} (hm:l+h  ≤  m) : degreeLE m (symBand (n:=n) l h) := by
  unfold symBand
  apply degree_sum
  intro j hj
  apply degree_mono (d:=l+j) (by have :=Finset.mem_range.mp hj;omega)
  exact symLevel_degree

theorem symBand_sq {n l h:ℕ} (hm:l+h  ≤  n) :
    cubeMean (fun x:Cube n=>symBand l h x^2)=(h:ℝ)+1 := by
  unfold symBand
  simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
  rw [mean_sum]
  calc
    _ = ∑ i∈Finset.range (h+1),∑ j∈Finset.range (h+1),if i=j then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mean_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [symLevel_inner (by have :=Finset.mem_range.mp hi;omega) (by have :=Finset.mem_range.mp hj;omega)]
      simp
    _ = ∑ i∈Finset.range (h+1),(1:ℝ) := Finset.sum_congr rfl fun i hi=>by rw [Finset.sum_ite_eq]; simp [hi]
    _ = _ := by simp

theorem symBand_succ {n l h:ℕ} (x:Cube n) :
    symBand l (h+1) x=symBand l h x+symLevel (l+h+1) x := by
  unfold symBand
  rw [Finset.sum_range_succ]
  congr 2

theorem symBand_shift_lower {n l h m:ℕ} (a:Fin n→ℝ) (ha:∀ i,0  ≤  a i)
    (hEnd:l+h  ≤  m) (hm:m  ≤  n) :
    2*(h:ℝ)*(Real.sqrt (((l+1:ℕ):ℝ)*((n-m+1:ℕ):ℝ))/n)*(∑ i:Fin n,a i)  ≤ 
      cubeMean (fun x:Cube n=>symBand l h x^2*linearWalsh a x) := by
  induction h with
  | zero =>
    have hE : 0  ≤  cubeMean (fun x:Cube n=>symLevel l x*symLevel l x*linearWalsh a x) :=
      symLevel_shift_nonneg a ha
    simpa [symBand,pow_two] using hE
  | succ h ih =>
    have hh : l+h  ≤  m := by omega
    have hi:=ih hh
    let P:=symBand (n:=n) l h
    let Y:=symLevel (n:=n) (l+h+1)
    let E:=cubeMean (fun x=>P x*Y x*linearWalsh a x)
    have hE : Real.sqrt (((l+1:ℕ):ℝ)*((n-m+1:ℕ):ℝ))/n*(∑ i:Fin n,a i)  ≤  E := by
      have hk:0 < l+h+1 := by omega
      have hkn:l+h+1 ≤ n := by omega
      have hA : cubeMean (fun x:Cube n=>symLevel (l+h) x*Y x*linearWalsh a x) =
          Real.sqrt (((l+h+1:ℕ):ℝ)*((n-(l+h+1)+1:ℕ):ℝ))/n*(∑ i:Fin n,a i) := by
        unfold Y
        simpa only [Nat.add_sub_cancel] using symLevel_adjacent a hk hkn
      have hs : Real.sqrt (((l+1:ℕ):ℝ)*((n-m+1:ℕ):ℝ))  ≤ 
        Real.sqrt (((l+h+1:ℕ):ℝ)*((n-(l+h+1)+1:ℕ):ℝ)) := by
        apply Real.sqrt_le_sqrt
        exact mul_le_mul (by exact_mod_cast (show l+1  ≤  l+h+1 by omega))
          (by exact_mod_cast (show n-m+1  ≤  n-(l+h+1)+1 by omega)) (by positivity) (by positivity)
      have hsum : 0  ≤  ∑ i:Fin n,a i := Finset.sum_nonneg fun i _=>ha i
      calc
        _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hs (by positivity)) hsum
        _=_ := hA.symm
        _ ≤ E := by
          unfold E P symBand
          simp_rw [Finset.sum_mul]
          rw [mean_sum]
          exact Finset.single_le_sum
            (fun j hj=>symLevel_shift_nonneg a ha) (Finset.mem_range.mpr (by omega : h<h+1))
    have hY : 0  ≤  cubeMean (fun x=>Y x^2*linearWalsh a x) := by
      simp only [pow_two,Y]
      exact symLevel_shift_nonneg a ha
    have he : (fun x:Cube n=>symBand l (h+1) x^2*linearWalsh a x)=
        fun x=>P x^2*linearWalsh a x+Y x^2*linearWalsh a x+2*(P x*Y x*linearWalsh a x) := by
      funext x; rw [symBand_succ]; unfold P Y;ring
    rw [he,mean_add,mean_add,mean_smul]
    change _  ≤  cubeMean (fun x=>P x^2*linearWalsh a x)+cubeMean (fun x=>Y x^2*linearWalsh a x)+2*E
    rw [Nat.cast_succ]
    change _ ≤ cubeMean (fun x=>P x^2*linearWalsh a x)+cubeMean (fun x=>Y x^2*linearWalsh a x)+2*E
    have hi' : _ ≤ cubeMean (fun x=>P x^2*linearWalsh a x) := hi
    nlinarith only [hi',hE,hY]

theorem squareTotal {n m:ℕ} (g:Cube n→ℝ) (hg:∀ x,|g x|  ≤  1)
    (b:ℝ) (a:Fin n→ℝ) (ha:∀ i,0  ≤  a i)
    (hm:0 < m) (hmn:m ≤ n) (hProj:project (2*m) g=fun x=>b+linearWalsh a x)
    (h:ℕ) (hh:0 < h) (hhm:h ≤ m) :
    (∑ i:Fin n,a i)  ≤  (1-|b|)*(n:ℝ)*(h+1)/
      (2*h*Real.sqrt (((m-h+1:ℕ):ℝ)*((n-m+1:ℕ):ℝ))) := by
  let P:=symBand (n:=n) (m-h) h
  let D:=Real.sqrt (((m-h+1:ℕ):ℝ)*((n-m+1:ℕ):ℝ))
  have hD : 0 < D := by unfold D; positivity
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hH : 0 < (h:ℝ) := by positivity
  have hp:degreeLE m P := symBand_degree (by omega)
  have hsq:cubeMean (fun x=>P x^2)=(h:ℝ)+1 := symBand_sq (by omega)
  have h1 : 2*(h:ℝ)*(D/n)*(∑ i:Fin n,a i) ≤ cubeMean (fun x=>P x^2*linearWalsh a x) :=
    symBand_shift_lower a ha (by omega : m-h+h ≤ m) hmn
  have h2:=squareTest_abs g hg b a hProj hp
  rw [hsq] at h2
  have h3 := h1.trans ((le_abs_self _).trans h2)
  have h4:=mul_le_mul_of_nonneg_right h3 hn.le
  apply (le_div_iff₀ (show 0 < 2*(h:ℝ)*D by positivity)).mpr
  calc
    _ = (2*(h:ℝ)*(D/n)*(∑ i:Fin n,a i))*n := by field_simp <;> ring
    _  ≤  ((1-|b|)*((h:ℝ)+1))*n := h4
    _ = _ := by ring

theorem actual_lemma_squares (n m:ℕ) (hm:1 ≤ m) (hmn:m ≤ n) (g:Cube n→ℝ) (hg:∀ x,  |g x|  ≤  1)
    (b:ℝ) (a:Fin n→ℝ) (ha:∀ i, 0 < a i) (hord:Antitone a)
    (hProj:project (2*m) g=fun x=>b+linearWalsh a x) :
    (∑ i∈Finset.univ.filter (fun i:Fin n=>m ≤ i.val+1),a i^2) ≤ (1-|b|)^2/m ∧
    ∀ h:ℕ,1 ≤ h→h ≤ m→(∑ i:Fin n,a i) ≤ (1-|b|)*(n:ℝ)*(h+1)/
      (2*h*Real.sqrt (((m-h+1:ℕ):ℝ)*((n-m+1:ℕ):ℝ))) := by
  exact ⟨squareTail g hg b a ha hord (by omega) hmn hProj,
    fun h hh hhm=>squareTotal g hg b a (fun i=>(ha i).le) (by omega) hmn hProj h (by omega) hhm⟩
end R572
