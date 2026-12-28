module
public import R572.ActualFiniteProbability
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def layerVertex (n r:ℕ) : Cube n := fun i=>decide (i.val < r)
def layerInBand (n:ℕ) (s:ℝ) (r:ℕ) : Prop := |(r:ℝ)-(n:ℝ)/2| ≤ centralWidth s

theorem weight_layerVertex {n r:ℕ} (hr:r ≤ n) : weight (layerVertex n r)=r := by
  unfold weight layerVertex
  simp only [decide_eq_true_eq]
  exact prefix_fin_card hr

theorem layerVertex_memBand {n r:ℕ} {s:ℝ} (hr:r ≤ n) :
    layerVertex n r∈centralBand n s↔layerInBand n s r := by
  change |(weight (layerVertex n r):ℝ)-(n:ℝ)/2| ≤ centralWidth s↔_
  rw [weight_layerVertex hr];rfl

theorem layerInBand_interval {n:ℕ} {s:ℝ} {a r b:ℕ} (ha:layerInBand n s a) (hb:layerInBand n s b)
    (har:a ≤ r) (hrb:r ≤ b) : layerInBand n s r := by
  unfold layerInBand at *
  have h1 : (a:ℝ) ≤ r := by exact_mod_cast har
  have h2 : (r:ℝ) ≤ b := by exact_mod_cast hrb
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1],by linarith [(abs_le.mp hb).2]⟩

theorem exists_band_endpoints {n:ℕ} {s:ℝ} (hN:4 ≤ n) (hs:0 < s) (hW:1 ≤ centralWidth s)
    (hWn:centralWidth s ≤ (n:ℝ)/6) :
    ∃ l u:ℕ,1 ≤ l ∧ l ≤ u ∧ u < n ∧
      ∀ r:ℕ,r ≤ n → (layerInBand n s r↔l ≤ r∧r ≤ u) := by
  let B:Finset ℕ:= (Finset.range (n+1)).filter (layerInBand n s)
  have hBn:B.Nonempty := by
    refine ⟨n/2,?_⟩
    have h1:(2:ℝ)*(n/2:ℕ) ≤ n := by exact_mod_cast (show 2*(n/2) ≤ n by omega)
    have h2:(n:ℝ) ≤ 2*(n/2:ℕ)+1 := by exact_mod_cast (show n ≤ 2*(n/2)+1 by omega)
    have hB:layerInBand n s (n/2) := abs_le.mpr ⟨by linarith,by linarith⟩
    simp [B,hB,show n/2 < n+1 by omega]
  let l:=B.min' hBn
  let u:=B.max' hBn
  have hl:l∈B := Finset.min'_mem _ _
  have hu:u∈B := Finset.max'_mem _ _
  have hlB:layerInBand n s l := (Finset.mem_filter.mp hl).2
  have huB:layerInBand n s u := (Finset.mem_filter.mp hu).2
  have hlP : (l:ℝ) ≥ (n:ℝ)/3 := by linarith [(abs_le.mp hlB).1]
  have huP : (u:ℝ) ≤ (2:ℝ)*n/3 := by linarith [(abs_le.mp huB).2]
  have hnR:4 ≤ (n:ℝ) := by exact_mod_cast hN
  have hl1:1 ≤ l := by exact_mod_cast (show 1 ≤ (l:ℝ) by linarith)
  have hun:u < n := by exact_mod_cast (show (u:ℝ)<n by linarith)
  refine ⟨l,u,hl1,Finset.min'_le B u hu,hun,?_⟩
  intro r hr
  constructor
  · intro hrB
    have H:r∈B := by simp [B,hrB,show r < n+1 by omega]
    exact ⟨Finset.min'_le B r H,Finset.le_max' B r H⟩
  · rintro ⟨hlr,hru⟩
    exact layerInBand_interval hlB huB hlr hru

def layerProfile {n:ℕ} (g:Cube n → ℝ) (r:ℕ) : ℝ:=g (layerVertex n r)
theorem layerProfile_eq {n:ℕ} {g:Cube n → ℝ} (hg:invariantPerm g) (x:Cube n) :
    layerProfile g (weight x)=g x :=
  invariantPerm_weight hg (weight_layerVertex (R274.hammingWeight_le x))
theorem layerProfile_range {n d r:ℕ} {s b:ℝ} {g:Cube n → ℝ} (hg:LegalBand d b s g)
    (hr:r ≤ n) (hB:layerInBand n s r) : layerProfile g r∈Icc (1/4:ℝ) (3/4) :=
  hg.range_band _ ((layerVertex_memBand hr).mpr hB)

theorem layerProfile_slope {n d r:ℕ} {s b:ℝ} {g:Cube n → ℝ} (hg:LegalBand d b s g)
    (hr:r < n) (hB:layerInBand n s r) (hB':layerInBand n s (r+1)) :
    (9/10:ℝ)*s ≤ layerProfile g (r+1)-layerProfile g r ∧
      layerProfile g (r+1)-layerProfile g r ≤ (11/10:ℝ)*s := by
  exact hg.slope _ ((layerVertex_memBand hr.le).mpr hB) _
    ((layerVertex_memBand (by omega : r+1 ≤ n)).mpr hB') (by rw [weight_layerVertex (by omega : r+1 ≤ n),weight_layerVertex hr.le])

def hazardHeight (v:ℝ) : ℝ := -Real.log (1-v)
theorem hazardHeight_bounds {v:ℝ} (hv:v∈Icc (1/4:ℝ) (3/4)) :
    1/4 ≤ hazardHeight v ∧ hazardHeight v ≤ 2 := by
  have hpos:0 < 1-v := by linarith [hv.2]
  have h1:=Real.log_le_sub_one_of_pos hpos
  have h2:Real.log (1/4:ℝ) ≤ Real.log (1-v) :=
    Real.log_le_log (by norm_num) (by linarith [hv.2])
  have h3:-(Real.log (1/4:ℝ)) ≤ 2 := by
    rw [←Real.log_inv]
    have he:Real.exp 2 ≥ 4 := by
      have H:=Real.add_one_le_exp (1:ℝ)
      have H2:=pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : (2:ℝ) ≤ Real.exp 1) 2
      rw [←Real.exp_natCast_mul] at H2;norm_num at H2;exact H2
    have he':(1/4:ℝ)⁻¹ ≤ Real.exp 2 := by norm_num;exact he
    have H:=Real.log_le_log (by norm_num : 0 < (1/4:ℝ)⁻¹) he'
    rwa [Real.log_exp] at H
  unfold hazardHeight;constructor <;> linarith [hv.1]
theorem hazardHeight_difference {v w:ℝ} (hv:v∈Icc (1/4:ℝ) (3/4)) (hw:w∈Icc (1/4:ℝ) (3/4)) (hvw:v ≤ w) :
    (4/3:ℝ)*(w-v) ≤ hazardHeight w-hazardHeight v ∧
      hazardHeight w-hazardHeight v ≤ 4*(w-v) := by
  have hvp:0 < 1-v := by linarith [hv.2]
  have hwp:0 < 1-w := by linarith [hw.2]
  have h1 := Real.log_le_sub_one_of_pos (div_pos hwp hvp)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hvp hwp)
  rw [Real.log_div hwp.ne' hvp.ne'] at h1
  rw [Real.log_div hvp.ne' hwp.ne'] at h2
  have hh1:1-(1-w)/(1-v)=(w-v)/(1-v) := by field_simp;ring
  have hh2:(1-v)/(1-w)-1=(w-v)/(1-w) := by field_simp;ring
  unfold hazardHeight
  constructor
  · calc _ ≤ (w-v)/(1-v) := by
          apply (le_div_iff₀ hvp).mpr
          nlinarith [mul_nonneg (sub_nonneg.mpr hv.1) (sub_nonneg.mpr hvw)]
      _=1-(1-w)/(1-v) := hh1.symm
      _ ≤ _ := by linarith
  · calc _ ≤ (1-v)/(1-w)-1 := by linarith
      _=(w-v)/(1-w) := hh2
      _ ≤ _ := by
        apply (div_le_iff₀ hwp).mpr
        nlinarith [mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hvw)]

theorem hazardHeight_exp {v:ℝ} (hv:v∈Icc (1/4:ℝ) (3/4)) :
    Real.exp (-hazardHeight v)=1-v := by unfold hazardHeight;rw [neg_neg,Real.exp_log (by linarith [hv.2])]

end R572
