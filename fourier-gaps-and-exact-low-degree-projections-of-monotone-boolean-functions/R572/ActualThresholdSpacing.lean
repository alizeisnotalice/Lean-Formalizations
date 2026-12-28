module
public import R572.ActualThresholdProfile
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

def labelMass (K r:ℕ) : ℝ := r.choose K
def labelHeight {n:ℕ} (g:Cube n→ℝ) (r:ℕ) : ℝ:=hazardHeight (layerProfile g r)
def labelCenter {n:ℕ} (K:ℕ) (g:Cube n→ℝ) (r:ℕ) : ℝ:=labelHeight g r/labelMass K r

theorem labelMass_pos {K r:ℕ} (h:K ≤ r) : 0 < labelMass K r := by unfold labelMass;exact_mod_cast Nat.choose_pos h
theorem labelMass_ratio {K r:ℕ} (h:K ≤ r) :
    labelMass K (r+1)/labelMass K r-1=(K:ℝ)/((r+1-K:ℕ):ℝ) := by
  have h₀:=labelMass_pos h
  have h₁:=labelMass_pos (show K ≤ r+1 by omega)
  have hD:0 < ((r+1-K:ℕ):ℝ) := by exact_mod_cast (show 0 < r+1-K by omega)
  have he:=Nat.choose_mul_succ_eq r K
  have he' : labelMass K r*((r:ℝ)+1)=labelMass K (r+1)*((r+1-K:ℕ):ℝ) := by
    unfold labelMass;exact_mod_cast he
  have hD' : ((r+1-K:ℕ):ℝ)=(r:ℝ)+1-K := by rw [Nat.cast_sub (by omega : K ≤ r+1)];push_cast <;> rfl
  field_simp
  calc _=labelMass K (r+1)*((r+1-K:ℕ):ℝ)-labelMass K r*((r+1-K:ℕ):ℝ) := by ring
    _=labelMass K r*((r:ℝ)+1)-labelMass K r*((r+1-K:ℕ):ℝ) := by rw [←he']
    _=_ := by rw [hD'];ring

theorem band_labelMass_bounds {n K r:ℕ} (hN:4 ≤ n) {s:ℝ} (hs:0 < s) (hs1:s ≤ 1)
    (hK:(K:ℝ) ≤ (n:ℝ)*s/16) (hW:centralWidth s ≤ (n:ℝ)/6) (hB:layerInBand n s r) :
    K ≤ r ∧ 1 ≤ labelMass K (r+1)/labelMass K r ∧
      labelMass K (r+1)/labelMass K r ≤ 1+s/4 := by
  have hR:(r:ℝ) ≥ (n:ℝ)/3 := by
    change |(r:ℝ)-n/2| ≤ centralWidth s at hB
    linarith [(abs_le.mp hB).1]
  have hNn:0 ≤ (n:ℝ) := by positivity
  have hK' : (K:ℝ) ≤ (n:ℝ)/16 := by nlinarith [mul_le_mul_of_nonneg_left hs1 hNn]
  have hKr:K ≤ r := by exact_mod_cast (show (K:ℝ) ≤ r by linarith)
  have hRatio:=labelMass_ratio hKr
  have hR' : 0 ≤ (K:ℝ)/((r+1-K:ℕ):ℝ) := by positivity
  have hDen : (n:ℝ)/4 ≤ ((r+1-K:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : K ≤ r+1)];push_cast;linarith
  have hDenPos:0 < ((r+1-K:ℕ):ℝ) := by exact_mod_cast (show 0 < r+1-K by omega)
  have hR'' : (K:ℝ)/((r+1-K:ℕ):ℝ) ≤ s/4 := by
    apply (div_le_iff₀ hDenPos).mpr
    have hh:=mul_le_mul_of_nonneg_left hDen (show 0 ≤ s/4 by positivity)
    nlinarith only [hK,hh]
  exact ⟨hKr,by linarith,by linarith⟩

theorem labelCenter_spacing {n d K r:ℕ} (hN:4 ≤ n) {s b:ℝ} {g:Cube n→ℝ} (hg:LegalBand d b s g)
    (hs:0 < s) (hs1:s ≤ 1) (hK:(K:ℝ) ≤ (n:ℝ)*s/16) (hW:centralWidth s ≤ (n:ℝ)/6)
    (hr:r < n) (hB:layerInBand n s r) (hB':layerInBand n s (r+1)) :
    s/2 ≤ labelMass K r*(labelCenter K g (r+1)-labelCenter K g r) ∧
      labelMass K r*(labelCenter K g (r+1)-labelCenter K g r) ≤ 5*s := by
  obtain ⟨hKr,hRlo,hRhi⟩:=band_labelMass_bounds hN hs hs1 hK hW hB
  have hMr:=labelMass_pos hKr
  have hMr':=labelMass_pos (show K ≤ r+1 by omega)
  let R:=labelMass K (r+1)/labelMass K r
  let H:=labelHeight g r
  let H':=labelHeight g (r+1)
  let A:=labelMass K r*(labelCenter K g (r+1)-labelCenter K g r)
  have hR : 0 < R := by change 1 ≤ R at hRlo;linarith
  have hH : 1/4 ≤ H ∧ H ≤ 2 := hazardHeight_bounds (layerProfile_range hg hr.le hB)
  have hSl:=layerProfile_slope hg hr hB hB'
  have hMon:layerProfile g r ≤ layerProfile g (r+1) := by linarith [hSl.1]
  have hDif:=hazardHeight_difference (layerProfile_range hg hr.le hB) (layerProfile_range hg (by omega) hB') hMon
  have hDlo:(6/5:ℝ)*s ≤ H'-H := by unfold H' H labelHeight;linarith [hDif.1,hSl.1]
  have hDhi:H'-H ≤ (22/5:ℝ)*s := by unfold H' H labelHeight;linarith [hDif.2,hSl.2]
  have hEq:R*A=H'-H-H*(R-1) := by unfold R A H H' labelCenter;field_simp <;> ring
  change 1 ≤ R at hRlo
  change R ≤ 1+s/4 at hRhi
  have hR0:0 ≤ R-1 := by linarith
  have hProd : H*(R-1) ≤ 2*(s/4) := mul_le_mul hH.2 (by linarith) hR0 (by norm_num)
  have hProd0:0 ≤ H*(R-1) := mul_nonneg (by linarith [hH.1]) hR0
  have hProdR : R*(s/2) ≤ (1+s/4)*(s/2) := mul_le_mul_of_nonneg_right hRhi (by positivity)
  have hSS:s^2 ≤ s := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  change s/2 ≤ A ∧ A ≤ 5*s
  constructor
  · apply le_of_mul_le_mul_left _ hR
    nlinarith only [hEq,hDlo,hProd,hProdR,hSS]
  · apply le_of_mul_le_mul_left _ hR
    have hR5:5*s ≤ R*(5*s) := by nlinarith [mul_nonneg (sub_nonneg.mpr hRlo) hs.le]
    nlinarith only [hEq,hDhi,hProd0,hR5,hs]

def layerThreshold {n:ℕ} (K l u:ℕ) (s:ℝ) (g:Cube n→ℝ) (j:ℕ) : ℝ :=
  if j < l then labelCenter K g l - s/(4*labelMass K l)
  else if j < u then (labelCenter K g j+labelCenter K g (j+1))/2
  else labelCenter K g u + s/(4*labelMass K u)

theorem layerThreshold_left {n K l u j:ℕ} {s:ℝ} {g:Cube n→ℝ} (hj:j < l) :
    layerThreshold K l u s g j=labelCenter K g l-s/(4*labelMass K l) := by simp [layerThreshold,hj]
theorem layerThreshold_mid {n K l u j:ℕ} {s:ℝ} {g:Cube n→ℝ} (hl:l ≤ j) (hu:j < u) :
    layerThreshold K l u s g j=(labelCenter K g j+labelCenter K g (j+1))/2 := by simp [layerThreshold,not_lt_of_ge hl,hu]
theorem layerThreshold_right {n K l u j:ℕ} {s:ℝ} {g:Cube n→ℝ} (hl:l ≤ u) (hu:u ≤ j) :
    layerThreshold K l u s g j=labelCenter K g u+s/(4*labelMass K u) := by simp [layerThreshold,not_lt_of_ge (hl.trans hu),not_lt_of_ge hu]

structure ThresholdData {n:ℕ} (s:ℝ) (K:ℕ) (g:Cube n→ℝ) where
  l : ℕ
  u : ℕ
  l_pos : 1 ≤ l
  l_le_u : l ≤ u
  u_lt_n : u < n
  band_iff : ∀ r ≤ n,layerInBand n s r↔l ≤ r∧r ≤ u
  threshold : ℕ→ℝ
  monotone_threshold : Monotone threshold
  nonnegative_threshold : ∀ j,0 ≤ threshold j
  mass_pos : ∀ r∈Set.Icc l u,0 < labelMass K r
  lower_gap : ∀ r∈Set.Icc l u,s/4 ≤ labelHeight g r-labelMass K r*threshold (r-1) ∧
      labelHeight g r-labelMass K r*threshold (r-1) ≤ 5*s
  upper_gap : ∀ r∈Set.Icc l u,s/4 ≤ labelMass K r*threshold r-labelHeight g r ∧
      labelMass K r*threshold r-labelHeight g r ≤ 5*s

end R572
