module
public import R572.ActualThresholdSpacing
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem labelCenter_mul {n K r:ℕ} (g:Cube n → ℝ) (h:0 < labelMass K r) :
    labelMass K r*labelCenter K g r=labelHeight g r := by unfold labelCenter;field_simp

theorem exists_thresholdData {n d K:ℕ} (hN:4 ≤ n) {s b:ℝ} {g:Cube n → ℝ} (hg:LegalBand d b s g)
    (hs:0 < s) (hs1:s ≤ 1) (hK:(K:ℝ) ≤ (n:ℝ)*s/16) (hWlo:1 ≤ centralWidth s)
    (hW:centralWidth s ≤ (n:ℝ)/6) : Nonempty (ThresholdData s K g) := by
  obtain ⟨l,u,hl,hlu,hun,hB⟩:=exists_band_endpoints hN hs hWlo hW
  let M:=labelMass K
  let H:=labelHeight g
  let z:=labelCenter K g
  let Lam:=layerThreshold K l u s g
  have hBR (r:ℕ) (hr:r∈Set.Icc l u) : layerInBand n s r := (hB r (by have:=hr.2;omega)).mpr hr
  have hM (r:ℕ) (hr:r∈Set.Icc l u) : 0 < M r :=
    labelMass_pos (band_labelMass_bounds hN hs hs1 hK hW (hBR r hr)).1
  have hH (r:ℕ) (hr:r∈Set.Icc l u) : 1/4 ≤ H r ∧ H r ≤ 2 :=
    hazardHeight_bounds (layerProfile_range hg (by have:=hr.2;omega) (hBR r hr))
  have hRatio (r:ℕ) (hr:r∈Set.Icc l u) : 1 ≤ M (r+1)/M r ∧ M (r+1)/M r ≤ 1+s/4 :=
    (band_labelMass_bounds hN hs hs1 hK hW (hBR r hr)).2
  have hStep (r:ℕ) (hr:l ≤ r) (hru:r < u) : s/2 ≤ M r*(z (r+1)-z r) ∧ M r*(z (r+1)-z r) ≤ 5*s :=
    labelCenter_spacing hN hg hs hs1 hK hW (by omega) (hBR r ⟨hr,hru.le⟩) (hBR (r+1) ⟨by omega,by omega⟩)
  have hzmono (r:ℕ) (hr:l ≤ r) (hru:r < u) : z r ≤ z (r+1) := by
    have hM':0 < M r:=hM r ⟨hr,hru.le⟩
    have h:= (hStep r hr hru).1
    by_contra! hn
    have hh := mul_neg_of_pos_of_neg hM' (sub_neg.mpr hn)
    linarith
  have hLeft : ∀ j < l,Lam j=z l-s/(4*M l) := fun j hj=>layerThreshold_left hj
  have hMid : ∀ j, l ≤ j → j < u → Lam j=(z j+z (j+1))/2 := fun j h1 h2=>layerThreshold_mid h1 h2
  have hRight : ∀ j ≥ u,Lam j=z u+s/(4*M u) := fun j hj=>layerThreshold_right hlu hj
  have hLpos:s/(4*M l) ≥ 0 := by have h:=hM l ⟨le_rfl,hlu⟩;positivity
  have hUpos:s/(4*M u) ≥ 0 := by have h:=hM u ⟨hlu,le_rfl⟩;positivity
  have hLambdaMono:Monotone Lam := by
    apply monotone_nat_of_le_succ
    intro j
    by_cases hL:j < l
    · rw [hLeft j hL]
      by_cases hL':j+1<l
      · rw [hLeft _ hL']
      · have hEq:j+1=l := by omega
        rw [hEq]
        by_cases hU:l < u
        · rw [hMid l le_rfl hU];linarith [hzmono l le_rfl hU]
        · have he:l=u := by omega
          rw [hRight l (by omega),he];linarith
    · by_cases hU:j < u
      · rw [hMid j (by omega) hU]
        by_cases hU':j+1<u
        · rw [hMid (j+1) (by omega) hU'];linarith [hzmono j (by omega) hU,hzmono (j+1) (by omega) hU']
        · have hEq:j+1=u := by omega
          rw [hRight (j+1) (by omega),hEq]
          have hh:=hzmono j (by omega) hU
          rw [hEq] at hh;linarith
      · rw [hRight j (by omega),hRight (j+1) (by omega)]
  have hLambda0 : 0 ≤ Lam 0 := by
    rw [hLeft 0 (by omega)]
    have hM':0 < M l := hM l ⟨le_rfl,hlu⟩
    have hHe:=labelCenter_mul g hM'
    change M l*z l=H l at hHe
    apply nonneg_of_mul_nonneg_left _ hM'
    have he:M l*(s/(4*M l))=s/4 := by field_simp
    rw [mul_comm,mul_sub,hHe,he]
    linarith [(hH l ⟨le_rfl,hlu⟩).1]
  refine ⟨⟨l,u,hl,hlu,hun,hB,Lam,hLambdaMono,fun j=>hLambda0.trans (hLambdaMono (Nat.zero_le j)),hM,?_,?_⟩⟩
  · intro r hr
    change s/4 ≤ H r-M r*Lam (r-1) ∧ H r-M r*Lam (r-1) ≤ 5*s
    have hr1:=hr.1
    have hr2:=hr.2
    have hMr:=hM r hr
    have hEq: M r*z r=H r := labelCenter_mul g hMr
    by_cases he:r=l
    · subst r
      rw [hLeft _ (by omega)]
      have he': M l*(s/(4*M l))=s/4 := by field_simp
      rw [mul_sub,hEq,he']
      constructor <;> linarith
    · have hlr:l ≤ r-1 := by omega
      have hru:r-1<u := by omega
      have hPrev:r-1+1=r := by omega
      have hMprev:=hM (r-1) ⟨hlr,hru.le⟩
      have hSp:=hStep (r-1) hlr hru
      have hRat:=hRatio (r-1) ⟨hlr,hru.le⟩
      rw [hPrev] at hSp hRat
      rw [hMid _ hlr hru,hPrev]
      have hEq' : H r-M r*((z (r-1)+z r)/2)=
          (M r/M (r-1))*(M (r-1)*(z r-z (r-1)))/2 := by
        rw [←hEq];field_simp <;> ring
      rw [hEq']
      have hRatPos:0 ≤ M r/M (r-1) := by positivity
      have hSpPos:0 ≤ M (r-1)*(z r-z (r-1)) := (by positivity : 0 ≤ s/2).trans hSp.1
      have hL:=mul_le_mul hRat.1 hSp.1 (by positivity : 0 ≤ s/2) hRatPos
      have hU:=mul_le_mul hRat.2 hSp.2 hSpPos (by positivity : 0 ≤ 1+s/4)
      have hSS:s^2 ≤ s := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
      exact ⟨by linarith,by nlinarith only [hU,hSS,hs]⟩
  · intro r hr
    change s/4 ≤ M r*Lam r-H r ∧ M r*Lam r-H r ≤ 5*s
    have hEq:M r*z r=H r := labelCenter_mul g (hM r hr)
    by_cases he:r=u
    · subst r
      rw [hRight u le_rfl]
      have he': M u*(s/(4*M u))=s/4 := by have H:=hM u hr;field_simp
      rw [mul_add,hEq,he']
      constructor <;> linarith
    · have hr1:=hr.1
      have hr2:=hr.2
      have hru:r < u := by omega
      rw [hMid r hr1 hru]
      have hSp:=hStep r hr1 hru
      rw [←hEq]
      constructor <;> nlinarith only [hSp.1,hSp.2,hs]

end R572
