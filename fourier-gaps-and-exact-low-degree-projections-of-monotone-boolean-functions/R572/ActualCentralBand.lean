module
public import R572.ActualCentralBandError
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem centralT_scale {n:ℕ} (hn:0 < n) {s:ℝ} (hs:0 < s) : (centralT n s)*((n:ℝ)*s^2)=1 := by
  unfold centralT;field_simp

theorem centralBand_exp_bound {n d:ℕ} (hn:0 < n) (hd:1 ≤ d)
    {s:ℝ} (hs:0 < s) (hT:1048576*(d:ℝ) ≤ centralT n s) (hTn:centralT n s ≤ n) :
    layerBoundExponent n d (centralWidth s) ≤ centralT n s/1024 := by
  let T:=centralT n s
  let W:=centralWidth s
  let t:=Real.sqrt (2*(d:ℝ)/n)
  have hN:0 < (n:ℝ) := by positivity
  have hD:1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hTp:0 < T := centralT_pos hn hs
  have hWp:0 < W := centralWidth_pos hs
  have htp:0 < t := Real.sqrt_pos.mpr (by positivity)
  have ht2:t^2=2*(d:ℝ)/n := Real.sq_sqrt (by positivity)
  have ht1:t ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by norm_num)
    rw [ht2,one_pow];apply (div_le_iff₀ hN).mpr
    change _ ≤ T at hT
    change T ≤ _ at hTn
    linarith
  have hWt : (2*W*t)^2=(d:ℝ)*T/32 := by
    rw [mul_pow,mul_pow,ht2]
    unfold W T centralWidth centralT
    field_simp <;> ring
  have hWt' : 2*W*t ≤ T/2048 := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [hWt]
    have hD' : (d:ℝ) ≤ T/1048576 := by change _ ≤ T at hT;linarith
    have hh:=mul_le_mul_of_nonneg_right hD' hTp.le
    nlinarith only [hh]
  change (d:ℝ)+(2*W+1)*t ≤ T/1024
  change _ ≤ T at hT
  nlinarith only [hD,ht1,hWt',hT]

theorem centralBand_radius_scale {n d:ℕ} (hn:0 < n) (hd:1 ≤ d) {s:ℝ} (hs:0 < s)
    (hT:2*(d:ℝ) ≤ centralT n s) :
    Real.sqrt (2*(d:ℝ)/n) ≤ centralT n s*s := by
  have hN:0 < (n:ℝ) := by positivity
  have hTp:=centralT_pos hn hs
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
  rw [Real.sq_sqrt (by positivity)]
  have he:(centralT n s*s)^2=(centralT n s)/n := by unfold centralT;field_simp <;> ring
  rw [he];exact div_le_div_of_nonneg_right hT hN.le

theorem central_exponential_threshold :
    ∃ T₀:ℝ,1 ≤ T₀ ∧ ∀ T ≥ T₀,20*T^2*Real.exp (-T/1024) ≤ 1/48 := by
  have h:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) (1/1024) (by norm_num)
  have he : ∀ᶠ T:ℝ in atTop, T^2*Real.exp (-T/1024) ≤ 1/960 :=
    (h.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/960))).mono fun T hT=>by
      have hT':T^2*Real.exp (-T/1024)=T^(2:ℝ)*Real.exp (-(1/1024)*T) := by
        rw [Real.rpow_two]; congr 1;ring
      rw [hT'];exact hT.le
  obtain ⟨A,hA⟩:=eventually_atTop.mp he
  refine ⟨max A 1,le_max_right _ _,?_⟩
  intro T hT
  have hh:=hA T ((le_max_left _ _).trans hT)
  linarith only [hh]

theorem centralBand_correction_bounds {n d:ℕ} (hn:0 < n) (hd:1 ≤ d)
    {s b:ℝ} (hs:0 < s) (hb:b∈Icc (1/3:ℝ) (2/3))
    (hT:1048576*(d:ℝ) ≤ centralT n s) (hTn:centralT n s ≤ n)
    (hsmall:20*(centralT n s)^2*Real.exp (-(centralT n s)/1024) ≤ 1/48)
    {P:Cube n → ℝ} (hP:degreeLE d P) (hInv:invariantPerm P)
    (hEq:project d (mask (centralBand n s) P)=project d (clippedError b s)) :
    (∀ x∈centralBand n s, |P x| ≤ 1/48) ∧
    (∀ x∈centralBand n s,∀ y:Cube n,weight y=weight x+1 →  |P y-P x| ≤ s/10) := by
  let T:=centralT n s
  let W:=centralWidth s
  let B:=centralBand n s
  let E:=layerBoundExponent n d W
  have hD:1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hT1:1 ≤ T := by change _ ≤ T at hT;linarith
  have hT2:2*(d:ℝ) ≤ T := by change _ ≤ T at hT;linarith
  have hdN:2*d ≤ n := by exact_mod_cast hT2.trans hTn
  have hG:=centralBand_small hn hd hs (by change _ ≤ T; change _ ≤ T at hT;linarith)
  have hNorm:=bandGram_norm B hG (clippedError b s) P hP hEq
  have hErr:=clippedError_norm hn hs hb hT1
  have hNorm' : cubeL2 P ≤ 10*Real.exp (-T/512) := by change _ ≤ 5*Real.exp (-T/512) at hErr;linarith
  have hExp:E ≤ T/1024 := centralBand_exp_bound hn hd hs hT hTn
  have hRadius:Real.sqrt (2*(d:ℝ)/n) ≤ T*s := centralBand_radius_scale hn hd hs hT2
  have hD':(d:ℝ)+1 ≤ T := by linarith
  have hW:0 ≤ W := (centralWidth_pos hs).le
  constructor
  · intro x hx
    have H:=symmetric_pointwise_bound hn hdN hInv hP W hW x (show |centeredWeight x| ≤ W from hx)
    change _ ≤ ((d:ℝ)+1)*cubeL2 P*Real.exp E at H
    calc _ ≤ _ := H
      _ ≤ (T*(10*Real.exp (-T/512)))*Real.exp (T/1024) :=
        mul_le_mul (mul_le_mul hD' hNorm' (by unfold cubeL2;positivity) (by linarith)) (Real.exp_le_exp.mpr hExp) (by positivity) (by positivity)
      _=10*T*Real.exp (-T/1024) := by
        have hh:Real.exp (-T/512)*Real.exp (T/1024)=Real.exp (-T/1024) := by rw [←Real.exp_add];congr 1;ring
        calc _=(10*T)*(Real.exp (-T/512)*Real.exp (T/1024)) := by ring
          _=_ := by rw [hh]
      _ ≤ 20*T^2*Real.exp (-T/1024) := mul_le_mul_of_nonneg_right (by nlinarith only [hT1]) (by positivity)
      _ ≤ _ := hsmall
  · intro x hx y hxy
    have H:=symmetric_step_bound hn hdN hInv hP W hW x y hxy (show |centeredWeight x| ≤ W from hx)
    change _ ≤ ((d:ℝ)+1)*cubeL2 P*(2*Real.sqrt (2*(d:ℝ)/n))*Real.exp E at H
    have hV : ((d:ℝ)+1)*cubeL2 P ≤ T*(10*Real.exp (-T/512)) :=
      mul_le_mul hD' hNorm' (by unfold cubeL2;positivity) (by linarith)
    have hR : 2*Real.sqrt (2*(d:ℝ)/n) ≤ 2*(T*s) := by linarith
    calc _ ≤ _ := H
      _ ≤  (T*(10*Real.exp (-T/512)))*(2*(T*s))*Real.exp (T/1024) :=
        mul_le_mul (mul_le_mul hV hR (by positivity) (by positivity)) (Real.exp_le_exp.mpr hExp) (by positivity) (by positivity)
      _=(20*T^2*Real.exp (-T/1024))*s := by
        have hh:Real.exp (-T/512)*Real.exp (T/1024)=Real.exp (-T/1024) := by rw [←Real.exp_add];congr 1;ring
        calc _=(20*T^2*s)*(Real.exp (-T/512)*Real.exp (T/1024)) := by ring
          _=_ := by rw [hh];ring
      _ ≤ (1/48:ℝ)*s := mul_le_mul_of_nonneg_right hsmall hs.le
      _ ≤ _ := by linarith

structure LegalBand {n:ℕ} (d:ℕ) (b s:ℝ) (g:Cube n → ℝ) : Prop where
  invariant : invariantPerm g
  projection : project d g=affine b s
  below : ∀ x,centeredWeight x < -centralWidth s → g x=0
  above : ∀ x,centralWidth s < centeredWeight x → g x=1
  range_band : ∀ x∈centralBand n s,g x∈Icc (1/4:ℝ) (3/4)
  slope : ∀ x∈centralBand n s,∀ y∈centralBand n s,weight y=weight x+1 → 
      (9/10:ℝ)*s ≤ g y-g x ∧ g y-g x ≤ (11/10:ℝ)*s

theorem actual_legal_central_band :
    ∃ C:ℝ,0 < C ∧ ∀ n d:ℕ,0 < n → 1 ≤ d → ∀ s b:ℝ,0 < s → b∈Icc (1/3:ℝ) (2/3) → 
      C*d ≤ centralT n s → centralT n s ≤ n → ∃ g:Cube n → ℝ,LegalBand d b s g := by
  obtain ⟨T₀,hT₀,hSmall⟩:=central_exponential_threshold
  let C:=max T₀ 1048576
  have hC:0 < C := lt_of_lt_of_le (by norm_num : (0:ℝ)<1048576) (le_max_right _ _)
  refine ⟨C,hC,?_⟩
  intro n d hn hd s b hs hb hT hTn
  have hD:1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hBig : 1048576*(d:ℝ) ≤ centralT n s := (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)).trans hT
  have hT0 : T₀ ≤ centralT n s := by
    have hh:=mul_le_mul_of_nonneg_left hD hC.le
    linarith [le_max_left T₀ (1048576:ℝ)]
  let B:=centralBand n s
  let F:=clippedError (n:=n) b s
  have hG:=centralBand_small hn hd hs (by linarith)
  obtain ⟨P,hP,_⟩:=bandGram_solve (d:=d) B hG F
  have hB : ∀ e:Equiv.Perm (Fin n),∀ x:Cube n,relabelCube e x∈B↔x∈B := by
    intro e x
    change |centeredWeight (relabelCube e x)| ≤ centralWidth s ↔ |centeredWeight x| ≤ centralWidth s
    unfold centeredWeight
    rw [weight_relabel]
  have hInvF:invariantPerm F := by
    intro e x;unfold F clippedError clippedAffine affine centeredWeight
    rw [weight_relabel]
  have hInvP:=gram_solution_invariant B hB hG F P hInvF hP.1 hP.2
  have hBounds:=centralBand_correction_bounds hn hd hs hb hBig hTn (hSmall _ hT0) hP.1 hInvP hP.2
  let g:Cube n → ℝ:=clippedAffine b s+mask B P
  have hProj:project d g=affine b s := by
    unfold g
    rw [project_add,hP.2,←project_add]
    have he:clippedAffine b s+F=affine (n:=n) b s := by funext x;unfold F clippedError;change clippedAffine b s x+(affine b s x-clippedAffine b s x)=affine b s x;ring
    rw [he]
    exact degree_mono hd (affine_degree b s)
  have hgInv:invariantPerm g := by
    intro e x
    unfold g
    change clippedAffine b s (relabelCube e x)+mask B P (relabelCube e x)=clippedAffine b s x+mask B P x
    have hh:clippedAffine b s (relabelCube e x)=clippedAffine b s x := by
      unfold clippedAffine affine centeredWeight
      rw [weight_relabel]
    rw [hh]
    simp [mask,hB,hInvP e x]
  have hgb (x:Cube n) (hx:x∈B): g x=affine b s x+P x := by
    change clippedAffine b s x+mask B P x=_
    rw [clipped_eq_affine hx]
    simp [mask,hx]
  refine ⟨g,⟨hgInv,hProj,?_,?_,?_,?_⟩⟩
  · intro x hx
    have hnB:x∉B := by intro h; exact (not_lt_of_ge (abs_le.mp (show |centeredWeight x| ≤ centralWidth s from h)).1) hx
    change clippedAffine b s x+mask B P x=_
    simp [clippedAffine,hx,mask,hnB]
  · intro x hx
    have hnB:x∉B := by intro h; exact (not_lt_of_ge (abs_le.mp (show |centeredWeight x| ≤ centralWidth s from h)).2) hx
    have hx' : ¬ centeredWeight x < -centralWidth s := by linarith [centralWidth_pos hs]
    change clippedAffine b s x+mask B P x=_
    simp [clippedAffine,hx,hx',mask,hnB]
  · intro x hx
    rw [hgb x hx]
    have hA:=centralAffine_range hs hb hx
    have hP':=abs_le.mp (hBounds.1 x hx)
    constructor <;> linarith [hA.1,hA.2,hP'.1,hP'.2]
  · intro x hx y hy hxy
    rw [hgb x hx,hgb y hy]
    have hh:affine b s y-affine b s x=s := by
      unfold affine;rw [hxy];push_cast;ring
    have hP':=abs_le.mp (hBounds.2 x hx y hxy)
    constructor <;> linarith [hP'.1,hP'.2]

end R572
