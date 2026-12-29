module
public import R532.ActualWWPaddedPhysicalChart
public import R532.ActualWWCoarseShadeProfile

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6000000

/-- Literal slope NC for the actual rescaled retained fine shade in
one physical cell. Its cardinality is compared with the exact
original terminal leaf count, and the padding costs only the
fixed block-width factor. -/
theorem ww_actual_local_shade_projection {m N M:ℕ}{s₁ A₁ C s A K L:ℝ}
    {D:NiceConfig (m*N) s₁ A₁ C M}(H:WWUniformGridShade D){p:GridPoint}(hp:p∈H.P)
    {b:ℕ}(hb:b ≤ N)(w:ℕ)(hw:3 ≤ w)(hs:0 ≤ s)(hs1:s ≤ 1)(hA:1 ≤ A)(hL:1 ≤ L)
    (Q:TubeLabel)(V:Finset TubeLabel)(hV:V.Nonempty)(hSub:V⊆H.rows p)
    (hQ:∀T∈V,coarseLabel (m*(N-b)) T=Q)
    (hNC:∀j∈wwNodeSet (2^m) (H.S p) (N-b),
      let R:=(H.S p).filter (fun i=>i/(2^m)^(N-b)=j)
      (R.card:ℝ)=K∧
      ∀a r:ℝ,delta (m*N) ≤ r → r ≤ delta (m*b) →
        ((R.filter (fun i:ℕ=>|delta (m*N)*(i:ℝ)-a| ≤ r)).card:ℝ) ≤
          A*(r/delta (m*b))^s*R.card)
    (hRet:K ≤ L*V.card):
    slopeNC (delta (m*(N-b)+w)) s (A*L*(2:ℝ)^w)
      (V.image (wwPaddedTubeChart (m*(N-b)) w)):=by
  let n:=m*(N-b)
  let l:=m*b
  let R:=delta l
  let d:=delta (m*N)
  let h:=delta (n+w)
  let f:=wwPaddedTubeChart n w
  have he:m*N=l+n:=by dsimp[n,l];rw[←Nat.mul_add];congr;omega
  have hdR:d ≤ R:=by dsimp[d,R];rw[he];exact delta_add_le_left l n
  have hR:0 < R:=delta_pos _
  have hh:0 < h:=delta_pos _
  have hPow:1 ≤ (2:ℝ)^w:=one_le_pow₀ (by norm_num)
  obtain ⟨T,hT⟩:=hV
  obtain ⟨i,hi,heT⟩:=Finset.mem_image.mp (hSub hT)
  let j:=i/(2^m)^(N-b)
  let S:=(H.S p).filter (fun k=>k/(2^m)^(N-b)=j)
  have hj:j∈wwNodeSet (2^m) (H.S p) (N-b):=Finset.mem_image_of_mem _ hi
  have hK: (S.card:ℝ)=K:=(hNC j hj).1
  have hSNC:∀a r:ℝ,d ≤ r → r ≤ R →
    ((S.filter (fun i:ℕ=>|d*(i:ℝ)-a| ≤ r)).card:ℝ)≤A*(r/R)^s*S.card:=(hNC j hj).2
  have hVS:V⊆S.image (H.F p):=by
    intro U hU
    obtain ⟨k,hk,rfl⟩:=Finset.mem_image.mp (hSub hU)
    have h₁:=ww_grid_shade_coarse_index H hp hi hb
    have h₂:=ww_grid_shade_coarse_index H hp hk hb
    rw[heT,hQ T hT] at h₁;rw[hQ (H.F p k) hU] at h₂
    have hEq:k/(2^m)^(N-b)=j:=by dsimp[j];omega
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hk,hEq⟩)
  have hCard:(V.image f).card=V.card:=Finset.card_image_of_injOn (fun T hT S hS he=>ww_paddedTube_inj n w (hQ T hT) (hQ S hS) he)
  intro a r hr
  have hr0:0 < r:=hh.trans_le hr
  let r₀:=max d (R*r)
  have hr₀:d ≤ r₀:=le_max_left _ _
  have hRatio:r₀/R ≤ (2:ℝ)^w*r:=by
    apply (div_le_iff₀ hR).2
    apply max_le
    · have hD:d=R*delta n:=by dsimp[d,R];rw[he,delta_add]
      have hH:h=delta n/(2:ℝ)^w:=ww_padded_delta n w
      have h':delta n ≤ (2:ℝ)^w*r:=by rw[mul_comm];apply (div_le_iff₀ (show 0<(2:ℝ)^w by positivity)).mp;rw[←hH];exact hr
      rw[hD,mul_comm ((2:ℝ)^w*r)]
      exact mul_le_mul_of_nonneg_left h' hR.le
    · have H':r ≤ (2:ℝ)^w*r:=le_mul_of_one_le_left hr0.le hPow
      nlinarith only [mul_le_mul_of_nonneg_left H' hR.le]
  have hCoef:1 ≤ A*L*(2:ℝ)^w:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hL) hPow
  by_cases hSmall:r₀ ≤ R
  · let z:=R*a+gridX R Q-(H.q p:ℝ)
    let U:=S.filter (fun k:ℕ=>|d*(k:ℝ)-z| ≤ r₀)
    have hSub':(V.image f).filter (fun T=>|gridX h T-a| ≤ r)⊆U.image (f∘H.F p):=by
      intro T hT
      obtain ⟨hT1,hT2⟩:=Finset.mem_filter.mp hT
      obtain ⟨U,hU,heU⟩ : ∃U∈V,f U=T := Finset.mem_image.mp hT1
      subst T
      obtain ⟨k,hk,heT⟩:=Finset.mem_image.mp (hVS hU)
      have hx:=ww_paddedTube_x l n w hw Q U (hQ U hU)
      rw[←he] at hx
      have hFine:=ww_grid_shade_coordinate H hp (Finset.mem_filter.mp hk).1
      rw[heT] at hFine
      rw[hFine] at hx
      change |gridX (delta (n+w)) (wwPaddedTubeChart n w U)-a| ≤ r at hT2
      rw[hx,show ((H.q p:ℝ)+d*(k:ℝ)-gridX R Q)/R-a=(d*(k:ℝ)-z)/R by dsimp[z,d,R];field_simp [(delta_pos l).ne'] <;> ring,
        abs_div,abs_of_pos hR] at hT2
      have hNear:|d*(k:ℝ)-z| ≤ r₀:=((div_le_iff₀ hR).1 hT2).trans (by rw[mul_comm];exact le_max_right _ _)
      exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,hNear⟩,by dsimp[f];rw[heT]⟩
    have hMass:((((V.image f).filter (fun T=>|gridX h T-a| ≤ r)).card):ℝ) ≤ A*(r₀/R)^s*S.card:=
      (by exact_mod_cast (Finset.card_le_card hSub').trans Finset.card_image_le : (_:ℝ) ≤ _).trans (hSNC z r₀ hr₀ hSmall)
    have hPow':(r₀/R)^s ≤ (2:ℝ)^w*r^s:=by
      refine (Real.rpow_le_rpow (div_nonneg ((delta_pos _).le.trans hr₀) hR.le) hRatio hs).trans ?_
      rw[Real.mul_rpow (by positivity) hr0.le]
      exact mul_le_mul_of_nonneg_right (by simpa using Real.rpow_le_rpow_of_exponent_le hPow hs1) (Real.rpow_nonneg hr0.le _)
    rw[hCard]
    calc
      _ ≤ A*(r₀/R)^s*S.card:=hMass
      _ ≤ A*((2:ℝ)^w*r^s)*(L*V.card):=mul_le_mul (mul_le_mul_of_nonneg_left hPow' (zero_le_one.trans hA))
        (hK.le.trans hRet) (Nat.cast_nonneg _) (by positivity)
      _=_:=by ring
  · have hr1:1 ≤ r:=by
      have H':R < r₀:=lt_of_not_ge hSmall
      have hH:R < R*r:=by
        exact (lt_max_iff).mp H' |>.resolve_left (not_lt_of_ge hdR)
      exact ((lt_mul_iff_one_lt_right hR).1 hH).le
    have hrPow:1 ≤ r^s:=Real.one_le_rpow hr1 hs
    calc
      _ ≤ ((V.image f).card:ℝ):=by exact_mod_cast Finset.card_filter_le _ _
      _=1*((V.image f).card:ℝ):=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hCoef hrPow) (Nat.cast_nonneg _)


end
end R532.OS29
