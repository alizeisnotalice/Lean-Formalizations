module
public import R532.ActualWWGlobalBCompose

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 7000000

def wwGlobalCComposeGamma (l a j:ℕ)(C Γ K0 d A s β:ℝ):ℝ:=
  wwGlobalCBigGamma (delta (l+a+j)) (delta (l+a)) (C+4) (2*d) Γ K0 β+
    wwGlobalCSmallGamma (delta l) (delta (l+a)) (C+4) (A*(2*d)) (min s β)
def wwGlobalCComposeFactor (C A:ℝ):ℝ:=(4+5*A)*(2*(C+4)+1)*2

/-- True original-size Case C assembly. Both the global line count
and the actual local restored physical shade blocks are retained.
The two-ends/absolute gamma are obtained from the genuine original
reference fibers and hereditary local NC. The suffix factor is
kept separately as x^ε. -/
theorem wwGlobal_caseC_from_mass (l a j M k d₁:ℕ){t s s₀ Γ ρ B C C' cRec e ε K J A g loss Gblock νScale:ℝ}
    (hj:0<j)(ht:0<t)(ht2:t<2)(hs:0 ≤ s)(hs1:s ≤ 1)(hs₀:0 ≤ s₀)(hs₀1:s₀ ≤ 1)
    (hK:1 ≤ K)(hJ:1 ≤ J)(hM:0<M)(hk:0<k)(hkEq:(k:ℝ)=(delta (a+j))^(-s))(hd₁:0<d₁)
    (hΓ:1 ≤ Γ)(hB:0 ≤ B)(hC:0 ≤ C)(hA:0 ≤ A)(hg:0<g)(hcRec:0 ≤ cRec)
    (hε:0 ≤ ε)(he:ε ≤ e)(hScale:delta j ≤ (delta (a+j))^νScale)(hLoss:loss ≤ νScale*(e-ε))
    (hBlock:g*(delta (a+j))^loss*(delta j)^(-1+ε)*k ≤ Gblock/2)
    (D:NiceConfig (l+a+j) 0 1 C M)(P:Finset GridPoint)(hP:P⊆D.P)
    (F Y:GridPoint → Finset TubeLabel)(W:GridPoint → TubeLabel → Finset TubeLabel)
    (hF:∀p ∈ P,F p⊆D.rows p)(hY:∀p ∈ P,Y p⊆F p)
    (hMass:(M:ℝ)*D.P.card ≤ J*∑p∈P,((Y p).card:ℝ))
    (hKT:∀q:GridPoint,∀r:ℝ,delta (l+a+j) ≤ r → ((D.P.filter (fun p=>gridDist (delta (l+a+j)) q p ≤ r)).card:ℝ)
      ≤ K*(r/delta (l+a+j))^t)
    (hUniform:∀p ∈ P,∀q ∈ wwGlobalParentSlopes (a+j) (F p),((F p).filter (fun T=>(coarseLabel (a+j) T).1=q)).card=k)
    (hAbs:∀p ∈ P,∀u r:ℝ,delta (l+a+j) ≤ r → (((D.rows p).filter (fun T=>|gridX (delta (l+a+j)) T-u| ≤ r)).card:ℝ) ≤ Γ*(r/delta (l+a+j))^(min t (2-t)))
    (hRel:∀p ∈ P,∀u r:ℝ,ρ ≤ r → (((D.rows p).filter (fun T=>|gridX (delta (l+a+j)) T-u| ≤ r)).card:ℝ) ≤ B*r^s₀*(D.rows p).card)
    (hParent:∀p ∈ P,∀q ∈ (Y p).image (coarseLabel (a+j)),∀v ∈ W p q,coarseLabel a v=q)
    (hCount:∀p ∈ P,∀q ∈ (Y p).image (coarseLabel (a+j)),(d₁:ℝ) ≤ ((W p q).card:ℝ)∧((W p q).card:ℝ) ≤ 2*d₁)
    (hNear:∀p ∈ P,∀q ∈ (Y p).image (coarseLabel (a+j)),∀v ∈ W p q,incidence (delta (l+a)) C' (coarseLabel j p) v∧|gridX (delta (l+a)) v| ≤ 1)
    (hDense:∀p ∈ P,∀q ∈ (Y p).image (coarseLabel (a+j)),∀v ∈ W p q,Gblock/(2*d₁) ≤ ((tubeFiber j D.U v).card:ℝ))
    (hLocal:∀p ∈ P,∀q ∈ (Y p).image (coarseLabel (a+j)),∀u r:ℝ,delta (l+a) ≤ r →
      (((W p q).filter (fun v=>|gridX (delta (l+a)) v-u| ≤ r)).card:ℝ) ≤ A*(2*d₁)*(r/delta l)^(min s (min t (2-t))))
    (hInd:∀Γc:ℝ,Γc=wwGlobalCComposeGamma l a j C Γ k d₁ A s (min t (2-t)) → 1 ≤ Γc →
      WWGlobalRecursiveAt (l+a) t (min t (2-t)) s₀ Γc (max ρ (delta l))
        (wwGlobalCRelative (C+4) d₁ (2*d₁) B (2*J)) C' cRec e):
    cRec*(g/((1440*K*(2*J)^2*(wwGlobalCComposeFactor C A+1))*(2*J)))*(delta (l+a+j))^e*
        wwGlobalQuantity (delta (l+a+j)) t Γ M D.P.card ≤ D.U.card:=by
  let L:=2*J
  let β:=min t (2-t)
  let θ:=min s β
  let G:=wwGlobalCComposeFactor C A
  let Γc:=wwGlobalCComposeGamma l a j C Γ k d₁ A s β
  let Ac:=1440*K*L^2*(G+1)
  let H:=Gblock/(2*d₁)
  let x:=delta (l+a+j)/delta (l+a)
  let α:=delta (a+j)
  let den:=(k:ℝ)*x/d₁
  have hβ:0 ≤ β:=le_min ht.le (by linarith)
  have hβ1:β ≤ 1:=by unfold β;by_cases ht':t ≤ 1 <;> linarith [min_le_left t (2-t),min_le_right t (2-t)]
  have htβ:t+β ≤ 2:=by unfold β;linarith [min_le_right t (2-t)]
  have hθ:0 ≤ θ:=le_min hs hβ
  have hθβ:θ ≤ β:=min_le_right _ _
  have hL:1 ≤ L:=by unfold L;linarith
  have hLp:0<L:=by linarith
  have hM0:0<(M:ℝ):=by exact_mod_cast hM
  have hk0:0<(k:ℝ):=by exact_mod_cast hk
  have hd0:0<(d₁:ℝ):=by exact_mod_cast hd₁
  have hG:0 ≤ G:=by unfold G wwGlobalCComposeFactor;positivity
  have hx:0<x:=div_pos (delta_pos _) (delta_pos _)
  have hα:0<α:=delta_pos _
  have hα1:α ≤ 1:=delta_le_one _
  have hden:0<den:=by unfold den;positivity
  have hxEq:x=delta j:=by unfold x;rw [delta_add];field_simp [(delta_pos (l+a)).ne']
  obtain ⟨P',hP',hP'0,hPM,hMY⟩:=wwGlobal_retain_full_rows D.P P hP D.P_pos Y hM0 hJ
    (fun p hp=>by exact_mod_cast ((Finset.card_le_card ((hY p hp).trans (hF p hp))).trans_eq (D.row_card p (hP hp)))) hMass
  have hP'D:P'⊆D.P:=hP'.trans hP
  let Q(p:GridPoint):Finset TubeLabel:=(Y p).image (coarseLabel (a+j))
  obtain ⟨R⟩:=wwGlobal_caseC_rows (n:=l) (j:=a) (k:=j) (K:=k)
    (C:=C) (C':=C') (β:=β) (s:=s₀) (θ:=θ) (Γ:=Γ) (ρ:=ρ) (B:=B) (L:=L) (d₁:=(d₁:ℝ)) (d₂:=2*d₁) (A:=A*(2*d₁)) (H:=H)
    hC hβ hβ1 hs₀ hs₀1 hθ hθβ (by linarith) hB hLp hk hd0 (by positivity) (by positivity)
    D P' hP'D F Y Q W (fun p hp=>hF p (hP' hp)) (fun p hp=>hY p (hP' hp))
    (fun p hp=>Finset.image_subset_image (hY p (hP' hp))) (fun p hp T hT=>Finset.mem_image_of_mem _ hT)
    hMY (fun p hp=>hUniform p (hP' hp)) (fun p hp=>hAbs p (hP' hp)) (fun p hp=>hRel p (hP' hp))
    (fun p hp=>hParent p (hP' hp)) (fun p hp=>hCount p (hP' hp)) (fun p hp=>hNear p (hP' hp))
    (fun p hp=>hDense p (hP' hp)) (fun p hp q hq u r hr hr'=>hLocal p (hP' hp) q hq u r hr)
  have hR':WWGlobalCoarseRowInput (l+a) j s₀ β Γc (max ρ (delta l)) (wwGlobalCRelative (C+4) d₁ (2*d₁) B L)
      C' (wwGlobalCRowThreshold M L k d₁) H P' D.U:=R
  have hThreshold:0<wwGlobalCRowThreshold M L k d₁:=by unfold wwGlobalCRowThreshold;positivity
  obtain ⟨p,hp⟩:=hP'0
  have hR0:(R.W p).Nonempty:=Finset.card_pos.mp (by exact_mod_cast hThreshold.trans_le (R.size p hp))
  obtain ⟨T,hT⟩:=hR0
  have hΓc:1 ≤ Γc:=by
    have H':=R.absolute p hp (gridX (delta (l+a)) T) (delta (l+a)) le_rfl
    rw [div_self (delta_pos _).ne',Real.one_rpow,mul_one] at H'
    have hT':T ∈ (R.W p).filter (fun T'=>|gridX (delta (l+a)) T'-gridX (delta (l+a)) T| ≤ delta (l+a)):=Finset.mem_filter.mpr ⟨hT,by simp[(delta_pos _).le]⟩
    exact (by exact_mod_cast (Finset.card_pos.mpr ⟨T,hT'⟩) : (1:ℝ) ≤ _).trans H'
  have hF0:(F p).Nonempty:=by
    have hY0:0<((Y p).card:ℝ):=by
      have HH:=hMY p hp
      by_contra! h
      have hZ:((Y p).card:ℝ)=0:=le_antisymm h (Nat.cast_nonneg _)
      rw [hZ,mul_zero] at HH
      linarith
    exact ⟨(Finset.card_pos.mp (show 0<(Y p).card by exact_mod_cast hY0)).choose,
      hY p (hP' hp) ((Finset.card_pos.mp (show 0<(Y p).card by exact_mod_cast hY0)).choose_spec)⟩
  have hFineGamma:=wwGlobal_reference_gamma_lower l (a+j) k (β:=β) (Γ:=Γ) (by linarith)
    (F p) (D.rows p) (hF p (hP' hp)) hF0 (hUniform p (hP' hp)) (by
      simpa only [Nat.add_assoc] using hAbs p (hP' hp))
  have hAlphaEq:delta (l+a+j)/delta l=α:=by unfold α;rw [Nat.add_assoc,delta_add];field_simp [(delta_pos l).ne']
  have hΓfine:α^(β-s) ≤ Γ:=by
    have H':(k:ℝ)*α^β ≤ Γ:=by simpa only [Nat.add_assoc,←hAlphaEq] using hFineGamma.2
    rw [hkEq,←Real.rpow_add hα] at H'
    convert H' using 1 <;> ring
  have hdD:delta (l+a+j) ≤ delta (l+a):=delta_add_le_left _ _
  have hDR:delta (l+a) ≤ delta l:=delta_add_le_left _ _
  have hGamma:=wwGlobal_caseC_gamma_combine (K:=(k:ℝ)) (delta_pos (l+a+j)) hdD hDR (show 0 ≤ C+4 by linarith)
    hd0 (by positivity:0 ≤ 2*(d₁:ℝ)) hΓ hβ hs hA (by positivity:0 ≤ A*(2*(d₁:ℝ))) (by norm_num:0 ≤ (2:ℝ))
    (by rw [hAlphaEq];exact hkEq) (by rwa [hAlphaEq]) le_rfl le_rfl
  have hGamma':Γc ≤ (G/den*x^(1-β))*Γ:=hGamma
  have hRich:g*α^loss*x^ε*den*x^(-2:ℝ) ≤ H:=by
    unfold den H
    rw [show g*α^loss*x^ε*((k:ℝ)*x/d₁)*x^(-2:ℝ)=g*α^loss*x^(-1+ε)*k/d₁ by
      rw [Real.rpow_add hx,Real.rpow_neg hx.le,Real.rpow_two,Real.rpow_neg hx.le,Real.rpow_one]
      field_simp [hx.ne',hd0.ne'] <;> ring]
    rw [hxEq]
    apply (div_le_div_of_nonneg_right hBlock hd0.le).trans_eq
    field_simp [hd0.ne'] <;> ring
  have hThresholdEq:wwGlobalCRowThreshold M L k d₁=(M:ℝ)/(L*den*x^(-1:ℝ)):=by
    unfold wwGlobalCRowThreshold den
    rw [Real.rpow_neg hx.le,Real.rpow_one]
    field_simp [hx.ne',hd0.ne',hk0.ne',hLp.ne'] <;> ring
  rw [hThresholdEq] at hR'
  obtain ⟨hAc,hBudget⟩:=wwGlobal_global_transport_budget hL hK hG
  have hRec:=wwGlobal_caseC_recursive_sharp (l+a) j hj ht ht2 htβ hK hM0 hLp (by linarith:0<Γ) (by linarith:0<Γc)
    hG hAc hg hcRec hden hα hα1 hε he hBudget hGamma' (by change x ≤ α^νScale;rw [hxEq];exact hScale) hLoss hRich P' D.U ⟨p,hp⟩
    (fun p hp=>D.P_box p (hP'D hp)) (fun q r hr=>(by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hP'D) : (_:ℝ) ≤ _).trans (hKT q r hr))
    hR' (hInd Γc rfl hΓc)
  exact wwGlobal_original_mass_transfer (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) hLp hcRec hg.le hAc
    (delta_pos _) (by linarith:0<Γ) hPM hRec

end
end R532.OS29
