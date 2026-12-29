module
public import R532.ActualWWThickParentCarrier
public import R532.ActualWWDiscreteInputs

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 7000000

/-- A horizontal interval deletion at the actual coarse label,
not a discarding of any arbitrary number of fine points. -/
def wwHorizontalCut (n:ℕ)(I:Finset (ℝ×ℝ))(T:TubeLabel):Prop:=
  ∃J∈I,|gridX (delta n) T-J.1| ≤ J.2

/-- A genuinely small beta-content of coarse horizontal intervals
removes at most half of each actual local s-NC row (beta ≤ s). -/
theorem ww_actual_cut_retains_half (n m:ℕ){s β A:ℝ}(hs:0 ≤ s)(hs1:s ≤ 1)(hβ:0 ≤ β)(hβs:β ≤ s)
    (hA:1 ≤ A)(V:Finset TubeLabel)(hNC:slopeNC (delta (n+m)) s A V)
    (I:Finset (ℝ×ℝ))(hI:∀J∈I,delta n ≤ J.2 ∧ J.2 ≤ 1)
    (hSmall:∑J∈I,J.2^β ≤ 1/(4*A)):
    (V.card:ℝ)/2 ≤ ((V.filter (fun T=>¬wwHorizontalCut n I (coarseLabel m T))).card:ℝ):=by
  classical
  let d:=delta (n+m)
  let D:=delta n
  let bad:=V.filter (fun T=>wwHorizontalCut n I (coarseLabel m T))
  let R:=V.filter (fun T=>¬wwHorizontalCut n I (coarseLabel m T))
  let X:=fun J:ℝ×ℝ=>V.filter (fun T=>|gridX D (coarseLabel m T)-J.1| ≤ J.2)
  have hD:0 < D:=delta_pos _
  have hA0:0 < A:=zero_lt_one.trans_le hA
  have hX:∀J∈I,((X J).card:ℝ) ≤ 2*A*J.2^β*V.card:=by
    intro J hJ
    have hR:0 < J.2:=hD.trans_le (hI J hJ).1
    have hdR:d ≤ 2*J.2:=by linarith [delta_add_le_left n m,(hI J hJ).1]
    have hSub:X J⊆V.filter (fun T=>|gridX d T-J.1| ≤ 2*J.2):=by
      intro T hT
      obtain ⟨hTV,hTr⟩:=Finset.mem_filter.mp hT
      have hOf:=offsets_general n m T
      obtain ⟨h1,h2⟩:=abs_le.mp hTr
      exact Finset.mem_filter.mpr ⟨hTV,abs_le.mpr ⟨by linarith [hOf.1,(hI J hJ).1],by linarith [hOf.2.1,(hI J hJ).1]⟩⟩
    have hPow:(2*J.2)^s ≤ 2*J.2^β:=by
      rw[Real.mul_rpow (by norm_num) hR.le]
      exact mul_le_mul (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hs1)
        (Real.rpow_le_rpow_of_exponent_ge hR (hI J hJ).2 hβs) (Real.rpow_nonneg hR.le _) (by norm_num)
    calc
      _ ≤ ((V.filter (fun T=>|gridX d T-J.1| ≤ 2*J.2)).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
      _ ≤ A*(2*J.2)^s*V.card:=hNC J.1 (2*J.2) hdR
      _ ≤ A*(2*J.2^β)*V.card:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow hA0.le) (Nat.cast_nonneg _)
      _=_:=by ring
  have hBad:bad=I.biUnion X:=by
    ext T
    constructor
    · intro hT
      have hT':=Finset.mem_filter.mp hT
      obtain ⟨J,hJ,he⟩:=hT'.2
      exact Finset.mem_biUnion.mpr ⟨J,hJ,Finset.mem_filter.mpr ⟨hT'.1,he⟩⟩
    · intro hT
      obtain ⟨J,hJ,hT⟩:=Finset.mem_biUnion.mp hT
      obtain ⟨hT,he⟩:=Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨hT,⟨J,hJ,he⟩⟩
  have hCard:(bad.card:ℝ) ≤ (V.card:ℝ)/2:=by
    calc
      _ ≤ ∑J∈I,((X J).card:ℝ):=by rw[hBad,←Nat.cast_sum];exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑J∈I,2*A*J.2^β*V.card:=Finset.sum_le_sum hX
      _ = 2*A*(∑J∈I,J.2^β)*V.card:=by rw[Finset.mul_sum,Finset.sum_mul]
      _ ≤ 2*A*(1/(4*A))*V.card:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hSmall (by positivity)) (Nat.cast_nonneg _)
      _ = _:=by field_simp [hA0.ne'] <;> ring
  have hVR:bad.card+R.card=V.card:=Finset.card_filter_add_card_filter_not (s:=V) (fun T=>wwHorizontalCut n I (coarseLabel m T))
  have hVR':(bad.card:ℝ)+R.card=V.card:=by exact_mod_cast hVR
  linarith

/-- Actual hereditary thick union lower bound needed for the
coarse gamma pruning in WW3.12 Case C. Apply the genuine local
high-dimensional theorem *again on each common horizontal
deletion*, retaining an equal degree at least M/2. This avoids
an unjustified internal distribution assumption on K1/K2. -/
theorem actual_WW_hereditary_thick_parent {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hε:0 < ε):
    ∃a:ℝ,0 < a ∧ ∀C₀:ℕ,1 ≤ C₀ → ∃c:ℝ,0 < c ∧ ∃N₀:ℕ,
      ∀n m:ℕ,N₀ ≤ m → ∀q:GridPoint,∀s t β A B C:ℝ,
        s₀ ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 2 → 2 ≤ s+t → 0 ≤ β → β ≤ s → 1 ≤ A → 0 ≤ B → C+4 ≤ C₀ →
      ∀M:ℕ,0 < M → ∀D:NiceConfig (n+m) s A C M,
      (∀p∈D.P,coarseLabel m p=q) →
      pointNC (delta m) t B (D.P.image (localLabel m)) →
      8*A*(Nat.log 2 M+1) ≤ (delta m)^(-a) → B*(Nat.log 2 M+1) ≤ (delta m)^(-a) →
      ∀E:Finset TubeLabel,D.used⊆E → branchUniformAt E m →
      ∃b:ℕ,0 < b ∧
      (∀v∈D.used.image (coarseLabel m),(pointFiber m E v).card=b) ∧
      ∀I:Finset (ℝ×ℝ),(∀J∈I,delta n ≤ J.2 ∧ J.2 ≤ 1) →
        (∑J∈I,J.2^β) ≤ 1/(4*A) →
        max (c/(4*(Nat.log 2 M+1))*(delta m)^(-1+ε)*(M:ℝ)/b)
            ((delta n)^(-s)/(2*A)) ≤
          (((D.used.image (coarseLabel m)).filter (fun v=>¬wwHorizontalCut n I v)).card:ℝ):=by
  obtain ⟨a,ha,H⟩:=actual_WW_local_high_dimension hs₀ hs₁ hε
  refine ⟨a,ha,?_⟩
  intro C₀ hC₀
  obtain ⟨c,hc,N₀,HN⟩:=H C₀ hC₀
  refine ⟨c,hc,N₀,?_⟩
  intro n m hm q s t β A B C hs hs1 ht ht2 hst hβ hβs hA hB hC M hM D hPar hNC hAa hBa E hE hEU
  obtain ⟨b,hb,hbE⟩:=hEU
  have hU:∀v∈D.used.image (coarseLabel m),(pointFiber m E v).card=b:=fun v hv=>
    hbE v (Finset.image_subset_image hE hv)
  refine ⟨b,hb,hU,?_⟩
  intro I hI hSmall
  let R:=fun p=>(D.rows p).filter (fun T=>¬wwHorizontalCut n I (coarseLabel m T))
  let k:ℕ:=(M+1)/2
  have hk:0 < k:=by dsimp[k];omega
  have hkM:k ≤ M:=by dsimp[k];omega
  have hM2:M ≤ 2*k:=by dsimp[k];omega
  have hR:∀p∈D.P,k ≤ (R p).card:=by
    intro p hp
    have H':=ww_actual_cut_retains_half n m (hs₀.le.trans hs) hs1 hβ hβs hA (D.rows p) (D.row_nc p hp) I hI hSmall
    rw[D.row_card p hp] at H'
    have hCast:(M:ℝ) ≤ 2*(R p).card:=by linarith only [H']
    have hNat:M ≤ 2*(R p).card:=by exact_mod_cast hCast
    dsimp[k];omega
  let W:=fun p:GridPoint=>if hp:p∈D.P then (Finset.exists_subset_card_eq (hR p hp)).choose else ∅
  have hW:∀p∈D.P,W p⊆R p∧(W p).card=k:=by
    intro p hp;dsimp[W];rw[dif_pos hp];exact (Finset.exists_subset_card_eq (hR p hp)).choose_spec
  have hWW:∀p∈D.P,W p⊆D.rows p:=fun p hp=>(hW p hp).1.trans (Finset.filter_subset _ _)
  let F:NiceConfig (n+m) s (A*2) C k:=
    {P:=D.P,U:=D.P.biUnion W,rows:=W,P_pos:=D.P_pos,P_box:=D.P_box,
     row_sub:=fun p hp T hT=>Finset.mem_biUnion.mpr ⟨p,hp,hT⟩,
     row_card:=fun p hp=>(hW p hp).2,
     row_nc:=by
       intro p hp
       apply slopeNC_subset (hWW p hp) (zero_le_one.trans hA) (fun r hr=>(delta_pos _).le.trans hr) _ (D.row_nc p hp)
       rw[D.row_card p hp,(hW p hp).2];exact_mod_cast hM2,
     row_inc:=fun p hp T hT=>D.row_inc p hp T (hWW p hp hT)}
  have hLog:(Nat.log 2 k:ℝ) ≤ Nat.log 2 M:=by exact_mod_cast Nat.log_mono_right hkM
  have hAa':4*(A*2)*((Nat.log 2 k:ℝ)+1) ≤ (delta m)^(-a):=by
    calc
      _ ≤ 4*(A*2)*((Nat.log 2 M:ℝ)+1):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 8*A*((Nat.log 2 M:ℝ)+1):=by ring
      _ ≤ _:=hAa
  have hBa':B*((Nat.log 2 k:ℝ)+1) ≤ (delta m)^(-a):=
    (mul_le_mul_of_nonneg_left (by linarith) hB).trans hBa
  have hGain:=HN n m hm q s t (A*2) B C hs hs1 ht ht2 hst (by linarith) hB hC k hk F hPar hNC hAa' hBa'
  let U:=(D.used.image (coarseLabel m)).filter (fun v=>¬wwHorizontalCut n I v)
  have hFU:F.U⊆D.used:=by
    intro T hT;obtain ⟨p,hp,hT⟩:=Finset.mem_biUnion.mp hT
    exact Finset.mem_biUnion.mpr ⟨p,hp,hWW p hp hT⟩
  have hFcoarse:F.U.image (coarseLabel m)⊆U:=by
    intro v hv
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨p,hp,hT'⟩:=Finset.mem_biUnion.mp hT
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (hFU hT),(Finset.mem_filter.mp ((hW p hp).1 hT')).2⟩
  have hLow:F.U.card ≤ U.card*b:=by
    calc
      _=∑v∈F.U.image (coarseLabel m),(pointFiber m F.U v).card:=Finset.card_eq_sum_card_image _ _
      _ ≤ ∑v∈F.U.image (coarseLabel m),(pointFiber m E v).card:=Finset.sum_le_sum (fun v hv=>Finset.card_le_card (Finset.filter_subset_filter _ (hFU.trans hE)))
      _ ≤ ∑v∈U,(pointFiber m E v).card:=Finset.sum_le_sum_of_subset_of_nonneg hFcoarse (fun _ _ _=>Nat.zero_le _)
      _=_:=Finset.sum_const_nat (fun v hv=>hU v (Finset.mem_filter.mp hv).1)
  have hkR:0 < (k:ℝ):=by exact_mod_cast hk
  have hbR:0 < (b:ℝ):=by exact_mod_cast hb
  have hLowR:(F.U.card:ℝ) ≤ U.card*b:=by exact_mod_cast hLow
  have hGain':(c/(4*(Nat.log 2 M+1)))*(delta m)^(-1+ε)*(M:ℝ) ≤ (F.U.card:ℝ):=by
    have H':=(le_div_iff₀ hkR).1 hGain
    have hM2R:(M:ℝ) ≤ 2*k:=by exact_mod_cast hM2
    have hDen:0 < 2*((Nat.log 2 M:ℝ)+1):=by positivity
    have hDen':0 < 2*((Nat.log 2 k:ℝ)+1):=by positivity
    have hDiv:c/(2*((Nat.log 2 M:ℝ)+1)) ≤ c/(2*((Nat.log 2 k:ℝ)+1)):=
      div_le_div_of_nonneg_left hc.le hDen' (by linarith)
    have hK:(M:ℝ)/2 ≤ k:=by linarith
    calc
      _=(c/(2*((Nat.log 2 M:ℝ)+1)))*(delta m)^(-1+ε)*((M:ℝ)/2):=by field_simp [show (Nat.log 2 M:ℝ)+1≠0 by positivity] <;> ring
      _ ≤ (c/(2*((Nat.log 2 k:ℝ)+1)))*(delta m)^(-1+ε)*k:=mul_le_mul
        (mul_le_mul_of_nonneg_right hDiv (Real.rpow_nonneg (delta_pos m).le _)) hK (by positivity) (mul_nonneg (div_nonneg hc.le hDen'.le) (Real.rpow_nonneg (delta_pos m).le _))
      _ ≤ _:=H'
  apply max_le
  · exact (div_le_iff₀ hbR).2 (hGain'.trans hLowR)
  · obtain ⟨p,hp⟩:=D.P_pos
    let V:=R p
    have hVcoarse:V.image (coarseLabel m)⊆U:=by
      intro v hv;obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hv
      obtain ⟨hT,hT'⟩:=Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,hT⟩),hT'⟩
    have hFib:∀v∈V.image (coarseLabel m),((V.filter (fun T=>coarseLabel m T=v)).card:ℝ) ≤ A*(delta n)^s*M:=by
      intro v hv
      have hs':V.filter (fun T=>coarseLabel m T=v)⊆
          (D.rows p).filter (fun T=>|gridX (delta (n+m)) T-gridX (delta n) v| ≤ delta n):=by
        intro T hT
        obtain ⟨hT,he⟩:=Finset.mem_filter.mp hT
        have hO:=offsets_general n m T
        rw[he] at hO
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1,by rw[abs_of_nonneg hO.1];exact hO.2.1.le⟩
      have H':=D.row_nc p hp (gridX (delta n) v) (delta n) (delta_add_le_left n m)
      rw[D.row_card p hp] at H'
      exact (by exact_mod_cast Finset.card_le_card hs' : (_:ℝ) ≤ _).trans H'
    have hVLow:(M:ℝ)/2 ≤ V.card:=by
      have H':=ww_actual_cut_retains_half n m (hs₀.le.trans hs) hs1 hβ hβs hA (D.rows p) (D.row_nc p hp) I hI hSmall
      rw[D.row_card p hp] at H'
      exact H'
    have hVBound:(V.card:ℝ) ≤ (U.card:ℝ)*(A*(delta n)^s*M):=by
      calc
        _=∑v∈V.image (coarseLabel m),((V.filter (fun T=>coarseLabel m T=v)).card:ℝ):=by rw[←Nat.cast_sum];exact_mod_cast Finset.card_eq_sum_card_image _ _
        _ ≤ ∑v∈V.image (coarseLabel m),A*(delta n)^s*M:=Finset.sum_le_sum hFib
        _ ≤ ∑v∈U,A*(delta n)^s*M:=Finset.sum_le_sum_of_subset_of_nonneg hVcoarse (fun _ _ _=>mul_nonneg (mul_nonneg (zero_le_one.trans hA) (Real.rpow_nonneg (delta_pos n).le _)) (Nat.cast_nonneg _))
        _=_:=by simp[nsmul_eq_mul]
    have hMP:0 < (M:ℝ):=by exact_mod_cast hM
    have hRpow:0 < (delta n)^s:=Real.rpow_pos_of_pos (delta_pos n) _
    have hA2:0 < 2*A:=by linarith
    have H':(1:ℝ)/2 ≤ (U.card:ℝ)*(A*(delta n)^s):=by
      apply (mul_le_mul_iff_of_pos_right hMP).mp
      convert hVLow.trans hVBound using 1 <;> ring
    rw[Real.rpow_neg (delta_pos n).le,inv_eq_one_div]
    apply (div_le_iff₀ hA2).2
    apply (div_le_iff₀ hRpow).2
    nlinarith only [H']

end
end R532.OS29
