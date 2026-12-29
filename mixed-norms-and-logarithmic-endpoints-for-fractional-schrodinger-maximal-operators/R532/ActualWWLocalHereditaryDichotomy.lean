module
public import R532.ActualWWDWUnconditional
public import R532.ActualWWHereditaryThickness
public import R532.ActualWWThickAt
public import R532.ActualWWDichotomyCases

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 6500000

/-- High suffix with actual hereditary thick support. K1 is the true
union of retained local rows in the same dual parent, and every
small-content horizontal deletion keeps quantitative thick support.
The exact per-coarse-cell fine carrier mass is retained. -/
def WWGridHereditaryAt (n m:ℕ)(C ε c s θ A:ℝ)(M:ℕ)
    (P:Finset GridPoint)(rows:GridPoint→Finset TubeLabel)(E:Finset TubeLabel):Prop:=
  ∀p∈P,
    let U:=(pointFiber m P (coarseLabel m p)).biUnion rows
    let K₁:=U.image (coarseLabel m)
    ∃b:ℕ,0<b∧
      (∀v∈K₁,incidence (delta n) (C+4) (coarseLabel m p) v) ∧
      (∀v∈K₁,(pointFiber m E v).card=b) ∧
      (∀v∈K₁,v∈E.image (coarseLabel m)) ∧
      ∀I:Finset (ℝ×ℝ),(∀J∈I,delta n ≤ J.2 ∧ J.2 ≤ 1) →
        (∑J∈I,J.2^θ) ≤ 1/(4*A) →
        max (c/(4*(Nat.log 2 M+1))*(delta m)^(-1+ε)*(M:ℝ)/b)
            ((delta n)^(-s)/(2*A)) ≤
          ((K₁.filter (fun v=>¬wwHorizontalCut n I v)).card:ℝ)

theorem ww_castNice_fields {N n M:ℕ}{s A C:ℝ}(he:N=n)(D:NiceConfig N s A C M):
    let F:NiceConfig n s A C M:=he ▸ D
    F.P=D.P ∧ F.rows=D.rows ∧ F.used=D.used:=by subst n;exact ⟨rfl,rfl,rfl⟩

/-- Actual uniform finite-grid WW Proposition 3.10. The larger E is
the actual preuniformized shade carrier; the selected used labels
are a subset. The three alternatives are genuine multiplicity,
genuine occupied shade labels, or a same suffix with true thick
parent and retained point fibers. -/
theorem actual_WW_local_hereditary_dichotomy {s₀ ν ηcap:ℝ}
    (hs₀:0 < s₀)(hs₁:s₀  ≤  1)(hν:0 < ν)(hCap:0 < ηcap):
    ∃η:ℝ,0 < η  ∧  η ≤ ηcap  ∧  η ≤ 1  ∧ 
      ∀T:ℕ,0 < T → ∀C₀:ℕ,1 ≤ C₀ → ∃c:ℝ,0 < c ∧ ∃m₀:ℕ,
      ∀m ≥ m₀,∀s C:ℝ,s₀ ≤ s → s ≤ 1 → 0 ≤ C → C+2 ≤ C₀ → 
      ∀M:ℕ,0 < M → ∀D:NiceConfig (T*m) s ((delta (T*m))^(-η)) C M,
      D.U=D.used → 
      (∀j ≤ m,branchUniformAt D.P (T*j)) → 
      (∀j ≤ m,(delta (T*j))^(-s)*(delta (T*m))^η ≤ ((branchNodes T m D.P j).card:ℝ)) → 
      (delta (T*m))^(-s+η) ≤ (M:ℝ) → (M:ℝ) ≤ (delta (T*m))^(-s-η) → 
      ∀E:Finset TubeLabel,D.used⊆E → 
      (∀j ≤ m,branchUniformAt E (T*j)) → 
      (∀p∈D.P,∀j ≤ m,branchUniformAt (D.rows p) (T*j)) → 
      ∀B:ℝ,0 ≤ B → 
      (∀v∈D.used,((fiber D.P D.rows v).card:ℝ) ≤ B*(M:ℝ)*D.P.card/D.U.card) → 
      ∀t:ℝ,0 ≤ t → t ≤ 2 →
      (∀v∈D.used,((fiber D.P D.rows v).card:ℝ) ≤ B*(delta (T*m))^((s-t)/2)) ∨ 
      (delta (T*m))^(-(3*s+t)/2+η+ν) ≤ (D.U.card:ℝ) ∨ 
      ∃k < m,Real.sqrt η*(m:ℝ) ≤ (m-k:ℕ) ∧ 
        WWGridHereditaryAt (T*k) (T*(m-k)) C (ν/4) c s (min s (min t (2-t))) ((delta (T*m))^(-η)) M D.P D.rows E:=by
  obtain ⟨a,ha,HThick⟩:=actual_WW_hereditary_thick_parent hs₀ hs₁ (show 0 < ν/4 by positivity)
  let ecap:=min ηcap (min (s₀^4) (min ((a/4)^2) 1))
  have hecap:0 < ecap:=lt_min hCap (lt_min (by positivity) (lt_min (by positivity) zero_lt_one))
  obtain ⟨η,hη,hηcap,hη1,HDW⟩:=actual_DW54_WW38 hs₀ hs₁ hν hecap
  have hηuser:η ≤ ηcap:=hηcap.trans (min_le_left _ _)
  have hηs:η ≤ s₀^4:=hηcap.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηa:η ≤ (a/4)^2:=hηcap.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hRootS:η^(1/4:ℝ) ≤ s₀:=by
    refine (Real.rpow_le_rpow hη.le hηs (by norm_num)).trans_eq ?_
    rw [←Real.rpow_natCast,←Real.rpow_mul hs₀.le];norm_num
  have hRootA:Real.sqrt η ≤ a/4:=(Real.sqrt_le_sqrt hηa).trans_eq (Real.sqrt_sq (by positivity))
  have hRoot:0 < Real.sqrt η:=Real.sqrt_pos.2 hη
  have hηlen:2*η ≤ a*Real.sqrt η:=by
    have H:=mul_le_mul_of_nonneg_right hRootA hRoot.le
    nlinarith only [H,Real.sq_sqrt hη.le,mul_nonneg ha.le hRoot.le]
  refine ⟨η,hη,hηuser,hη1,?_⟩
  intro T hT C₀ hC₀
  obtain ⟨N₁,H₁⟩:=HDW T hT C₀ hC₀
  obtain ⟨c,hc,N₂,H₂⟩:=HThick (C₀+2) (by omega)
  obtain ⟨N₃,H₃⟩:=dyadic_poly_eventual hη 24 (by norm_num) 1
  obtain ⟨N₄,hN₄⟩:=exists_nat_gt ((N₂:ℝ)/Real.sqrt η+1)
  refine ⟨c,hc,max N₁ (max N₃ N₄),?_⟩
  intro m hm s C hs hs1 hC hC₀' M hM D hUsed hUni hCover hMlow hMhigh E hE hEU hRU B hB hMult t ht ht2
  let N:=T*m
  let d:=delta N
  let K:=d^(-η)
  have hd:0 < d:=delta_pos N
  have hd1:d ≤ 1:=delta_le_one N
  have hK:1 ≤ K:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
  have hM0:0 < (M:ℝ):=by exact_mod_cast hM
  have hU0:0 < (D.U.card:ℝ):=by
    obtain ⟨p,hp⟩:=D.P_pos
    have h1:M ≤ D.U.card:=(D.row_card p hp).symm.le.trans (Finset.card_le_card (D.row_sub p hp))
    exact_mod_cast hM.trans_le h1
  rcases H₁ m ((le_max_left _ _).trans hm) s C hs hs1 hC hC₀' M hM D hUni hCover with hLow|hHigh
  · by_cases hVol:d^(-(3*s+t)/2+η+ν) ≤ (D.U.card:ℝ)
    · exact Or.inr (Or.inl hVol)
    · left
      intro v hv
      rcases ww_actual_DW_small_or_large (t:=t) hd hM0 (Nat.cast_nonneg (α:=ℝ) D.P.card) hU0 hB hMlow hLow (hMult v hv) with h|h
      · exact h
      · exact (hVol h).elim
  · right;right
    obtain ⟨k,hk,hLen,hLoc⟩:=hHigh
    let n:=T*k
    let l:=T*(m-k)
    have hTotal:N=n+l:=by dsimp[N,n,l];rw [←Nat.mul_add];congr;omega
    have hN₂:N₂ ≤ l:=by
      have hN4:(N₄:ℝ) ≤ m:=by exact_mod_cast (le_max_right _ _).trans ((le_max_right _ _).trans hm)
      have h1:(N₂:ℝ)/Real.sqrt η ≤ m:=by linarith
      have h2:(N₂:ℝ) ≤ Real.sqrt η*m:=by
        have H: (N₂:ℝ)  ≤  m*Real.sqrt η:=(div_le_iff₀ hRoot).1 h1
        rwa [mul_comm] at H
      have h3:(N₂:ℝ) ≤ (m-k:ℕ):=h2.trans hLen
      exact (by exact_mod_cast h3 : N₂ ≤ m-k).trans (by dsimp[l];simpa using Nat.mul_le_mul_right (m-k) (show 1 ≤ T by omega))
    have hml:m ≤ N:=by dsimp[N];simpa using Nat.mul_le_mul_right m (show 1 ≤ T by omega)
    have hN₃:N₃ ≤ N:=((le_max_left _ _).trans ((le_max_right _ _).trans hm)).trans hml
    have hPoly:24*((N:ℝ)+3) ≤ K:=by simpa only [pow_one] using H₃ N hN₃
    have hMup:(M:ℝ) ≤ (2:ℝ)^(2*N):=by
      have H: (M:ℝ) ≤ d^(-2:ℝ):=hMhigh.trans (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by linarith))
      dsimp[d] at H
      rw [delta_rpow] at H
      rw [←Real.rpow_natCast,Nat.cast_mul,Nat.cast_ofNat]; rw [neg_neg] at H 
      exact H
    have hMnat:M ≤ (2:ℕ)^(2*N):=by exact_mod_cast hMup
    have hLog:Nat.log 2 M ≤ 2*N:=(Nat.log_mono_right hMnat).trans_eq (Nat.log_pow (by norm_num : 1<2) _)
    have hL:8*((Nat.log 2 M:ℝ)+1) ≤ K:=by
      have H:(Nat.log 2 M:ℝ) ≤ 2*(N:ℝ):=by exact_mod_cast hLog
      linarith
    have hLen':Real.sqrt η*N ≤ (l:ℝ):=by
      dsimp[N,l];push_cast
      nlinarith only [mul_le_mul_of_nonneg_left hLen (show 0 ≤ (T:ℝ) by positivity)]
    have hPow:K^2 ≤ (delta l)^(-a):=by
      dsimp[K,d]
      rw [delta_rpow_nat_pow,delta_rpow,delta_rpow]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right hηlen (Nat.cast_nonneg (α:=ℝ) N),
        mul_le_mul_of_nonneg_left hLen' ha.le]
    have hAa:8*K*((Nat.log 2 M:ℝ)+1) ≤ (delta l)^(-a):=by
      exact (by rw [show 8*K*((Nat.log 2 M:ℝ)+1)=K*(8*((Nat.log 2 M:ℝ)+1)) by ring,pow_two]
                exact mul_le_mul_of_nonneg_left hL (zero_le_one.trans hK) : _ ≤ K^2).trans hPow
    have hBa:K*((Nat.log 2 M:ℝ)+1) ≤ (delta l)^(-a):=by
      exact (by nlinarith [mul_nonneg (zero_le_one.trans hK) (show 0 ≤ ((Nat.log 2 M:ℝ)+1) by positivity)] : 
        K*((Nat.log 2 M:ℝ)+1) ≤ 8*K*((Nat.log 2 M:ℝ)+1)).trans hAa
    let u:=2-s+η^(1/4:ℝ)
    have hu:0 ≤ u:=by dsimp[u];linarith [Real.rpow_nonneg hη.le (1/4:ℝ)]
    have hu2:u ≤ 2:=by dsimp[u];linarith
    have hus:2 ≤ s+u:=by dsimp[u];linarith [Real.rpow_nonneg hη.le (1/4:ℝ)]
    have hNC:∀q∈D.P.image (coarseLabel l),pointNC (delta l) u K (localPoints l D.P q):=by
      intro q hq
      have hq':q∈branchNodes T m D.P k:=by rw [branch_nodes_eq];exact hq
      have H:=(hLoc q hq').1
      have he:branchNodes T m D.P m=D.P:=by
        rw [branch_nodes_eq,Nat.sub_self,Nat.mul_zero]
        have hi:coarseLabel 0=id:=by funext p;simp [coarseLabel,gridBase]
        rw [hi,Finset.image_id]
      rw [branch_local_eq,he] at H
      exact H
    refine ⟨k,hk,hLen,?_⟩
    let θ:=min s (min t (2-t))
    have hθ:0 ≤ θ:=le_min (hs₀.le.trans hs) (le_min ht (by linarith))
    have hθs:θ ≤ s:=min_le_left _ _
    -- Reindex the same actual family, not a second local selection.
    let D₀:NiceConfig (n+l) s K C M:=hTotal ▸ D
    have hPP:D₀.P=D.P:=(ww_castNice_fields hTotal D).1
    have hRR:D₀.rows=D.rows:=(ww_castNice_fields hTotal D).2.1
    have hUsed0:D₀.used⊆E:=by rw[(ww_castNice_fields hTotal D).2.2];exact hE
    intro p hp
    let q:=coarseLabel l p
    have hq:q∈D₀.P.image (coarseLabel l):=by rw[hPP];exact Finset.mem_image_of_mem _ hp
    let F:=wwParentNice D₀ q hq
    have hPar:∀p∈F.P,coarseLabel l p=q:=fun z hz=>(Finset.mem_filter.mp hz).2
    have hLoc':pointNC (delta l) u K (F.P.image (localLabel l)):=by
      change pointNC (delta l) u K (localPoints l D₀.P q)
      rw[hPP]
      exact hNC q (by rwa[hPP] at hq)
    have hFE:F.used⊆E:=by
      intro z hz
      obtain ⟨r,hr,hzR⟩:=Finset.mem_biUnion.mp hz
      exact hUsed0 (Finset.mem_biUnion.mpr ⟨r,(Finset.mem_filter.mp hr).1,hzR⟩)
    obtain ⟨bb,hbb,hCarrier,hCut⟩:=H₂ n l hN₂ q s u θ K K C hs hs1 hu hu2 hus hθ hθs hK (zero_le_one.trans hK)
      (by push_cast;linarith) M hM F hPar hLoc' hAa hBa E hFE (hEU (m-k) (Nat.sub_le _ _))
    have hK1:F.used= (pointFiber l D.P q).biUnion D.rows:=by
      change (pointFiber l D₀.P q).biUnion D₀.rows=(pointFiber l D.P q).biUnion D.rows
      rw[hPP,hRR]
    refine ⟨bb,hbb,?_,?_,?_,?_⟩
    · intro v hv
      have hv':v∈F.used.image (coarseLabel l):=by rw[hK1];exact hv
      obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hv'
      obtain ⟨z,hz,hT'⟩:=Finset.mem_biUnion.mp hT
      have hI:=F.row_inc z hz T hT'
      have hCoarse:=coarse_incidence_general n l hC (F.P_box z hz) hI.2 hI.1
      rw[hPar z hz] at hCoarse
      exact hCoarse
    · intro v hv
      exact hCarrier v (by rw[hK1];exact hv)
    · intro v hv
      exact Finset.image_subset_image hFE (by rw[hK1];exact hv)
    · intro I hI hSmall
      have HH:=hCut I hI hSmall
      rw[hK1] at HH
      exact HH

end
end R532.OS29
