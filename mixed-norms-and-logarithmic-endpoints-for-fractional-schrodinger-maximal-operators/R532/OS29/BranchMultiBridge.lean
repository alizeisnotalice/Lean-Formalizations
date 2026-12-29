module
public import R532.OS29.BranchBlockRatio

@[expose] public section
namespace R532.OS29
open Set Filter Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

theorem list_sum_take_succ_getD (L:List ℕ)(j:ℕ):
    (L.take (j+1)).sum=(L.take j).sum+L.getD j 0:=by
  induction L generalizing j with
  |nil=>simp
  |cons a L ih=>cases j with
    |zero=>simp
    |succ j=>simp [List.take_succ_cons,List.getD_cons_succ,ih,Nat.add_assoc]

theorem branch_schedule_width {ι:Type*}{a b:ι→ℕ}{S:Finset ι}{N:ℕ}(D:BranchSchedule a b S N)
    (w:ℕ){i:ι}(hi:i∈S):
    rwMultiBlock (D.L.map (w*·)) (D.index i)=w*(b i-a i):=by
  unfold rwMultiBlock
  rw [list_weight_get,D.width i hi]

theorem branch_schedule_suffix {ι:Type*}{a b:ι→ℕ}{S:Finset ι}{N:ℕ}(D:BranchSchedule a b S N)
    (w:ℕ){i:ι}(hi:i∈S):
    rwMultiSuffix (D.L.map (w*·)) (D.index i)=w*(N-b i):=by
  unfold rwMultiSuffix
  rw [list_weight_take,D.suffix i hi]

theorem branch_schedule_parent_suffix {ι:Type*}{a b:ι→ℕ}{S:Finset ι}{N:ℕ}(D:BranchSchedule a b S N)
    (w:ℕ){i:ι}(hi:i∈S)(hab:a i ≤ b i)(hb:b i ≤ N):
    rwMultiSuffix (D.L.map (w*·)) (D.index i+1)=w*(N-a i):=by
  unfold rwMultiSuffix
  rw [list_weight_take,list_sum_take_succ_getD,D.suffix i hi,D.width i hi]
  congr 1; omega

theorem branch_schedule_parent {f:ℝ→ℝ}{s ε:ℝ}{m:ℕ}(R:RoundedBranch f s ε m)
    (S:BranchSchedule R.a R.b Finset.univ m)(w:ℕ)(P:Finset GridPoint)(i:Fin R.size):
    rwMultiParent P (S.L.map (w*·)) (S.index i)=branchNodes w m P (R.a i):=by
  unfold rwMultiParent
  rw [branch_schedule_parent_suffix S w (Finset.mem_univ i) (R.bounds i).1.le (R.bounds i).2,branch_nodes_eq]

theorem branch_schedule_local {f:ℝ→ℝ}{s ε:ℝ}{m:ℕ}(R:RoundedBranch f s ε m)
    (S:BranchSchedule R.a R.b Finset.univ m)(w:ℕ)(P:Finset GridPoint)(i:Fin R.size)(q:GridPoint):
    rwMultiLocal P (S.L.map (w*·)) (S.index i) q=branchLocal w m P (R.a i) (R.b i) q:=by
  unfold rwMultiLocal
  rw [branch_schedule_width S w (Finset.mem_univ i),branch_schedule_suffix S w (Finset.mem_univ i),branch_local_eq,branch_nodes_eq]

theorem branch_schedule_total {f:ℝ→ℝ}{s ε:ℝ}{m:ℕ}(R:RoundedBranch f s ε m)
    (S:BranchSchedule R.a R.b Finset.univ m)(w:ℕ):
    rwMultiTotal (S.L.map (w*·))=w*m:=by rw [rwMultiTotal_eq_sum,list_weight_sum,S.total]

theorem branch_schedule_uniform {f:ℝ→ℝ}{s ε:ℝ}{m:ℕ}(R:RoundedBranch f s ε m)
    (S:BranchSchedule R.a R.b Finset.univ m)(w:ℕ)(P:Finset GridPoint)(hU:∀k ≤ m,branchUniformAt P (w*k)):
    ∀j ≤ (S.L.map (w*·)).length,rwMultiUniform P (rwMultiSuffix (S.L.map (w*·)) j):=by
  intro j hj
  unfold rwMultiSuffix
  rw [list_weight_take]
  apply hU
  have h:=List.sum_take_add_sum_drop S.L j
  rw [S.total] at h
  omega

def NiceConfig.castDepth {n n' M:ℕ}{s A C:ℝ}(D:NiceConfig n s A C M)(h:n=n'):NiceConfig n' s A C M:=
  h ▸ D
theorem NiceConfig.castDepth_P {n n' M:ℕ}{s A C:ℝ}(D:NiceConfig n s A C M)(h:n=n'):
    (D.castDepth h).P=D.P:=by subst n'; rfl
theorem NiceConfig.castDepth_U {n n' M:ℕ}{s A C:ℝ}(D:NiceConfig n s A C M)(h:n=n'):
    (D.castDepth h).U=D.U:=by subst n'; rfl

def branchHigh {f:ℝ→ℝ}{s ε:ℝ}{m:ℕ}(R:RoundedBranch f s ε m)(t:ℝ)(i:Fin R.size):Prop:=
    R.good i=true∧t ≤ R.u i

/-- All normal/regular block ratios from the exact actual common
recursive refinement; no assumed incidence gain. -/
theorem actual_branch_all_block_ratios {v m M lmax:ℕ}{s ε t C Cmax K α:ℝ}
    (hs:0 < s)(hs1:s < 1)(hst:s < t)(ht2:t ≤ 2)(hε:0 ≤ ε)(hv:0 < v)(hm:0 < m)
    (hK:4 ≤ K)(hC:1 ≤ C)(hCmax:C+4*lmax ≤ Cmax)(hKC:8*Cmax ≤ K)
    (hKn:((2*v*m:ℕ):ℝ)+1 ≤ K)(hGeom:25*((2:ℝ)^(2*v))^2 ≤ K)(hM:0 < M)
    {P:Finset GridPoint}(hP:P.Nonempty)(hU:∀j ≤ m,branchUniformAt P ((2*v)*j))
    (R:RoundedBranch (branchNormalizedProfile (2*v) m hm P) s ε m)
    (S:BranchSchedule R.a R.b Finset.univ m)
    (hLen:S.L.length ≤ lmax)
    (D:NiceConfig (rwMultiTotal (S.L.map ((2*v)*·))) s K C M)(hD:D.P=P)
    (W:RWMultiResult (K:=K) (B:=1) (S.L.map ((2*v)*·)) D P)
    (hα:0 < α)
    (hReg:∀i,branchHigh R t i→∀M':ℕ,0 < M'→
      ∀E:NiceConfig (v*(R.b i-R.a i)+v*(R.b i-R.a i)) s ((delta (v*(R.b i-R.a i)))^(-α)) Cmax M',
      pointNC (delta (v*(R.b i-R.a i)+v*(R.b i-R.a i))) (R.u i) ((delta (v*(R.b i-R.a i)))^(-α)) E.P→
      ((E.P.image (coarseLabel (v*(R.b i-R.a i)))).card:ℝ) ≤ (delta (v*(R.b i-R.a i)))^(-α)*(delta (v*(R.b i-R.a i)))^(-R.u i)→
      (delta (v*(R.b i-R.a i)))^(-α)*(delta (v*(R.b i-R.a i)+v*(R.b i-R.a i)))^(-s) < (E.U.card:ℝ)/M')
    (hGoodLoss:∀i,branchHigh R t i→
      K^(1+7*lmax+10*(lmax+1)^2+4)*(delta ((2*v)*(R.b i-R.a i)))^(-ε) ≤ (delta (v*(R.b i-R.a i)))^(-α)):
    ∀i:Fin R.size,
      (delta ((2*v)*(R.b i-R.a i)))^(-s+ε-(if branchHigh R t i then α/2 else 0))/
        K^(1+7*lmax+10*(lmax+1)^2+4) ≤ W.ratio (S.index i):=by
  intro i
  let w:=2*v
  let c:=R.a i
  let d:=R.b i
  let n:=w*(d-c)
  let a:=1+7*lmax
  let b:=10*(lmax+1)^2+1
  let Epow:=a+b+3
  let L:=S.L.map ((2*v)*·)
  let j:=S.index i
  let f:=branchNormalizedProfile (2*v) m hm P
  have hK1:1 ≤ K:=by linarith
  have hKp:0 < K:=by linarith
  have hCmax1:1 ≤ Cmax:=by linarith [Nat.cast_nonneg (α:=ℝ) lmax]
  have hnEq:rwMultiBlock L j=n:=branch_schedule_width S w (Finset.mem_univ i)
  have hj:j < L.length:=by simpa [L,j] using S.index_lt i (Finset.mem_univ i)
  have hWsub:W.P⊆P:=Eq.mp (congrArg (fun Q=>W.P⊆Q) hD) W.sub
  obtain ⟨q,hq⟩:=W.pos.image (coarseLabel (rwMultiSuffix L (j+1)))
  have hq':q∈rwMultiParent W.P L j:=hq
  have hqP:q∈rwMultiParent P L j:=Finset.image_subset_image hWsub hq
  have hqN:q∈branchNodes w m P c:=by rwa [branch_schedule_parent] at hqP
  obtain ⟨hMass,M',hM',A',C',hA',hC',H,hHP,hRatio⟩:=W.local_data j hj q hq'
  let H' : NiceConfig n s (K^a) Cmax M':=by
    have hA'':A'≤K^a:=by
      apply hA'.trans
      rw [show a=1+7*lmax by rfl,pow_add,pow_one]
      exact mul_le_mul_of_nonneg_left (pow_growth hK1 (by simpa [L] using Nat.mul_le_mul_left 7 hLen)) hKp.le
    have hC'':C'≤Cmax:=hC'.trans (by simpa [L] using (show C+4*(S.L.length:ℝ) ≤ Cmax by linarith [show (S.L.length:ℝ) ≤ lmax by exact_mod_cast hLen]))
    exact (H.enlarge_inc hA'' hC'').castDepth hnEq
  have hH'eq:H'.P=rwMultiLocal W.P L j q:=by
    rw [show H'.P=H.P by dsimp only [H']; rw [NiceConfig.castDepth_P]; rfl,hHP]
  have hUeq:H'.U=H.U:=by dsimp only [H']; rw [NiceConfig.castDepth_U]; rfl
  have hSub:H'.P⊆branchLocal w m P c d q:=by
    rw [hH'eq,←branch_schedule_local R S w P i q]
    exact Finset.image_subset_image (Finset.filter_subset_filter _ (Finset.image_subset_image hWsub))
  have hRefMass:((branchLocal w m P c d q).card:ℝ) ≤ K^(10*(lmax+1)^2)*H'.P.card:=by
    rw [←branch_schedule_local R S w P i q,hH'eq]
    exact hMass.trans (mul_le_mul_of_nonneg_right (branch_rw_loss_fixed hK (by simpa [L] using hLen)) (by positivity))
  have hLower:∀x∈Icc ((c:ℝ)/m) ((d:ℝ)/m),f ((c:ℝ)/m)+R.u i*(x-(c:ℝ)/m)-ε*((d:ℝ)/m-(c:ℝ)/m) ≤ f x:=by
    intro x hx
    cases h:R.good i with
    |true=>have hh:=(abs_le.mp (R.affine i h x hx)).1; dsimp [f]; linarith
    |false=>obtain ⟨he,hh,_⟩:=R.normal i h; rw [he]; exact hh x hx
  have hNC:=branch_local_density_from_lower (w:=w) (m:=m) (c:=c) (d:=d) (by dsimp [w]; omega) hm
    (R.bounds i).1 (R.bounds i).2 hP hU hqN (hs.le.trans (R.slopes i).1) (R.slopes i).2 hε hLower
  have hNC':pointNC (delta n) (R.u i) (K^b*(delta n)^(-ε)) H'.P:=by
    have hh:=pointNC_subset hSub
      (show 0 ≤ 25*((2:ℝ)^w)^2*(delta n)^(-ε) by positivity [Real.rpow_nonneg (delta_pos n).le (-ε)])
      (fun r hr=>(delta_pos _).le.trans hr) hRefMass hNC
    apply pointNC_enlarge (delta_pos _) _ hh
    calc
      _ ≤ K*(delta n)^(-ε)*K^(10*(lmax+1)^2):=mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hGeom (Real.rpow_nonneg (delta_pos n).le _)) (by positivity)
      _ = _:=by dsimp [b]; rw [pow_add]; ring
  have hNormal:(delta n)^(-s+ε)/K^Epow ≤ W.ratio j:=by
    have hA:1 ≤ K^a:=one_le_pow₀ hK1
    have hB:1 ≤ K^b*(delta n)^(-ε):=one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos _) (delta_le_one _) (by linarith))
    have hN:=pointNC_lower_dimension (delta_pos n) hs.le (R.slopes i).1 hB hNC'
    have hnN:(n+1:ℝ) ≤ K:=by
      have h:n ≤ w*m:=Nat.mul_le_mul_left _ (by have h:=R.bounds i; dsimp [c,d]; omega)
      exact (by exact_mod_cast Nat.succ_le_succ h : (n+1:ℝ) ≤ (2*v*m:ℕ)+1).trans hKn
    have h:=nice_ratio_normal (a:=a) (b:=b) hs.le hs1.le hA hCmax1 (by linarith) hM' le_rfl le_rfl
      (by positivity [Real.rpow_nonneg (delta_pos n).le (-ε)]) hKC hnN H' hN
    rw [hUeq] at h
    exact h.trans hRatio
  by_cases hi:branchHigh R t i
  · have hEven:n=v*(d-c)+v*(d-c):=by dsimp [n,w]; ring
    let k:=v*(d-c)
    let A:=(delta k)^(-α)
    have hLoss:=hGoodLoss i hi
    change K^Epow*(delta n)^(-ε) ≤ A at hLoss
    have hd1:1 ≤ (delta n)^(-ε):=Real.one_le_rpow_of_pos_of_le_one_of_nonpos (delta_pos n) (delta_le_one n) (by linarith)
    have hEpow:K^Epow ≤ A:=(le_mul_of_one_le_right (show 0 ≤ K^Epow by positivity) hd1).trans hLoss
    have hAK:K^a ≤ A:=(pow_growth hK1 (by dsimp [Epow,b]; omega)).trans hEpow
    have hBK:K^b*(delta n)^(-ε) ≤ A:=(mul_le_mul_of_nonneg_right (pow_growth hK1 (by dsimp [Epow]; omega)) (Real.rpow_nonneg (delta_pos n).le _)).trans hLoss
    have hMid:=branch_local_midpoint_cover hv hm (R.bounds i).1 (R.bounds i).2 hP hU hqN (hs.le.trans (R.slopes i).1) (R.slopes i).2 hε (R.affine i hi.1)
    have hMid':((H'.P.image (coarseLabel k)).card:ℝ) ≤ A*(delta k)^(-R.u i):=by
      have hh:((H'.P.image (coarseLabel k)).card:ℝ) ≤ ((branchLocal w m P c d q).image (coarseLabel k)).card:=by
        exact_mod_cast Finset.card_le_card (Finset.image_subset_image hSub)
      apply hh.trans (hMid.trans _)
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (delta_pos k).le _)
      have hW:((2:ℝ)^w)^2 ≤ K:=by
        exact (le_mul_of_one_le_left (by positivity : 0 ≤ ((2:ℝ)^w)^2) (by norm_num : 1 ≤ (25:ℝ))).trans hGeom
      exact (mul_le_mul_of_nonneg_right (hW.trans (by simpa using pow_growth hK1 (show 1 ≤ Epow by dsimp [Epow]; omega))) (Real.rpow_nonneg (delta_pos n).le _)).trans hLoss
    let G:NiceConfig (k+k) s A Cmax M':=(H'.enlarge hAK).castDepth hEven
    have hGNC:pointNC (delta (k+k)) (R.u i) A G.P:=by
      have h:=pointNC_enlarge (delta_pos n) hBK hNC'
      rw [show G.P=H'.P by dsimp only [G]; rw [NiceConfig.castDepth_P]; rfl,←hEven]
      exact h
    have hGCov:((G.P.image (coarseLabel k)).card:ℝ) ≤ A*(delta k)^(-R.u i):=by rw [show G.P=H'.P by dsimp only [G];rw [NiceConfig.castDepth_P];rfl];exact hMid'
    have hGUn:G.U=H'.U:=by dsimp only [G]; rw [NiceConfig.castDepth_U]; rfl
    have hGood:=hReg i hi M' hM' G hGNC hGCov
    rw [hGUn,hUeq] at hGood
    have hEq:(delta k)^(-α)*(delta (k+k))^(-s)=(delta n)^(-s-α/2):=by
      have hHalf:(delta k)^(-α)=(delta n)^(-α/2):=by
        rw [hEven,delta_add,←pow_two,←Real.rpow_natCast,←Real.rpow_mul (delta_pos k).le]
        congr 1; norm_num; ring
      rw [←hEven,hHalf,←Real.rpow_add (delta_pos n)]
      congr 1; ring
    rw [hEq] at hGood
    simp only [hi,if_pos]
    have hd:=delta_pos n
    have hk1:1 ≤ K^Epow:=one_le_pow₀ hK1
    exact (div_le_self (Real.rpow_nonneg hd.le _) hk1).trans ((Real.rpow_le_rpow_of_exponent_ge hd (delta_le_one n) (by linarith)).trans (hGood.le.trans hRatio))
  · simpa [hi,n,w,c,d,Epow,a,b,j,Nat.add_assoc] using hNormal

end
end R532.OS29
