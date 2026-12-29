module
public import R532.OS29.RegularRefinement

@[expose] public section
namespace R532.OS29
open Set Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

theorem regular_power_loss {K γ u:ℝ}(hK:1≤K)(hγ:0<γ)(hu:u≤100/γ):
    K^u≤K^(100/γ):=Real.rpow_le_rpow_of_exponent_le hK hu

/-- Refined normalized failure implies the literal A.1 configuration;
no lower or upper absolute row-cardinality assumption. -/
theorem actual_regular_ratio_failure {n M:ℕ}{s t K C L:ℝ}
    (hs:0<s)(hs1:s<1)(hst:s<t)(ht2:t≤2)(hK:64≤K)
    (hKn:(12*n+1:ℝ)≤K)(hKbase:K≤(2:ℝ)^n)
    (hC:1≤C)(hKC:8*(C+4)≤K)(hKabs:3*(2*(C+4)+1)≤K)
    (hKabs2:(2*(C+4)+1)*(16*(C+4)+1)≤K^2)
    (hL:K^(100/((t-s)/4))≤L)(hM:0<M)
    (D:NiceConfig (n+n) s K C M)
    (hP:pointNC (delta (n+n)) t K D.P)
    (hCover:((D.P.image (coarseLabel n)).card:ℝ)≤K*(delta n)^(-t))
    (hRatio:(D.U.card:ℝ)/M≤K*(delta (n+n))^(-s)):
    Nonempty (A1Input n s t L C):=by
  let d:=delta n
  let v:=d^(-s)
  let γ:=(t-s)/4
  have hd:=delta_pos n
  have hv:0<v:=Real.rpow_pos_of_pos hd _
  have hγ:0<γ:=by dsimp [γ]; linarith
  have hγ1:γ≤1:=by dsimp [γ]; linarith
  have hK1:1≤K:=by linarith
  have hKp:0<K:=by linarith
  have hMp:0<(M:ℝ):=by exact_mod_cast hM
  have hKbase2:K≤(2:ℝ)^(n+n):=hKbase.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hKn2:(↑(n+n)+1:ℝ)≤K:=by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hKn1:(n+1:ℝ)≤K:=by linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hfKC:8*C≤K:=by linarith
  have hfabs:3*(2*C+1)≤K:=by linarith
  have hfabs2:(2*C+1)*(16*C+1)≤K^2:=by
    exact (mul_le_mul (by linarith : 2*C+1≤2*(C+4)+1) (by linarith : 16*C+1≤16*(C+4)+1) (by linarith) (by linarith)).trans hKabs2
  have hVeq:(delta (n+n))^(-s)=v^2:=by simpa [two_mul,v,d] using delta_inv_rpow_two n s
  have hfBase:(delta (n+n))⁻¹=((2:ℝ)^n)^2:=by rw [←Real.rpow_neg_one,delta_inv_base,pow_add,pow_two]
  have hMabs:(M:ℝ)≤K/(delta (n+n)):= (nice_row_absolute (by linarith) D).trans (div_le_div_of_nonneg_right hfabs (delta_pos _).le)
  have hVbase:v≤(2:ℝ)^n:=delta_inv_pow_le_base n hs1.le
  have hUabs:(D.U.card:ℝ)≤(2:ℝ)^(6*n):=by
    calc
      _ ≤ (K*v^2)*(M:ℝ):=by apply (div_le_iff₀ hMp).mp; simpa only [hVeq] using hRatio
      _ ≤ (K*v^2)*(K/(delta (n+n))):=mul_le_mul_of_nonneg_left hMabs (by positivity)
      _ = K^2*v^2*((2:ℝ)^n)^2:=by rw [div_eq_mul_inv,hfBase]; ring
      _ ≤ ((2:ℝ)^n)^2*((2:ℝ)^n)^2*((2:ℝ)^n)^2:=by gcongr
      _ = _:=by simp only [←pow_mul,←pow_add]; congr 1; omega
  have hUbound:D.U.card≤2^(6*n):=by exact_mod_cast hUabs
  obtain ⟨R⟩:=actual_regular_refinement hs.le hs1.le (by linarith) ht2 hK hKn (by linarith) hM D hUbound hP hCover
  let F:=R.decomposition
  let B:=F.coarse
  let U:=F.fineP.biUnion F.fineRows
  have hRsub:∀p∈F.fineP,F.fineRows p⊆D.rows p:=by
    intro p hp
    rw [←R.restrict_rows]
    exact F.row_sub p hp
  have hUsub:U⊆D.U:=by
    intro T hT; obtain ⟨p,hp,hT'⟩:=Finset.mem_biUnion.mp hT
    exact D.row_sub p (R.point_sub hp) (hRsub p hp hT')
  have hFineM:(M:ℝ)≤K^(7/γ)*v^2:=by
    have h:=nice_row_bound_from_ratio (i:=1) (j:=1) (b:=1) hs.le hs1.le hst ht2 hK1 hKp.le hC (by linarith) hM (by norm_num)
      (by simp) (by simp) hfKC hfabs hfabs2 hKn2 hKbase2 D hP (by simpa using hRatio)
    norm_num at h
    simpa only [γ,hVeq,show (1+1+1+4:ℝ)=7 by norm_num] using h
  have hCoarseRatio:(B.coarseNice.U.card:ℝ)/B.Mc≤K^(28:ℕ)*v:=by
    obtain ⟨q,hq⟩:=B.Q_pos
    let W:=F.locals q hq
    have hLocA:1≤K*K^7:=by have h:=loss_one_le hK1 7; nlinarith
    have hLoc:=nice_ratio_basic (i:=8) (j:=9) hs.le hs1.le hst.le hLocA (by positivity : 0≤K^9) (by linarith : 1≤C+2)
      hK1 W.Ml_pos (by ring_nf; exact le_rfl) le_rfl (by linarith) hKn1 (by linarith)
      W.Local (R.local_nc q hq hq)
    change v/K^(8+9+3:ℕ)≤(W.Local.U.card:ℝ)/W.Ml at hLoc
    have hh:F.coarse.coarseNice.U.card/(F.coarse.Mc:ℝ)*((W.Local.U.card:ℝ)/W.Ml)≤K^7*(K*v^2):=by
      apply (F.ratio q hq hq).trans
      rw [R.restrict_U]
      gcongr
      rwa [hVeq] at hRatio
    have hpos:0<v/K^(20:ℕ):=by positivity
    apply (mul_le_mul_iff_left₀ hpos).mp
    calc
      _ ≤ ((B.coarseNice.U.card:ℝ)/B.Mc)*((W.Local.U.card:ℝ)/W.Ml):=mul_le_mul_of_nonneg_left hLoc (by positivity)
      _ ≤ K^7*(K*v^2):=hh
      _ = _:=by field_simp [hKp.ne']
  have hCoarseM:(B.Mc:ℝ)≤K^(45/γ)*v:=by
    have hA:1≤K*K^4:=by have h:=loss_one_le hK1 4; nlinarith
    have h:=nice_row_bound_from_ratio (i:=5) (j:=8) (b:=28) hs.le hs1.le hst ht2 hA (by positivity : 0≤K^8)
      (by linarith : 1≤C+4) (by linarith) B.Mc_pos (by norm_num) (by ring_nf; exact le_rfl) le_rfl hKC hKabs hKabs2
      hKn1 hKbase B.coarseNice R.coarse_nc (by simpa using hCoarseRatio)
    norm_num at h
    exact h
  have hpLoss (j:ℕ)(hj:(j:ℝ)≤100/γ):K^j≤L:=(by rw [←Real.rpow_natCast]; exact (regular_power_loss hK1 hγ hj).trans hL)
  have hFineCount:(U.card:ℝ)≤L*v^4:=by
    calc
      _ ≤ (D.U.card:ℝ):=by exact_mod_cast Finset.card_le_card hUsub
      _ ≤ (K*v^2)*(M:ℝ):=(div_le_iff₀ hMp).mp (by simpa only [hVeq] using hRatio)
      _ ≤ (K*v^2)*(K^(7/γ)*v^2):=mul_le_mul_of_nonneg_left hFineM (by positivity)
      _ = K^(1+7/γ:ℝ)*v^4:=by rw [Real.rpow_add hKp,Real.rpow_one]; ring
      _ ≤ _:=mul_le_mul_of_nonneg_right ((regular_power_loss hK1 hγ (by
        apply (le_div_iff₀ hγ).2; calc
          _ = γ+7:=by field_simp [hγ.ne']
          _ ≤ _:=by linarith)).trans hL) (by positivity)
  have hCoarseCount:((U.image (coarseLabel n)).card:ℝ)≤L*v^2:=by
    have hsub:(U.image (coarseLabel n))⊆B.coarseNice.U:=by
      intro T hT
      obtain ⟨W,hW,rfl⟩:=Finset.mem_image.mp hT
      obtain ⟨p,hp,hW'⟩:=Finset.mem_biUnion.mp hW
      have hq:coarseLabel n p∈B.Q:=by rw [←F.fine_img]; exact Finset.mem_image_of_mem _ hp
      exact Finset.mem_biUnion.mpr ⟨_,hq,F.row_parent p hp (Finset.mem_image_of_mem _ hW')⟩
    have hMc:0<(B.Mc:ℝ):=by exact_mod_cast B.Mc_pos
    calc
      _ ≤ (B.coarseNice.U.card:ℝ):=by exact_mod_cast Finset.card_le_card hsub
      _ ≤ (K^(28:ℕ)*v)*(B.Mc:ℝ):=(div_le_iff₀ hMc).mp hCoarseRatio
      _ ≤ (K^(28:ℕ)*v)*(K^(45/γ)*v):=mul_le_mul_of_nonneg_left hCoarseM (by positivity)
      _ = K^(28+45/γ:ℝ)*v^2:=by rw [Real.rpow_add hKp]; norm_num; ring
      _ ≤ _:=mul_le_mul_of_nonneg_right ((regular_power_loss hK1 hγ (by
        apply (le_div_iff₀ hγ).2; calc
          _ = 28*γ+45:=by field_simp [hγ.ne']
          _ ≤ _:=by linarith)).trans hL) (by positivity)
  have hPointNC:pointNC (delta (n+n)) t L F.fineP:=by
    have h:=pointNC_subset R.point_sub hKp.le (fun r hr=>(delta_pos _).le.trans hr) R.point_mass hP
    apply pointNC_enlarge (delta_pos _) _ h
    calc
      _ = K^12:=by ring
      _ ≤ L:=hpLoss 12 (by apply (le_div_iff₀ hγ).2; norm_num; linarith)
  have hRowNC:∀p∈F.fineP,slopeNC (delta (n+n)) s L (F.fineRows p):=by
    intro p hp
    have hmass:((D.rows p).card:ℝ)≤K^6*(F.fineRows p).card:=by
      rw [D.row_card p (R.point_sub hp)]
      have h: (M:ℝ)≤((F.fineRows p).card:ℝ)*K^6:=(div_le_iff₀ (by positivity)).mp (F.row_mass p hp)
      simpa [mul_comm] using h
    have h:=slopeNC_subset (hRsub p hp) hKp.le (fun r hr=>(delta_pos _).le.trans hr) hmass (D.row_nc p (R.point_sub hp))
    apply slopeNC_enlarge (delta_pos _) _ h
    calc
      _ = K^7:=by ring
      _ ≤ L:=hpLoss 7 (by apply (le_div_iff₀ hγ).2; norm_num; linarith)
  have hPpos:F.fineP.Nonempty:=by
    have h:=B.Q_pos
    rw [←F.fine_img] at h
    exact Finset.Nonempty.of_image h
  have hCover':((F.fineP.image (coarseLabel n)).card:ℝ)≤L*d^(-t):=by
    calc
      _ ≤ ((D.P.image (coarseLabel n)).card:ℝ):=by exact_mod_cast Finset.card_le_card (Finset.image_subset_image R.point_sub)
      _ ≤ K*d^(-t):=hCover
      _ ≤ _:=mul_le_mul_of_nonneg_right (by simpa using hpLoss 1 (by apply (le_div_iff₀ hγ).2; norm_num; linarith)) (by positivity)
  refine ⟨{
    P := F.fineP
    U := U
    rows := F.fineRows
    point_pos := hPpos
    point_box := by intro p hp; simpa [two_mul] using D.P_box p (R.point_sub hp)
    point_nc := by simpa [two_mul] using hPointNC
    row_pos := ?_
    row_sub := fun p hp T hT => Finset.mem_biUnion.mpr ⟨p,hp,hT⟩
    row_nc := by simpa [two_mul] using hRowNC
    row_inc := ?_
    point_cover := hCover'
    tube_cover := hCoarseCount
    tube_count := hFineCount }⟩
  · intro p hp
    apply Finset.card_pos.mp
    have h:0<((F.fineRows p).card:ℝ):=lt_of_lt_of_le (by positivity : 0<(M:ℝ)/K^6) (F.row_mass p hp)
    exact_mod_cast h
  · intro p hp T hT
    simpa [two_mul] using D.row_inc p (R.point_sub hp) T (hRsub p hp hT)

end
end R532.OS29
