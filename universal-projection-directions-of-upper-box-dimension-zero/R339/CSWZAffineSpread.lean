module

public import R339.CSWZPackPlanePrune
public import R339.CSWZRankTreeEntropyInput
public import R339.CSWZGaussianQuadratic
public import R339.CSWZFiniteLawConvolution
public import R339.CSWZBSGChainReceiver

/-! ## R339.CSWZPairBudgets -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

lemma log_card_loss_of_mul {α β:Type*}{P:Finset α}{Q:Finset β}(hP:P.Nonempty)(hQ:Q.Nonempty)
    {K:ℝ}(hK:0 < K)(H:(P.card:ℝ) ≤ K*Q.card):
    Real.log P.card-Real.log Q.card ≤ Real.log K := by
  have h := Real.log_le_log (by exact_mod_cast hP.card_pos : 0 < (P.card:ℝ)) H
  rw [Real.log_mul hK.ne' (by exact_mod_cast hQ.card_pos.ne')] at h
  linarith

lemma log_card_loss_of_pow {α β:Type*}{P:Finset α}{Q:Finset β}(hP:P.Nonempty)(hQ:Q.Nonempty)
    {K n:ℕ}(hK:0 < K)(H:P.card ≤ K^n*Q.card):
    Real.log P.card-Real.log Q.card ≤ (n:ℝ)*Real.log K := by
  have hk:0 < (K:ℝ) := by exact_mod_cast hK
  have H':(P.card:ℝ) ≤ (K:ℝ)^n*Q.card := by exact_mod_cast H
  have T := log_card_loss_of_mul hP hQ (pow_pos hk n) H'
  rwa [Real.log_pow] at T

lemma log_card_ratio_le {α β:Type*}{P:Finset α}{Q:Finset β}(hP:P.Nonempty)(hQ:Q.Nonempty)
    {j:ℕ}{η:ℝ}(H:dyScale j^η*P.card ≤ (Q.card:ℝ)):
    Real.log P.card-Real.log Q.card ≤ η*(j:ℝ)*Real.log 2 := by
  rw [dyScale_pow_exp] at H
  have hPp:0 < (P.card:ℝ) := by exact_mod_cast hP.card_pos
  have h := Real.log_le_log (mul_pos (Real.exp_pos _) hPp) H
  rw [Real.log_mul (Real.exp_pos _).ne' hPp.ne',Real.log_exp] at h
  nlinarith

lemma log_card_upper_ratio {α β:Type*}{P:Finset α}{Q:Finset β}(hP:P.Nonempty)(hQ:Q.Nonempty)
    {j:ℕ}{η:ℝ}(H:(P.card:ℝ) ≤ dyScale j^(-η)*Q.card):
    Real.log P.card-Real.log Q.card ≤ η*(j:ℝ)*Real.log 2 := by
  rw [dyScale_pow_exp] at H
  have h := log_card_loss_of_mul hP hQ (Real.exp_pos _) H
  rw [Real.log_exp] at h
  nlinarith

lemma card_ratio_of_log_loss {α β:Type*}{P:Finset α}{Q:Finset β}(hP:P.Nonempty)(hQ:Q.Nonempty)
    {j:ℕ}{η:ℝ}(H:Real.log P.card-Real.log Q.card ≤ η*(j:ℝ)*Real.log 2):
    dyScale j^η*P.card ≤ (Q.card:ℝ) := by
  rw [dyScale_pow_exp]
  have hPp:0 < (P.card:ℝ) := by exact_mod_cast hP.card_pos
  have hQp:0 < (Q.card:ℝ) := by exact_mod_cast hQ.card_pos
  apply (Real.log_le_log_iff (mul_pos (Real.exp_pos _) hPp) hQp).mp ?_
  rw [Real.log_mul (Real.exp_pos _).ne' hPp.ne',Real.log_exp]
  nlinarith

lemma nat_block_exp (L n:ℕ)(η:ℝ):
    η*((L*n:ℕ):ℝ)*Real.log 2=η*(n:ℝ)*blockLog L := by
  rw [Nat.cast_mul,blockLog_eq]
  ring

lemma nat_log_nonneg {a:ℕ}(ha:0 < a):0 ≤ Real.log (a:ℝ) := 
  Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt ha)

lemma log_nat_le_log_nat {a b:ℕ}(ha:0 < a)(h:a ≤ b):Real.log (a:ℝ) ≤ Real.log (b:ℝ) := 
  Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

def pairBlockCost (d L:ℕ):ℝ := 
  Real.log (2*(L*d+1)^2:ℕ)+(d:ℝ)*Real.log 4+Real.log (sumPackConstant d)+
    Real.log 2+Real.log (planeShiftConstant d (8*d+2))

theorem pair_block_cost_bounds (d L:ℕ):
    Real.log (2*(L*d+1):ℕ) ≤ pairBlockCost d L∧
    (d:ℝ)*Real.log 4 ≤ pairBlockCost d L∧
    Real.log (2*(L*d+1)^2:ℕ) ≤ pairBlockCost d L∧
    Real.log (sumPackConstant d) ≤ pairBlockCost d L∧
    Real.log 2+Real.log (planeShiftConstant d (8*d+2)) ≤ pairBlockCost d L := by
  have h1 := nat_log_nonneg (show 0 < 2*(L*d+1)^2 by positivity)
  have h2:0 ≤ (d:ℝ)*Real.log 4 := by positivity
  have h3 := nat_log_nonneg (show 0 < sumPackConstant d by unfold sumPackConstant;positivity)
  have h4:0 ≤ Real.log 2+Real.log (planeShiftConstant d (8*d+2)) := add_nonneg (by positivity)
    (nat_log_nonneg (show 0 < planeShiftConstant d (8*d+2) by unfold planeShiftConstant;positivity))
  have h5 := log_nat_le_log_nat (show 0 < 2*(L*d+1) by positivity) (show 2*(L*d+1) ≤ 2*(L*d+1)^2 by nlinarith)
  norm_cast at h1 h3 h5
  unfold pairBlockCost
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- All sufficiently long block lengths absorb every local
pair cost; the chosen length is subsequently allowed to
depend on the true rank inverse. -/
theorem pair_block_cost_eventually (d:ℕ)(γ:ℝ)(hγ:0 < γ):
    ∃L0:ℕ,4 ≤ L0∧∀L ≥ L0,pairBlockCost d L ≤ γ*blockLog L := by
  let C := Real.log (2*(d+1)^2:ℕ)+(d:ℝ)*Real.log 4+Real.log (sumPackConstant d)+
    Real.log 2+Real.log (planeShiftConstant d (8*d+2))
  have hC:0 ≤ C := by
    unfold C
    have h1 := nat_log_nonneg (show 0 < 2*(d+1)^2 by positivity)
    have h3 := nat_log_nonneg (show 0 < sumPackConstant d by unfold sumPackConstant;positivity)
    have h4 := nat_log_nonneg (show 0 < planeShiftConstant d (8*d+2) by unfold planeShiftConstant;positivity)
    positivity
  have hE:0 < γ*Real.log 2 := mul_pos hγ (Real.log_pos (by norm_num))
  obtain ⟨m,hm⟩ := exists_nat_gt (max (2:ℝ) ((C+4)/(γ*Real.log 2)))
  have hm2:2 ≤ m := by exact_mod_cast (le_of_lt ((le_max_left _ _).trans_lt hm): (2:ℝ) ≤ (m:ℝ))
  have hM:C+4 ≤ γ*Real.log 2*(m:ℝ) := by
    have H := ((le_max_right (2:ℝ) ((C+4)/(γ*Real.log 2))).trans_lt hm)
    linarith [(div_lt_iff₀ hE).mp H]
  refine ⟨m*m,by nlinarith,?_⟩
  intro L hL
  have hL1:1 ≤ L := by nlinarith
  have hLp:0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  let t := Real.sqrt (L:ℝ)
  have ht0:0 ≤ t := Real.sqrt_nonneg _
  have htSq:t^2=(L:ℝ) := Real.sq_sqrt hLp.le
  have htM:(m:ℝ) ≤ t := by
    have H:((m:ℝ)^2) ≤ (L:ℝ) := by exact_mod_cast (show m^2 ≤ L by simpa [pow_two] using hL)
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have ht1:1 ≤ t := by exact (show (1:ℝ) ≤ (m:ℝ) from by exact_mod_cast (show 1 ≤ m by omega)).trans htM
  have htP:0 < t := by linarith
  have hSize:2*(L*d+1)^2 ≤ (2*(d+1)^2)*L^2 := by
    have H:L*d+1 ≤ (d+1)*L := by nlinarith
    calc
      _ ≤ 2*((d+1)*L)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left H _)
      _=_ := by ring
  have hLog1 : Real.log (2*(L*d+1)^2:ℕ) ≤ Real.log (2*(d+1)^2:ℕ)+2*Real.log (L:ℝ) := by
    calc
      _ ≤ Real.log ((2*(d+1)^2)*L^2:ℕ) := log_nat_le_log_nat (by positivity) hSize
      _ = _ := by
        rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),Nat.cast_pow,Real.log_pow]
        norm_num
  have hLog2:Real.log (L:ℝ) ≤ 2*t := by
    rw [←htSq,Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos htP]
  have hMain:C+4*t ≤ γ*blockLog L := by
    rw [blockLog_eq,←htSq]
    have H:C+4 ≤ γ*Real.log 2*t := hM.trans (mul_le_mul_of_nonneg_left htM hE.le)
    have H':C ≤ C*t := le_mul_of_one_le_right hC ht1
    nlinarith [mul_le_mul_of_nonneg_right H ht0]
  unfold pairBlockCost
  unfold C at hMain
  linarith

lemma local_loss_absorbed (d L:ℕ){β:ℝ}(hβ:0 < β)(hL:0 < L):
    ∃n0:ℕ,∀n ≥ n0,Real.log ((11:ℕ)^d) ≤ β*(n:ℝ)*blockLog L∧
      Real.log 2 ≤ β*(n:ℝ)*blockLog L := by
  have hBL:0 < blockLog L := blockLog_pos hL
  have hE:0 < β*blockLog L := mul_pos hβ hBL
  obtain ⟨n0,hn0⟩ := exists_nat_gt (max (Real.log ((11:ℕ)^d)) (Real.log 2)/(β*blockLog L))
  refine ⟨n0,?_⟩
  intro n hn
  have hn':max (Real.log ((11:ℕ)^d)) (Real.log 2)/(β*blockLog L) ≤ (n:ℝ) := 
    hn0.le.trans (by exact_mod_cast hn)
  have H: max (Real.log ((11:ℕ)^d)) (Real.log 2) ≤ (n:ℝ)*(β*blockLog L) := (div_le_iff₀ hE).mp hn'
  exact ⟨(le_max_left _ _).trans (by linarith), (le_max_right _ _).trans (by linarith)⟩
end
end R339.CSWZ

end

/-! ## R339.CSWZPairGeometry -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Filter MeasureTheory
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma translated_subset {G:Type*}[AddCommGroup G][DecidableEq G]{P Q:Finset G}(h:P⊆Q)(t:G):
    t+ᵥP⊆t+ᵥQ := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_vadd_finset.mp hx
  exact Finset.mem_vadd_finset.mpr ⟨y,h hy,rfl⟩

lemma untranslate_subset {G:Type*}[AddCommGroup G][DecidableEq G]{P Q:Finset G}{t:G}(h:P⊆t+ᵥQ):
    (-t)+ᵥP⊆Q := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_vadd_finset.mp hx
  obtain ⟨z,hz,rfl⟩ := Finset.mem_vadd_finset.mp (h hy)
  simpa [←add_vadd] using hz

lemma translate_untranslate {G:Type*}[AddCommGroup G][DecidableEq G](P:Finset G)(t:G):
    t+ᵥ((-t)+ᵥP)=P := by simp [←add_vadd]

lemma log_sum_cover {G:Type*}[AddCommGroup G][DecidableEq G]{P H X H0:Finset G}{t:G}
    (hP:P.Nonempty)(hH:H.Nonempty)(hX:X.Nonempty)(hH0:H0.Nonempty)
    (hPC:P⊆X+H0)(hHC:H⊆t+ᵥH0):
    Real.log (P+H).card ≤ Real.log X.card+Real.log (H0+H0).card := by
  have hSub:P+H⊆(X+H0)+(t+ᵥH0) := add_subset_add hPC hHC
  have hCard: (P+H).card ≤ (X+H0+H0).card := (Finset.card_le_card hSub).trans_eq (translated_sum_card_left (X+H0) H0 t)
  rw [add_assoc] at hCard
  have hMax:(P+H).card ≤ X.card*(H0+H0).card := hCard.trans Finset.card_add_le
  have h := Real.log_le_log (by exact_mod_cast (hP.add hH).card_pos : 0 < ((P+H).card:ℝ)) (by exact_mod_cast hMax :
    ((P+H).card:ℝ) ≤ (X.card:ℝ)*(H0+H0).card)
  rwa [Real.log_mul (by exact_mod_cast hX.card_pos.ne') (by exact_mod_cast (hH0.add hH0).card_pos.ne')] at h

lemma log_sum_both_translated {G:Type*}[AddCommGroup G][DecidableEq G]{P H H0:Finset G}{s t:G}
    (hP:P.Nonempty)(hH:H.Nonempty)(hPC:P⊆s+ᵥH0)(hHC:H⊆t+ᵥH0):
    Real.log (P+H).card ≤ Real.log (H0+H0).card := 
  Real.log_le_log (by exact_mod_cast (hP.add hH).card_pos) (by exact_mod_cast translated_sum_card_mono hPC hHC)

/-- Full deterministic geometry receiver. Hypotheses are
actual retained sets and exact pair count inequalities, not
an assumed inverse or geometric conclusion. The output is
a genuinely centered, translated subset of B and literal
hyperplane intersections at every low-branch scale of A. -/
theorem actual_pair_geometry {d L n:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0 < d)
    (b:OrthonormalBasis (Fin d) ℝ E)(hL:4 ≤ L)(hn:0 < n)
    (γ ζ:ℝ)(hγ:0 < γ)(hζ:0 < ζ)(hγζ:γ ≤ ζ/2)
    (hc:pairBlockCost d L ≤ γ*blockLog L)
    (A B H0 X H:Finset (Param d))(hA:A.Nonempty)(hB:B.Nonempty)(hH0:H0.Nonempty)(hX:X.Nonempty)
    (hAg:GridPoints (baseScale L n) A)(hBg:GridPoints (baseScale L n) B)(hHg:GridPoints (baseScale L n) H)
    (hAHalf:∀x∈A,∀i,0 ≤ x i∧x i < 1)(hBCent:∀x∈B,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3)
    (hHHalf:∀x∈H,∀i,0 ≤ x i∧x i < 1)
    (tH:Param d)(hHC:H⊆tH+ᵥH0)
    (r S:ℕ→ℕ)(hH:rankTreeData b L n H r S)
    (hHigh:∀i < n,((r i:ℝ)-γ)*blockLog L ≤ Real.log (S i))
    (hA0:(A∩(X+H0)).Nonempty)(hB0:(B∩H0).Nonempty)
    (hAL:Real.log A.card-Real.log (A∩(X+H0)).card ≤ γ*(n:ℝ)*blockLog L)
    (hBL:Real.log B.card-Real.log (B∩H0).card ≤ γ*(n:ℝ)*blockLog L)
    (hHL:Real.log H0.card-Real.log H.card ≤ 2*γ*(n:ℝ)*blockLog L)
    (hD:Real.log (H0+H0).card-Real.log H0.card ≤ γ*(n:ℝ)*blockLog L)
    (hP:Real.log H0.card+Real.log X.card-Real.log A.card ≤ γ*(n:ℝ)*blockLog L):
    ∃A'⊆A,∃B'⊆B,∃t:Param d,A'.Nonempty∧B'.Nonempty∧
      (∃v:Lattice d,t=gridCenter (baseScale L n) v)∧
      (∀x∈t+ᵥB',∀i,0 ≤ x i∧x i < 1)∧
      (∀x∈t+ᵥB',∀i < n,centralAt L i x)∧
      Real.log B.card-Real.log B'.card ≤ (8*γ+10*γ/ζ)*(n:ℝ)*blockLog L∧
      ∃R:ℕ→ℕ,branchData L n A' R∧∀i < n,
        (1-ζ)*(d:ℝ)*blockLog L ≤ Real.log (R i)∨
        ∀u∈cubeParent L i (t+ᵥB'),
          planeHitChildren b (baseScale L (i+1)) (cubeChildren L i (cubeParent L (i+1) (t+ᵥB')) u) := by
  have hLog:0 < blockLog L := blockLog_pos (by omega)
  have hNL:0 ≤ (n:ℝ)*blockLog L := by positivity
  have hHN := cubeUniform_nonempty hH.1
  let A0 := A∩(X+H0)
  let B0 := B∩H0
  have hA0g:GridPoints (baseScale L n) A0 := gridPoint_subset hAg Finset.inter_subset_left
  have hB0g:GridPoints (baseScale L n) B0 := gridPoint_subset hBg Finset.inter_subset_left
  have hA0Half:∀x∈A0,∀i,0 ≤ x i∧x i < 1 := fun x hx=>hAHalf x (Finset.inter_subset_left hx)
  have hB0Cent:∀x∈B0,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3 := fun x hx=>hBCent x (Finset.inter_subset_left hx)
  obtain ⟨U,hUA0,hU,hULoss⟩ := cube_uniform_extract n A0 hA0 hA0g hA0Half
  have hUn := cubeUniform_nonempty hU
  have hUg := gridPoint_subset hA0g hUA0
  have hUHalf:∀x∈U,∀i,0 ≤ x i∧x i < 1 := fun x hx=>hA0Half x (hUA0 hx)
  obtain ⟨R,hR⟩ := branchData_exists hUg hUHalf hU
  obtain ⟨V,hVB0,t,hVn,hVLoss,ht,hVHalf,hVC⟩ := centralize_unit_interior hL hn B0 hB0 hB0Cent
  let Vt := t+ᵥV
  have hVtn:Vt.Nonempty := hVn.vadd_finset
  have hVtg := grid_translate (gridPoint_subset hB0g hVB0) ht
  have hVtHalf:∀x∈Vt,∀i,0 ≤ x i∧x i < 1 := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_vadd_finset.mp hx
    simpa [vadd_eq_add,add_comm] using hVHalf y hy
  have hVtCent:∀x∈Vt,∀i < n,centralAt L i x := by
    intro x hx i hi
    obtain ⟨y,hy,rfl⟩ := Finset.mem_vadd_finset.mp hx
    simpa [vadd_eq_add,add_comm] using hVC y hy i hi
  obtain ⟨W,hWV,m,T,hW,hWLoss⟩ := pack_tree_extract b r Vt hVtn hVtg hVtHalf
  have hWn := cubeUniform_nonempty hW.1.1
  have hWg := gridPoint_subset hVtg hWV
  have hWHalf:∀x∈W,∀i,0 ≤ x i∧x i < 1 := fun x hx=>hVtHalf x (hWV hx)
  have hL0 := pair_block_cost_bounds d L
  have hALoss:Real.log A0.card-Real.log U.card ≤ γ*(n:ℝ)*blockLog L := by
    have H := log_card_loss_of_pow hA0 hUn (show 0 < 2*(L*d+1) by positivity) hULoss
    have H':Real.log (2*(L*d+1):ℕ) ≤ γ*blockLog L := hL0.1.trans hc
    have H'' := mul_le_mul_of_nonneg_left H' (Nat.cast_nonneg n)
    nlinarith
  have hVLoss':Real.log B0.card-Real.log Vt.card ≤ γ*(n:ℝ)*blockLog L := by
    have H := log_card_loss_of_pow hB0 hVn (show 0 < (4:ℕ)^d by positivity) hVLoss
    rw [Nat.cast_pow,Real.log_pow] at H
    norm_num only [Nat.cast_ofNat] at H
    have H' := (mul_le_mul_of_nonneg_left (hL0.2.1.trans hc) (Nat.cast_nonneg n))
    have hEq:Vt.card=V.card := by simp [Vt]
    rw [hEq]
    nlinarith
  have hWLoss':Real.log Vt.card-Real.log W.card ≤ γ*(n:ℝ)*blockLog L := by
    have H := log_card_loss_of_pow hVtn hWn (show 0 < 2*(L*d+1)^2 by positivity) hWLoss
    have H' := mul_le_mul_of_nonneg_left (hL0.2.2.1.trans hc) (Nat.cast_nonneg n)
    nlinarith
  have hUC:U⊆X+H0 := hUA0.trans Finset.inter_subset_right
  have hWC:W⊆t+ᵥ H0 := hWV.trans (translated_subset (hVB0.trans Finset.inter_subset_right) t)
  have hUS := log_sum_cover hUn hHN hX hH0 hUC hHC
  have hWS := log_sum_both_translated hWn hHN hWC hHC
  have hLocal := mul_le_mul_of_nonneg_left (hL0.2.2.2.1.trans hc) (Nat.cast_nonneg n)
  have hProjection := actual_projection_branch_sum b W H hWg hHg hHHalf r m T S hW hH
  have hProjBudget:Real.log 2*(∑i∈Finset.range n,(m i:ℝ)) ≤ 4*γ*(n:ℝ)*blockLog L := by
    linarith [hProjection,hHL,hD,hWS,hLocal]
  have hd1:1 ≤ (d:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hd0
  have hζd:ζ ≤ ζ*(d:ℝ) := by nlinarith
  have hSmall:γ < ζ*(d:ℝ) := by linarith
  let J := (Finset.range n).filter (fun i=>r i=d∧Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L)
  have hJ := max_branch_bad_count b U H hUg hHg hUHalf r R S hR hH ζ γ hSmall (by omega) hHigh
  change (J.card:ℝ)*(ζ*(d:ℝ)-γ)*blockLog L ≤ _ at hJ
  change Real.log A.card-Real.log A0.card ≤ _ at hAL
  have hBdg:(J.card:ℝ)*(ζ*(d:ℝ)-γ)*blockLog L ≤ 5*γ*(n:ℝ)*blockLog L := by
    linarith [hJ,hUS,hAL,hALoss,hD,hP,hLocal]
  have hGap:ζ*(d:ℝ)/2 ≤ ζ*(d:ℝ)-γ := by linarith
  have hBad:(J.card:ℝ)*(d:ℝ)*blockLog L ≤ (10*γ/ζ)*(n:ℝ)*blockLog L := by
    have HH := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGap (Nat.cast_nonneg J.card)) hLog.le
    have H2:(J.card:ℝ)*(d:ℝ)*blockLog L*ζ ≤ 10*γ*(n:ℝ)*blockLog L := by linarith
    have H3:((10*γ/ζ)*(n:ℝ)*blockLog L)*ζ=10*γ*(n:ℝ)*blockLog L := by field_simp [hζ.ne'] <;> ring
    exact (mul_le_mul_iff_left₀ hζ).mp (by rw [H3];exact H2)
  obtain ⟨Z,hZW,hZn,hZLoss,hZPlane⟩ := actual_pack_plane_prune hd hd0 b W hWg hWHalf r m T hW J (Finset.filter_subset _ _)
  have hPlaneCost := mul_le_mul_of_nonneg_left (hL0.2.2.2.2.trans hc) (Nat.cast_nonneg n)
  let B' := (-t)+ᵥZ
  have hB'V:B'⊆V := untranslate_subset (hZW.trans hWV)
  have hB'n:B'.Nonempty := hZn.vadd_finset
  have hB'e:t+ᵥB'=Z := translate_untranslate Z t
  have hB'card:B'.card=Z.card := by simp [B']
  change Real.log B.card-Real.log B0.card ≤ _ at hBL
  refine ⟨U,hUA0.trans Finset.inter_subset_left,B',hB'V.trans (hVB0.trans Finset.inter_subset_left),t,hUn,hB'n,ht,?_,?_,?_,R,hR,?_⟩
  · rw [hB'e];exact fun x hx=>hWHalf x (hZW hx)
  · rw [hB'e];exact fun x hx=>hVtCent x (hWV (hZW hx))
  · rw [hB'card]
    linarith [hBL,hVLoss',hWLoss',hZLoss,hBad,hPlaneCost,hProjBudget]
  · intro i hi
    by_cases hGood:(1-ζ)*(d:ℝ)*blockLog L ≤ Real.log (R i)
    · exact Or.inl hGood
    · apply Or.inr
      rw [hB'e]
      have hr: r i ≤ d := (hH.2 i hi).1
      have hBad':i∈J∨r i < d := by
        by_cases he:r i=d
        · left;exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,he,lt_of_not_ge hGood⟩
        · right;omega
      exact hZPlane i hi hBad'
end
end R339.CSWZ

end

/-! ## R339.CSWZFiniteConvolution -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4500000

def finiteL2Square {I:Type*}(S:Finset I)(w:I→ℝ):ℝ:=∑x∈S,(w x)^2
def finiteL2 {I:Type*}(S:Finset I)(w:I→ℝ):ℝ:=Real.sqrt (finiteL2Square S w)

lemma finiteL2_nonneg {I:Type*}(S:Finset I)(w:I→ℝ):0≤finiteL2 S w:=Real.sqrt_nonneg _
lemma finiteL2_sq {I:Type*}(S:Finset I)(w:I→ℝ):(finiteL2 S w)^2=finiteL2Square S w:=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)
lemma finiteL2_const_mul {I:Type*}(S:Finset I)(w:I→ℝ)(c:ℝ)(hc:0≤c):
    finiteL2 S (fun x=>c*w x)=c*finiteL2 S w:=by
  apply (sq_eq_sq₀ (finiteL2_nonneg _ _) (mul_nonneg hc (finiteL2_nonneg _ _))).mp
  rw [finiteL2_sq,mul_pow,finiteL2_sq]
  unfold finiteL2Square
  simp_rw [mul_pow,←Finset.mul_sum]
lemma finiteL2_triangle {I:Type*}(S:Finset I)(w v:I→ℝ):
    finiteL2 S (fun x=>w x+v x)≤finiteL2 S w+finiteL2 S v:=by
  apply (sq_le_sq₀ (finiteL2_nonneg _ _) (add_nonneg (finiteL2_nonneg _ _) (finiteL2_nonneg _ _))).mp
  rw [finiteL2_sq,add_sq,finiteL2_sq,finiteL2_sq]
  have H:∑x∈S,w x*v x≤finiteL2 S w*finiteL2 S v:=by
    have H':(∑x∈S,w x*v x)^2≤(finiteL2 S w*finiteL2 S v)^2:=by
      rw [mul_pow,finiteL2_sq,finiteL2_sq]
      exact Finset.sum_mul_sq_le_sq_mul_sq S w v
    exact (le_abs_self _).trans (by simpa [abs_of_nonneg (mul_nonneg (finiteL2_nonneg _ _) (finiteL2_nonneg _ _))] using sq_le_sq.mp H')
  have he:finiteL2Square S (fun x=>w x+v x)=finiteL2Square S w+finiteL2Square S v+2*(∑x∈S,w x*v x):=by
    unfold finiteL2Square
    rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _=>by ring
  rw [he]
  linarith
lemma finiteL2_sum {I J:Type*}(S:Finset I)(T:Finset J)(w:J→I→ℝ):
    finiteL2 S (fun x=>∑j∈T,w j x)≤∑j∈T,finiteL2 S (w j):=by
  induction T using Finset.induction_on with
  |empty=>simp [finiteL2,finiteL2Square]
  |insert a T ha ih=>
    simp_rw [Finset.sum_insert ha]
    exact (finiteL2_triangle S (w a) (fun x=>∑j∈T,w j x)).trans (add_le_add_right ih _)
lemma finiteL2_mono_weight {I:Type*}(S:Finset I)(w v:I→ℝ)(hw:∀i∈S,0≤w i)(h:∀i∈S,w i≤v i):
    finiteL2 S w≤finiteL2 S v:=by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i hi=>pow_le_pow_left₀ (hw i hi) (h i hi) 2

def finiteConv {G:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ)(z:G):ℝ:=
  ∑b∈B,if z-b∈A then u (z-b)*v b else 0

lemma finiteConv_nonneg {G:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ)
    (hu:∀a∈A,0≤u a)(hv:∀b∈B,0≤v b)(z:G):0≤finiteConv A B u v z:=by
  unfold finiteConv
  apply Finset.sum_nonneg
  intro b hb
  split
  · exact mul_nonneg (hu _ (by assumption)) (hv b hb)
  · norm_num

lemma finiteConv_unsupported {G:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ){z:G}(hz:z∉A+B):
    finiteConv A B u v z=0:=by
  unfold finiteConv
  apply Finset.sum_eq_zero
  intro b hb
  have hn:z-b∉A:=fun ha=>hz (Finset.mem_add.mpr ⟨z-b,ha,b,hb,sub_add_cancel _ _⟩)
  simp [hn]

lemma finiteConv_shift_norm {G:Type*}[AddCommGroup G](A B:Finset G)(w:G→ℝ){b:G}(hb:b∈B):
    finiteL2 (A+B) (fun x=>if x-b∈A then w (x-b) else 0)=finiteL2 A w:=by
  unfold finiteL2 finiteL2Square
  congr 1
  let S:=A.image (fun a=>a+b)
  have hSA:S⊆A+B:=by
    intro x hx
    obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩
  have hZero:∀x∈A+B,x∉S→(if x-b∈A then w (x-b) else 0)^2=0:=by
    intro x hx h
    have hn:x-b∉A:=fun H=>h (Finset.mem_image.mpr ⟨x-b,H,sub_add_cancel _ _⟩)
    simp [hn]
  rw [←Finset.sum_subset hSA hZero]
  unfold S
  rw [Finset.sum_image (fun x _ y _ h=>add_right_cancel h)]
  apply Finset.sum_congr rfl
  intro x hx
  simp [hx]

/-- Actual Young (2,1) inequality on finite-support convolutions.
All weights may be real; nonnegative second weights suffice. -/
theorem finite_young_21 {G:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ)(hv:∀b∈B,0≤v b):
    finiteL2 (A+B) (finiteConv A B u v)≤finiteL2 A u*(∑b∈B,v b):=by
  let W:=fun b z:G=>v b*(if z-b∈A then u (z-b) else 0)
  have he:finiteConv A B u v=(fun z=>∑b∈B,W b z):=by
    funext z
    unfold finiteConv W
    apply Finset.sum_congr rfl
    intro b hb
    split <;> simp_all [mul_comm]
  rw [he]
  refine (finiteL2_sum (A+B) B W).trans_eq ?_
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  unfold W
  rw [finiteL2_const_mul _ _ _ (hv b hb),finiteConv_shift_norm A B u hb,mul_comm]

lemma finiteConv_card_bound {G:Type*}[AddCommGroup G](A B:Finset G)(z:G):
    finiteConv A B (fun _=>1) (fun _=>1) z=((B.filter fun b=>z-b∈A).card:ℝ):=by
  unfold finiteConv
  simp [Finset.sum_boole]
lemma finiteConv_sum_eq {G:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ):
    ∑z∈A+B,finiteConv A B u v z=(∑a∈A,u a)*(∑b∈B,v b):=by
  unfold finiteConv
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  let S:=A.image (fun a=>a+b)
  have hSA:S⊆A+B:=by intro z hz;obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hz;exact Finset.mem_add.mpr ⟨a,ha,b,hb,rfl⟩
  have hZero:∀x∈A+B,x∉S→(if x-b∈A then u (x-b)*v b else 0)=0:=by
    intro x hx h
    have hn:x-b∉A:=fun H=>h (Finset.mem_image.mpr ⟨x-b,H,sub_add_cancel _ _⟩)
    simp [hn]
  rw [←Finset.sum_subset hSA hZero]
  unfold S
  rw [Finset.sum_image (fun x _ y _ h=>add_right_cancel h),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  simp [ha]

end
end R339.CSWZ

end

/-! ## R339.CSWZConvolutionEnergy -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4000000

lemma sumRep_card_exact {G:Type*}[AddCommGroup G](A B:Finset G)(z:G):
    ((A×ˢB).filter fun p=>p.1+p.2=z).card=(B.filter fun b=>z-b∈A).card:=by
  let S:=(A×ˢB).filter fun p=>p.1+p.2=z
  have h:S.image Prod.snd=B.filter fun b=>z-b∈A:=by
    ext b
    constructor
    · intro hb
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hb
      obtain ⟨hpAB,he⟩:=Finset.mem_filter.mp hp
      have H:z-p.2=p.1:=by rw [←he,add_sub_cancel_right]
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpAB).2,H.symm ▸ (Finset.mem_product.mp hpAB).1⟩
    · intro hb
      obtain ⟨hbB,hbA⟩:=Finset.mem_filter.mp hb
      exact Finset.mem_image.mpr ⟨(z-b,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbA,hbB⟩,sub_add_cancel _ _⟩,rfl⟩
  have hI:Set.InjOn (Prod.snd:G×G→G) S:=by
    intro p hp q hq he
    refine Prod.ext ?_ he
    have h1:p.1+p.2=z:=(Finset.mem_filter.mp hp).2
    have h2:q.1+q.2=z:=(Finset.mem_filter.mp hq).2
    rw [he,←h2] at h1
    exact add_right_cancel h1
  rw [←h,Finset.card_image_of_injOn hI]
lemma indicator_conv_energy {G:Type*}[AddCommGroup G](A B:Finset G):
    finiteL2Square (A+B) (finiteConv A B (fun _=>1) (fun _=>1))=(Finset.addEnergy A B:ℝ):=by
  rw [Finset.addEnergy_eq_sum_sq',Nat.cast_sum]
  unfold finiteL2Square
  apply Finset.sum_congr rfl
  intro z hz
  rw [finiteConv_card_bound,sumRep_card_exact]
  push_cast
  rfl

lemma finiteL2Square_const_le {I:Type*}(A:Finset I)(u:I→ℝ){a:ℝ}(ha:0≤a)(hu:∀x∈A,a≤u x):
    a^2*(A.card:ℝ)≤finiteL2Square A u:=by
  unfold finiteL2Square
  calc
    _=∑x∈A,a^2:=by simp;ring
    _≤_:=Finset.sum_le_sum fun x hx=>pow_le_pow_left₀ ha (hu x hx) _
lemma finiteConv_weight_upper {G:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ){a b:ℝ}
    (ha:0≤a)(hb:0≤b)(hu:∀x∈A,0≤u x∧u x≤a)(hv:∀y∈B,0≤v y∧v y≤b):
    ∀z,finiteConv A B u v z≤a*b*finiteConv A B (fun _=>1) (fun _=>1) z:=by
  intro z
  unfold finiteConv
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y hy
  by_cases h:z-y∈A
  · simp [h]
    exact mul_le_mul (hu _ h).2 (hv y hy).2 (hv y hy).1 ha
  · simp [h]

/-- Actual comparison converts dyadically comparable density
convolution failure into the unweighted asymmetric energy lower
bound, keeping true BSG subsets rather than assuming equal masses. -/
theorem comparable_weight_energy {G:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ)
    {a b σ:ℝ}(ha:0<a)(hb:0<b)(hσ:0≤σ)
    (hu:∀x∈A,a≤u x∧u x≤2*a)(hv:∀y∈B,b≤v y∧v y≤2*b)
    (hLarge:σ*finiteL2 A u*(∑y∈B,v y)≤finiteL2 (A+B) (finiteConv A B u v)):
    σ^2/16*(A.card:ℝ)*(B.card:ℝ)^2≤Finset.addEnergy A B:=by
  have hU:a^2*A.card≤finiteL2Square A u:=finiteL2Square_const_le A u ha.le fun x hx=>(hu x hx).1
  have hU':a*Real.sqrt (A.card:ℝ)≤finiteL2 A u:=by
    apply (sq_le_sq₀ (by positivity) (finiteL2_nonneg _ _)).mp
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),finiteL2_sq]
    exact hU
  have hV:b*(B.card:ℝ)≤∑y∈B,v y:=by
    calc
      _=∑y∈B,b:=by simp;ring
      _≤_:=Finset.sum_le_sum fun y hy=>(hv y hy).1
  have hV0:0≤∑y∈B,v y:=Finset.sum_nonneg fun y hy=>hb.le.trans (hv y hy).1
  have hConv:=finiteConv_weight_upper A B u v (show 0≤2*a by positivity) (show 0≤2*b by positivity)
    (fun x hx=>⟨ha.le.trans (hu x hx).1,(hu x hx).2⟩) (fun y hy=>⟨hb.le.trans (hv y hy).1,(hv y hy).2⟩)
  have hL2:finiteL2 (A+B) (finiteConv A B u v)≤(2*a)*(2*b)*finiteL2 (A+B) (finiteConv A B (fun _=>1) (fun _=>1)):=by
    refine (finiteL2_mono_weight (A+B) _ _ (fun x _=>finiteConv_nonneg A B u v (fun x hx=>ha.le.trans (hu x hx).1) (fun y hy=>hb.le.trans (hv y hy).1) x) (fun x _=>hConv x)).trans_eq ?_
    exact finiteL2_const_mul _ _ _ (by positivity)
  have hLow:σ*(a*Real.sqrt (A.card:ℝ))*(b*(B.card:ℝ))≤finiteL2 (A+B) (finiteConv A B u v):=
    (mul_le_mul (mul_le_mul_of_nonneg_left hU' hσ) hV (by positivity) (mul_nonneg hσ (finiteL2_nonneg _ _))).trans hLarge
  have hSq:(σ*(a*Real.sqrt (A.card:ℝ))*(b*(B.card:ℝ)))^2≤((2*a)*(2*b)*finiteL2 (A+B) (finiteConv A B (fun _=>1) (fun _=>1)))^2:=pow_le_pow_left₀ (by positivity) (hLow.trans hL2) _
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hSq
  rw [show ((2*a)*(2*b)*finiteL2 (A+B) (finiteConv A B (fun _=>1) (fun _=>1)))^2=((2*a)*(2*b))^2*(finiteL2 (A+B) (finiteConv A B (fun _=>1) (fun _=>1)))^2 by ring,finiteL2_sq,indicator_conv_energy] at hSq
  apply le_of_mul_le_mul_left _ (show 0<16*a^2*b^2 by positivity)
  nlinarith
end
end R339.CSWZ

end

/-! ## R339.CSWZWeightedBinPair -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Set Filter
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 6000000
local instance (priority:=2000) cswzBinNatDecidableEq:DecidableEq ℕ:=Nat.decEq

lemma finiteL2_support_eq {I:Type*}{S T:Finset I}(h:S⊆T)(w:I→ℝ)(hz:∀x∈T,x∉S→w x=0):
    finiteL2 T w=finiteL2 S w:=by
  unfold finiteL2 finiteL2Square
  rw [←Finset.sum_subset h (fun x hx hn=>by rw [hz x hx hn];norm_num)]
lemma finiteL2_subset_le {I:Type*}{S T:Finset I}(h:S⊆T)(w:I→ℝ):
    finiteL2 S w≤finiteL2 T w:=by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>sq_nonneg _)

lemma finiteConv_split_first {G I:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ)(T:Finset I)(f:G→I)
    (hf:∀x∈A,f x∈T)(z:G):
    (∑i∈T,finiteConv (A.filter (fun x=>f x=i)) B u v z)=finiteConv A B u v z:=by
  unfold finiteConv
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [Finset.mem_filter]
  by_cases h:z-b∈A
  · simp [h,Finset.sum_ite_eq',hf _ h]
  · simp [h]

lemma finiteConv_split_second {G I:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ)(T:Finset I)(f:G→I)
    (hf:∀x∈B,f x∈T)(z:G):
    (∑i∈T,finiteConv A (B.filter (fun x=>f x=i)) u v z)=finiteConv A B u v z:=by
  unfold finiteConv
  exact Finset.sum_fiberwise_of_maps_to hf _

lemma finiteConv_bin_sum_norm {G I J:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ)(T:Finset I)(S:Finset J)
    (f:G→I)(g:G→J)(hf:∀x∈A,f x∈T)(hg:∀x∈B,g x∈S):
    finiteL2 (A+B) (finiteConv A B u v)≤
      ∑p∈T×ˢS,finiteL2 ((A.filter fun x=>f x=p.1)+(B.filter fun y=>g y=p.2))
        (finiteConv (A.filter fun x=>f x=p.1) (B.filter fun y=>g y=p.2) u v):=by
  let W:=fun p:I×J=>finiteConv (A.filter fun x=>f x=p.1) (B.filter fun y=>g y=p.2) u v
  have he:finiteConv A B u v=fun z=>∑p∈T×ˢS,W p z:=by
    funext z
    rw [Finset.sum_product]
    calc
      _=∑i∈T,finiteConv (A.filter fun x=>f x=i) B u v z:=(finiteConv_split_first A B u v T f hf z).symm
      _=_:=by apply Finset.sum_congr rfl;intro i hi;exact (finiteConv_split_second _ _ _ _ _ _ hg z).symm
  rw [he]
  refine (finiteL2_sum (A+B) (T×ˢS) W).trans_eq ?_
  apply Finset.sum_congr rfl
  intro p hp
  exact finiteL2_support_eq (Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _)) _
    (fun z hz h=>finiteConv_unsupported _ _ _ _ h)

lemma finiteL2_mass_lower {I:Type*}(A:Finset I)(hA:A.Nonempty)(u:I→ℝ)(hMass:∑x∈A,u x=1):
    1≤Real.sqrt (A.card:ℝ)*finiteL2 A u:=by
  have H:=Finset.sum_mul_sq_le_sq_mul_sq A (fun _=>1) u
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,hMass] at H
  have hS:0≤Real.sqrt (A.card:ℝ)*finiteL2 A u:=mul_nonneg (Real.sqrt_nonneg _) (finiteL2_nonneg _ _)
  apply (sq_le_sq₀ (by norm_num:0≤(1:ℝ)) hS).mp
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),finiteL2_sq]
  simpa [finiteL2Square] using H

def massBucketIndex (K:ℕ)(w:ℝ):ℕ:=
  (insert 0 ((Finset.range (K+1)).filter fun i=>w≤dyScale i)).max' (by simp)
lemma massBucketIndex_le (K:ℕ)(w:ℝ):massBucketIndex K w≤K:=by
  unfold massBucketIndex
  have H:=Finset.max'_mem (insert 0 ((Finset.range (K+1)).filter fun i=>w≤dyScale i)) (by simp)
  rcases Finset.mem_insert.mp H with h|h
  · omega
  · exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
lemma massBucketIndex_upper (K:ℕ)(w:ℝ)(hw:w≤1):w≤dyScale (massBucketIndex K w):=by
  unfold massBucketIndex
  have H:=Finset.max'_mem (insert 0 ((Finset.range (K+1)).filter fun i=>w≤dyScale i)) (by simp)
  rcases Finset.mem_insert.mp H with h|h
  · rw [h]
    simpa [dyScale] using hw
  · exact (Finset.mem_filter.mp h).2
lemma massBucketIndex_lower (K:ℕ)(w:ℝ)(hi:massBucketIndex K w<K):
    dyScale (massBucketIndex K w+1)<w:=by
  by_contra! H
  have hMem:massBucketIndex K w+1∈insert 0 ((Finset.range (K+1)).filter fun i=>w≤dyScale i):=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),H⟩)
  have HH:=Finset.le_max' _ _ hMem
  change massBucketIndex K w + 1 ≤ massBucketIndex K w at HH
  omega

lemma finiteL2_tail_bound {I:Type*}(A:Finset I)(u:I→ℝ)(hU:∀x∈A,0≤u x)(hMass:∑x∈A,u x=1)
    (S:Finset I)(hS:S⊆A)(a:ℝ)(ha:0≤a)(hTail:∀x∈S,u x≤a):
    finiteL2 S u≤Real.sqrt a:=by
  have hSum:∑x∈S,u x≤1:=(Finset.sum_le_sum_of_subset_of_nonneg hS (fun x hx _=>hU x hx)).trans_eq hMass
  apply Real.sqrt_le_sqrt
  unfold finiteL2Square
  calc
    _≤∑x∈S,a*u x:=Finset.sum_le_sum fun x hx=>by rw [pow_two];exact mul_le_mul_of_nonneg_right (hTail x hx) (hU x (hS hx))
    _=a*(∑x∈S,u x):=by rw [Finset.mul_sum]
    _≤a:=by simpa using mul_le_mul_of_nonneg_left hSum ha

/-- True finite weighted bin extraction. A large convolution
cannot be supplied by small-weight tails. On the retained true
dyadic bins, weights are mutually factor-two comparable and
B mass is explicitly controlled. -/
theorem finite_weighted_bin_pair {G:Type*}[AddCommGroup G](A B:Finset G)(hA:A.Nonempty)(hB:B.Nonempty)
    (u v:G→ℝ)(hu:∀x∈A,0≤u x)(hv:∀y∈B,0≤v y)(hm:∑x∈A,u x=1)(hn:∑y∈B,v y=1)
    (K:ℕ)(τ:ℝ)(hτ:0<τ)
    (hLarge:τ*finiteL2 A u≤finiteL2 (A+B) (finiteConv A B u v))
    (hTailA:Real.sqrt (dyScale K)*Real.sqrt (A.card:ℝ)<τ/((K+1:ℕ):ℝ)^2)
    (hTailB:(B.card:ℝ)*dyScale K<τ/((K+1:ℕ):ℝ)^2):
    ∃A'⊆A,∃B'⊆B, A'.Nonempty∧B'.Nonempty∧∃a b:ℝ,0<a∧0<b∧
      (∀x∈A',a≤u x∧u x≤2*a)∧(∀y∈B',b≤v y∧v y≤2*b)∧
      τ/((K+1:ℕ):ℝ)^2≤∑y∈B',v y∧
      (τ/((K+1:ℕ):ℝ)^2)*finiteL2 A' u*(∑y∈B',v y)≤finiteL2 (A'+B') (finiteConv A' B' u v):=by
  let f:=fun x:G=>massBucketIndex K (u x)
  let g:=fun y:G=>massBucketIndex K (v y)
  let T:=Finset.range (K+1)
  let A0:=fun i=>A.filter (fun x=>f x=i)
  let B0:=fun j=>B.filter (fun y=>g y=j)
  let V:=fun p:ℕ×ℕ=>finiteL2 (A0 p.1+B0 p.2) (finiteConv (A0 p.1) (B0 p.2) u v)
  let r:=τ/((K+1:ℕ):ℝ)^2
  have hr:0<r:=by unfold r;positivity
  have hT:T.Nonempty:=⟨0,Finset.mem_range.mpr (by omega)⟩
  have hTT:(T×ˢT).Nonempty:=hT.product hT
  obtain ⟨p,hp,hMax⟩:=Finset.exists_max_image (T×ˢT) V hTT
  have hSum:=finiteConv_bin_sum_norm A B u v T T f g
    (fun x hx=>Finset.mem_range.mpr (Nat.lt_succ_of_le (massBucketIndex_le K _)))
    (fun y hy=>Finset.mem_range.mpr (Nat.lt_succ_of_le (massBucketIndex_le K _)))
  have hPair:r*finiteL2 A u≤V p:=by
    have HH:τ*finiteL2 A u≤((K+1:ℕ):ℝ)^2*V p:=by
      refine hLarge.trans (hSum.trans ?_)
      calc
        _=∑q∈T×ˢT,V q:=by
          apply Finset.sum_congr rfl
          intro q hq
          unfold V A0 B0
          congr 2 <;> apply Finset.filter_congr_decidable
        _≤∑q∈T×ˢT,V p:=Finset.sum_le_sum fun q hq=>hMax q hq
        _=_:=by simp [T,Finset.card_product,pow_two]
    unfold r
    have hD:0<((K+1:ℕ):ℝ)^2:=by positivity
    apply le_of_mul_le_mul_right _ hD
    have he:τ/((K+1:ℕ):ℝ)^2*finiteL2 A u*((K+1:ℕ):ℝ)^2=τ*finiteL2 A u:=by field_simp
    rw [he]
    linarith
  have hA0:A0 p.1⊆A:=Finset.filter_subset _ _
  have hB0:B0 p.2⊆B:=Finset.filter_subset _ _
  have hAL2:finiteL2 (A0 p.1) u≤finiteL2 A u:=finiteL2_subset_le hA0 u
  have hBmass:∑y∈B0 p.2,v y≤1:=(Finset.sum_le_sum_of_subset_of_nonneg hB0 (fun y hy _=>hv y hy)).trans_eq hn
  have hBN:0≤∑y∈B0 p.2,v y:=Finset.sum_nonneg fun y hy=>hv y (hB0 hy)
  have hY:=finite_young_21 (A0 p.1) (B0 p.2) u v (fun y hy=>hv y (hB0 hy))
  have hMassLow:=finiteL2_mass_lower A hA u hm
  have huPos:0<finiteL2 A u:=by
    apply lt_of_not_ge
    intro H
    have HH:=mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (A.card:ℝ)) H
    linarith
  have hBA:r≤∑y∈B0 p.2,v y:=by
    apply le_of_mul_le_mul_right _ huPos
    exact hPair.trans (hY.trans ((mul_le_mul_of_nonneg_right hAL2 hBN).trans_eq (mul_comm _ _)))
  have hApos:0<finiteL2 (A0 p.1) u:=by
    have HH:0<V p:=(mul_pos hr huPos).trans_le hPair
    have H0:0<finiteL2 (A0 p.1) u*(∑y∈B0 p.2,v y):=HH.trans_le hY
    exact pos_of_mul_pos_left H0 hBN
  have hAn:(A0 p.1).Nonempty:=by
    apply Finset.card_pos.mp
    apply Nat.pos_of_ne_zero
    intro H
    rw [Finset.card_eq_zero.mp H] at hApos
    simp [finiteL2,finiteL2Square] at hApos
  have hBn:(B0 p.2).Nonempty:=by
    apply Finset.card_pos.mp
    apply Nat.pos_of_ne_zero
    intro H
    rw [Finset.card_eq_zero.mp H,Finset.sum_empty] at hBA
    linarith
  have hu1:∀x∈A,u x≤1:=fun x hx=>(Finset.single_le_sum hu hx).trans_eq hm
  have hv1:∀x∈B,v x≤1:=fun x hx=>(Finset.single_le_sum hv hx).trans_eq hn
  have hp1 : p.1 < K := by
    have hLe:p.1≤K:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
    apply lt_of_not_ge
    intro hGE
    have he:p.1=K:=by omega
    have hTail:∀x∈A0 p.1,u x≤dyScale K:=by
      intro x hx
      have heq:f x=K:=(Finset.mem_filter.mp hx).2.trans he
      have HH:=massBucketIndex_upper K (u x) (hu1 x (hA0 hx))
      change u x≤dyScale (f x) at HH
      rwa [heq] at HH
    have hL2:=finiteL2_tail_bound A u hu hm (A0 p.1) hA0 (dyScale K) (dyScale_pos K).le hTail
    have hV:V p≤Real.sqrt (dyScale K):=hY.trans ((mul_le_mul hL2 hBmass hBN (Real.sqrt_nonneg _)).trans_eq (mul_one _))
    have H1:r*finiteL2 A u*Real.sqrt (A.card:ℝ)≤Real.sqrt (dyScale K)*Real.sqrt (A.card:ℝ):=
      mul_le_mul_of_nonneg_right (hPair.trans hV) (Real.sqrt_nonneg _)
    have H2:r≤r*finiteL2 A u*Real.sqrt (A.card:ℝ):=by nlinarith [mul_le_mul_of_nonneg_left hMassLow hr.le]
    exact (not_lt_of_ge (H2.trans H1)) hTailA
  have hp2 : p.2 < K := by
    have hLe:p.2≤K:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
    apply lt_of_not_ge
    intro hGE
    have he:p.2=K:=by omega
    have hTail:∀y∈B0 p.2,v y≤dyScale K:=by
      intro y hy
      have heq:g y=K:=(Finset.mem_filter.mp hy).2.trans he
      have HH:=massBucketIndex_upper K (v y) (hv1 y (hB0 hy))
      change v y≤dyScale (g y) at HH
      rwa [heq] at HH
    have H':∑y∈B0 p.2,v y≤(B.card:ℝ)*dyScale K:=by
      calc
        _≤∑y∈B0 p.2,dyScale K:=Finset.sum_le_sum hTail
        _=((B0 p.2).card:ℝ)*dyScale K:=by simp
        _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hB0) (dyScale_pos K).le
    exact (not_lt_of_ge (hBA.trans H')) hTailB
  let a:=dyScale (p.1+1)
  let b:=dyScale (p.2+1)
  refine ⟨A0 p.1,hA0,B0 p.2,hB0,hAn,hBn,a,b,dyScale_pos _,dyScale_pos _,?_,?_,hBA,?_⟩
  · intro x hx
    have he:f x=p.1:=(Finset.mem_filter.mp hx).2
    have H1:=massBucketIndex_lower K (u x) (by change f x<K;rw [he];exact hp1)
    have H2:=massBucketIndex_upper K (u x) (hu1 x (hA0 hx))
    change dyScale (f x+1)<u x at H1
    change u x≤dyScale (f x) at H2
    rw [he] at H1 H2
    exact ⟨H1.le,by rwa [dyScale_succ_eq] at H2⟩
  · intro y hy
    have he:g y=p.2:=(Finset.mem_filter.mp hy).2
    have H1:=massBucketIndex_lower K (v y) (by change g y<K;rw [he];exact hp2)
    have H2:=massBucketIndex_upper K (v y) (hv1 y (hB0 hy))
    change dyScale (g y+1)<v y at H1
    change v y≤dyScale (g y) at H2
    rw [he] at H1 H2
    exact ⟨H1.le,by rwa [dyScale_succ_eq] at H2⟩
  · exact (mul_le_mul (mul_le_mul_of_nonneg_left hAL2 hr.le) hBmass hBN (mul_nonneg hr.le (finiteL2_nonneg _ _))).trans (by simpa using hPair)

end
end R339.CSWZ

end

/-! ## R339.CSWZWeightedBinDyadic -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma dyScale_mul_nat (a j:ℕ):dyScale (a*j)=(dyScale j)^a:=by
  unfold dyScale
  rw [Nat.mul_comm,pow_mul]

/-- Actual dyadic probability flattening: at a slightly
smaller loss exponent, large L² convolution supplies an
unweighted asymmetric additive energy input on comparable
weight bins, with genuine positive B mass. -/
theorem weighted_dyadic_energy_extract (d:ℕ)(ε:ℝ)(hε:0<ε)(hεSmall:ε<1/4):
    ∃J0:ℕ,∀j≥J0,∀{G:Type*}[AddCommGroup G],∀A B:Finset G,
    A.Nonempty→B.Nonempty→(A.card:ℝ)≤dyScale j^(-(d:ℝ))→(B.card:ℝ)≤dyScale j^(-(d:ℝ))→
    ∀u v:G→ℝ,(∀x∈A,0≤u x)→(∀y∈B,0≤v y)→(∑x∈A,u x=1)→(∑y∈B,v y=1)→
    dyScale j^ε*finiteL2 A u≤finiteL2 (A+B) (finiteConv A B u v)→
    ∃A'⊆A,∃B'⊆B,A'.Nonempty∧B'.Nonempty∧∃a b:ℝ,0<a∧0<b∧
      (∀x∈A',a≤u x∧u x≤2*a)∧(∀y∈B',b≤v y∧v y≤2*b)∧
      dyScale j^(2*ε)≤∑y∈B',v y∧
      dyScale j^(5*ε)*(A'.card:ℝ)*(B'.card:ℝ)^2≤Finset.addEnergy A' B':=by
  have hL:∀ᶠ j:ℕ in atTop,2*(2*((d:ℝ)+1)*(j:ℝ)+1)*dyScale j^(ε/2)<1:=
    (dyScale_linear_decay d (show 0<ε/2 by linarith)).eventually (gt_mem_nhds (by norm_num:0<(1:ℝ)))
  have hSm:∀ᶠ j:ℕ in atTop,dyScale j^ε<1/16:=(dyScale_pos_power_zero hε).eventually (gt_mem_nhds (by norm_num:0<(1/16:ℝ)))
  obtain ⟨J,hJ⟩:=eventually_atTop.mp (hL.and hSm)
  refine ⟨max J 1,?_⟩
  intro j hj G _ A B hA hB hAc hBc u v hu hv hm hn hLarge
  have hj1:0<j:=(show 0 < max J 1 from by omega).trans_le hj
  have hJj:J≤j:=(le_max_left _ _).trans hj
  let δ:=dyScale j
  let K:=2*(d+1)*j
  let τ:=δ^ε
  let r:=τ/((K+1:ℕ):ℝ)^2
  have hδ:0<δ:=dyScale_pos _
  have hδ1:δ<1:=by unfold δ dyScale;exact pow_lt_one₀ (by norm_num) (by norm_num) hj1.ne'
  have hτ:0<τ:=Real.rpow_pos_of_pos hδ _
  have hD:0<((K+1:ℕ):ℝ)^2:=by positivity
  have hSmall' : ((K+1:ℕ):ℝ)*δ^(ε/2)≤1:=by
    have H:2*((K+1:ℕ):ℝ)*δ^(ε/2)<1:=by
      unfold K δ
      push_cast
      exact (hJ j hJj).1
    linarith
  have hSmall:((K+1:ℕ):ℝ)^2*δ^ε≤1:=by
    have H:=pow_le_pow_left₀ (by positivity:0≤((K+1:ℕ):ℝ)*δ^(ε/2)) hSmall' 2
    rw [mul_pow,←Real.rpow_mul_natCast hδ.le] at H
    norm_num only [Nat.cast_ofNat,one_pow] at H
    rwa [show ε/2*2=ε by ring] at H
  have hr:δ^(2*ε)≤r:=by
    unfold r τ
    apply (le_div_iff₀ hD).mpr
    rw [show 2*ε=ε+ε by ring,Real.rpow_add hδ]
    nlinarith [mul_le_mul_of_nonneg_left hSmall (Real.rpow_nonneg hδ.le ε)]
  have hStrict0:δ<δ^(2*ε):=by
    conv_lhs=>rw [←Real.rpow_one δ]
    exact Real.rpow_lt_rpow_of_exponent_gt hδ hδ1 (by linarith : 2*ε<1)
  have hStrict:δ<r:=hStrict0.trans_le hr
  have hK:dyScale K=δ^((2*(d+1):ℕ):ℝ):=by
    unfold K δ
    rw [dyScale_mul_nat,Real.rpow_natCast]
  have hTail (C:ℕ)(hC:(C:ℝ)≤δ^(-(d:ℝ))):dyScale K*(C:ℝ)≤δ^2:=by
    rw [hK]
    calc
      _≤δ^((2*(d+1):ℕ):ℝ)*δ^(-(d:ℝ)):=mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hδ.le _)
      _=δ^(((2*(d+1):ℕ):ℝ)-(d:ℝ)):=by rw [←Real.rpow_add hδ];congr 1 <;> ring
      _≤δ^(2:ℝ):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by push_cast;linarith [show 0≤(d:ℝ) by positivity])
      _=δ^2:=Real.rpow_natCast δ 2
  have hTailA:Real.sqrt (dyScale K)*Real.sqrt (A.card:ℝ)<r:=by
    refine lt_of_le_of_lt ?_ hStrict
    apply (sq_le_sq₀ (by positivity) hδ.le).mp
    rw [mul_pow,Real.sq_sqrt (dyScale_pos K).le,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hTail A.card hAc
  have hTailB:(B.card:ℝ)*dyScale K<r:=by
    rw [mul_comm]
    have H:δ^2≤δ:=by nlinarith
    exact (hTail B.card hBc).trans_lt (H.trans_lt hStrict)
  obtain ⟨A',hA',B',hB',hAn,hBn,a,b,ha,hb,hua,hvb,hMass,hConv⟩:=
    finite_weighted_bin_pair A B hA hB u v hu hv hm hn K τ hτ hLarge hTailA hTailB
  have hE:=comparable_weight_energy A' B' u v ha hb (show 0≤r by unfold r;positivity) hua hvb hConv
  have hLow:δ^(5*ε)≤r^2/16:=by
    have H:=pow_le_pow_left₀ (Real.rpow_nonneg hδ.le _) hr 2
    rw [←Real.rpow_mul_natCast hδ.le] at H
    have hSm':δ^ε≤(1/16:ℝ):=(hJ j hJj).2.le
    have HH:δ^(5*ε)=δ^(2*ε*2)*δ^ε:=by rw [←Real.rpow_add hδ];congr 1 <;> ring
    rw [HH]
    norm_num only [Nat.cast_ofNat] at H
    exact (mul_le_mul H hSm' (Real.rpow_nonneg hδ.le ε) (sq_nonneg _)).trans_eq (by ring)
  exact ⟨A',hA',B',hB',hAn,hBn,a,b,ha,hb,hua,hvb,hr.trans hMass,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLow (Nat.cast_nonneg _)) (sq_nonneg _)).trans hE⟩

end
end R339.CSWZ

end

/-! ## R339.CSWZBSGLocalized -/

@[expose] public section
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 6000000
theorem asym_BSG_structured_localized_finite {G:Type*}[AddCommGroup G](A B:Finset G)(hA:A.Nonempty)(hB:B.Nonempty)
    (n:ℕ)(hn:0<n)(τ:ℕ → ℝ){τmin M c K:ℝ}(hτmin:0<τmin)(hτ:∀i,0<τ i)
    (hτlo:∀i ≤ n+1,τmin ≤ τ i)(hStep:∀i,1 ≤ i → τ (i+1) ≤ (τ i)^2/2)
    (hAcap:(A.card:ℝ) ≤ τmin*M)(hBcap:(B.card:ℝ) ≤ M)
    (hc:0<c)(hc1:c ≤ 1)(hcBound:∀X:Finset G,(X.card:ℝ) ≤ M → c ≤ τmin/(2*((Nat.log 2 (X.card^2)+1:ℕ):ℝ)))
    (hK:1 ≤ K)(hKM:M ≤ K^n)
    (hE:2*τ 1*(A.card:ℝ)*(B.card:ℝ)^2 ≤ Finset.addEnergy A B):
    let θ:ℝ:=c^2/(2*K)
    let q:ℝ:=c^n*θ/4
    let K':ℝ:=65536*θ^(-10:ℤ)
    ∃H X:Finset G,H.Nonempty ∧ X.Nonempty ∧
      τmin/2*(A.card:ℝ) ≤ (A∩(X+H)).card ∧ q*(B.card:ℝ) ≤ (B∩H).card ∧
      ((H+H).card:ℝ) ≤ K'^4*H.card ∧ (H.card:ℝ)*X.card ≤ 2*K'/τmin*A.card ∧ ∃u:G,H⊆u+ᵥ((A-A)-(A-A)):=by
  dsimp
  let θ:ℝ:=c^2/(2*K)
  let q:ℝ:=c^n*θ/4
  let K':ℝ:=65536*θ^(-10:ℤ)
  have hKpos:0<K:=by linarith
  have hθ:0<θ:=by unfold θ;positivity
  have hθ1:θ ≤ 1:=by unfold θ;apply (div_le_iff₀ (by positivity:0<2*K)).mpr;nlinarith
  have hq:0<q:=by unfold q;positivity
  have hK':0 ≤ K':=by unfold K';positivity
  obtain ⟨S,hS0,hSN,hSS,hSR⟩:=regular_symmetry_chain A B hA hB n τ hτmin hτ hτlo hStep hAcap hBcap hc hcBound hE
  obtain ⟨j,hj1,hjn,hGrowth⟩:=chain_small_growth S hn hK hSN hKM
  have hSB:(S j).Nonempty:=(hSN j (by omega)).1
  have hSX:(S (j+1)).Nonempty:=(hSN (j+1) (by omega)).1
  have hEnergy:=energy_of_regular_growth (S j) (S (j+1)) hSB hSX hc hKpos hGrowth (hSR j hjn)
  have hE':2*θ*((S j).card:ℝ)^3 ≤ (Finset.addEnergy (S j) (S j):ℝ):=by
    refine le_trans ?_ hEnergy
    unfold θ
    field_simp
    ring_nf <;> rfl
  obtain ⟨T,hTS,hTN,hTlow,hTSmall⟩:=symmetric_BSG (S j) hSB hθ hθ1 hE'
  have hTsym:T ⊆ symmetrySet A τmin:=by
    intro x hx
    exact (symm_iff hA hτmin).mpr ((mul_le_mul_of_nonneg_right (hτlo j (by omega)) (Nat.cast_nonneg _)).trans ((symm_iff hA (hτ _)).mp (hSS j hj1 (by omega) (hTS hx))))
  have hSmall:((T-T).card:ℝ) ≤ K'*(T.card:ℝ):=by
    refine hTSmall.trans ?_
    have H:=mul_le_mul_of_nonneg_left hTlow (show 0 ≤ K' by exact hK')
    have he:K'*(θ*((S j).card:ℝ)/4)=16384*θ^(-9:ℤ)*((S j).card:ℝ):=by
      unfold K'
      rw [zpow_neg,zpow_neg]
      simp only [zpow_ofNat]
      change 65536*(θ^10)⁻¹*(θ*((S j).card:ℝ)/4)=16384*(θ^9)⁻¹*((S j).card:ℝ)
      field_simp [hθ.ne']
      ring
    rwa [he] at H
  obtain ⟨t,ht⟩:=hTN
  let H:=T-T
  have hTsub:T ⊆ (S j).filter (fun x=>x-t∈H):=by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hTS hx,Finset.mem_sub.mpr ⟨x,hx,t,ht,rfl⟩⟩
  have hStart:θ/4*((S j).card:ℝ) ≤ ((S j).filter fun x=>x-t∈H).card:=by
    exact (by simpa [mul_comm,div_eq_mul_inv,mul_assoc,mul_left_comm] using hTlow : θ/4*((S j).card:ℝ) ≤ (T.card:ℝ)).trans (by exact_mod_cast Finset.card_le_card hTsub)
  obtain ⟨u,hu⟩:=chain_backward S H j (fun i hi=>(hSN i (by omega)).1) hc.le (fun i hi=>hSR i (by omega)) (by positivity:0 ≤ θ/4) t hStart
  rw [hS0] at hu
  have hBover:q*(B.card:ℝ) ≤ ((B.filter fun b=>b-u∈H).card:ℝ):=by
    have Hc:c^n ≤ c^j:=pow_le_pow_of_le_one hc.le hc1 hjn
    refine le_trans ?_ hu
    unfold q
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Hc (by positivity:0 ≤ θ/4)) (Nat.cast_nonneg _)
  obtain ⟨C,hCA,F,hC,hBudget,hCov⟩:=goodCenters_cover A T hA ⟨t,ht⟩ hτmin hTsym
  let H':=u+ᵥ H
  let X:=(-u)+ᵥ F
  have hHN:H.Nonempty:=⟨0,Finset.mem_sub.mpr ⟨t,ht,t,ht,sub_self _⟩⟩
  have hH'N:H'.Nonempty:=by exact hHN.vadd_finset
  have hCN:C.Nonempty:=by
    apply Finset.card_pos.mp
    have h0:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
    have HH:= (mul_pos (by positivity:0<τmin/2) h0).trans_le hC
    exact_mod_cast HH
  have hFN:F.Nonempty:=by
    obtain ⟨x,hx⟩:=hCN
    obtain ⟨f,hf,h,hh,he⟩:=Finset.mem_add.mp (hCov hx)
    exact ⟨f,hf⟩
  have hXN:X.Nonempty:=by exact hFN.vadd_finset
  have hA'low:τmin/2*(A.card:ℝ)≤(A∩(X+H')).card:=by
    refine hC.trans ?_
    have hSub:C⊆A∩(X+H'):=by
      intro x hx
      obtain ⟨f,hf,h,hh,he⟩:=Finset.mem_add.mp (hCov hx)
      exact Finset.mem_inter.mpr ⟨hCA hx,Finset.mem_add.mpr ⟨-u+f, Finset.mem_vadd_finset.mpr ⟨f,hf,rfl⟩,u+h,Finset.mem_vadd_finset.mpr ⟨h,hh,rfl⟩,by rw [←he];abel⟩⟩
    exact_mod_cast Finset.card_le_card hSub
  have hB'low:q*(B.card:ℝ)≤(B∩H').card:=by
    refine hBover.trans ?_
    have hSub:B.filter (fun b=>b-u∈H)⊆B∩H':=by
      intro x hx
      obtain ⟨hxb,hxh⟩:=Finset.mem_filter.mp hx
      exact Finset.mem_inter.mpr ⟨hxb,Finset.mem_vadd_finset.mpr ⟨x-u,hxh,by change u+(x-u)=x;abel⟩⟩
    exact_mod_cast Finset.card_le_card hSub
  have hCard:(H'.card:ℝ)=H.card:=by simp [H']
  have hXcard:(X.card:ℝ)=F.card:=by simp [X]
  have hTle:(T.card:ℝ)≤H.card:=by
    have hSub:T.image (fun x=>x-t)⊆H:=by
      intro x hx
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
      exact Finset.mem_sub.mpr ⟨y,hy,t,ht,rfl⟩
    exact_mod_cast (show T.card≤H.card from by rw [←Finset.card_image_of_injective T (sub_left_injective (b:=t))];exact Finset.card_le_card hSub)
  have hDouble:((H'+H').card:ℝ)≤K'^4*H'.card:=by
    rw [hCard]
    have hs:H'+H'⊆(2•u)+ᵥ(H+H):=by
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hx
      obtain ⟨v,hv,rfl⟩:=Finset.mem_vadd_finset.mp ha
      obtain ⟨w,hw,rfl⟩:=Finset.mem_vadd_finset.mp hb
      exact Finset.mem_vadd_finset.mpr ⟨v+w,Finset.mem_add.mpr ⟨v,hv,w,hw,rfl⟩,by simp only [vadd_eq_add,two_nsmul];abel⟩
    calc
      _≤((H+H).card:ℝ):=by exact_mod_cast (Finset.card_le_card hs).trans_eq (by simp)
      _≤K'^4*T.card:=difference_double_bound T ⟨t,ht⟩ hK' hSmall
      _≤_:=mul_le_mul_of_nonneg_left hTle (by positivity)
  have hProd:(H'.card:ℝ)*X.card≤2*K'/τmin*A.card:=by
    rw [hCard,hXcard]
    have HH:=mul_le_mul_of_nonneg_right hSmall (Nat.cast_nonneg F.card)
    have HB:=mul_le_mul_of_nonneg_left hBudget (show 0≤2*K' by positivity)
    apply (le_of_mul_le_mul_right _ hτmin)
    calc
      _≤(K'*T.card*F.card)*τmin:=mul_le_mul_of_nonneg_right HH hτmin.le
      _≤2*K'*A.card:=by nlinarith only [HB]
      _=_:=by field_simp [hτmin.ne']
  have hTA:T⊆A-A:=fun x hx=>(Finset.mem_filter.mp (hTsym hx)).1
  have hLoc:H'⊆u+ᵥ((A-A)-(A-A)):=by
    intro x hx
    obtain ⟨v,hv,rfl⟩:=Finset.mem_vadd_finset.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_sub.mp hv
    exact Finset.mem_vadd_finset.mpr ⟨a-b,Finset.mem_sub.mpr ⟨a,hTA ha,b,hTA hb,rfl⟩,rfl⟩
  exact ⟨H',X,hH'N,hXN,hA'low,hB'low,hDouble,hProd,u,hLoc⟩
end
end R339.CSWZ

end

/-! ## R339.CSWZBSGLocalizedDyadic -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Filter
open scoped BigOperators Classical Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000
theorem asymmetric_BSG_localized_dyadic (d:ℕ)(η:ℝ)(hη:0<η):
    ∃ζ:ℝ,0<ζ∧∃J0:ℕ,∀j≥J0,∀{G:Type*}[AddCommGroup G],∀A B:Finset G,
      A.Nonempty → B.Nonempty → (A.card:ℝ) ≤ dyScale j^(-(d:ℝ)) → (B.card:ℝ) ≤ dyScale j^(-(d:ℝ)) → 
      (dyScale j)^ζ*(A.card:ℝ)*(B.card:ℝ)^2 ≤ Finset.addEnergy A B → 
      ∃H X:Finset G,H.Nonempty∧X.Nonempty∧
        (dyScale j)^η*A.card ≤ ((A∩(X+H)).card:ℝ)∧
        (dyScale j)^η*B.card ≤ ((B∩H).card:ℝ)∧
        ((H+H).card:ℝ) ≤ (dyScale j)^(-η)*H.card ∧
        (H.card:ℝ)*X.card ≤ (dyScale j)^(-η)*A.card ∧ ∃u:G,H⊆u+ᵥ((A-A)-(A-A)):=by
  let b:=min (η/1000) (1/4)
  have hb:0<b:=lt_min (by linarith) (by norm_num)
  have hb1:b ≤ 1/4:=min_le_right _ _
  have hbη:b ≤ η/1000:=min_le_left _ _
  obtain ⟨n',hn'⟩:=exists_nat_gt (((d:ℝ)+1)/b)
  let n:=n'+1
  have hn:0<n:=Nat.succ_pos _
  have hnb:(d:ℝ)+1 ≤ b*(n:ℝ):=by
    have H:((d:ℝ)+1)/b<(n:ℝ):=hn'.trans_le (by unfold n;push_cast;linarith)
    exact (div_lt_iff₀ hb).mp H |>.le.trans_eq (mul_comm _ _)
  let e:=b/((n:ℝ)+1)
  have he:0<e:=by unfold e;positivity
  have heb:e ≤ b:=div_le_self hb.le (by linarith : 1≤(n:ℝ)+1)
  have hen:e*((n:ℝ)+1)=b:=by unfold e;field_simp
  have he1:e ≤ 1:=heb.trans (by linarith)
  let ζ:=e/(3:ℝ)^(n+1)
  have hζ:0<ζ:=by unfold ζ;positivity
  have hζE:ζ*(3:ℝ)^(n+1)=e:=by unfold ζ;field_simp
  have hSmall1:∀ᶠ j:ℕ in atTop,dyScale j^ζ<1/2:=(dyScale_pos_power_zero hζ).eventually (gt_mem_nhds (by norm_num:0<(1/2:ℝ)))
  have hSmall2:∀ᶠ j:ℕ in atTop,2*(2*((d:ℝ)+1)*(j:ℝ)+1)*dyScale j^e<1:=(dyScale_linear_decay d he).eventually (gt_mem_nhds (by norm_num:0<(1:ℝ)))
  have hSmall3:∀ᶠ j:ℕ in atTop,(2:ℝ)^105*dyScale j^(η/2)<1:=((dyScale_pos_power_zero (show 0<η/2 by linarith)).const_mul ((2:ℝ)^105)).eventually (gt_mem_nhds (by norm_num:(2:ℝ)^105*0<1))
  have hSmall4:∀ᶠ j:ℕ in atTop,dyScale j^(η/2)<1/16:=(dyScale_pos_power_zero (show 0<η/2 by linarith)).eventually (gt_mem_nhds (by norm_num:0<(1/16:ℝ)))
  obtain ⟨J0,hJ0⟩:=eventually_atTop.mp (hSmall1.and (hSmall2.and (hSmall3.and hSmall4)))
  refine ⟨ζ,hζ,J0,?_⟩
  intro j hj G _ A B hA hB hAc hBc hE
  let δ:=dyScale j
  let τ:=fun i:ℕ=>δ^(ζ*(3:ℝ)^i)
  let τmin:=δ^e
  let M:=δ^(-((d:ℝ)+1))
  let c:=δ^(2*e)
  let K:=δ^(-b)
  have hδ:0<δ:=dyScale_pos j
  have hδ1:δ ≤ 1:=dyScale_le_one j
  have hτmin:0<τmin:=Real.rpow_pos_of_pos hδ _
  have hτ:∀i,0<τ i:=fun _=>Real.rpow_pos_of_pos hδ _
  have hτlo:∀i ≤ n+1,τmin ≤ τ i:=by
    intro i hi
    have H:ζ*(3:ℝ)^i ≤ e:=by rw [←hζE];exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) hζ.le
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 H
  have hTsmall:∀i,τ i ≤ 1/2:=by
    intro i
    have H:ζ ≤ ζ*(3:ℝ)^i:=by exact le_mul_of_one_le_right hζ.le (one_le_pow₀ (by norm_num))
    exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 H).trans (hJ0 j hj).1.le
  have hStep:∀i,1 ≤ i → τ (i+1) ≤ (τ i)^2/2:=by
    intro i hi
    have heq:τ (i+1)=(τ i)^3:=by
      unfold τ
      rw [←Real.rpow_mul_natCast hδ.le]
      congr 1
      rw [pow_succ]
      ring
    rw [heq,pow_succ,show (τ i)^2/2=(τ i)^2*(1/2:ℝ) by ring]
    exact mul_le_mul_of_nonneg_left (hTsmall i) (sq_nonneg _)
  have hAcap:(A.card:ℝ) ≤ τmin*M:=by
    refine hAc.trans ?_
    unfold τmin M
    rw [←Real.rpow_add hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hBcap:(B.card:ℝ) ≤ M:=hBc.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hc:0<c:=Real.rpow_pos_of_pos hδ _
  have hc1:c ≤ 1:=Real.rpow_le_one hδ.le hδ1 (by linarith)
  have hcBound:∀X:Finset G,(X.card:ℝ) ≤ M → c ≤ τmin/(2*((Nat.log 2 (X.card^2)+1:ℕ):ℝ)):=by
    intro X hX
    have H:=log_card_dyadic_bound X d j hX
    have H':((Nat.log 2 (X.card^2)+1:ℕ):ℝ) ≤ 2*((d:ℝ)+1)*(j:ℝ)+1:=by exact_mod_cast H
    apply (le_div_iff₀ (by positivity)).mpr
    have H2:2*((Nat.log 2 (X.card^2)+1:ℕ):ℝ)*δ^e ≤ 1:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H' (by norm_num)) hτmin.le).trans (hJ0 j hj).2.1.le
    unfold c τmin
    rw [show 2*e=e+e by ring,Real.rpow_add hδ]
    nlinarith [mul_le_mul_of_nonneg_right H2 hτmin.le]
  have hK:1 ≤ K:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hKM:M ≤ K^n:=by
    unfold M K
    rw [←Real.rpow_mul_natCast hδ.le]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hE':2*τ 1*(A.card:ℝ)*(B.card:ℝ)^2 ≤ Finset.addEnergy A B:=by
    refine le_trans ?_ hE
    have heq:τ 1=(δ^ζ)^3:=by unfold τ;rw [pow_one,←Real.rpow_mul_natCast hδ.le];congr 1 <;> ring
    have H:2*τ 1 ≤ δ^ζ:=by rw [heq];nlinarith [sq_nonneg (δ^ζ), (hJ0 j hj).1.le,Real.rpow_pos_of_pos hδ ζ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H (Nat.cast_nonneg _)) (sq_nonneg _)
  obtain ⟨H,X,hHN,hXN,hAL,hBL,hSmall,hProd,hLoc⟩:=asym_BSG_structured_localized_finite A B hA hB n hn τ hτmin hτ hτlo hStep hAcap hBcap hc hc1 hcBound hK hKM hE'
  let θ:ℝ:=c^2/(2*K)
  let q:ℝ:=c^n*θ/4
  let K':ℝ:=65536*θ^(-10:ℤ)
  change τmin/2*(A.card:ℝ) ≤ ((A∩(X+H)).card:ℝ) at hAL
  change q*(B.card:ℝ) ≤ ((B∩H).card:ℝ) at hBL
  change ((H+H).card:ℝ) ≤ K'^4*(H.card:ℝ) at hSmall
  change (H.card:ℝ)*X.card≤2*K'/τmin*(A.card:ℝ) at hProd
  have hθ:θ=δ^(4*e+b)/2:=by
    unfold θ c K
    rw [←Real.rpow_mul_natCast hδ.le,Real.rpow_neg hδ.le]
    have H:δ^(2*e*2)*δ^b=δ^(4*e+b):=by rw [←Real.rpow_add hδ];congr 1;ring
    field_simp [show δ^b≠0 from (Real.rpow_pos_of_pos hδ _).ne']
    rw [show e*4=4*e by ring,←H] <;> ring
  have hq:q=δ^(2*e*(n:ℝ)+4*e+b)/8:=by
    unfold q c
    rw [hθ,←Real.rpow_mul_natCast hδ.le]
    rw [show δ^(2*e*(n:ℝ))*(δ^(4*e+b)/2)/4=δ^(2*e*(n:ℝ))*δ^(4*e+b)/8 by ring,←Real.rpow_add hδ]
    congr 1
    ring
  have hK':K'=(2:ℝ)^26*δ^(-(40*e+10*b)):=by
    unfold K'
    rw [hθ,zpow_neg,zpow_ofNat]
    change 65536*((δ^(4*e+b)/2)^10)⁻¹=2^26*δ^(-(40*e+10*b))
    rw [div_pow,inv_div,←Real.rpow_mul_natCast hδ.le,Real.rpow_neg hδ.le]
    have heq:(4*e+b)*(10:ℝ)=40*e+10*b:=by ring
    norm_num only [Nat.cast_ofNat]
    rw [heq]
    ring
  have hFrac:δ^η ≤ τmin/2*q:=by
    rw [hq]
    unfold τmin
    rw [show δ^e/2*(δ^(2*e*(n:ℝ)+4*e+b)/8)=δ^e*δ^(2*e*(n:ℝ)+4*e+b)/16 by ring,←Real.rpow_add hδ]
    have hExp:e+(2*e*(n:ℝ)+4*e+b) ≤ η/2:=by nlinarith [hen,heb,hbη]
    have hSmall:δ^(η/2) ≤ 1/16:=(hJ0 j hj).2.2.2.le
    have H:δ^(η/2)*δ^(η/2) ≤ δ^(e+(2*e*(n:ℝ)+4*e+b))/16:=by
      calc
        _ ≤ (1/16:ℝ)*δ^(η/2):=mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hδ.le _)
        _ ≤ (1/16:ℝ)*δ^(e+(2*e*(n:ℝ)+4*e+b)):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hExp) (by norm_num)
        _=_:=by ring
    rwa [←Real.rpow_add hδ,show η/2+η/2=η by ring] at H
  have hGain:2*K'^4/τmin ≤ δ^(-η):=by
    rw [hK']
    unfold τmin
    have heq:2*((2:ℝ)^26*δ^(-(40*e+10*b)))^4/δ^e=(2:ℝ)^105*δ^(-(161*e+40*b)):=by
      rw [mul_pow,←Real.rpow_mul_natCast hδ.le,div_eq_mul_inv,←Real.rpow_neg hδ.le]
      have H:δ^(-(40*e+10*b)*4)*δ^(-e)=δ^(-(161*e+40*b)):=by rw [←Real.rpow_add hδ];congr 1;ring
      calc
        _=2^105*(δ^(-(40*e+10*b)*4)*δ^(-e)):=by ring
        _=_:=by rw [H]
    rw [heq]
    have hExp:161*e+40*b ≤ η/2:=by linarith
    have hSm:(2:ℝ)^105*δ^(η/2) ≤ 1:=(hJ0 j hj).2.2.1.le
    have H:(2:ℝ)^105 ≤ δ^(-(η/2)):=by rw [Real.rpow_neg hδ.le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos hδ _)];exact hSm
    calc
      _ ≤ (2:ℝ)^105*δ^(-(η/2)):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)) (by positivity)
      _ ≤ δ^(-(η/2))*δ^(-(η/2)):=mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hδ.le _)
      _=_:=by rw [←Real.rpow_add hδ,show -(η/2)+ -(η/2)= -η by ring]
  have hτ1:τmin≤1:=Real.rpow_le_one hδ.le hδ1 he.le
  have hθpos:0<θ:=by unfold θ;positivity
  have hθ1:θ≤1:=by rw [hθ];have H:=Real.rpow_le_one hδ.le hδ1 (show 0≤4*e+b by positivity);linarith
  have hq1:q≤1:=by
    unfold q
    have HC:c^n≤1:=pow_le_one₀ hc.le hc1
    have H:=mul_le_mul HC hθ1 hθpos.le (by norm_num:0≤(1:ℝ))
    linarith
  have hK'1:1≤K':=by
    rw [hK']
    have H:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (show -(40*e+10*b)≤0 by linarith)
    nlinarith
  have hK'0:0≤K':=by linarith
  have hFr1:δ^η≤τmin/2:=hFrac.trans (by simpa using mul_le_mul_of_nonneg_left hq1 (show 0≤τmin/2 by positivity))
  have hFr2:δ^η≤q:=hFrac.trans (by simpa using mul_le_mul_of_nonneg_right (show τmin/2≤1 by linarith) (show 0≤q by unfold q;positivity))
  have hGain1:K'^4≤δ^(-η):=by
    refine le_trans ((le_div_iff₀ hτmin).mpr ?_) hGain
    calc
      _≤K'^4*1:=mul_le_mul_of_nonneg_left hτ1 (by positivity)
      _≤_:=by rw [mul_one];exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hGain2:2*K'/τmin≤δ^(-η):=by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hτmin.le) hGain
    simpa using (pow_le_pow_right₀ hK'1 (show (1:ℕ)≤4 by omega))
  exact ⟨H,X,hHN,hXN,(mul_le_mul_of_nonneg_right hFr1 (Nat.cast_nonneg _)).trans hAL,(mul_le_mul_of_nonneg_right hFr2 (Nat.cast_nonneg _)).trans hBL,hSmall.trans (mul_le_mul_of_nonneg_right hGain1 (Nat.cast_nonneg _)),hProd.trans (mul_le_mul_of_nonneg_right hGain2 (Nat.cast_nonneg _)),hLoc⟩
end
end R339.CSWZ

end

/-! ## R339.CSWZPairActual -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Filter MeasureTheory
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 10000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma retained_card_nonempty {α β:Type*}{A:Finset α}{B:Finset β}(hA:A.Nonempty)
    {c:ℝ}(hc:0 < c)(h:c*A.card  ≤  (B.card:ℝ)):B.Nonempty  :=  by
  apply Finset.card_pos.mp
  exact_mod_cast (mul_pos hc (by exact_mod_cast hA.card_pos)).trans_le h

lemma bsg_log_product {α β χ:Type*}{P:Finset α}{Q:Finset β}{R:Finset χ}
    (hP:P.Nonempty)(hQ:Q.Nonempty)(hR:R.Nonempty)
    {j:ℕ}{η:ℝ}(H:(P.card:ℝ)*Q.card  ≤  dyScale j^(-η)*R.card):
    Real.log P.card+Real.log Q.card-Real.log R.card  ≤  η*(j:ℝ)*Real.log 2  :=  by
  rw [dyScale_pow_exp] at H
  have hP':0 < (P.card:ℝ) := by exact_mod_cast hP.card_pos
  have hQ':0 < (Q.card:ℝ) := by exact_mod_cast hQ.card_pos
  have hR':0 < (R.card:ℝ) := by exact_mod_cast hR.card_pos
  have W := Real.log_le_log (mul_pos hP' hQ') H
  rw [Real.log_mul hP'.ne' hQ'.ne',Real.log_mul (Real.exp_pos _).ne' hR'.ne',Real.log_exp] at W
  nlinarith

lemma log_to_branch_lower {d L R:ℕ}(hR:0 < R)(ζ:ℝ)
    (h:(1-ζ)*(d:ℝ)*blockLog L  ≤  Real.log (R:ℝ)):
    dyScale L^(-(1-ζ)*(d:ℝ))  ≤  (R:ℝ)  :=  by
  rw [dyScale_pow_exp]
  have H := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by exact_mod_cast hR)] at H
  rw [blockLog_eq] at H
  convert H using 1
  congr 1
  ring

lemma comparable_mass_ratio {G:Type*}{B Q:Finset G}(hQB:Q⊆B)(v:G→ℝ)(b:ℝ)(hb:0 < b)
    (hv:∀y∈B,b ≤ v y∧v y ≤ 2*b)
    {δ η ε:ℝ}(hδ:0 < δ)
    (hCard:δ^η*(B.card:ℝ)  ≤  Q.card)(hMass:δ^(2*ε)  ≤  ∑y∈B,v y):
    δ^(η+2*ε)  ≤  2*∑y∈Q,v y := by
  have hM1:(∑y∈B,v y)  ≤  (2*b)*B.card := by
    calc
      _ ≤ ∑y∈B,(2*b) := Finset.sum_le_sum fun y hy=>(hv y hy).2
      _=_ := by simp;ring
  have hM2:b*Q.card  ≤  ∑y∈Q,v y := by
    calc
      _=∑y∈Q,b := by simp;ring
      _ ≤ _ := Finset.sum_le_sum fun y hy=>(hv y (hQB hy)).1
  rw [Real.rpow_add hδ]
  calc
    _ ≤ δ^η*(∑y∈B,v y) := mul_le_mul_of_nonneg_left hMass (Real.rpow_nonneg hδ.le _)
    _ ≤ δ^η*(2*b*B.card) := mul_le_mul_of_nonneg_left hM1 (Real.rpow_nonneg hδ.le _)
    _=(2*b)*(δ^η*B.card) := by ring
    _ ≤ (2*b)*Q.card := mul_le_mul_of_nonneg_left hCard (by positivity)
    _ ≤ _ := by linarith

/-- Literal CSWZ I Theorem 3.4, finite lattice probability
form. Actual finite convolution, actual retained support,
actual lattice translations, actual uniform branching and
central half-cell conditions, and actual half-open children
intersecting a hyperplane. No inverse theorem is assumed. -/
theorem actual_CSWZ_pair {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0 < d)(b:OrthonormalBasis (Fin d) ℝ E)
    (ζ:ℝ)(hζ:0 < ζ)(hζ1:ζ ≤ 1)(Lmin:ℕ):
    ∃L:ℕ,Lmin ≤ L∧4 ≤ L∧∃ε:ℝ,0 < ε∧∃n0:ℕ,∀n ≥ n0,
      ∀A B:Finset (Param d),A.Nonempty→B.Nonempty→
      GridPoints (baseScale L n) A→GridPoints (baseScale L n) B→
      (∀x∈A,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3)→
      (∀x∈B,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3)→
      ∀u v:Param d→ℝ,(∀x∈A,0 ≤ u x)→(∀x∈B,0 ≤ v x)→
      (∑x∈A,u x=1)→(∑x∈B,v x=1)→
      (baseScale L n)^ε*finiteL2 A u ≤ finiteL2 (A+B) (finiteConv A B u v)→
      ∃A'⊆A,∃B'⊆B,∃t:Param d,A'.Nonempty∧B'.Nonempty∧
        (∀x∈A',0 < u x)∧(∀x∈B',0 < v x)∧
        (∃v':Lattice d,t=gridCenter (baseScale L n) v')∧
        (∀x∈t+ᵥB',∀i,0 ≤ x i∧x i < 1)∧
        (∀x∈t+ᵥB',∀i < n,centralAt L i x)∧
        (baseScale L n)^ζ ≤ ∑y∈B',v y∧
        ∃R:ℕ→ℕ,branchData L n A' R∧∀i < n,
          dyScale L^(-(1-ζ)*(d:ℝ)) ≤ (R i:ℝ)∨
          ∀z∈cubeParent L i (t+ᵥB'),
            planeHitChildren b (baseScale L (i+1)) (cubeChildren L i (cubeParent L (i+1) (t+ᵥB')) z) := by
  let γ := ζ^2/1000
  have hγ:0 < γ := by unfold γ;positivity
  have hγζ:γ ≤ ζ/1000 := by unfold γ;nlinarith [mul_nonneg hζ.le (sub_nonneg.mpr hζ1)]
  have hγζ':γ ≤ ζ/2 := by linarith only [hγζ,hζ]
  obtain ⟨L0,hL0,hCost⟩ := pair_block_cost_eventually d γ hγ
  obtain ⟨L,hLL,hL2,σ,hσ,nRank,hRank⟩ := actual_small_doubling_rank hd hd0 γ hγ (max L0 Lmin)
  have hL4:4 ≤ L := hL0.trans ((le_max_left _ _).trans hLL)
  have hL:0 < L := by omega
  have hC := hCost L ((le_max_left _ _).trans hLL)
  let η := min γ (σ/2)
  have hη:0 < η := lt_min hγ (by positivity)
  have hηγ:η ≤ γ := min_le_left _ _
  have hησ:η ≤ σ/2 := min_le_right _ _
  obtain ⟨ζ0,hζ0,Jb,hBSG⟩ := asymmetric_BSG_localized_dyadic.{0} d η hη
  let ε := min (ζ0/5) (min (γ/2) (1/8))
  have hε:0 < ε := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hε1:ε ≤ ζ0/5 := min_le_left _ _
  have hε2:ε ≤ γ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3:ε < 1/4 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨Jw,hWeight⟩ := weighted_dyadic_energy_extract.{0} d ε hε hε3
  obtain ⟨nLoss,hLoss⟩ := local_loss_absorbed d L hη hL
  refine ⟨L,(le_max_right _ _).trans hLL,hL4,ε,hε,max (max nRank nLoss) (max Jb Jw)+1,?_⟩
  intro n hn A B hA hB hAg hBg hACent hBCent u v hu hv hmu hmv hConv
  have hn0:0 < n := by omega
  have hnR:nRank ≤ n := by omega
  have hnL:nLoss ≤ n := by omega
  let j := L*n
  let δ := dyScale j
  have hjn:n≤j:=by
    unfold j
    simpa using Nat.mul_le_mul_right n (show 1≤L by omega)
  have hjb:Jb≤j:=(show Jb≤n by omega).trans hjn
  have hjw:Jw≤j:=(show Jw≤n by omega).trans hjn
  have heδ:baseScale L n=δ := rfl
  have hδ:0 < δ := dyScale_pos j
  have hδ1:δ ≤ 1 := dyScale_le_one j
  have hLog:0 < blockLog L := blockLog_pos hL
  have hN:0 ≤ (n:ℝ)*blockLog L := by positivity
  have hAL:∀x∈A,∀i,0 ≤ x i∧x i < 1 := fun x hx i=>⟨by linarith only [(hACent x hx i).1],by linarith only [(hACent x hx i).2]⟩
  have hBL:∀x∈B,∀i,0 ≤ x i∧x i < 1 := fun x hx i=>⟨by linarith only [(hBCent x hx i).1],by linarith only [(hBCent x hx i).2]⟩
  have hAc := unit_grid_card hAg hAL
  have hBc := unit_grid_card hBg hBL
  have hDE : (fun a b : Param d => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq (Param d)) := Subsingleton.elim _ _
  obtain ⟨P,hPA,Q,hQB,hPn,hQn,a,c,ha,hc,hu',hv',hMass,hE⟩ := @hWeight j hjw (Param d) inferInstance A B hA hB hAc hBc u v hu hv hmu hmv (by rw [hDE];exact hConv)
  rw [hDE] at hE
  have hE':δ^ζ0*(P.card:ℝ)*(Q.card:ℝ)^2 ≤ Finset.addEnergy P Q := 
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hε1]:5*ε ≤ ζ0)) (Nat.cast_nonneg _)) (sq_nonneg _)).trans hE
  have hPc:(P.card:ℝ) ≤ δ^(-(d:ℝ)) := (by exact_mod_cast Finset.card_le_card hPA : (P.card:ℝ) ≤ A.card).trans hAc
  have hQc:(Q.card:ℝ) ≤ δ^(-(d:ℝ)) := (by exact_mod_cast Finset.card_le_card hQB : (Q.card:ℝ) ≤ B.card).trans hBc
  obtain ⟨H0,X,hH0,hX,hPC,hQC,hDouble,hProd,hLoc⟩  :=  @hBSG j hjb (Param d) inferInstance P Q hPn hQn hPc hQc (by rw [hDE];exact hE')
  rw [hDE] at hPC hQC hDouble hLoc
  have hP0 := retained_card_nonempty hPn (Real.rpow_pos_of_pos hδ η) hPC
  have hQ0 := retained_card_nonempty hQn (Real.rpow_pos_of_pos hδ η) hQC
  have hPg := gridPoint_subset hAg hPA
  have hQg := gridPoint_subset hBg hQB
  have hPHalf:∀x∈P,∀i,0 ≤ x i∧x i < 1 := fun x hx=>hAL x (hPA hx)
  have hQCent:∀x∈Q,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3 := fun x hx=>hBCent x (hQB hx)
  obtain ⟨hH0g,z,hz,hDia⟩ := localized_H_grid_diameter hPg hQg hPHalf hQ0 hLoc
  obtain ⟨U,hUH0,tH,hUn,hLocL,htH,hUtg,hUtHalf⟩ := localized_H_unit hH0 hH0g z hDia
  let P0 := tH+ᵥU
  have hP0n:P0.Nonempty := hUn.vadd_finset
  have hP0c:P0.card=U.card := by simp [P0]
  have hLocLog:Real.log H0.card-Real.log P0.card ≤ η*(n:ℝ)*blockLog L := by
    have H := log_card_loss_of_mul hH0 hUn (show 0 < ((11:ℕ)^d:ℝ) by positivity) (by exact_mod_cast hLocL)
    rw [hP0c]
    exact H.trans (hLoss n hnL).1
  have hDD:(H0+H0).Nonempty := hH0.add hH0
  have hDLog := log_card_upper_ratio hDD hH0 hDouble
  change Real.log (H0+H0).card-Real.log H0.card ≤ η*((L*n:ℕ):ℝ)*Real.log 2 at hDLog
  rw [nat_block_exp] at hDLog
  have hP0Sum:(P0+P0).Nonempty := hP0n.add hP0n
  have hP0Sub:P0⊆tH+ᵥH0 := translated_subset hUH0 tH
  have hSmallLog := log_sum_both_translated hP0n hP0n hP0Sub hP0Sub
  have hSmall:((P0+P0).card:ℝ) ≤ Real.exp (σ*(L*n:ℕ)*Real.log 2)*P0.card := by
    have hP0p:0 < (P0.card:ℝ) := by exact_mod_cast hP0n.card_pos
    apply (Real.log_le_log_iff (by exact_mod_cast hP0Sum.card_pos) (mul_pos (Real.exp_pos _) hP0p)).mp ?_
    rw [Real.log_mul (Real.exp_pos _).ne' hP0p.ne',Real.log_exp,nat_block_exp]
    have H := mul_le_mul_of_nonneg_right (show 2*η ≤ σ by linarith only [hησ]) hN
    linarith only [H,hSmallLog,hDLog,hLocLog]
  obtain ⟨H,hHP0,r,S,hH,hHL,hHigh⟩ := hRank n hnR P0 hP0n b hUtg hUtHalf hSmall
  have hHg := gridPoint_subset hUtg hHP0
  have hHHalf:∀x∈H,∀i,0 ≤ x i∧x i < 1 := fun x hx=>hUtHalf x (hHP0 hx)
  have hHC := hHP0.trans hP0Sub
  have hEt := mul_le_mul_of_nonneg_right hηγ hN
  have hAlog := log_card_ratio_le hPn hP0 hPC
  change Real.log P.card-Real.log (P∩(X+H0)).card ≤ η*((L*n:ℕ):ℝ)*Real.log 2 at hAlog
  rw [nat_block_exp] at hAlog
  have hBlog := log_card_ratio_le hQn hQ0 hQC
  change Real.log Q.card-Real.log (Q∩H0).card ≤ η*((L*n:ℕ):ℝ)*Real.log 2 at hBlog
  rw [nat_block_exp] at hBlog
  have hProdLog := bsg_log_product hH0 hX hPn hProd
  change Real.log H0.card+Real.log X.card-Real.log P.card ≤ η*((L*n:ℕ):ℝ)*Real.log 2 at hProdLog
  rw [nat_block_exp] at hProdLog
  obtain ⟨A',hA'P,B',hB'Q,t,hA'n,hB'n,ht,hBHalf,hBC,hBLoss,R,hR,hPlane⟩ := 
    actual_pair_geometry hd hd0 b hL4 hn0 γ ζ hγ hζ hγζ' hC P Q H0 X H hPn hQn hH0 hX hPg hQg hHg hPHalf hQCent hHHalf tH hHC r S hH hHigh hP0 hQ0
      (by linarith only [hAlog,hEt]) (by linarith only [hBlog,hEt]) (by linarith only [hHL,hLocLog,hEt])
      (by linarith only [hDLog,hEt]) (by linarith only [hProdLog,hEt])
  let τ := 8*γ+10*γ/ζ
  have hBCards:δ^τ*(Q.card:ℝ) ≤ B'.card := by
    apply card_ratio_of_log_loss hQn hB'n
    change Real.log Q.card-Real.log B'.card  ≤  τ*((L*n:ℕ):ℝ)*Real.log 2
    rw [nat_block_exp]
    exact hBLoss
  have hBMass := comparable_mass_ratio hB'Q v c hc hv' hδ hBCards hMass
  have hHalf:δ^γ ≤ 1/2 := by
    rw [dyScale_pow_exp]
    have hL2:Real.log 2 ≤ γ*(n:ℝ)*blockLog L := ((hLoss n hnL).2).trans (by linarith only [hEt])
    have hExp:-(γ*Real.log 2)*(j:ℝ) ≤  -Real.log 2 := by
      have he := nat_block_exp L n γ
      change γ*((L*n:ℕ):ℝ)*Real.log 2=γ*(n:ℝ)*blockLog L at he
      change -(γ*Real.log 2)*((L*n:ℕ):ℝ) ≤  -Real.log 2
      linarith only [he,hL2]
    have hI := Real.exp_le_exp.mpr hExp
    simpa [Real.exp_neg,Real.exp_log (by norm_num:0 < (2:ℝ))] using hI
  have hτγ:τ=8*γ+ζ/100 := by
    unfold τ γ
    field_simp [hζ.ne'] <;> ring
  have hExpBudget:γ+τ+2*ε ≤ ζ := by
    calc
      _ ≤ γ+τ+γ := by linarith only [hε2]
      _ = 10*γ+ζ/100 := by rw [hτγ];ring
      _ ≤ 10*(ζ/1000)+ζ/100 := add_le_add_left (mul_le_mul_of_nonneg_left hγζ (by norm_num)) _
      _ ≤ ζ := by linarith only [hζ]
  have hFinalMass:δ^ζ ≤ ∑y∈B',v y := by
    calc
      _ ≤ δ^(γ+(τ+2*ε)) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hExpBudget])
      _=δ^γ*δ^(τ+2*ε) := Real.rpow_add hδ _ _
      _ ≤ (1/2:ℝ)*δ^(τ+2*ε) := mul_le_mul_of_nonneg_right hHalf (Real.rpow_nonneg hδ.le _)
      _ ≤ _ := by linarith only [hBMass]
  refine ⟨A',hA'P.trans hPA,B',hB'Q.trans hQB,t,hA'n,hB'n,
    fun x hx=>ha.trans_le (hu' x (hA'P hx)).1,fun x hx=>hc.trans_le (hv' x (hB'Q hx)).1,ht,hBHalf,hBC,hFinalMass,R,hR,?_⟩
  intro i hi
  exact (hPlane i hi).imp (log_to_branch_lower (hR.2 i hi).1 ζ) id
end
end R339.CSWZ

end

/-! ## R339.CSWZPairSingularScales -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Filter MeasureTheory Metric Set
open scoped Classical BigOperators Pointwise Topology RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma centralAt_snap_margin {d L i:ℕ}{x:Param d}(h:centralAt L i x)(a:Fin d):
    baseScale L i/4  ≤  x a-(snap (baseScale L i) x) a ∧
      x a-(snap (baseScale L i) x) a  <  3*baseScale L i/4  :=  by
  let s := baseScale L i
  have hs:0 < s := baseScale_pos _ _
  have H := h a
  change (1:ℝ)/4 ≤ Int.fract (x a/s)∧Int.fract (x a/s) < 3/4 at H
  have he:Int.fract (x a/s)*s=x a-(snap s x) a := by
    unfold snap gridCenter gridIndex
    have hF:Int.fract (x a/s)=x a/s-(⌊x a/s⌋:ℝ) := by linarith [Int.fract_add_floor (x a/s)]
    rw [hF]
    field_simp [hs.ne'] <;> ring
  change s/4  ≤  x a-(snap s x) a∧x a-(snap s x) a < 3*s/4
  rw [←he]
  constructor <;> nlinarith [(mul_le_mul_of_nonneg_right H.1 hs.le),mul_lt_mul_of_pos_right H.2 hs]

lemma centralAt_same_parent {d L i:ℕ}{x y:Param d}
    (h:centralAt L i x)(hD:dist y x  <  baseScale L i/4):
    snap (baseScale L i) y=snap (baseScale L i) x := by
  let s := baseScale L i
  let u := gridIndex s x
  have hs:0 < s := baseScale_pos _ _
  have hY:y∈gridCell s u := by
    intro a
    have H := centralAt_snap_margin h a
    change s/4  ≤  x a-(gridCenter s u) a∧x a-(gridCenter s u) a < 3*s/4 at H
    have hDist := dist_le_pi_dist y x a
    rw [Real.dist_eq] at hDist
    have hC := abs_lt.mp (hDist.trans_lt hD)
    change (u a:ℝ)*s ≤ y a∧y a < ((u a:ℝ)+1)*s
    change s/4 ≤ x a-(u a:ℝ)*s∧x a-(u a:ℝ)*s < 3*s/4 at H
    constructor <;> linarith [H.1,H.2,hC.1,hC.2]
  have he: gridIndex s y=u := (gridCell_iff hs _ _).mp hY
  change gridCenter s (gridIndex s y)=gridCenter s u
  rw [he]

lemma inner_frame_scalarDot {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(e:E)(x:Param d):
    inner ℝ e (framePoint b x)=scalarDot (fun i=>basisCoord b i e) x := by
  have H := b.sum_repr (framePoint b x)
  have H2:∑i:Fin d,x i•b i=framePoint b x := by simpa [←basisCoord_repr,framePoint_coord] using H
  rw [←H2,inner_sum]
  unfold scalarDot
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right]
  change x i * inner ℝ e (b i)=inner ℝ (b i) e*x i
  rw [real_inner_comm e (b i),mul_comm]

lemma frame_normal_coordinates_nonzero {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E){e:E}(he:‖e‖=1):
    (fun i:Fin d=>basisCoord b i e)≠(0:Param d) := by
  intro H
  have H':e=framePoint b 0 := by calc
      _=framePoint b (fun i:Fin d=>basisCoord b i e) := (framePoint_coord_inverse b e).symm
      _=_ := congrArg (framePoint b) H
  rw [H',framePoint_zero,norm_zero] at he
  norm_num at he

lemma scalarDot_translate {d:ℕ}(v x t:Param d):
    scalarDot v (x+t)=scalarDot v x+scalarDot v t := by
  unfold scalarDot
  simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]

/-- An actual central parent with all occupied child cubes
meeting one real hyperplane produces an actual singular
dyadic scale. The tube estimate uses the true point in the
half-open child cube, not a chosen representative normal. -/
theorem central_plane_parent_singular {d L i:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (P:Finset (Param d))(x:Param d)(hx:x∈P)(hCent:centralAt L i x)
    (hPlane:∀u∈cubeParent L i P,planeHitChildren b (baseScale L (i+1))
      (cubeChildren L i (cubeParent L (i+1) P) u))
    (r β:ℝ)(hr:0 < r)(hrS:r ≤ baseScale L i/4)(hWidth:baseScale L (i+1) ≤ β*r):
    actualSingular (P:Set (Param d)) x r β := by
  let u := snap (baseScale L i) x
  have hu:u∈cubeParent L i P := Finset.mem_image.mpr ⟨x,hx,rfl⟩
  obtain ⟨e,he,c,hE⟩ := hPlane u hu
  let a:Param d := fun i=>basisCoord b i e
  have ha:a≠0 := frame_normal_coordinates_nonzero b he
  let v := normalizedNormal a
  refine ⟨v,c/normalL1 a,normalizedNormal_unit ha,?_⟩
  intro y hy hD
  have hD':dist y x < baseScale L i/4 := hD.trans_le ((div_le_self hr.le (by linarith [Nat.cast_nonneg (α:=ℝ) d]:1 ≤ (d:ℝ)+1)).trans hrS)
  have hY := centralAt_same_parent hCent hD'
  let z := snap (baseScale L (i+1)) y
  have hz:z∈cubeChildren L i (cubeParent L (i+1) P) u := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨y,hy,rfl⟩,?_⟩
    change snap (baseScale L i) (snap (baseScale L (i+1)) y)=u
    rw [snap_base_nested (Nat.le_succ i),hY]
  obtain ⟨p,hp,hpc⟩ := hE z hz
  have hYcell:y∈gridCell (baseScale L (i+1)) (gridIndex (baseScale L (i+1)) y) := (gridCell_iff (baseScale_pos _ _) _ _).mpr rfl
  have hpDist:dist y p ≤ baseScale L (i+1) := by
    apply (dist_pi_le_iff (baseScale_pos _ _).le).mpr
    intro a
    rw [Real.dist_eq,abs_le]
    have H := hYcell a
    have H':z a ≤ y a∧y a < z a+baseScale L (i+1) := by
      change ((gridIndex (baseScale L (i+1)) y a:ℤ):ℝ)*baseScale L (i+1) ≤ y a ∧ y a < (((gridIndex (baseScale L (i+1)) y a:ℤ):ℝ)+1)*baseScale L (i+1) at H
      change ((gridIndex (baseScale L (i+1)) y a:ℤ):ℝ)*baseScale L (i+1) ≤ y a ∧y a < ((gridIndex (baseScale L (i+1)) y a:ℤ):ℝ)*baseScale L (i+1)+baseScale L (i+1)
      exact ⟨H.1,by linarith [H.2]⟩
    constructor <;> linarith [H'.1,H'.2,(hp a).1,(hp a).2]
  have hpc':scalarDot a p=c := by rw [←inner_frame_scalarDot];exact hpc
  have hDot:scalarDot v p=c/normalL1 a := by rw [show v=normalizedNormal a from rfl,normalizedNormal_dot,hpc']
  rw [←hDot]
  exact (dot_le_dist _ _ _ (normalizedNormal_unit ha)).trans (hpDist.trans hWidth)

lemma translate_singular_back {d:ℕ}(P:Finset (Param d))(t x:Param d)(r β:ℝ)
    (H:actualSingular ((t+ᵥP:Finset (Param d)):Set (Param d)) (x+t) r β):
    actualSingular (P:Set (Param d)) x r β := by
  obtain ⟨v,c,hv,h⟩ := H
  refine ⟨v,c-scalarDot v t,hv,?_⟩
  intro y hy hD
  have hy':y+t∈t+ᵥP := Finset.mem_vadd_finset.mpr ⟨y,hy,by simp [vadd_eq_add,add_comm]⟩
  have H := h (y+t) hy' (by simpa using hD)
  rw [scalarDot_translate] at H
  convert H using 1 <;> ring

/-- Genuine disjoint dyadic index ranges selected at every
low-branch block; no approximate count of scales. -/
theorem low_blocks_singular_count {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (hL:12 ≤ L)(P:Finset (Param d))(t:Param d)
    (J:Finset ℕ)(hJ:J⊆Finset.range n)(β:ℝ)(hβ:0 < β)
    (hβL:dyScale (L/2) ≤ β)
    (hCent:∀x∈t+ᵥP,∀i < n,centralAt L i x)
    (hPlane:∀i∈J,∀u∈cubeParent L i (t+ᵥP),planeHitChildren b (baseScale L (i+1))
      (cubeChildren L i (cubeParent L (i+1) (t+ᵥP)) u)):
    ∀x∈P, J.card*(L/2-1) ≤ (singularScales (P:Set (Param d)) x (L*n) β).card ∧
      (J.card:ℝ)*(L:ℝ)/3 ≤ (singularScales (P:Set (Param d)) x (L*n) β).card := by
  let K := Finset.Icc 2 (L/2)
  let f := fun p:ℕ×ℕ=>L*p.1+p.2
  intro x hx
  have hInj:Set.InjOn f (J×ˢK:Finset (ℕ×ℕ)) := by
    intro p hp q hq he
    have hp':p.2∈K := (Finset.mem_product.mp hp).2
    have hq':q.2∈K := (Finset.mem_product.mp hq).2
    have hpk:p.2 < L := by have H: p.2 ≤ L/2 := (Finset.mem_Icc.mp hp').2;omega
    have hqk:q.2 < L := by have H:q.2 ≤ L/2 := (Finset.mem_Icc.mp hq').2;omega
    change L*p.1+p.2=L*q.1+q.2 at he
    have h2 := congrArg (fun z:ℕ=>z%L) he
    have he2:p.2=q.2 := by simpa [Nat.add_mod,Nat.mul_mod_right,Nat.mod_eq_of_lt hpk,Nat.mod_eq_of_lt hqk] using h2
    apply Prod.ext
    · rw [he2] at he
      exact Nat.eq_of_mul_eq_mul_left (by omega:0 < L) (Nat.add_right_cancel he)
    · exact he2
  have hAll:(J×ˢK).image f⊆singularScales (P:Set (Param d)) x (L*n) β := by
    intro a ha
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hpJ,hpK⟩ := Finset.mem_product.mp hp
    have hi:p.1 < n := Finset.mem_range.mp (hJ hpJ)
    obtain ⟨hq2,hqL⟩ := Finset.mem_Icc.mp hpK
    have hq:p.2 ≤ L := by omega
    have hj:L*p.1+p.2 ≤ L*n := by
      calc
        _ ≤ L*(p.1+1) := by rw [Nat.mul_succ];omega
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by unfold f;omega),?_⟩
    let r := dyScale (L*p.1+p.2)
    have hr:0 < r := dyScale_pos _
    have hrS:r ≤ baseScale L p.1/4 := by
      unfold r baseScale
      rw [show L*p.1+p.2=p.2+L*p.1 by omega]
      unfold dyScale
      rw [pow_add]
      have H:((2:ℝ)⁻¹)^p.2 ≤ 1/4 := by
        have H:=dyScale_le 2 p.2 hq2
        norm_num [dyScale] at H ⊢
        exact H
      nlinarith [mul_le_mul_of_nonneg_right H (pow_nonneg (by norm_num:(0:ℝ) ≤ 2⁻¹) (L*p.1))]
    have hChild:baseScale L (p.1+1) ≤ β*r := by
      have he:baseScale L (p.1+1)=dyScale (L-p.2)*r := by
        unfold baseScale r dyScale
        rw [←pow_add,Nat.mul_succ]
        congr 1
        omega
      rw [he]
      have H:dyScale (L-p.2) ≤ β := (dyScale_le (L/2) (L-p.2) (by omega)).trans hβL
      exact mul_le_mul_of_nonneg_right H hr.le
    have hx':x+t∈t+ᵥP := Finset.mem_vadd_finset.mpr ⟨x,hx,by simp [vadd_eq_add,add_comm]⟩
    exact translate_singular_back P t x r β (central_plane_parent_singular b (t+ᵥP) (x+t) hx' (hCent _ hx' _ hi) (hPlane _ hpJ) r β hr hrS hChild)
  have H := Finset.card_le_card hAll
  rw [Finset.card_image_of_injOn hInj,Finset.card_product] at H
  have hK:K.card=L/2-1 := by simp [K,Nat.card_Icc]
  rw [hK] at H
  have hRate:(L:ℝ)/3 ≤ ((L/2-1:ℕ):ℝ) := by
    have H':L ≤ 2*(L/2)+1 := by omega
    have H'':(L:ℝ) ≤ 2*((L/2:ℕ):ℝ)+1 := by exact_mod_cast H'
    rw [Nat.cast_sub (by omega:1 ≤ L/2)]
    have hR:(12:ℝ) ≤ L := by exact_mod_cast hL
    linarith
  refine ⟨H,?_⟩
  calc
    _=(J.card:ℝ)*((L:ℝ)/3):=by ring
    _≤(J.card:ℝ)*((L/2-1:ℕ):ℝ):=mul_le_mul_of_nonneg_left hRate (Nat.cast_nonneg _)
    _≤_:=by exact_mod_cast H
end
end R339.CSWZ

end

/-! ## R339.CSWZCentralFlattening -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Filter MeasureTheory Set
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Actual spread of a weighted finite point set, using the
native normalized-normal singular scales and no assumed
flattening. -/
def pointSpread {d:ℕ}(P:Finset (Param d))(w:Param d→ℝ)(J:ℕ)(β C:ℝ):Prop := 
  ∀Q⊆P,∀ℓ:ℕ,(∀x∈Q,ℓ ≤ (singularScales (Q:Set (Param d)) x J β).card)→
    ∑x∈Q,w x ≤ C*(2:ℝ)^(-β*(ℓ:ℝ))

lemma actual_branch_low_count {d L n:ℕ}(hL:0 < L)(hd:0 < d)
    (P:Finset (Param d))(hPg:GridPoints (baseScale L n) P)(hHalf:∀x∈P,∀i,0 ≤ x i∧x i < 1)
    (R:ℕ→ℕ)(hP:branchData L n P R)(α ζ g:ℝ)(hα:0 ≤ α)(hζ:0 ≤ ζ)(hg:0 < g)
    (hζg:ζ ≤ g)(he:α=(1-2*g)*(d:ℝ))
    (hSize:Real.log P.card ≤ α*(n:ℝ)*blockLog L):
    g*(n:ℝ) ≤ (((Finset.range n).filter (fun i=>Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L)).card:ℝ) := by
  let J := (Finset.range n).filter (fun i=>Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L)
  let K := (Finset.range n).filter (fun i=>¬Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L)
  have hLog:0 < blockLog L := blockLog_pos hL
  have hd':0 < (d:ℝ) := by exact_mod_cast hd
  have hg1:g ≤ 1/2 := by
    have H:0 ≤ (1-2*g)*(d:ℝ) := he ▸ hα
    have H':0 ≤ 1-2*g := nonneg_of_mul_nonneg_left H hd'
    linarith
  have hζ1:ζ ≤ 1/2 := hζg.trans hg1
  have hHigh:(K.card:ℝ)*((1-ζ)*(d:ℝ)*blockLog L) ≤ Real.log P.card := by
    have H:(K.card:ℝ)*((1-ζ)*(d:ℝ)*blockLog L) ≤ ∑i∈K,Real.log (R i) := by
      calc
        _=∑i∈K,(1-ζ)*(d:ℝ)*blockLog L  := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi=>le_of_not_gt ((Finset.mem_filter.mp hi).2)
    have H':(∑i∈K,Real.log (R i)) ≤ ∑i∈Finset.range n,Real.log (R i) := 
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun i hi _=>nat_log_nonneg (hP.2 i (Finset.mem_range.mp hi)).1)
    exact H.trans (H'.trans_eq (branchData_log_card hPg hHalf hP).symm)
  have hJK:J.card+K.card=n := by
    simpa [J,K] using (Finset.card_filter_add_card_filter_not (s := Finset.range n)
      (fun i=>Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L))
  have hJKR:(J.card:ℝ)+(K.card:ℝ)=n := by exact_mod_cast hJK
  have hK0:(K.card:ℝ) ≤ n := by exact_mod_cast (show K.card≤n by omega)
  have hR1:(K.card:ℝ)*(1-ζ) ≤ (1-2*g)*(n:ℝ) := by
    apply (mul_le_mul_iff_left₀ (mul_pos hd' hLog)).mp
    rw [he] at hSize
    calc
      _=(K.card:ℝ)*((1-ζ)*d*blockLog L) := by ring
      _ ≤ Real.log P.card := hHigh
      _ ≤ (1-2*g)*(d:ℝ)*n*blockLog L := hSize
      _=_ := by ring
  have hR2:(K.card:ℝ)*ζ ≤ g*(n:ℝ) := by
    calc
      _ ≤ (K.card:ℝ)*g := mul_le_mul_of_nonneg_left hζg (Nat.cast_nonneg _)
      _ ≤ _ := (mul_le_mul_of_nonneg_right hK0 hg.le).trans_eq (mul_comm _ _)
  change g*(n:ℝ) ≤ J.card
  nlinarith

/-- The scalar weighted finite grid flattening theorem at
the exact inverse theorem block scales. This is the central
geometric contradiction in CSWZ I Theorem 3.2, independent
of any unproved matrix projection or rescaling step. -/
theorem actual_central_flattening {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0 < d)(b:OrthonormalBasis (Fin d) ℝ E)
    (α β:ℝ)(hα:0 ≤ α)(hαd:α < d)(hβ:0 < β)(Lmin:ℕ):
    ∃L:ℕ,Lmin ≤ L∧12 ≤ L∧∃ε:ℝ,0 < ε∧∃n0:ℕ,∀n ≥ n0,
      ∀A B:Finset (Param d),A.Nonempty→B.Nonempty→
      GridPoints (baseScale L n) A→GridPoints (baseScale L n) B→
      (∀x∈A,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3)→
      (∀x∈B,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3)→
      (A.card:ℝ) ≤ (baseScale L n)^(-α)→
      ∀u v:Param d→ℝ,(∀x∈A,0 ≤ u x)→(∀x∈B,0 ≤ v x)→
      (∑x∈A,u x=1)→(∑x∈B,v x=1)→
      pointSpread B v (L*n) β ((baseScale L n)^(-2*ε))→
      finiteL2 (A+B) (finiteConv A B u v) < (baseScale L n)^ε*finiteL2 A u := by
  have hd':0 < (d:ℝ) := by exact_mod_cast hd0
  let g := ((d:ℝ)-α)/(2*d)
  have hg:0 < g := div_pos (sub_pos.mpr hαd) (by positivity)
  have he:α=(1-2*g)*(d:ℝ) := by unfold g;field_simp [hd'.ne'] <;> ring
  have hg1:g ≤ 1/2 := by
    have H:0 ≤ (1-2*g)*(d:ℝ) := he ▸ hα
    have H':0 ≤ 1-2*g := nonneg_of_mul_nonneg_left H hd'
    linarith
  let ζ := min g (min (β*g/12) (1/4))
  have hζ:0 < ζ := lt_min hg (lt_min (by positivity) (by norm_num))
  have hζg:ζ ≤ g := min_le_left _ _
  have hζs:ζ ≤ β*g/12 := (min_le_right _ _).trans (min_le_left _ _)
  have hζ1:ζ ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num))
  have hTail:∀ᶠ m:ℕ in atTop,dyScale m < β := by
    simpa only [Real.rpow_one] using (dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)).eventually (gt_mem_nhds hβ)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hTail
  let L0 := max Lmin (max 12 (2*M))
  obtain ⟨L,hL0,hL4,ε0,hε0,n0,H⟩ := actual_CSWZ_pair hd hd0 b ζ hζ hζ1 L0
  have hLmin:Lmin ≤ L := (le_max_left _ _).trans hL0
  have hL12:12 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL0)
  have hL:0 < L := by omega
  have hLM:M ≤ L/2 := by
    have H':2*M ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL0)
    omega
  let ε := min ε0 (β*g/24)
  have hε:0 < ε := lt_min hε0 (by positivity)
  have hεa:ε ≤ ε0 := min_le_left _ _
  have hεb:ε ≤ β*g/24 := min_le_right _ _
  refine ⟨L,hLmin,hL12,ε,hε,n0+1,?_⟩
  intro n hn A B hA hB hAg hBg hAH hBH hAc u v hu hv hmu hmv hSpread
  let δ := baseScale L n
  have hδ:0 < δ := baseScale_pos _ _
  have hδ1:δ < 1 := baseScale_lt_one (Nat.mul_pos hL (by omega:0 < n))
  have hLog:0 < blockLog L := blockLog_pos hL
  apply lt_of_not_ge
  intro hConv
  have hFail:δ^ε0*finiteL2 A u ≤ finiteL2 (A+B) (finiteConv A B u v) := 
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le hεa) (by unfold finiteL2;positivity)).trans hConv
  obtain ⟨P,hPA,Q,hQB,t,hPn,hQn,huP,hvQ,ht,hQH,hCent,hMass,R,hR,hAlt⟩ := H n (by omega) A B hA hB hAg hBg hAH hBH u v hu hv hmu hmv hFail
  have hPg := gridPoint_subset hAg hPA
  have hPHalf:∀x∈P,∀i,0 ≤ x i∧x i < 1 := fun x hx i=>⟨by linarith only [(hAH x (hPA hx) i).1],by linarith only [(hAH x (hPA hx) i).2]⟩
  have hPsize:(P.card:ℝ) ≤ δ^(-α) := (by exact_mod_cast Finset.card_le_card hPA:(P.card:ℝ) ≤ A.card).trans hAc
  have hPlog := Real.log_le_log (by exact_mod_cast hPn.card_pos : 0 < (P.card:ℝ)) hPsize
  change Real.log P.card ≤ Real.log (dyScale (L*n)^(-α)) at hPlog
  rw [dyScale_pow_exp,Real.log_exp] at hPlog
  have hPlog':Real.log P.card ≤ α*(n:ℝ)*blockLog L := by linarith only [hPlog,nat_block_exp L n α]
  let J := (Finset.range n).filter (fun i=>Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L)
  have hJ:g*(n:ℝ) ≤ (J.card:ℝ) := actual_branch_low_count hL hd0 P hPg hPHalf R hR α ζ g hα hζ.le hg hζg he hPlog'
  have hPlane:∀i∈J,∀z∈cubeParent L i (t+ᵥQ),
      planeHitChildren b (baseScale L (i+1)) (cubeChildren L i (cubeParent L (i+1) (t+ᵥQ)) z) := by
    intro i hi
    have hi':i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    refine (hAlt i hi').resolve_left ?_
    intro HA
    have Hlog := Real.log_le_log (Real.rpow_pos_of_pos (dyScale_pos L) _) HA
    rw [dyScale_pow_exp,Real.log_exp] at Hlog
    have HJ:Real.log (R i) < (1-ζ)*(d:ℝ)*blockLog L := (Finset.mem_filter.mp hi).2
    rw [blockLog_eq] at HJ
    linarith only [Hlog,HJ]
  have hS := low_blocks_singular_count b hL12 Q t J (Finset.filter_subset _ _) β hβ (hM _ hLM).le hCent hPlane
  let ℓ := J.card*(L/2-1)
  have hAll:∀x∈Q,ℓ ≤ (singularScales (Q:Set (Param d)) x (L*n) β).card := fun x hx=>(hS x hx).1
  have hRate:(g*(n:ℝ))*L/3 ≤ (ℓ:ℝ) := by
    have hR:(L:ℝ)/3 ≤ ((L/2-1:ℕ):ℝ) := by
      have H':(L:ℝ) ≤ 2*((L/2:ℕ):ℝ)+1 := by exact_mod_cast (show L ≤ 2*(L/2)+1 by omega)
      rw [Nat.cast_sub (by omega:1 ≤ L/2)]
      have hR:(12:ℝ) ≤ L := by exact_mod_cast hL12
      linarith
    calc
      _ ≤ (J.card:ℝ)*L/3 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hJ (Nat.cast_nonneg _)) (by norm_num)
      _=(J.card:ℝ)*(L/3) := by ring
      _ ≤ _ := by unfold ℓ;push_cast;exact mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
  have hSM := hSpread Q hQB ℓ hAll
  have hExp:ζ < β*g/3-2*ε := by linarith only [hζs,hεb,mul_pos hβ hg]
  have hFinal:(2:ℝ)^(-β*(ℓ:ℝ)) ≤ δ^(β*g/3) := by
    change (2:ℝ)^(-β*(ℓ:ℝ)) ≤ dyScale (L*n)^(β*g/3)
    rw [dyScale_pow_exp,Real.rpow_def_of_pos (by norm_num:0 < (2:ℝ))]
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hRate (mul_nonneg hβ.le (Real.log_nonneg (by norm_num:1 ≤ (2:ℝ))))]
  have hU:δ^ζ ≤ δ^(β*g/3-2*ε) := by
    calc
      _ ≤ ∑x∈Q,v x := hMass
      _ ≤ δ^(-2*ε)*(2:ℝ)^(-β*(ℓ:ℝ)) := hSM
      _ ≤ δ^(-2*ε)*δ^(β*g/3) := mul_le_mul_of_nonneg_left hFinal (Real.rpow_nonneg hδ.le _)
      _=_ := by rw [←Real.rpow_add hδ];congr 1;ring
  exact not_le_of_gt (Real.rpow_lt_rpow_of_exponent_gt hδ hδ1 hExp) hU
end
end R339.CSWZ

end

/-! ## R339.CSWZAffineFiniteConvolution -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

def affineGridMap {d:ℕ}(a:ℝ)(t:Param d)(x:Param d):Param d:=a•x+t
def affineWeight {d:ℕ}(a:ℝ)(t:Param d)(u:Param d→ℝ)(x:Param d):ℝ:=u (a⁻¹•(x-t))
lemma affineGridMap_inj {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d):Function.Injective (affineGridMap a t):=by
  intro x y h
  funext i
  have H:=congrFun h i
  change a*x i+t i=a*y i+t i at H
  exact mul_left_cancel₀ ha.ne' (add_right_cancel H)

lemma affineWeight_map {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d)(u:Param d→ℝ)(x:Param d):
    affineWeight a t u (affineGridMap a t x)=u x:=by
  unfold affineWeight affineGridMap
  rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ ha.ne',one_smul]

lemma affineGridMap_add {d:ℕ}(a:ℝ)(t x y:Param d):
    affineGridMap a t x+affineGridMap a t y=affineGridMap a (t+t) (x+y):=by
  unfold affineGridMap
  simp [smul_add]
  abel

lemma affineGridMap_sub {d:ℕ}(a:ℝ)(t x y:Param d):
    affineGridMap a (t+t) x-affineGridMap a t y=affineGridMap a t (x-y):=by
  unfold affineGridMap
  simp [smul_sub]
  abel

lemma affine_sumset_eq {d:ℕ}(a:ℝ)(t:Param d)(A B:Finset (Param d)):
    A.image (affineGridMap a t)+B.image (affineGridMap a t)=(A+B).image (affineGridMap a (t+t)):=by
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,v,hv,rfl⟩:=Finset.mem_add.mp hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨p+q,Finset.mem_add.mpr ⟨p,hp,q,hq,rfl⟩,(affineGridMap_add a t p q).symm⟩
  · intro hx
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
    obtain ⟨p,hp,q,hq,rfl⟩:=Finset.mem_add.mp hy
    exact Finset.mem_add.mpr ⟨affineGridMap a t p,Finset.mem_image.mpr ⟨p,hp,rfl⟩,affineGridMap a t q,Finset.mem_image.mpr ⟨q,hq,rfl⟩,affineGridMap_add a t p q⟩

lemma affine_mem_image_iff {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d)(A:Finset (Param d))(x:Param d):
    affineGridMap a t x∈A.image (affineGridMap a t)↔x∈A:=by
  constructor
  · intro hx
    obtain ⟨y,hy,hxy⟩:=Finset.mem_image.mp hx
    rw [←affineGridMap_inj ha t hxy]
    exact hy
  · intro hx
    exact Finset.mem_image.mpr ⟨x,hx,rfl⟩

lemma affine_weight_sum {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d)(A:Finset (Param d))(u:Param d→ℝ):
    ∑x∈A.image (affineGridMap a t),affineWeight a t u x=∑x∈A,u x:=by
  rw [Finset.sum_image (fun x _ y _ h=>affineGridMap_inj ha t h)]
  apply Finset.sum_congr rfl
  intro x _
  exact affineWeight_map ha t u x

lemma affine_weight_nonneg {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d)(A:Finset (Param d))(u:Param d→ℝ)
    (hu:∀x∈A,0≤u x):∀y∈A.image (affineGridMap a t),0≤affineWeight a t u y:=by
  intro y hy
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
  simpa [affineWeight_map ha t u x] using hu x hx

lemma affine_l2_invariant {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d)(A:Finset (Param d))(u:Param d→ℝ):
    finiteL2 (A.image (affineGridMap a t)) (affineWeight a t u)=finiteL2 A u:=by
  unfold finiteL2 finiteL2Square
  congr 1
  rw [Finset.sum_image (fun x _ y _ h=>affineGridMap_inj ha t h)]
  apply Finset.sum_congr rfl
  intro x _
  rw [affineWeight_map ha]

/-- Exact affine covariance of the genuine convolution on
finite supports. In particular arbitrarily fine lattice
normalization does not rely on a coarsening inequality. -/
theorem affine_conv_value {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d)(A B:Finset (Param d))(u v:Param d→ℝ)(z:Param d):
    finiteConv (A.image (affineGridMap a t)) (B.image (affineGridMap a t))
      (affineWeight a t u) (affineWeight a t v) (affineGridMap a (t+t) z)=finiteConv A B u v z:=by
  unfold finiteConv
  rw [Finset.sum_image (fun x _ y _ h=>affineGridMap_inj ha t h)]
  apply Finset.sum_congr rfl
  intro x _
  rw [affineGridMap_sub,affineWeight_map ha,affineWeight_map ha]
  by_cases h:z-x∈A
  · rw [if_pos h,if_pos]
    exact (affine_mem_image_iff ha t A (z-x)).mpr h
  · rw [if_neg h,if_neg]
    exact fun H=>h ((affine_mem_image_iff ha t A (z-x)).mp H)

theorem affine_conv_l2_invariant {d:ℕ}{a:ℝ}(ha:0<a)(t:Param d)(A B:Finset (Param d))(u v:Param d→ℝ):
    finiteL2 ((A.image (affineGridMap a t))+(B.image (affineGridMap a t)))
      (finiteConv (A.image (affineGridMap a t)) (B.image (affineGridMap a t))
        (affineWeight a t u) (affineWeight a t v))=
      finiteL2 (A+B) (finiteConv A B u v):=by
  rw [affine_sumset_eq]
  unfold finiteL2 finiteL2Square
  congr 1
  -- finiteConv uses generic classical decidability, whereas
  -- finite pointwise sums and image at Param d are native.
  rw [Finset.sum_image (fun x _ y _ h=>affineGridMap_inj ha _ h)]
  apply Finset.sum_congr rfl
  intro x _
  rw [affine_conv_value ha]

lemma affineGridMap_dist {d:ℕ}{a:ℝ}(ha:0<a)(t x y:Param d):
    dist (affineGridMap a t x) (affineGridMap a t y)=a*dist x y:=by
  unfold affineGridMap
  rw [dist_add_right,dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg ha.le,←dist_eq_norm]

lemma dyScale_add_nat (i j:ℕ):dyScale (i+j)=dyScale i*dyScale j:=by
  unfold dyScale
  rw [pow_add]

lemma affine_dyadic_grid_centered {d j k:ℕ}(A:Finset (Param d))(hA:GridPoints (dyScale j) A)
    (hjk:0<j+k):
    GridPoints (dyScale (j+k)) (A.image (affineGridMap (dyScale k) (fun _=>(1:ℝ)/2))):=by
  intro x hx
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨u,rfl⟩:=hA y hy
  refine ⟨fun i=>u i+(2:ℤ)^(j+k-1),?_⟩
  funext i
  change dyScale k*((u i:ℝ)*dyScale j)+1/2=((u i+(2:ℤ)^(j+k-1):ℤ):ℝ)*dyScale (j+k)
  rw [Int.cast_add,Int.cast_pow,Int.cast_ofNat,add_mul,dyScale_add_nat]
  have hPow:(2:ℝ)^(j+k-1)*(dyScale j*dyScale k)=1/2:=by
    rw [←dyScale_add_nat]
    unfold dyScale
    have he:j+k=(j+k-1)+1:=by omega
    have hh:((2:ℝ)⁻¹)^(j+k)=((2:ℝ)⁻¹)^(j+k-1)*((2:ℝ)⁻¹):=by
      conv_lhs=>rw [he,pow_succ]
    rw [hh,←mul_assoc,←mul_pow,mul_inv_cancel₀ (by norm_num: (2:ℝ)≠0),one_pow,one_mul]
    norm_num
  rw [hPow]
  ring
end
end R339.CSWZ

end

/-! ## R339.CSWZAffineSpread -/

@[expose] public section
namespace R339.CSWZ
open R339.Actual Finset Filter MeasureTheory Metric Set
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma scalarDot_smul {d:ℕ}(v x:Param d)(a:ℝ):
    scalarDot v (a•x)=a*scalarDot v x := by
  unfold scalarDot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change v i*(a*x i)=a*(v i*x i)
  ring

/-- Affine pullback of an actual singular scale under a
positive isotropic coordinate dilation; exact integer
dyadic scale transport will be used below. -/
theorem affine_singular_pullback {d:ℕ}(P:Finset (Param d)){a:ℝ}(ha:0 < a)(t x:Param d)
    (r β:ℝ)(hr:0 < r)
    (H:actualSingular ((P.image (affineGridMap a t)):Set (Param d)) (affineGridMap a t x) (a*r) β):
    actualSingular (P:Set (Param d)) x r β := by
  obtain ⟨v,c,hv,h⟩ := H
  refine ⟨v,(c-scalarDot v t)/a,hv,?_⟩
  intro y hy hD
  have hy':affineGridMap a t y∈P.image (affineGridMap a t) := Finset.mem_image.mpr ⟨y,hy,rfl⟩
  have hDist:dist (affineGridMap a t y) (affineGridMap a t x) < a*r/((d:ℝ)+1) := by
    rw [affineGridMap_dist ha]
    simpa [mul_div_assoc] using mul_lt_mul_of_pos_left hD ha
  have hTube := h _ hy' hDist
  rw [affineGridMap,scalarDot_translate,scalarDot_smul] at hTube
  have hEq:a*(scalarDot v y-(c-scalarDot v t)/a)=a*scalarDot v y+scalarDot v t-c := by field_simp [ha.ne'] <;> ring
  rw [←hEq,abs_mul,abs_of_pos ha] at hTube
  apply (mul_le_mul_iff_right₀ ha).mp
  calc
    _ ≤ β*(a*r) := hTube
    _=_ := by ring

theorem affine_singular_count {d j k:ℕ}(P:Finset (Param d))(t x:Param d)(β:ℝ):
    (singularScales ((P.image (affineGridMap (dyScale k) t)):Set (Param d))
      (affineGridMap (dyScale k) t x) (j+k) β).card  ≤ 
      (singularScales (P:Set (Param d)) x j β).card+k := by
  let S := singularScales ((P.image (affineGridMap (dyScale k) t)):Set (Param d))
      (affineGridMap (dyScale k) t x) (j+k) β
  let U := S.filter fun i=>k ≤ i
  let V := S.filter fun i=>¬(k ≤ i)
  have hUV:U.card+V.card=S.card := Finset.card_filter_add_card_filter_not (s := S) (fun i=>k ≤ i)
  have hVc:V.card ≤ k := by
    rw [←Finset.card_range k]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hi).2)
  have hInj:Set.InjOn (fun i:ℕ=>i-k) (U:Set ℕ) := by
    intro i hi l hl he
    have hi':k ≤ i := (Finset.mem_filter.mp hi).2
    have hl':k ≤ l := (Finset.mem_filter.mp hl).2
    change i-k=l-k at he
    omega
  have hSub:U.image (fun i=>i-k)⊆singularScales (P:Set (Param d)) x j β := by
    intro i hi
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hi
    have hL:k ≤ l := (Finset.mem_filter.mp hl).2
    obtain ⟨hl',hS⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hl).1
    have hj:l-k < j+1 := by have H := Finset.mem_range.mp hl';omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hj,?_⟩
    have he:dyScale l=dyScale k*dyScale (l-k) := by rw [←dyScale_add_nat,Nat.add_sub_of_le hL]
    rw [he] at hS
    exact affine_singular_pullback P (dyScale_pos _) t x (dyScale (l-k)) β (dyScale_pos _) hS
  have hUc := Finset.card_le_card hSub
  rw [Finset.card_image_of_injOn hInj] at hUc
  change S.card ≤ _
  omega

theorem affine_pointSpread {d j k:ℕ}(P:Finset (Param d))(u:Param d→ℝ)(t:Param d)(β C:ℝ)
    (hβ:0 ≤ β)(hC:0 ≤ C)(H:pointSpread P u j β C):
    pointSpread (P.image (affineGridMap (dyScale k) t)) (affineWeight (dyScale k) t u)
      (j+k) β (C*(2:ℝ)^(β*(k:ℝ)))  :=  by
  intro Q hQ ℓ hSing
  let f := affineGridMap (dyScale k) t
  let Q0 := P.filter fun x=>f x∈Q
  have hEq:Q0.image f=Q := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp (hQ hy)
      exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hy⟩,rfl⟩
  have hS0:∀x∈Q0,ℓ-k ≤ (singularScales (Q0:Set (Param d)) x j β).card := by
    intro x hx
    have hS := hSing (f x) (Finset.mem_filter.mp hx).2
    have hCount := affine_singular_count (j := j) (k := k) Q0 t x β
    rw [show Q0.image (affineGridMap (dyScale k) t)=Q from hEq] at hCount
    change ℓ ≤ (singularScales (Q:Set (Param d)) (affineGridMap (dyScale k) t x) (j+k) β).card at hS
    omega
  have hM := H Q0 (Finset.filter_subset _ _) (ℓ-k) hS0
  rw [←hEq,affine_weight_sum (dyScale_pos _) t Q0 u]
  refine hM.trans ?_
  rw [mul_assoc,←Real.rpow_add (by norm_num:0 < (2:ℝ))]
  apply mul_le_mul_of_nonneg_left ?_ hC
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hZ:((ℓ:ℝ)-(k:ℝ)) ≤ ((ℓ-k:ℕ):ℝ) := by
    by_cases h:k ≤ ℓ
    · rw [Nat.cast_sub h]
    · have H:(ℓ:ℝ) ≤ k := by exact_mod_cast le_of_not_ge h
      linarith [Nat.cast_nonneg (α := ℝ) (ℓ-k)]
  nlinarith [mul_le_mul_of_nonneg_left hZ hβ]
end
end R339.CSWZ

end
