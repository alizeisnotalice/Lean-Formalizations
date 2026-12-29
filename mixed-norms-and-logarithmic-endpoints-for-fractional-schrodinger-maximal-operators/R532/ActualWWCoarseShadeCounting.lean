module
public import R532.ActualWWCoarseShadeProfile

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section
set_option maxHeartbeats 5000000

/-- Exact interval-count correspondence between the representatives
of the actual coarse shade and the occupied dyadic parent indices. -/
theorem ww_actual_coarse_shade_interval (b:ℕ)(q:ℤ)(U:Finset ℕ)(W:Finset TubeLabel)
    (hW:W.image Prod.fst=U.image (fun i:ℕ=>q*gridBase b+(i:ℤ)))
    (hInj:Set.InjOn Prod.fst (↑W:Set TubeLabel))(a r:ℝ):
    (W.filter (fun T=>|gridX (delta b) T-a| ≤ r)).card=
      (U.filter (fun i:ℕ=>|delta b*(i:ℝ)-(a-(q:ℝ))| ≤ r)).card:=by
  let L:=fun i:ℕ=>q*gridBase b+(i:ℤ)
  let A:=W.filter (fun T=>|gridX (delta b) T-a| ≤ r)
  let B:=U.filter (fun i:ℕ=>|delta b*(i:ℝ)-(a-(q:ℝ))| ≤ r)
  have hL:Function.Injective L:=by intro i j he;dsimp[L] at he;omega
  have hEq:∀T:TubeLabel,∀i:ℕ,T.1=L i → gridX (delta b) T=(q:ℝ)+delta b*(i:ℝ):=by
    intro T i he
    unfold gridX
    rw[he]
    dsimp[L]
    push_cast
    rw[mul_add,show delta b*((q:ℝ)*(gridBase b:ℝ))=(q:ℝ)*(delta b*(gridBase b:ℝ)) by ring,delta_mul_base,mul_one]
  have hAB:A.image Prod.fst=B.image L:=by
    ext z;constructor
    · intro hz
      obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨hT,hTr⟩:=Finset.mem_filter.mp hT
      have hT':T.1∈U.image L:=by rw[←hW];exact Finset.mem_image_of_mem _ hT
      obtain ⟨i,hi,he⟩:=Finset.mem_image.mp hT'
      refine Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,?_⟩,he⟩
      rwa[hEq T i he.symm,show (q:ℝ)+delta b*(i:ℝ)-a=delta b*(i:ℝ)-(a-(q:ℝ)) by ring] at hTr
    · intro hz
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨hi,hir⟩:=Finset.mem_filter.mp hi
      have hT':L i∈W.image Prod.fst:=by rw[hW];exact Finset.mem_image_of_mem _ hi
      obtain ⟨T,hT,he⟩:=Finset.mem_image.mp hT'
      refine Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨hT,?_⟩,he⟩
      rw[hEq T i he,show (q:ℝ)+delta b*(i:ℝ)-a=delta b*(i:ℝ)-(a-(q:ℝ)) by ring]
      exact hir
  have hA:(A.image Prod.fst).card=A.card:=Finset.card_image_of_injOn
    (fun T hT S hS he=>hInj (Finset.mem_filter.mp hT).1 (Finset.mem_filter.mp hS).1 he)
  have hB:(B.image L).card=B.card:=Finset.card_image_of_injective _ hL
  exact hA.symm.trans ((congrArg Finset.card hAB).trans hB)

theorem ww_actual_coarse_shade_KT {m N M:ℕ}{s A C β Γ:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){p:GridPoint}(hp:p∈H.P){b:ℕ}(hb:b ≤ N)
    (hβ:0 ≤ β)(hΓ:0 ≤ Γ)(W:Finset TubeLabel)
    (hW:W.image Prod.fst=(wwNodeSet (2^m) (H.S p) (N-b)).image (fun i:ℕ=>H.q p*gridBase (m*b)+(i:ℤ)))
    (hInj:Set.InjOn Prod.fst (↑W:Set TubeLabel))
    (hNC:∀a r:ℝ,delta (m*b) ≤ r → r ≤ 1 →
      (((wwNodeSet (2^m) (H.S p) (N-b)).filter (fun i:ℕ=>|delta (m*b)*(i:ℝ)-a| ≤ r)).card:ℝ) ≤ Γ*(r/delta (m*b))^β):
    wwRowKT (delta (m*b)) β Γ W:=by
  intro a r hr
  let U:=wwNodeSet (2^m) (H.S p) (N-b)
  rw[ww_actual_coarse_shade_interval _ _ U W hW hInj]
  by_cases hr1:r ≤ 1
  · exact hNC _ _ hr hr1
  · have hD:=delta_pos (m*b)
    have hU:∀i∈U,0 ≤ delta (m*b)*(i:ℝ) ∧ delta (m*b)*(i:ℝ)<1:=by
      intro i hi
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
      have hjB:=H.S_box p hp j hj
      have he:2^(m*N)=2^(m*b)*(2^m)^(N-b):=by
        rw[←pow_mul,←pow_add,←Nat.mul_add];congr;omega
      have hDiv:j/(2^m)^(N-b)<2^(m*b):=by
        apply (Nat.div_lt_iff_lt_mul (by positivity)).2
        rwa[←he]
      refine ⟨by positivity,?_⟩
      have hReal:((j/(2^m)^(N-b):ℕ):ℝ)<(2:ℝ)^(m*b):=by exact_mod_cast hDiv
      exact (mul_lt_mul_of_pos_left hReal hD).trans_eq (delta_mul_pow _)
    have hWhole:U.filter (fun i:ℕ=>|delta (m*b)*(i:ℝ)-(0:ℝ)| ≤ 1)=U:=Finset.filter_true_of_mem (fun i hi=>by
      rw[sub_zero,abs_of_nonneg (hU i hi).1];exact (hU i hi).2.le)
    have H':=(hNC 0 1 (delta_le_one _) le_rfl)
    rw[hWhole] at H'
    have hR:(1/delta (m*b))^β ≤ (r/delta (m*b))^β:=Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_right (le_of_not_ge hr1) hD.le) hβ
    exact (by exact_mod_cast Finset.card_filter_le _ _ : (_:ℝ) ≤ (U.card:ℝ)).trans
      (H'.trans (mul_le_mul_of_nonneg_left hR hΓ))

/-- True relative coarse two-ends constraint after retaining every
horizontal parent. A retained coarse representative need not
contain every fine leaf, but every fine leaf in each represented
parent is used to prove the bound. -/
theorem ww_actual_coarse_shade_relative {m N M:ℕ}{s A C ρ β B L:ℝ}{D:NiceConfig (m*N) s A C M}
    (H:WWUniformGridShade D){p:GridPoint}(hp:p∈H.P){b:ℕ}(hb:b ≤ N)
    (hβ:0 ≤ β)(hβ1:β ≤ 1)(hB:0 ≤ B)(hL:0 ≤ L)
    (W:Finset TubeLabel)
    (hW:W.image Prod.fst=(wwNodeSet (2^m) (H.S p) (N-b)).image (fun i:ℕ=>H.q p*gridBase (m*b)+(i:ℤ)))
    (hInj:Set.InjOn Prod.fst (↑W:Set TubeLabel))
    (hMass:(M:ℝ) ≤ L*(wwLeafProduct H.g (N-b):ℝ)*W.card)
    (hCoarse:wwRowCoarse ρ (delta (m*N)) β B (D.rows p)):
    wwRowCoarse (max ρ (delta (m*b))) (delta (m*b)) β (2*B*L) W:=by
  intro a r hr
  let U:=wwNodeSet (2^m) (H.S p) (N-b)
  let d:=delta (m*N)
  let R:=delta (m*b)
  let V:=U.filter (fun j:ℕ=>|R*(j:ℝ)-(a-(H.q p:ℝ))| ≤ r)
  let f:=fun i:ℕ=>i/(2^m)^(N-b)
  let S:=(H.S p).filter (fun i=>f i∈V)
  let K:=wwLeafProduct H.g (N-b)
  have hR:0 < R:=delta_pos _
  have hrR:R ≤ r:=(le_max_right ρ R).trans hr
  have hrρ:ρ ≤ 2*r:=by linarith[(le_max_left ρ R).trans hr,hR]
  have hSImg:S.image f=V:=by
    ext j;constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
      exact (Finset.mem_filter.mp hi).2
    · intro hj
      obtain ⟨hi,hj'⟩:=Finset.mem_filter.mp hj
      change j∈(H.S p).image f at hi
      obtain ⟨i,hiS,he⟩ : ∃i∈H.S p,f i=j := Finset.mem_image.mp hi
      rw[←he] at hj ⊢
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hiS,hj⟩)
  have hCard:S.card=V.card*K:=by
    rw[Finset.card_eq_sum_card_image f S,hSImg]
    apply Finset.sum_const_nat
    intro j hj
    have hEq:S.filter (fun i=>f i=j)=(H.S p).filter (fun i=>f i=j):=by
      ext i; simp only [S,Finset.mem_filter];constructor
      · tauto
      · rintro ⟨hi,he⟩;exact ⟨⟨hi,he.symm ▸ hj⟩,he⟩
    rw[hEq]
    exact wwProfileLeafCard (H.S_profile p hp) (N-b) (Nat.sub_le _ _) j (Finset.mem_filter.mp hj).1
  have hSub:S.image (H.F p)⊆(D.rows p).filter (fun T=>|gridX d T-a| ≤ 2*r):=by
    intro T hT
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hT
    obtain ⟨hiS,hiV⟩:=Finset.mem_filter.mp hi
    have hLocal:=wwOneCell_parent hb (ww_grid_shade_oneCell m N i)
    have hA:= (Finset.mem_filter.mp hiV).2
    change |R*(f i:ℝ)-(a-(H.q p:ℝ))| ≤ r at hA
    rw[abs_le] at hA
    refine Finset.mem_filter.mpr ⟨H.F_mem p hp i hiS,?_⟩
    rw[ww_grid_shade_coordinate H hp hiS]
    unfold wwOneCell at hLocal
    apply abs_le.mpr
    constructor <;> linarith [hLocal.1,hLocal.2,hA.1,hA.2,hrR]
  have hSC:(S.image (H.F p)).card=S.card:=Finset.card_image_of_injOn (fun i hi j hj he=>
    ww_grid_shade_inj H hp (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 he)
  have hFine:(S.card:ℝ) ≤ B*(2*r)^β*M:=by
    have H':=hCoarse a (2*r) hrρ
    rw[D.row_card p (H.P_sub hp)] at H'
    exact (by rw[←hSC];exact_mod_cast Finset.card_le_card hSub : (S.card:ℝ) ≤ _).trans H'
  have hCast:(S.card:ℝ)=(V.card:ℝ)*K:=by exact_mod_cast hCard
  have hFine':(V.card:ℝ)*K ≤ B*(2*r)^β*M:=by rwa[←hCast]
  have hWCard:(W.filter (fun T=>|gridX (delta (m*b)) T-a| ≤ r)).card=V.card:=
    ww_actual_coarse_shade_interval _ _ U W hW hInj a r
  rw[hWCard]
  have hK0:0 < (K:ℝ):=by exact_mod_cast wwLeafProduct_pos H.g (N-b)
  have hr0:0 ≤ r:=hR.le.trans hrR
  have hExp:(2*r)^β ≤ 2*r^β:=by
    rw[Real.mul_rpow (by norm_num) hr0]
    exact mul_le_mul_of_nonneg_right
      (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num:1 ≤ (2:ℝ)) hβ1)
      (Real.rpow_nonneg hr0 _)
  apply (le_of_mul_le_mul_right ?_ hK0)
  calc
    _ ≤ B*(2*r)^β*M:=hFine'
    _ ≤ B*(2*r^β)*(L*K*W.card):=mul_le_mul (mul_le_mul_of_nonneg_left hExp hB) hMass (Nat.cast_nonneg _) (by positivity)
    _=_:=by ring

end
end R532.OS29
