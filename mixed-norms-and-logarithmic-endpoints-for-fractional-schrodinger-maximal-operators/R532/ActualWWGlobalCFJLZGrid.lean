module
public import R532.ActualWWGlobalCFJLZWeightedKT
public import R532.ActualCFJLZShadingGrowth
public import R532.OS29.ScaleNice

@[expose] public section
namespace R532.OS29
open Set Finset MeasureTheory
open scoped Classical BigOperators Topology ENNReal
noncomputable section
set_option maxHeartbeats 5000000

def wwCFJLZScale (V:ℝ):ℝ:=1/(16*(1+V))

theorem wwCFJLZScale_pos {V:ℝ}(hV:0 ≤ V):0<wwCFJLZScale V:=by unfold wwCFJLZScale;positivity
theorem wwCFJLZScale_bound {V:ℝ}(hV:0 ≤ V):wwCFJLZScale V ≤ 1/16∧2*wwCFJLZScale V*V ≤ 1/8:=by
  unfold wwCFJLZScale
  have H:0<16*(1+V):=by positivity
  constructor
  · apply (div_le_iff₀ H).mpr;ring_nf;linarith
  · calc
      _=(2*V)/(16*(1+V)):=by ring
      _ ≤ 1/8:=(div_le_iff₀ H).mpr (by ring_nf;linarith)
      
theorem wwCFJLZ_choose_grid {δ V:ℝ}(hδ:0<δ)(hδ1:δ ≤ 1)(hV:0 ≤ V):
    ∃N:ℕ,wwCFJLZScale V*δ/16 ≤ delta N∧delta N ≤ wwCFJLZScale V*δ/8:=by
  let κ:=wwCFJLZScale V
  have hk:=wwCFJLZScale_pos hV
  obtain ⟨N,hN,hN'⟩:=cfjlzGridSide_exists (show 0<κ*δ/16 by positivity)
    (show κ*δ/16 ≤ 1 by nlinarith [(wwCFJLZScale_bound hV).1,mul_le_mul_of_nonneg_left hδ1 hk.le])
  have he:cfjlzGridSide N=delta N:=by unfold cfjlzGridSide delta;rw [zpow_neg,zpow_natCast,one_div]
  rw [he] at hN hN'
  exact ⟨N,hN,by linarith⟩

/-- Rounded dual line parameter and true incidence point. The latter
uses the value x-tv for this line, not an artificial rounded label
intercept; its displacement from the label is controlled by F. -/
def wwCFJLZGridPoint (N:ℕ)(κ:ℝ)(z:ℝ×ℝ):GridPoint:=
  (⌊κ*z.1/delta N⌋,⌊z.2/(2*delta N)⌋)

def wwCFJLZGridTube (N:ℕ)(κ:ℝ)(z:ℝ×ℝ)(v:ℝ):TubeLabel:=
  (⌊2*κ*v/delta N⌋,⌊κ*(z.1-z.2*v)/delta N⌋)

theorem wwCFJLZPoint_round (N:ℕ)(κ:ℝ)(z:ℝ×ℝ):
    0 ≤ κ*z.1-gridX (delta N) (wwCFJLZGridPoint N κ z)∧
    κ*z.1-gridX (delta N) (wwCFJLZGridPoint N κ z)<delta N∧
    0 ≤ z.2/2-gridY (delta N) (wwCFJLZGridPoint N κ z)∧
    z.2/2-gridY (delta N) (wwCFJLZGridPoint N κ z)<delta N:=by
  have hx:=wwGlobal_grid_floor_error (delta_pos N) (κ*z.1)
  have hy:=wwGlobal_grid_floor_error (delta_pos N) (z.2/2)
  have h:z.2/2/delta N=z.2/(2*delta N):=by ring
  rw [h] at hy
  exact ⟨hx.1,hx.2,hy.1,hy.2⟩

theorem wwCFJLZTube_round (N:ℕ)(κ v:ℝ)(z:ℝ×ℝ):
    0 ≤ 2*κ*v-gridX (delta N) (wwCFJLZGridTube N κ z v)∧
    2*κ*v-gridX (delta N) (wwCFJLZGridTube N κ z v)<delta N∧
    0 ≤ κ*(z.1-z.2*v)-gridY (delta N) (wwCFJLZGridTube N κ z v)∧
    κ*(z.1-z.2*v)-gridY (delta N) (wwCFJLZGridTube N κ z v)<delta N:=
  ⟨(wwGlobal_grid_floor_error (delta_pos N) (2*κ*v)).1,(wwGlobal_grid_floor_error (delta_pos N) (2*κ*v)).2,
   (wwGlobal_grid_floor_error (delta_pos N) (κ*(z.1-z.2*v))).1,(wwGlobal_grid_floor_error (delta_pos N) (κ*(z.1-z.2*v))).2⟩

theorem wwCFJLZGridPoint_box (N:ℕ){κ:ℝ}(hκ:0<κ)(hκ1:κ ≤ 1/16){z:ℝ×ℝ}(hz:z ∈ Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1):
    inBox N (wwCFJLZGridPoint N κ z):=by
  let d:=delta N
  have hd:0<d:=delta_pos _
  let p:=wwCFJLZGridPoint N κ z
  have H:=wwCFJLZPoint_round N κ z
  have hpX:0 ≤ p.1:=by
    change 0 ≤ ⌊κ*z.1/d⌋
    exact Int.floor_nonneg.mpr (by positivity [hz.1.1])
  have hpY:0 ≤ p.2:=by
    change 0 ≤ ⌊z.2/(2*d)⌋
    exact Int.floor_nonneg.mpr (by positivity [hz.2.1])
  have hx:gridX d p<1:=by nlinarith only [H.1,mul_le_mul_of_nonneg_left hz.1.2 hκ.le,hκ1]
  have hy:gridY d p<1:=by linarith [H.2.2.1,hz.2.2]
  have hmul:=delta_mul_base N
  refine ⟨hpX,?_,hpY,?_⟩
  · have H':(p.1:ℝ)<gridBase N:=(mul_lt_mul_iff_right₀ hd).mp (by unfold gridX at hx;linarith)
    exact_mod_cast H'
  · have H':(p.2:ℝ)<gridBase N:=(mul_lt_mul_iff_right₀ hd).mp (by unfold gridY at hy;linarith)
    exact_mod_cast H'

theorem wwCFJLZGridTube_slope (N:ℕ){κ v V:ℝ}(hκ:0<κ)(hV:0 ≤ V)(hκV:2*κ*V ≤ 1/8)
    (hd:delta N ≤ 1/8)(hv:|v| ≤ V)(z:ℝ×ℝ):
    |gridX (delta N) (wwCFJLZGridTube N κ z v)| ≤ 1:=by
  have H:=wwCFJLZTube_round N κ v z
  have hl:=mul_le_mul_of_nonneg_left (abs_le.mp hv).1 (show 0 ≤ 2*κ by positivity)
  have hu:=mul_le_mul_of_nonneg_left (abs_le.mp hv).2 (show 0 ≤ 2*κ by positivity)
  exact abs_le.mpr ⟨by linarith [H.2.1,hl,hκV,hd],by linarith [H.1,hu,hκV]⟩

theorem wwCFJLZGrid_incidence (N:ℕ){κ v V:ℝ}(hκ:0<κ)(hκ1:κ ≤ 1/16)(hV:0 ≤ V)(hκV:2*κ*V ≤ 1/8)
    (hd:delta N ≤ 1/8)(hv:|v| ≤ V){z:ℝ×ℝ}(hz:z ∈ Icc (0:ℝ) 1×ˢIcc (0:ℝ) 1):
    incidence (delta N) 4 (wwCFJLZGridPoint N κ z) (wwCFJLZGridTube N κ z v):=by
  let d:=delta N
  let p:=wwCFJLZGridPoint N κ z
  let T:=wwCFJLZGridTube N κ z v
  let A:=gridX d T
  let B:=gridY d T
  let X:=gridX d p
  let Y:=gridY d p
  have hP:=wwCFJLZPoint_round N κ z
  have hT:=wwCFJLZTube_round N κ v z
  have hA:|A| ≤ 1:=wwCFJLZGridTube_slope N hκ hV hκV hd hv z
  have h1:|A*(Y-z.2/2)| ≤ d:=by
    rw [abs_mul,abs_sub_comm Y (z.2/2),abs_of_nonneg hP.2.2.1]
    exact (mul_le_mul hA hP.2.2.2.le (by positivity [hP.2.2.1]) (by norm_num)).trans_eq (by ring)
  have h2:|(A-2*κ*v)*(z.2/2)| ≤ d:=by
    rw [abs_mul,abs_sub_comm A (2*κ*v),abs_of_nonneg hT.1,abs_of_nonneg (by linarith [hz.2.1]:0 ≤ z.2/2)]
    exact (mul_le_mul_of_nonneg_left (show z.2/2 ≤ 1 by linarith [hz.2.2]) hT.1).trans_eq (by ring) |>.trans hT.2.1.le
  have h3:|B-κ*(z.1-z.2*v)| ≤ d:=by rw [abs_sub_comm B _,abs_of_nonneg hT.2.2.1];exact hT.2.2.2.le
  have h4:|κ*z.1-X| ≤ d:=by rw [abs_of_nonneg hP.1];exact hP.2.1.le
  change |A*Y+B-X| ≤ 4*d
  rw [show A*Y+B-X=A*(Y-z.2/2)+(A-2*κ*v)*(z.2/2)+(B-κ*(z.1-z.2*v))+(κ*z.1-X) by ring]
  linarith [abs_add_le (A*(Y-z.2/2)+(A-2*κ*v)*(z.2/2)+(B-κ*(z.1-z.2*v))) (κ*z.1-X),
    abs_add_le (A*(Y-z.2/2)+(A-2*κ*v)*(z.2/2)) (B-κ*(z.1-z.2*v)),abs_add_le (A*(Y-z.2/2)) ((A-2*κ*v)*(z.2/2))]

theorem wwCFJLZGridTube_inj (N:ℕ){κ δ:ℝ}(hκ:0<κ)(hδ:0<δ)(hd:delta N ≤ κ*δ/8)
    {α:Type*}(z:ℝ×ℝ)(v:α → ℝ)(L:Finset α)
    (hSep:∀a ∈ L,∀b ∈ L,a≠b → 10*δ ≤ |v a-v b|):
    Set.InjOn (fun a=>wwCFJLZGridTube N κ z (v a)) (↑L:Set α):=by
  intro a ha b hb he
  by_contra hne
  have hx:=congrArg (gridX (delta N)) he
  have H1:=wwCFJLZTube_round N κ (v a) z
  have H2:=wwCFJLZTube_round N κ (v b) z
  rw [hx] at H1
  have H:|2*κ*(v a-v b)| ≤ delta N:=by apply abs_le.mpr;constructor <;> linarith [H1.1,H1.2.1,H2.1,H2.2.1]
  rw [abs_mul,abs_of_pos (by positivity:0<2*κ)] at H
  nlinarith [mul_le_mul_of_nonneg_left (hSep a ha b hb hne) (show 0 ≤ 2*κ by positivity),mul_pos hκ hδ]

end
end R532.OS29
