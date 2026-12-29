module
public import R532.ActualWWGlobalCoarseRows

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Same actual physical local chart as wwPhysicalTubeChart, with
optional exact dyadic pad. -/
def wwGlobalChartFine (m a:ℕ)(T:TubeLabel):TubeLabel:=
  (gridBase a*(8*(localLabel m T).1),gridBase a*((localLabel m T).2+4*gridBase m))

/-- The coarse rectangle has width one eighth its height. Its actual
aligned physical square is obtained by horizontal division by eight. -/
def wwGlobalChartSquare (m k:ℕ)(Q v:TubeLabel):TubeLabel:=
  (Q.1*gridBase (m-k)+v.1/8,Q.2*gridBase (m-k)+v.2-4*gridBase (m-k))

theorem wwGlobal_int_div_scale {a b:ℤ}(ha:0<a)(hb:0<b)(x:ℤ):
    (a*x)/(a*b)=x/b:=by
  let q:=x/b
  have hq:q*b≤x:=(Int.le_ediv_iff_mul_le hb).mp le_rfl
  have hq':x<(q+1)*b:=(Int.ediv_lt_iff_lt_mul hb).mp (by omega)
  have h1:q≤a*x/(a*b):=(Int.le_ediv_iff_mul_le (mul_pos ha hb)).mpr (by
    have H:=mul_le_mul_of_nonneg_left hq ha.le
    linarith only [H,show a*(q*b)=q*(a*b) by ring])
  have h2:a*x/(a*b)<q+1:=(Int.ediv_lt_iff_lt_mul (mul_pos ha hb)).mpr (by
    have H:=mul_lt_mul_of_pos_left hq' ha
    linarith only [H,show a*((q+1)*b)=(q+1)*(a*b) by ring])
  omega

theorem wwGlobal_chart_pad_parent (m a k:ℕ)(T:TubeLabel):
    coarseLabel (k+a) (wwGlobalChartFine m a T)=coarseLabel k (wwGlobalChartFine m 0 T):=by
  have hBase:gridBase (k+a)=gridBase a*gridBase k:=by rw [gridBase_add,mul_comm]
  ext <;> simp only [coarseLabel,wwGlobalChartFine,hBase]
  · rw [wwGlobal_int_div_scale (gridBase_pos a) (gridBase_pos k)]
    norm_num [gridBase]
  · rw [wwGlobal_int_div_scale (gridBase_pos a) (gridBase_pos k)]
    norm_num [gridBase]

theorem wwGlobal_chart_div_eight (k:ℕ)(x:ℤ):
    (8*x/gridBase k)/8=x/gridBase k:=by
  rw [Int.ediv_ediv,if_neg (fun h=> (not_lt_of_ge (gridBase_pos k).le) h.1),sub_zero,mul_comm (gridBase k) 8]
  exact wwGlobal_int_div_scale (by norm_num) (gridBase_pos k) _

theorem wwGlobal_coarse_decompose {m k:ℕ}(hk:k≤ m)(T:TubeLabel):
    coarseLabel k T=
      ((coarseLabel m T).1*gridBase (m-k)+(localLabel m T).1/gridBase k,
       (coarseLabel m T).2*gridBase (m-k)+(localLabel m T).2/gridBase k):=by
  have hB:gridBase m=gridBase (m-k)*gridBase k:=by
    conv_lhs =>rw [show m=m-k+k by omega]
    exact gridBase_add _ _
  have hN:∀v:ℤ,v/gridBase k=(v/gridBase m)*gridBase (m-k)+v%gridBase m/gridBase k:=by
    intro v
    conv_lhs => rw [←Int.emod_add_mul_ediv v (gridBase m),hB]
    rw [show v%(gridBase (m-k)*gridBase k)+(gridBase (m-k)*gridBase k)*(v/(gridBase (m-k)*gridBase k))=
      ((v/(gridBase (m-k)*gridBase k))*gridBase (m-k))*gridBase k+v%(gridBase (m-k)*gridBase k) by ring]
    rw [Int.mul_add_ediv_right _ _ (gridBase_pos k).ne',←hB]
  exact Prod.ext (hN T.1) (hN T.2)

/-- Every chart coarse rectangle lies in the asserted actual original
coarse square, even after exact dyadic horizontal/vertical padding.
This does not identify the two coarse grids. -/
theorem wwGlobal_chart_parent_square (m a k:ℕ)(hk:k≤ m)(T:TubeLabel):
    wwGlobalChartSquare m k (coarseLabel m T) (coarseLabel (k+a) (wwGlobalChartFine m a T))=coarseLabel k T:=by
  rw [wwGlobal_chart_pad_parent,wwGlobal_coarse_decompose hk T]
  have hB:gridBase m=gridBase (m-k)*gridBase k:=by
    conv_lhs=>rw [show m=m-k+k by omega]
    exact gridBase_add _ _
  ext
  · change (coarseLabel m T).1*gridBase (m-k)+(gridBase 0*(8*(localLabel m T).1)/gridBase k)/8=_
    have hOne:gridBase 0=1:=by norm_num [gridBase]
    rw [hOne,one_mul,wwGlobal_chart_div_eight]
  · change (coarseLabel m T).2*gridBase (m-k)+(gridBase 0*((localLabel m T).2+4*gridBase m)/gridBase k)-4*gridBase (m-k)=_
    have hOne:gridBase 0=1:=by norm_num [gridBase]
    rw [hOne,one_mul,hB,show (localLabel m T).2+4*(gridBase (m-k)*gridBase k)=(4*gridBase (m-k))*gridBase k+(localLabel m T).2 by ring,
      Int.mul_add_ediv_right _ _ (gridBase_pos k).ne']
    ring

theorem wwGlobal_chart_inj {m a:ℕ}{T S:TubeLabel}(hQ:coarseLabel m T=coarseLabel m S)
    (h:wwGlobalChartFine m a T=wwGlobalChartFine m a S):T=S:=by
  have hx:=congrArg Prod.fst h
  have hy:=congrArg Prod.snd h
  change gridBase a*(8*(localLabel m T).1)=gridBase a*(8*(localLabel m S).1) at hx
  change gridBase a*((localLabel m T).2+4*gridBase m)=gridBase a*((localLabel m S).2+4*gridBase m) at hy
  have h1:=mul_left_cancel₀ (gridBase_pos a).ne' hx
  have h2:=mul_left_cancel₀ (gridBase_pos a).ne' hy
  exact localLabel_injective hQ (Prod.ext (by omega) (by omega))

/-- Local chart carrier fine points inject into the genuine original
physical fine-cell fibre. Thus true local occupancy is not counted
multiple times under chart restoration. -/
theorem wwGlobal_chart_fiber_transfer (m a k:ℕ)(hk:k≤ m)(Q:TubeLabel)(U E:Finset TubeLabel)
    (hE:E⊆((tubeFiber m U Q).image (wwGlobalChartFine m a)))(v:TubeLabel):
    (tubeFiber (k+a) E v).card≤(tubeFiber k U (wwGlobalChartSquare m k Q v)).card:=by
  let F:=tubeFiber k U (wwGlobalChartSquare m k Q v)
  have hSub:tubeFiber (k+a) E v⊆F.image (wwGlobalChartFine m a):=by
    intro t ht
    obtain ⟨htE,htv⟩:=Finset.mem_filter.mp ht
    obtain ⟨T,hT,rfl⟩:=Finset.mem_image.mp (hE htE)
    obtain ⟨hTU,hTQ⟩:=Finset.mem_filter.mp hT
    refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hTU,?_⟩)
    rw [←hTQ,←htv,wwGlobal_chart_parent_square m a k hk]
  exact (Finset.card_le_card hSub).trans Finset.card_image_le

/-- At most eight actual coarse chart rectangles map to each physical
coarse square: the vertical index is fixed and the horizontal residue
modulo 8 determines the local rectangle. -/
theorem wwGlobal_chart_square_fiber (m k:ℕ)(Q T:TubeLabel)(V:Finset TubeLabel):
    (V.filter (fun v=>wwGlobalChartSquare m k Q v=T)).card≤8:=by
  let F:=V.filter (fun v=>wwGlobalChartSquare m k Q v=T)
  have hMap:Set.MapsTo (fun v:TubeLabel=>v.1%8) (↑F:Set TubeLabel) (↑(Finset.Ico (0:ℤ) 8):Set ℤ):=by
    intro v hv;exact Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by norm_num),Int.emod_lt_of_pos _ (by norm_num)⟩
  have hInj:Set.InjOn (fun v:TubeLabel=>v.1%8) (↑F:Set TubeLabel):=by
    intro v hv u hu he
    have H:wwGlobalChartSquare m k Q v=wwGlobalChartSquare m k Q u:=((Finset.mem_filter.mp hv).2).trans ((Finset.mem_filter.mp hu).2).symm
    have hx:=congrArg Prod.fst H
    have hy:=congrArg Prod.snd H
    change Q.1*gridBase (m-k)+v.1/8=Q.1*gridBase (m-k)+u.1/8 at hx
    change Q.2*gridBase (m-k)+v.2-4*gridBase (m-k)=Q.2*gridBase (m-k)+u.2-4*gridBase (m-k) at hy
    have hD:v.1/8=u.1/8:=by omega
    change v.1%8=u.1%8 at he
    exact Prod.ext (by omega) (by omega)
  exact (Finset.card_le_card_of_injOn _ hMap hInj).trans (by decide)

theorem wwGlobal_chart_square_count (m k:ℕ)(Q:TubeLabel)(V:Finset TubeLabel):
    V.card≤8*(V.image (wwGlobalChartSquare m k Q)).card:=by
  rw [Finset.card_eq_sum_card_image (wwGlobalChartSquare m k Q) V]
  calc
    _≤∑T∈V.image (wwGlobalChartSquare m k Q),8:=Finset.sum_le_sum (fun _ _=>wwGlobal_chart_square_fiber m k Q _ V)
    _=_:=by simp [mul_comm]

end
end R532.OS29
