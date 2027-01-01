module
public import R604.HelperParamChainPrefix

@[expose] public section
namespace R604
open Set Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 1800000

def ParamChainPrefix.restrict {m n b D E:ℕ}(P:ParamChainPrefix m n b D)
    (B:SAExpr (m+1))(hBS:B.size≤E)(hBD:B.degree≤E)(hSub:B.denotation⊆P.S)
    (hOpen:∀y,IsOpen (paramFiber B.denotation y)):ParamChainPrefix m n b (D+E+1) where
  S:=B.denotation
  X:=P.X
  w:=P.w
  pivot:=P.pivot
  sign:=P.sign
  A:=fun j i=>paramScalarRestrict (P.A j i) B
  W:=fun j=>paramScalarRestrict (P.W j) B
  hAS:=fun j hj i=>(paramScalarRestrict_bound (P.A j i) B (P.hAS j hj i) (P.hAD j hj i) hBS hBD).1
  hAD:=fun j hj i=>(paramScalarRestrict_bound (P.A j i) B (P.hAS j hj i) (P.hAD j hj i) hBS hBD).2
  hA:=by
    intro j hj i
    have H:=paramScalarRestrict_exact (P.A j i) B (P.hA j hj i)
    rwa [Set.inter_eq_right.mpr hSub] at H
  hWS:=fun j hj=>(paramScalarRestrict_bound (P.W j) B (P.hWS j hj) (P.hWD j hj) hBS hBD).1
  hWD:=fun j hj=>(paramScalarRestrict_bound (P.W j) B (P.hWS j hj) (P.hWD j hj) hBS hBD).2
  hW:=by
    intro j hj
    have H:=paramScalarRestrict_exact (P.W j) B (P.hW j hj)
    rwa [Set.inter_eq_right.mpr hSub] at H
  hOpen:=hOpen
  hAnalytic:=fun j hj i y t ht=>P.hAnalytic j hj i y t (hSub ht)
  hWeightAnalytic:=fun j hj y t ht=>P.hWeightAnalytic j hj y t (hSub ht)
  sign_unit:=P.sign_unit
  pivot_value:=fun j hj x hx=>P.pivot_value j hj x (hSub hx)
  coordinate_bound:=fun j hj x hx=>P.coordinate_bound j hj x (hSub hx)
  weight_pos:=fun j hj x hx=>P.weight_pos j hj x (hSub hx)
  deriv_eq:=fun j hj y t ht i=>P.deriv_eq j hj y t (hSub ht) i
  K:=P.K
  hK:=P.hK
  hRel:=fun j hj y a c hac hI t ht=>P.hRel j hj y a c hac (fun u hu=>hSub (hI hu)) t ht

end
end R604
