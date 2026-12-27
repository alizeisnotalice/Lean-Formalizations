module

public import R543.ActualCurveTangentMass
public import R543.ActualColumnBounds
public import R543.ActualCurveProduct

@[expose] public section

namespace R543.Actual

open MeasureTheory Set Metric R543.GroupedConvolution
open scoped ENNReal RealInnerProductSpace Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 7000000

def curveCellCount (a b r:ℝ):ℕ:=⌈(b-a)/r⌉₊+1

def curveCell (a b r:ℝ)(i:Fin (curveCellCount a b r)):Set ℝ :=
  Icc (max a (a+(i.val:ℝ)*r)) (min b (a+((i.val:ℝ)+1)*r))

theorem curveCell_subset (a b r:ℝ)(i:Fin (curveCellCount a b r)):curveCell a b r i⊆Icc a b :=
  Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)

theorem curveCell_diameter {a b r:ℝ}(hr:0<r)(i:Fin (curveCellCount a b r)){x y:ℝ}
    (hx:x∈curveCell a b r i)(hy:y∈curveCell a b r i):|x-y|≤r :=by
  have hx1: a+(i.val:ℝ)*r≤x:=(le_max_right _ _).trans hx.1
  have hy1: a+(i.val:ℝ)*r≤y:=(le_max_right _ _).trans hy.1
  have hx2: x≤a+((i.val:ℝ)+1)*r:=hx.2.trans (min_le_right _ _)
  have hy2: y≤a+((i.val:ℝ)+1)*r:=hy.2.trans (min_le_right _ _)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem curveCell_cover {a b r:ℝ}(hr:0<r){x:ℝ}(hx:x∈Icc a b):
    ∃i:Fin (curveCellCount a b r),x∈curveCell a b r i :=by
  let q:=(x-a)/r
  have hq:0≤q:=div_nonneg (sub_nonneg.mpr hx.1) hr.le
  let j:=⌊q⌋₊
  have hj:j<curveCellCount a b r:=by
    unfold curveCellCount
    have hQ:q≤(b-a)/r:=div_le_div_of_nonneg_right (sub_le_sub_right hx.2 _) hr.le
    have hJ:(j:ℝ)≤q:=Nat.floor_le hq
    have hK:(b-a)/r≤(⌈(b-a)/r⌉₊:ℝ):=Nat.le_ceil _
    have hNat:j≤⌈(b-a)/r⌉₊:=by exact_mod_cast hJ.trans (hQ.trans hK)
    omega
  refine ⟨⟨j,hj⟩,?_⟩
  have hJ:(j:ℝ)≤q:=Nat.floor_le hq
  have hK:q<(j:ℝ)+1:=Nat.lt_floor_add_one q
  unfold curveCell
  simp only [mem_Icc,max_le_iff,le_min_iff]
  have h1: (j:ℝ)*r≤x-a:=(le_div_iff₀ hr).mp hJ
  have h2: x-a<((j:ℝ)+1)*r:=(div_lt_iff₀ hr).mp hK
  exact ⟨⟨hx.1,by linarith⟩,⟨hx.2,by linarith⟩⟩

def curveBox {d:ℕ}(a b r:ℝ)(I:Fin d→Fin (curveCellCount a b r)):Set (Fin d→ℝ) :=
  Set.univ.pi (fun i=>curveCell a b r (I i))

theorem curveBox_measurable {d:ℕ}(a b r:ℝ)(I:Fin d→Fin (curveCellCount a b r)):
    MeasurableSet (curveBox a b r I):=MeasurableSet.univ_pi (fun _=>measurableSet_Icc)

theorem curveBox_cover {d:ℕ}{a b r:ℝ}(hr:0<r)(z:Fin d→ℝ)(hz:∀i,z i∈Icc a b):
    ∃I:Fin d→Fin (curveCellCount a b r),z∈curveBox a b r I :=by
  choose I hI using fun i=>curveCell_cover hr (hz i)
  exact ⟨I,by simp [curveBox,Set.mem_pi,hI]⟩

theorem curveCellCount_le {a b q u:ℝ}(hab:a≤b)(hq:0<q)(hu:0<u)(hu1:u≤1)(m:ℕ):
    (curveCellCount a b ((q*u)^m):ℝ)≤((b-a)*q^(-(m:ℝ))+2)*u^(-(m:ℝ)) :=by
  have hpos:0<(q*u)^m:=by positivity
  have hh:=Nat.ceil_lt_add_one (show 0≤(b-a)/(q*u)^m by positivity)
  unfold curveCellCount
  push_cast
  have hU:1≤u^(-(m:ℝ)):=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hu hu1 (neg_nonpos.mpr (Nat.cast_nonneg m))
  have hEq:(b-a)/(q*u)^m=(b-a)*q^(-(m:ℝ))*u^(-(m:ℝ)) :=by
    rw [mul_pow,div_eq_mul_inv,mul_inv,Real.rpow_neg hq.le,Real.rpow_neg hu.le,Real.rpow_natCast,Real.rpow_natCast]
    ring
  rw [hEq] at hh ⊢
  nlinarith

end
end R543.Actual
