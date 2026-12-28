module
public import R533.ActualScreenCertificates

@[expose] public section
namespace R533.Actual
open Finset Real
open scoped BigOperators

def ternaryRow (a b c d:ℕ):Fin 4→ℤ:=![(a:ℤ)-1,(b:ℤ)-1,(c:ℤ)-1,(d:ℤ)-1]

def ternaryRows:List (Fin 4→ℤ):=
  (List.range 3).flatMap fun a=>(List.range 3).flatMap fun b=>(List.range 3).flatMap fun c=>
    (List.range 3).map fun d=>ternaryRow a b c d

theorem ternaryRows_sound {v:Fin 4→ℤ}(hv:v∈ternaryRows)(i:Fin 4):v i= -1∨v i=0∨v i=1:=by
  obtain ⟨a,ha,ha'⟩:=List.mem_flatMap.mp hv
  obtain ⟨b,hb,hb'⟩:=List.mem_flatMap.mp ha'
  obtain ⟨c,hc,hc'⟩:=List.mem_flatMap.mp hb'
  obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hc'
  simp only[List.mem_range] at ha hb hc hd
  fin_cases i <;> simp[ternaryRow] <;> omega

theorem ternaryRows_complete {v:Fin 4→ℤ}(hv:∀i,v i= -1∨v i=0∨v i=1):v∈ternaryRows:=by
  let a:=(v 0+1).toNat
  let b:=(v 1+1).toNat
  let c:=(v 2+1).toNat
  let d:=(v 3+1).toNat
  have Ha:=hv 0
  have Hb:=hv 1
  have Hc:=hv 2
  have Hd:=hv 3
  refine List.mem_flatMap.mpr ⟨a,List.mem_range.mpr (by unfold a;omega),
    List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by unfold b;omega),List.mem_flatMap.mpr
    ⟨c,List.mem_range.mpr (by unfold c;omega),List.mem_map.mpr
    ⟨d,List.mem_range.mpr (by unfold d;omega),?_⟩⟩⟩⟩
  funext i
  fin_cases i <;> simp[ternaryRow,a,b,c,d] <;> omega

def ternarySlope (k r:Fin 4→ℤ):Prop:=
  (∑i,k i*r i).natAbs≤∑i,if r i=0 then (k i).natAbs else 0

instance (k r:Fin 4→ℤ):Decidable (ternarySlope k r):=by unfold ternarySlope;infer_instance

def ternaryDirectionCheck (k r v:Fin 4→ℤ):Bool:=
  decide ((∑i,k i*v i)=0∧(∀i,r i≠0→v i=r i)∧
    (∀i,v i=0→k i=0∨(k i).natAbs=2))

def ternaryDirectionExists (k r:Fin 4→ℤ):Bool:=
  if ternarySlope k r then ternaryRows.any (ternaryDirectionCheck k r) else true

def ternaryDirectionAll:Bool:=
  (screenRows 4).all fun k=>ternaryRows.all (ternaryDirectionExists k)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem ternaryDirectionAll_true:ternaryDirectionAll=true:=by decide +kernel

theorem ternaryDirection_exists {k r:Fin 4→ℤ}(hk:(∑i,k i)=0)(hl:relationLength k=4)
    (hr:∀i,r i= -1∨r i=0∨r i=1)(hSlope:ternarySlope k r):
    ∃v:Fin 4→ℤ,(∀i,v i= -1∨v i=0∨v i=1)∧(∑i,k i*v i)=0∧
      (∀i,r i≠0→v i=r i)∧(∀i,v i=0→k i=0∨(k i).natAbs=2):=by
  have H:= (List.all_eq_true.mp ternaryDirectionAll_true) k (screenRows_complete hk hl)
  have hR:ternaryDirectionExists k r=true:=(List.all_eq_true.mp H) r (ternaryRows_complete hr)
  unfold ternaryDirectionExists at hR
  rw[if_pos hSlope] at hR
  obtain ⟨v,hv,hv'⟩:=List.any_eq_true.mp hR
  exact ⟨v,ternaryRows_sound hv,of_decide_eq_true hv'⟩

noncomputable section

theorem lengthFour_transverse_direction {k b:Fin 4→ℤ}(hk:(∑i,k i)=0)(hl:relationLength k=4):
    ∃v:Fin 4→ℝ,(∀i,v i= -1∨v i=0∨v i=1)∧relationDot k v=0∧
      relationDot b v=transverseDistance k b∧(∀i,v i=0→k i=0∨(k i).natAbs=2):=by
  have hK:∃i,k i≠0:=by
    by_contra! h
    simp[relationLength,h] at hl
  obtain ⟨lam,hmin⟩:=rowDistance_minimum k b hK
  let r:Fin 4→ℝ:=fun i=>(b i:ℝ)-lam*(k i:ℝ)
  let s:Fin 4→ℤ:=fun i=>if r i=0 then 0 else if 0<r i then 1 else -1
  have hs(i:Fin 4):s i= -1∨s i=0∨s i=1:=by unfold s;split_ifs <;> simp
  have HS:=min_rowDistance_sign_slopes k b lam (fun u=>hmin.2 ⟨u,rfl⟩)
  change |∑i,if r i=0 then 0 else (k i:ℝ)*(if 0<r i then 1 else -1)|≤
    ∑i,if r i=0 then |(k i:ℝ)| else 0 at HS
  have hs0(i:Fin 4):s i=0↔r i=0:=by unfold s;split_ifs <;> simp_all
  have hleft(i:Fin 4):((k i*s i:ℤ):ℝ)=if r i=0 then 0 else (k i:ℝ)*(if 0<r i then 1 else -1):=by
    unfold s
    split_ifs <;> push_cast <;> ring
  have hright(i:Fin 4):((if s i=0 then (k i).natAbs else 0:ℕ):ℝ)=if r i=0 then |(k i:ℝ)| else 0:=by
    by_cases hi:r i=0
    · simp[hi,(hs0 i).2 hi,natAbs_real]
    · have H:s i≠0:=fun h=>hi ((hs0 i).1 h)
      simp[hi,H]
  have hSlope:ternarySlope k s:=by
    unfold ternarySlope
    have H:(↑((∑i,k i*s i).natAbs):ℝ)≤↑(∑i,if s i=0 then (k i).natAbs else 0):=by
      rw[natAbs_real,Int.cast_sum,Nat.cast_sum]
      simp_rw[hleft,hright]
      exact HS
    exact_mod_cast H
  obtain ⟨v,hv,hkv,hvs,hv0⟩:=ternaryDirection_exists hk hl hs hSlope
  let V:Fin 4→ℝ:=fun i=>(v i:ℝ)
  have hkv':relationDot k V=0:=by unfold relationDot V; exact_mod_cast hkv
  have hrv:∑i,r i*V i=rowDistance k b lam:=by
    apply Finset.sum_congr rfl
    intro i _
    change r i*V i=|r i|
    by_cases hi:r i=0
    · simp[hi]
    · have hs':s i≠0:=fun h=>hi ((hs0 i).1 h)
      have he:v i=s i:=hvs i hs'
      unfold V
      rw[he]
      unfold s
      simp only[hi,if_false]
      by_cases hp:0<r i
      · simp[hp,abs_of_pos hp]
      · simp[hp,abs_of_nonpos (le_of_not_gt hp)]
  have hD:rowDistance k b lam=transverseDistance k b:=hmin.csInf_eq.symm
  have hBV:relationDot b V=rowDistance k b lam:=by
    unfold relationDot at *
    unfold r at hrv
    simp_rw[sub_mul,mul_assoc,Finset.sum_sub_distrib,←Finset.mul_sum,hkv',mul_zero,sub_zero] at hrv
    exact hrv
  refine ⟨V,?_,hkv',hBV.trans hD,?_⟩
  · intro i
    rcases hv i with H|H|H <;> simp[V,H]
  · intro i hi
    exact hv0 i (by unfold V at hi;exact_mod_cast hi)
end
end R533.Actual
