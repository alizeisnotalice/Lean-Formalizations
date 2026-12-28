module
public import R533.ActualFiniteScreen

@[expose] public section
namespace R533.Actual
def screenDiameterCheck (H:ℕ):Bool:=
  (List.range H).all fun a=>(List.range H).all fun b=>screenDistinctCheck a b H

theorem screenDiameterCheck_sound {H:ℕ}(h:screenDiameterCheck H=true){A B:ℕ}
    (ha:A<H)(hb:B<H):screenDistinctCheck A B H=true:=by
  unfold screenDiameterCheck at h
  exact List.all_eq_true.mp (List.all_eq_true.mp h A (List.mem_range.mpr ha)) B (List.mem_range.mpr hb)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCertThree:screenDiameterCheck 3=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCertTen:screenDiameterCheck 10=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert4:screenDiameterCheck 4=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert5:screenDiameterCheck 5=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert6:screenDiameterCheck 6=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert7:screenDiameterCheck 7=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert8:screenDiameterCheck 8=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert9:screenDiameterCheck 9=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert11:screenDiameterCheck 11=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert12:screenDiameterCheck 12=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert13:screenDiameterCheck 13=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert14:screenDiameterCheck 14=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert15:screenDiameterCheck 15=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert16:screenDiameterCheck 16=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert17:screenDiameterCheck 17=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert18:screenDiameterCheck 18=true:=by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem screenCert19:screenDiameterCheck 19=true:=by decide

theorem allScreenDiameters {H:ℕ}(hlo:3≤H)(hhi:H<20):screenDiameterCheck H=true:=by
  interval_cases H
  · exact screenCertThree
  · exact screenCert4
  · exact screenCert5
  · exact screenCert6
  · exact screenCert7
  · exact screenCert8
  · exact screenCert9
  · exact screenCertTen
  · exact screenCert11
  · exact screenCert12
  · exact screenCert13
  · exact screenCert14
  · exact screenCert15
  · exact screenCert16
  · exact screenCert17
  · exact screenCert18
  · exact screenCert19

theorem actual_distinct_finite_reduction {A B H:ℕ}(hn:normalizedTuple A B H)
    (hd:¬repeatedDifference (fourTuple A B H))
    (hBad:Real.sqrt 2≤sidonConstant (fourTuple A B H)):
    (A=2∧B=3∧H=7)∨(A=1∧B=3∧H=8):=by
  have hhi:=actual_distinct_exceptional_diameter hn hd hBad
  have hA:=hn.1
  have hB:=hn.2.1
  have hH:=hn.2.2.1
  have hlo:3≤H:=by omega
  have hC:=screenDiameterCheck_sound (allScreenDiameters hlo hhi) (hB.trans hH) hH
  by_contra hne
  exact not_lt_of_ge hBad (screenDistinctCheck_sound hn hd hne hC)

end R533.Actual
