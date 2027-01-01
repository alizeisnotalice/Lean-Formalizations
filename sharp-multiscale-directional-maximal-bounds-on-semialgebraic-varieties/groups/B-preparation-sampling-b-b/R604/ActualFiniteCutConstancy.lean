module
public import R604.ActualBivariateProjectionLocal
public import R604.ActualUnivariateComponents

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

theorem actual_cut_constancy {T:Finset ℝ}{E:ℝ→Prop}
    (h:∀t:ℝ,t∉T→∀ᶠu in 𝓝 t,E u↔E t)
    {S:Set ℝ}(hConn:IsPreconnected S)(hNo:∀t∈S,t∉T)
    {x y:ℝ}(hx:x∈S)(hy:y∈S):
    E x↔E y:=by
  classical
  letI:PreconnectedSpace S:=Subtype.preconnectedSpace hConn
  let A:Set S:={s|E s.val}
  have hLocal:∀s:S,∀ᶠv in 𝓝 s,E v.val↔E s.val:=by
    intro s
    exact (continuous_subtype_val.continuousAt.tendsto.eventually (h s.val (hNo _ s.property)))
  have hOpen:IsOpen A:=by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    exact (hLocal s).mono (fun v hv=>hv.mpr hs)
  have hClosed:IsClosed A:=by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    exact (hLocal s).mono (fun v hv hV=>hs (hv.mp hV))
  let hCl:IsClopen A:=⟨hClosed,hOpen⟩
  constructor
  · intro hX
    have hEq:=hCl.eq_univ ⟨⟨x,hx⟩,hX⟩
    have H:(⟨y,hy⟩:S)∈A:=hEq.symm ▸ mem_univ _
    exact H
  · intro hY
    have hEq:=hCl.eq_univ ⟨⟨y,hy⟩,hY⟩
    have H:(⟨x,hx⟩:S)∈A:=hEq.symm ▸ mem_univ _
    exact H

theorem actual_cutLabel_constancy {T:Finset ℝ}{E:ℝ→Prop}
    (h:∀t:ℝ,t∉T→∀ᶠu in 𝓝 t,E u↔E t)
    {x y:ℝ}(hLabel:cutLabel T x=cutLabel T y):
    E x↔E y:=by
  rcases lt_trichotomy x y with hlt|rfl|hgt
  · exact actual_cut_constancy h isPreconnected_Icc (cutLabel_equal_no_root hlt hLabel)
      ⟨le_rfl,hlt.le⟩ ⟨hlt.le,le_rfl⟩
  · rfl
  · exact (actual_cut_constancy h isPreconnected_Icc (cutLabel_equal_no_root hgt hLabel.symm)
      ⟨le_rfl,hgt.le⟩ ⟨hgt.le,le_rfl⟩).symm

end
end R604
