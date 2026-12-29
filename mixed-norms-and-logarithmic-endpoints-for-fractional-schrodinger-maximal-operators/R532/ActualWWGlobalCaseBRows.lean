module
public import R532.ActualWWGlobalCoarseBuild

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Case B: actual retained fine incidences, full common shade
fibres from Step 1, and actual rich physical cells produce true coarse
rows satisfying both angular and relative bounds. The fine occupancy
lower bound is checked on every selected real coarse cell. -/
theorem wwGlobal_caseB_rows {n l M k:ℕ}{C β s Γc ρ B L H:ℝ}
    (hC:0≤C)(hs:0≤ s)(hs1:s≤1)(hB:0≤B)(hL:0<L)(hk:0<k)
    (D:NiceConfig (n+l) 0 1 C M)(P:Finset GridPoint)(hP:P⊆D.P)
    (F Y:GridPoint→Finset TubeLabel)
    (hF:∀p∈P,F p⊆D.rows p)(hY:∀p∈P,Y p⊆F p)
    (hMass:∀p∈P,(M:ℝ)≤L*(Y p).card)
    (hUniform:∀p∈P,∀a∈wwGlobalParentSlopes l (F p),((F p).filter (fun T=>(coarseLabel l T).1=a)).card=k)
    (hAbs:∀p∈P,∀a r:ℝ,delta n≤r→(((wwGlobalParentSlopes l (F p)).filter (fun i:ℤ=>|delta n*(i:ℝ)-a|≤r)).card:ℝ)≤Γc*(r/delta n)^β)
    (hRel:∀p∈P,∀a r:ℝ,ρ≤r→(((D.rows p).filter (fun T=>|gridX (delta (n+l)) T-a|≤r)).card:ℝ)≤B*r^s*(D.rows p).card)
    (hDense:∀p∈P,∀T∈(Y p).image (coarseLabel l),H≤((tubeFiber l D.U T).card:ℝ)):
    Nonempty (WWGlobalCoarseRowInput n l s β Γc (max ρ (delta n)) (2*B*L) (C+4) (M/(L*k)) H P D.U):=by
  choose W hW hWproj hInj hWcard using fun p=>wwGlobal_representatives l (Y p)
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hChoose:∀p∈P,(M:ℝ)≤L*(k:ℝ)*(W p).card:=by
    intro p hp
    have hYcount:(Y p).card≤(wwGlobalParentSlopes l (Y p)).card*k:=by
      apply wwGlobal_parent_count l (Y p) k
      intro a ha
      have haF:a∈wwGlobalParentSlopes l (F p):=Finset.image_subset_image (hY p hp) ha
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (hY p hp))).trans (le_of_eq (hUniform p hp a haF))
    rw [←hWcard p] at hYcount
    have H':((Y p).card:ℝ)≤((W p).card:ℝ)*k:=by exact_mod_cast hYcount
    exact (hMass p hp).trans ((mul_le_mul_of_nonneg_left H' hL.le).trans_eq (by ring))
  refine ⟨⟨W,?_,?_,?_,?_,?_⟩⟩
  · intro p hp
    exact (div_le_iff₀ (mul_pos hL hkR)).mpr (by simpa [mul_assoc,mul_comm,mul_left_comm] using hChoose p hp)
  · intro p hp T hT
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp (hW p hT)
    have H':=D.row_inc p (hP hp) t (hF p hp (hY p hp ht))
    exact ⟨coarse_incidence_general n l hC (D.P_box p (hP hp)) H'.2 H'.1,coarse_slope_general n l H'.2⟩
  · intro p hp T hT;exact hDense p hp T (hW p hT)
  · intro p hp a r hr
    exact wwGlobal_coarse_abs (F p) (W p) ((hW p).trans (Finset.image_subset_image (hY p hp))) (hInj p) (hAbs p hp) a r hr
  · intro p hp V hV hMass' a r hr
    have hM':(M:ℝ)≤L*k*V.card:=(div_le_iff₀ (mul_pos hL hkR)).mp hMass' |>.trans_eq (by ring)
    exact wwGlobal_coarse_relative n l hs hs1 hB hL.le hk (F p) (D.rows p) V
      (hF p hp) (D.row_card p (hP hp)) (hV.trans ((hW p).trans (Finset.image_subset_image (hY p hp))))
      (fun _ hw _ hw' he=>hInj p (hV hw) (hV hw') he) (hUniform p hp) hM' (hRel p hp) a r hr

end
end R532.OS29
