module
public import R587.ActualCornerEmbedding
public import R587.ActualFreeFamilyFinite
@[expose] public section
noncomputable section
namespace R587
open scoped CStarAlgebra ComplexOrder
variable {A B:Type*}[CStarAlgebra A][PartialOrder A][StarOrderedRing A]
  [CStarAlgebra B][PartialOrder B][StarOrderedRing B]

theorem cornerEmbed_radialAlgebra (e:A→⋆ₐ[ℂ]B)(Q:TracialProjection A)(U:ℕ→unitary A)(V:ℕ→unitary B)
    (t:ℝ)(i:ℕ)(hUV:e (U i:A)=(V i:B)) {x:CornerType Q}
    (hx:x∈actualCornerRadialAlgebra Q U t i):
    cornerEmbed e Q x∈actualCornerRadialAlgebra (cornerProjectionMap e Q) V t i:=by
  let L:=actualCornerPolynomialStarAlgebra Q (actualCornerRadial Q U t i) (actualCornerRadial_selfadjoint Q U t i)
  let R:=actualCornerRadialAlgebra (cornerProjectionMap e Q) V t i
  let φ:=cornerEmbed e Q
  have hL:L≤R.comap φ:=by
    rintro x ⟨P,rfl⟩
    change φ.toAlgHom (Polynomial.aeval (actualCornerRadial Q U t i) P)∈R
    rw [←Polynomial.aeval_algHom_apply (f:=φ.toAlgHom)]
    change Polynomial.aeval (cornerEmbed e Q (actualCornerRadial Q U t i)) P∈R
    rw [cornerEmbed_radial e Q U V t i hUV]
    apply StarSubalgebra.le_topologicalClosure
    exact ⟨P,rfl⟩
  have hR:IsClosed (R.comap φ:Set (CornerType Q)):=by
    have hφ:Continuous (cornerEmbed e Q):=by fun_prop
    exact (StarSubalgebra.isClosed_topologicalClosure _).preimage hφ
  exact StarSubalgebra.topologicalClosure_minimal hL hR hx

theorem cornerEmbed_freePrefix (τ:ComplexTracialState A)(ρ:ComplexTracialState B)
    (e:A→⋆ₐ[ℂ]B)(he:∀x,ρ.complexTrace (e x)=τ.complexTrace x)
    (Q:TracialProjection A)(hQ:0<τ.realTrace Q.val)(hQ':0<ρ.realTrace (cornerProjectionMap e Q).val)
    (U:ℕ→unitary A)(V:ℕ→unitary B)(t:ℝ)(n:ℕ)
    (hUV:∀i<n,e (U i:A)=(V i:B))
    (hF:FreeFamily (actualCornerTrace ρ (cornerProjectionMap e Q) hQ')
      (actualCornerRadialAlgebra (cornerProjectionMap e Q) V t)):
    FreeFamilyPrefix (actualCornerTrace τ Q hQ) (actualCornerRadialAlgebra Q U t) n:=by
  intro w hne hw
  let φ:=cornerEmbed e Q
  let v:=w.map (fun (a:ℕ×CornerType Q)=>(a.1,φ a.2))
  have hV:v≠[]:=by simpa [v] using hne
  have hR:freeReducedWord (actualCornerTrace ρ (cornerProjectionMap e Q) hQ')
      (actualCornerRadialAlgebra (cornerProjectionMap e Q) V t) v:=by
    constructor
    · intro a ha
      obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
      exact ⟨cornerEmbed_radialAlgebra e Q U V t b.1 (hUV b.1 (hw.2 b hb)) (hw.1.1 b hb).1,
        by rw [cornerEmbed_trace τ ρ e he Q hQ hQ'];exact (hw.1.1 b hb).2⟩
    · exact (List.isChain_map _).mpr hw.1.2
  have H:=hF v hV hR
  have hEq:freeWordValue v=φ (freeWordValue w):=by
    unfold v freeWordValue
    have h:=map_list_prod φ (w.map Prod.snd)
    simpa only [List.map_map,Function.comp_def] using h.symm
  rw [hEq,cornerEmbed_trace τ ρ e he Q hQ hQ'] at H
  exact H

theorem cornerEmbed_continuous_law_transfer (τ:ComplexTracialState A)(ρ:ComplexTracialState B)
    (e:A→⋆ₐ[ℂ]B)(he:∀x,ρ.complexTrace (e x)=τ.complexTrace x)
    (Q:TracialProjection A)(hQ:0<τ.realTrace Q.val)(hQ':0<ρ.realTrace (cornerProjectionMap e Q).val)
    (U:ℕ→unitary A)(V:ℕ→unitary B)(t:ℝ)(i:ℕ)(hUV:e (U i:A)=(V i:B))
    (f:ℝ→ℝ)(hf:Continuous f):
    (actualCornerTrace τ Q hQ).realTrace (cfc f (actualCornerRadial Q U t i))=
      (actualCornerTrace ρ (cornerProjectionMap e Q) hQ').realTrace (cfc f (actualCornerRadial (cornerProjectionMap e Q) V t i)):=by
  rw [←cornerEmbed_radial e Q U V t i hUV,←cornerEmbed_cfc e Q _ (actualCornerRadial_selfadjoint Q U t i) f hf,
    cornerEmbed_trace_real τ ρ e he Q hQ hQ']

end R587
