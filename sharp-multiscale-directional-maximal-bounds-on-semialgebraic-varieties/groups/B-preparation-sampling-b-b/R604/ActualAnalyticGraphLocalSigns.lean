module
public import R604.ActualAnalyticSimpleRoot

@[expose] public section
namespace R604
open Set Filter Polynomial
open scoped Topology
noncomputable section

theorem SAExpr.eventually_holds_same_atoms {n:ℕ}(a:SAExpr n){g:ℝ→Ambient n}{t:ℝ}
    (h:∀p∈a.atoms,∀ᶠu in 𝓝 t,
      (saEval p (g u)=0↔saEval p (g t)=0)∧
      (0<saEval p (g u)↔0<saEval p (g t))):
    ∀ᶠu in 𝓝 t,a.holds (g u)↔a.holds (g t):=by
  induction a with
  | truth|falsity=>simp [SAExpr.holds]
  | eqZero p=>exact (h p (Finset.mem_singleton_self _)).mono (fun u hu=>hu.1)
  | gtZero p=>exact (h p (Finset.mem_singleton_self _)).mono (fun u hu=>hu.2)
  | neg a ih=>exact (ih h).mono (fun _ hu=>not_congr hu)
  | conj a b ia ib|disj a b ia ib=>
    filter_upwards [ia (fun p hp=>h p (Finset.mem_union_left _ hp)),
      ib (fun p hp=>h p (Finset.mem_union_right _ hp))] with u ha hb
    simp only [SAExpr.holds,ha,hb]

theorem bivariateBranch_atom_local_sign {p q:RealBivariate}{g:ℝ→ℝ}{t:ℝ}
    (hg:ContinuousAt g t)(hRoot:∀ᶠu in 𝓝 t,bivariateEval p u (g u)=0)
    (h: (∀u v,bivariateEval p u v=0→bivariateEval q u v=0)∨bivariateEval q t (g t)≠0):
    ∀ᶠu in 𝓝 t,
      (bivariateEval q u (g u)=0↔bivariateEval q t (g t)=0)∧
      (0<bivariateEval q u (g u)↔0<bivariateEval q t (g t)):=by
  rcases h with hId|hn
  · have ht:=hId t (g t) hRoot.self_of_nhds
    filter_upwards [hRoot] with u hu
    simp [hId u (g u) hu,ht]
  · have hC:ContinuousAt (fun u=>bivariateEval q u (g u)) t:=
      (bivariateEval_continuous q).continuousAt.comp (continuousAt_id.prodMk hg)
    rcases lt_or_gt_of_ne hn with hneg|hpos
    · filter_upwards [hC.eventually_lt continuousAt_const hneg] with u hu
      exact ⟨iff_of_false (ne_of_lt hu) (ne_of_lt hneg),iff_of_false (not_lt_of_ge hu.le) (not_lt_of_ge hneg.le)⟩
    · filter_upwards [continuousAt_const.eventually_lt hC hpos] with u hu
      exact ⟨iff_of_false (ne_of_gt hu) (ne_of_gt hpos),iff_of_true hu hpos⟩

theorem graph_analytic_of_local_branch {g G:ℝ→ℝ}{l r t:ℝ}{a:SAExpr 2}
    (ht:t∈Ioo l r)(hGraph:a.denotation=scalarGraphOn g (Ioo l r))
    (hEq:G t=g t)(hA:AnalyticAt ℝ G t)
    (hSign:∀p∈a.atoms,∀ᶠu in 𝓝 t,
      (saEval p (scalarGraphPoint u (G u))=0↔saEval p (scalarGraphPoint t (G t))=0)∧
      (0<saEval p (scalarGraphPoint u (G u))↔0<saEval p (scalarGraphPoint t (G t)))):
    AnalyticAt ℝ g t:=by
  have htG:a.holds (scalarGraphPoint t (G t)):=by
    change scalarGraphPoint t (G t)∈a.denotation
    rw [hGraph,hEq]
    exact ⟨t,ht,rfl⟩
  have hE:=a.eventually_holds_same_atoms hSign
  have hgEq:∀ᶠu in 𝓝 t,g u=G u:=by
    filter_upwards [hE] with u hu
    have hM:scalarGraphPoint u (G u)∈a.denotation:=hu.mpr htG
    rw [hGraph] at hM
    obtain ⟨v,hv,hvEq⟩:=hM
    have huv:u=v:=congrArg (fun z:Ambient 2=>z 0) hvEq
    subst v
    exact (congrArg (fun z:Ambient 2=>z 1) hvEq).symm
  exact hA.congr (hgEq.mono (fun _ hu=>hu.symm))

end
end R604
