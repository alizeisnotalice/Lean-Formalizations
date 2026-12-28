module
public import R572.ActualInfluence
@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace R572
open Set Finset Filter Topology
open scoped BigOperators Classical

theorem coeff_empty {n:ℕ} (f:Cube n→ℝ) : coeff f ∅=cubeMean f := by unfold coeff; simp [walsh_empty]

def relabelCube {n:ℕ} (e:Equiv.Perm (Fin n)) : Cube n≃Cube n where
  toFun x i := x (e.symm i)
  invFun x i := x (e i)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem relabel_monotone {n:ℕ} (e:Equiv.Perm (Fin n)) : Monotone (relabelCube e) :=
  fun x y h i=>h (e.symm i)

theorem walsh_relabel {n:ℕ} (e:Equiv.Perm (Fin n)) (S:Finset (Fin n)) (x:Cube n) :
    walsh (S.map e.toEmbedding) (relabelCube e x)=walsh S x := by
  unfold walsh
  rw [Finset.prod_map]; apply Finset.prod_congr rfl
  intro i hi
  simp [sigma,relabelCube]

theorem coeff_relabel {n:ℕ} (e:Equiv.Perm (Fin n)) (f:Cube n→ℝ) (S:Finset (Fin n)) :
    coeff (fun x=>f (relabelCube e x)) S=coeff f (S.map e.toEmbedding) := by
  unfold coeff cubeMean
  congr 1
  have h:=Equiv.sum_comp (relabelCube e) (fun x=>f x*walsh (S.map e.toEmbedding) x)
  simpa only [walsh_relabel] using h

theorem gap_relabel {n:ℕ} (e:Equiv.Perm (Fin n)) {f:BoolFunction n} {d:ℕ} (hg:gap f d) :
    gap (fun x=>f (relabelCube e x)) d := by
  intro S h2 hd
  change coeff (fun x=>signReal f (relabelCube e x)) S=_
  rw [coeff_relabel]
  exact hg _ (by simpa using h2) (by simpa using hd)

theorem influence_relabel {n:ℕ} (e:Equiv.Perm (Fin n)) {f:BoolFunction n} (hf:Monotone f) (i:Fin n) :
    influence (fun x=>f (relabelCube e x)) i=influence f (e i) := by
  have hf' : Monotone (fun x=>f (relabelCube e x)) := hf.comp (relabel_monotone e)
  rw [influence_coeff hf',influence_coeff hf]
  change coeff (fun x=>signReal f (relabelCube e x)) {i}=_
  rw [coeff_relabel]; simp

theorem dependsAll_relabel {n:ℕ} (e:Equiv.Perm (Fin n)) {f:BoolFunction n}
    (hf:Monotone f) (hAll:dependsAll f) : dependsAll (fun x=>f (relabelCube e x)) := by
  intro i
  apply (influence_pos_iff _ i).mp
  rw [influence_relabel e hf]
  exact (influence_pos_iff _ (e i)).mpr (hAll (e i))

theorem mean_relabel {n:ℕ} (e:Equiv.Perm (Fin n)) (f:Cube n→ℝ) :
    cubeMean (fun x=>f (relabelCube e x))=cubeMean f := by
  unfold cubeMean
  rw [Equiv.sum_comp (relabelCube e) f]

theorem exists_antitone_relabel {n:ℕ} (a:Fin n→ℝ) :
    ∃ e:Equiv.Perm (Fin n), Antitone (fun i=>a (e i)) := by
  let u : Fin n ↪ Lex (OrderDual ℝ × Fin n) :=
    ⟨fun i=>toLex (OrderDual.toDual (a i),i),fun i j h=>by
      exact congrArg (fun p : Lex (OrderDual ℝ × Fin n)=>(ofLex p).2) h⟩
  let S := Finset.univ.map u
  have hS:S.card=n := by simp [S]
  let f : Fin n ↪o Lex (OrderDual ℝ × Fin n) := S.orderEmbOfFin hS
  have hF (i:Fin n) : ∃ j,f i=u j := by
    have hi:=S.orderEmbOfFin_mem hS i
    obtain ⟨j,_,hj⟩:=Finset.mem_map.mp hi
    exact ⟨j,hj.symm⟩
  let p : Fin n→Fin n:=fun i=>(ofLex (f i)).2
  have hp (i:Fin n) : f i=u (p i) := by
    obtain ⟨j,hj⟩:=hF i
    have hpj:p i=j := congrArg (fun x:Lex (OrderDual ℝ × Fin n)=>(ofLex x).2) hj
    rw [hpj];exact hj
  have hInject : Function.Injective p := by
    intro i j h
    exact f.injective (by rw [hp i,hp j,h])
  let e := Equiv.ofBijective p ⟨hInject,Finite.surjective_of_injective hInject⟩
  refine ⟨e,?_⟩
  intro i j hij
  have H:=f.monotone hij
  rw [hp i,hp j] at H
  change toLex (OrderDual.toDual (a (p i)),p i)  ≤  toLex (OrderDual.toDual (a (p j)),p j) at H
  change a (p j) ≤ a (p i)
  rcases Prod.Lex.le_iff.mp H with h|h
  · exact h.le
  · have he : a (p i)=a (p j) := h.1
    exact he.ge
end R572
