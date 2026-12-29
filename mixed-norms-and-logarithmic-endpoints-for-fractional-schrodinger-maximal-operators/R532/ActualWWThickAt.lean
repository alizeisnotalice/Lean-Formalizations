module
public import R532.ActualWWThickParentCarrier

@[expose] public section
namespace R532.OS29
open Set Finset
open scoped Classical Topology BigOperators
noncomputable section

/-- The exact physical grid thickened alternative at the actual
selected absolute scale, allowing the original uniform carrier E. -/
def WWGridThickAt (n m:ℕ)(C ε c:ℝ)(M:ℕ)
    (P:Finset GridPoint)(rows:GridPoint → Finset TubeLabel)(E:Finset TubeLabel):Prop :=
  ∀p∈P,∃K₁ K₂:Finset TubeLabel,K₂=(rows p).image (coarseLabel m)  ∧  K₁.Nonempty  ∧ 
       K₂⊆K₁  ∧  K₁⊆E.image (coarseLabel m)  ∧ 
       (∀v∈K₁,incidence (delta n) (C+4) (coarseLabel m p) v)  ∧ 
       (∀v∈K₁,(c/(2*(Nat.log 2 M+1)))*(delta m)^(-1+ε)*(M:ℝ) ≤ 
          ((pointFiber m E v).card:ℝ)*K₁.card)  ∧ 
       ∀v∈K₂,(pointFiber m (rows p) v).card*K₂.card=M

def WWThickReceiver (s₀ ε a c:ℝ)(C₀ N₀:ℕ):Prop :=
  ∀n m:ℕ,N₀ ≤ m → ∀s t A B C:ℝ,s₀ ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 2 → 2 ≤ s+t → 1 ≤ A → 0 ≤ B → 0 ≤ C → C+4 ≤ C₀ → 
  ∀M:ℕ,0 < M → ∀D:NiceConfig (n+m) s A C M,
      (∀q∈D.P.image (coarseLabel m),pointNC (delta m) t B (localPoints m D.P q)) → 
      4*A*(Nat.log 2 M+1) ≤ (delta m)^(-a) → B*(Nat.log 2 M+1) ≤ (delta m)^(-a) → 
      ∀E:Finset TubeLabel,D.used⊆E → branchUniformAt E m → (∀p∈D.P,branchUniformAt (D.rows p) m) → 
      WWGridThickAt n m C ε c M D.P D.rows E

theorem actual_WW_thick_receiver {s₀ ε:ℝ}(hs₀:0 < s₀)(hs₁:s₀ ≤ 1)(hε:0 < ε):
    ∃a:ℝ,0 < a ∧ ∀C₀:ℕ,1 ≤ C₀ → ∃c:ℝ,0 < c ∧ ∃N₀:ℕ,WWThickReceiver s₀ ε a c C₀ N₀ :=
  actual_WW_thick_parent_carrier hs₀ hs₁ hε

/-- Reindex the same actual dyadic family at the selected split.
There is no separate choice of the points, tube rows, or carrier. -/
theorem ww_apply_thick_at_total {s₀ ε a c:ℝ}{C₀ N₀:ℕ}(H:WWThickReceiver s₀ ε a c C₀ N₀)
    {N n m:ℕ}(hTotal:N=n+m)(hm:N₀ ≤ m){s t A B C:ℝ}
    (hs:s₀ ≤ s)(hs1:s ≤ 1)(ht:0 ≤ t)(ht2:t ≤ 2)(hst:2 ≤ s+t)(hA:1 ≤ A)(hB:0 ≤ B)(hC:0 ≤ C)(hC₀:C+4 ≤ C₀)
    {M:ℕ}(hM:0 < M)(D:NiceConfig N s A C M)
    (hNC:∀q∈D.P.image (coarseLabel m),pointNC (delta m) t B (localPoints m D.P q))
    (hAa:4*A*(Nat.log 2 M+1) ≤ (delta m)^(-a))(hBa:B*(Nat.log 2 M+1) ≤ (delta m)^(-a))
    (E:Finset TubeLabel)(hE:D.used⊆E)(hUE:branchUniformAt E m)(hRows:∀p∈D.P,branchUniformAt (D.rows p) m):
    WWGridThickAt n m C ε c M D.P D.rows E:=by
  subst N
  exact H n m hm s t A B C hs hs1 ht ht2 hst hA hB hC hC₀ M hM D hNC hAa hBa E hE hUE hRows

end
end R532.OS29
