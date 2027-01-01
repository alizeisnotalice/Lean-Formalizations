module
public import R587.ActualPrefixEmbedding
@[expose] public section
noncomputable section
namespace R587
variable {G:Type*}[DecidableEq G]

/-- Concatenation introduces a single junction. Cancellation from that
junction is at most twice the maximum positive prefix length. -/
theorem tailOverhead_append_bounds (C:PrefixFamily G) (K:ℕ)
    (hK:∀a,(C.code a).length≤K)(a:G×Bool)(w v:SignedWord G):
    tailOverhead C a (w++v)≤tailOverhead C a w+codeOverhead C v ∧
    tailOverhead C a w+codeOverhead C v≤tailOverhead C a (w++v)+2*K:=by
  induction w generalizing a with
  | nil=>
    cases v with
    | nil=>simp [codeOverhead]
    | cons b bs=>
      simp only [List.nil_append,tailOverhead,codeOverhead,transitionWord_length]
      have h₁:=commonLength_le_left (C.code a.1) (C.code b.1)
      have h₂:=commonLength_le_right (C.code a.1) (C.code b.1)
      have h₃:=hK a.1
      omega
  | cons b bs ih =>
    simp only [List.cons_append,tailOverhead]
    obtain ⟨h₁,h₂⟩:=ih b
    omega

theorem codeOverhead_append_bounds (C:PrefixFamily G)(K:ℕ)
    (hK:∀a,(C.code a).length≤K)(w v:SignedWord G):
    codeOverhead C (w++v)≤codeOverhead C w+codeOverhead C v ∧
    codeOverhead C w+codeOverhead C v≤codeOverhead C (w++v)+2*K:=by
  cases w with
  | nil=>simp [codeOverhead]
  | cons a as=>
    obtain ⟨h₁,h₂⟩:=tailOverhead_append_bounds C K hK a as v
    simp only [List.cons_append,codeOverhead] at h₁ h₂ ⊢
    omega

theorem codeOverhead_singleton (C:PrefixFamily G)(a:G×Bool):
    codeOverhead C [a]=2*(C.code a.1).length:=by
  simp [codeOverhead,tailOverhead];omega

/-- The length of a concatenated family of code segments differs from
the sum of their individual overheads by at most two prefixes per
junction. Empty segments are allowed. -/
theorem codeOverhead_flatten_bounds (C:PrefixFamily G)(K:ℕ)
    (hK:∀a,(C.code a).length≤K)(blocks:List (SignedWord G)):
    codeOverhead C blocks.flatten≤(blocks.map (codeOverhead C)).sum ∧
      (blocks.map (codeOverhead C)).sum≤codeOverhead C blocks.flatten+2*K*blocks.length:=by
  induction blocks with
  | nil=>simp [codeOverhead]
  | cons w ws ih=>
    obtain ⟨h₁,h₂⟩:=codeOverhead_append_bounds C K hK w ws.flatten
    simp only [List.flatten_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

end R587
