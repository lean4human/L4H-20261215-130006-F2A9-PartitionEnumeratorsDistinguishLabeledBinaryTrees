import Mathlib

def wishpool_target_prop : Prop :=
  let isCover (V : Type) [PartialOrder V] (a b : V) : Prop :=
    a < b ∧ ¬ ∃ c : V, a < c ∧ c < b
  let hasseGraph (V : Type) [PartialOrder V] : SimpleGraph V :=
    { Adj := fun a b => isCover V a b ∨ isCover V b a
      symm := by
        constructor
        intro a b h
        exact h.elim Or.inr Or.inl
      loopless := by
        constructor
        intro a h
        have selfCover : isCover V a a := h.elim id id
        exact (lt_irrefl a) selfCover.1 }
  let isBinaryRootedTree (V : Type) [PartialOrder V] : Prop :=
    (hasseGraph V).IsTree ∧
      (∃! root : V, ∀ v : V, ¬ v < root) ∧
      (∀ v : V,
        let children := Nat.card { w : V // isCover V v w }
        children = 0 ∨ children = 2)
  let coefficient (V : Type) [Fintype V] [PartialOrder V]
      (label : V ≃ Fin (Fintype.card V)) (m : ℕ →₀ ℕ) : ℕ :=
    Nat.card { f : V → ℕ //
      (∀ a b : V, isCover V a b →
        f a ≤ f b ∧ (label b < label a → f a < f b)) ∧
      (∀ i : ℕ, Nat.card { v : V // f v = i } = m i) }
  ∀ (P Q : Type) [Fintype P] [Fintype Q] [PartialOrder P] [PartialOrder Q]
    (ω : P ≃ Fin (Fintype.card P)) (η : Q ≃ Fin (Fintype.card Q)),
    isBinaryRootedTree P →
    isBinaryRootedTree Q →
    (∀ m : ℕ →₀ ℕ, coefficient P ω m = coefficient Q η m) →
    ∃ e : P ≃o Q, ∀ a b : P, isCover P a b →
      (ω b < ω a ↔ η (e b) < η (e a))
