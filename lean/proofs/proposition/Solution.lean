-- trureturing-ref: f339d0c960c3936f274bc79b6908aa573dc1d2ec
import Target
import D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

open D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

private theorem target_is_binary {V : Type} [PartialOrder V] {G : SimpleGraph V}
    (adj : ∀ a b : V, G.Adj a b ↔
      (a < b ∧ ¬ ∃ c, a < c ∧ c < b) ∨ (b < a ∧ ¬ ∃ c, b < c ∧ c < a))
    (h : G.IsTree ∧ (∃! r : V, ∀ x : V, ¬ x < r) ∧
      (∀ x : V, Nat.card {y : V // x < y ∧ ¬ ∃ c : V, x < c ∧ c < y} = 0 ∨
        Nat.card {y : V // x < y ∧ ¬ ∃ c : V, x < c ∧ c < y} = 2)) : BinaryRooted V := by
  have hg : G = SimpleGraph.hasse V := by
    ext a b
    exact (adj a b).trans (or_congr covBy_iff_target covBy_iff_target).symm
  refine ⟨hg ▸ h.1,h.2.1,?_⟩
  intro x
  rw [Nat.card_congr (Equiv.subtypeEquivRight (fun _ => covBy_iff_target))]
  exact h.2.2 x

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro P Q _ _ _ _ ω η HP HQ heq
  have hP := target_is_binary (fun _ _ => Iff.rfl) HP
  have hQ := target_is_binary (fun _ _ => Iff.rfl) HQ
  obtain ⟨e,he⟩ := result ω η hP hQ heq
  exact ⟨e,fun a b hab => he a b (covBy_iff_target.mpr hab)⟩
