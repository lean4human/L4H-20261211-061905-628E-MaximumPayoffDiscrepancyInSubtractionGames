import PayoffComputability

namespace SubtractionPayoffs

open Primrec

private def alphabet (largest : ℕ) : List ℕ :=
  (List.range largest).map Nat.succ

private theorem mem_alphabet {largest move : ℕ} :
    move ∈ alphabet largest ↔ 0 < move ∧ move ≤ largest := by
  unfold alphabet
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    omega
  · intro h
    exact ⟨move - 1, by omega, by omega⟩

private def words (largest : ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | length + 1 =>
    [] :: (alphabet largest).flatMap fun move => (words largest length).map (List.cons move)

private theorem mem_words {largest length : ℕ} {moves : List ℕ} :
    moves ∈ words largest length ↔ moves.length ≤ length ∧ moves ⊆ alphabet largest := by
  induction length generalizing moves with
  | zero =>
    cases moves <;> simp [words]
  | succ length ih =>
    cases moves with
    | nil => simp [words]
    | cons move moves =>
      simp only [words, List.mem_cons, reduceCtorEq, false_or, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨x, hx, ys, hy, eq⟩
        injection eq with ex eys
        subst x
        subst ys
        obtain ⟨hlen, hsub⟩ := ih.mp hy
        exact ⟨Nat.succ_le_succ hlen, List.cons_subset.mpr ⟨hx, hsub⟩⟩
      · rintro ⟨hlen, hsub⟩
        obtain ⟨hx, ht⟩ := List.cons_subset.mp hsub
        exact ⟨move, hx, moves, ih.mpr ⟨Nat.le_of_succ_le_succ hlen, ht⟩, rfl⟩

private def permitted (moves : List ℕ) (largest : ℕ) : Prop :=
  moves.Nodup ∧ largest ∈ moves

private instance (moves : List ℕ) (largest : ℕ) : Decidable (permitted moves largest) :=
  inferInstanceAs (Decidable (_ ∧ _))

def rulesets (largest : ℕ) : List (List ℕ) :=
  (words largest largest).filter fun moves => decide (permitted moves largest)

theorem mem_rulesets {largest : ℕ} {moves : List ℕ} :
    moves ∈ rulesets largest ↔
      moves.Nodup ∧ largest ∈ moves ∧ (∀ move ∈ moves, 0 < move ∧ move ≤ largest) := by
  rw [rulesets, List.mem_filter]
  rw [show (decide (permitted moves largest) = true) = permitted moves largest from
    decide_eq_true_eq, mem_words]
  change (_ ∧ moves.Nodup ∧ largest ∈ moves) ↔ _
  constructor
  · rintro ⟨⟨_, hsub⟩, hnd, hmem⟩
    exact ⟨hnd, hmem, fun move hm => mem_alphabet.mp (hsub hm)⟩
  · rintro ⟨hnd, hmem, hrange⟩
    have hsub : moves ⊆ alphabet largest := fun _ h => mem_alphabet.mpr (hrange _ h)
    have hlen := (hnd.subperm hsub).length_le
    simp [alphabet] at hlen
    exact ⟨⟨hlen, hsub⟩, hnd, hmem⟩

private theorem alphabet_primrec : Primrec alphabet :=
  list_map list_range (succ.comp₂ Primrec₂.right)

private theorem words_primrec : Primrec₂ words := by
  have hmap : Primrec₂ (fun (p : ℕ × (ℕ × List (List ℕ))) move =>
      p.2.2.map (List.cons move)) := by
    refine Primrec₂.mk (list_map (snd.comp (snd.comp fst)) ?_)
    exact list_cons.comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right
  have hstep : Primrec₂ (fun (largest : ℕ) (p : ℕ × List (List ℕ)) =>
      [] :: (alphabet largest).flatMap fun move => p.2.map (List.cons move)) := by
    have hh := list_flatMap (alphabet_primrec.comp (fst : Primrec (Prod.fst :
      ℕ × (ℕ × List (List ℕ)) → ℕ))) hmap
    exact Primrec₂.mk (list_cons.comp (const ([] : List ℕ)) hh)
  refine (nat_rec (const [[]]) hstep).of_eq ?_
  intro largest n
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih]

private theorem mem_primrec : PrimrecRel (fun (moves : List ℕ) (move : ℕ) => move ∈ moves) :=
  PrimrecRel.of_eq (PrimrecRel.exists_mem_list Primrec.eq) (by intros; simp)

private theorem nodup_primrec : PrimrecPred (fun moves : List ℕ => moves.Nodup) := by
  let step (p : ℕ × List ℕ × Bool) := !decide (p.1 ∈ p.2.1) && p.2.2
  have hs : Primrec step :=
    Primrec.and.comp (Primrec.not.comp (mem_primrec.decide.comp (fst.comp snd) fst)) (snd.comp snd)
  have hrec := list_rec (Primrec.id : Primrec (@id (List ℕ))) (const true)
    (hs.comp₂ (Primrec₂.right : Primrec₂ (fun (_ : List ℕ) (p : ℕ × List ℕ × Bool) => p)))
  apply Primrec.primrecPred
  refine hrec.of_eq ?_
  intro moves
  simp only [id_eq]
  induction moves with
  | nil => rfl
  | cons move moves ih =>
    simp only [List.nodup_cons, step, ih]
    by_cases hm : move ∈ moves <;> by_cases hn : moves.Nodup <;> simp [hm, hn]

theorem rulesets_primrec : Primrec rulesets := by
  have hp : PrimrecPred (fun p : List ℕ × ℕ => permitted p.1 p.2) :=
    PrimrecPred.and (nodup_primrec.comp fst) mem_primrec
  exact (PrimrecRel.listFilter (PrimrecPred.primrecRel hp)).comp (words_primrec.comp .id .id) .id


end SubtractionPayoffs
