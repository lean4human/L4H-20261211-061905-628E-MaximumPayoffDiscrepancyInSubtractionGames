import CenteredPayoffRecursion

namespace SubtractionPayoffs

def centeredWindow (moves : List ℕ) (M start : ℕ) : Fin M → Bool → ℤ × ℤ :=
  fun offset antagonistic => centered moves (antagonistic, antagonistic) (start + offset.val)

theorem centeredWindow_succ (moves : List ℕ) (M : ℕ) (hM : M ∈ moves)
    (hpos : ∀ s ∈ moves, 0 < s) (hbound : ∀ s ∈ moves, s ≤ M)
    {a b : ℕ} (h : centeredWindow moves M a = centeredWindow moves M b) :
    centeredWindow moves M (a + 1) = centeredWindow moves M (b + 1) := by
  funext offset mode
  by_cases hnext : offset.val + 1 < M
  · simpa only [centeredWindow, Nat.add_assoc, Nat.add_comm 1 offset.val] using
      congrFun (congrFun h ⟨offset.val + 1, hnext⟩) mode
  · have hlast : offset.val + 1 = M := by
      have := offset.isLt
      omega
    have ha : a + 1 + offset.val = a + M := by omega
    have hb : b + 1 + offset.val = b + M := by omega
    simp only [centeredWindow, ha, hb]
    rw [centered_recursion moves M _ hM hpos hbound (by omega),
      centered_recursion moves M _ hM hpos hbound (by omega)]
    congr 1
    apply List.map_congr_left
    intro step hstep
    congr 1
    have hs := hpos step hstep
    have hs' := hbound step hstep
    let j : Fin M := ⟨M - step, by omega⟩
    have hrec := congrFun (congrFun h j) mode
    change centered moves (mode, mode) (a + (M - step)) =
      centered moves (mode, mode) (b + (M - step)) at hrec
    have hap : a + M - step = a + (M - step) := by omega
    have hbp : b + M - step = b + (M - step) := by omega
    simpa only [swapSubtractionPlayers, Prod.swap, hap, hbp] using hrec

theorem centeredWindow_translate (moves : List ℕ) (M : ℕ) (hM : M ∈ moves)
    (hpos : ∀ s ∈ moves, 0 < s) (hbound : ∀ s ∈ moves, s ≤ M)
    {a b : ℕ} (h : centeredWindow moves M a = centeredWindow moves M b) (k : ℕ) :
    centeredWindow moves M (a + k) = centeredWindow moves M (b + k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact centeredWindow_succ moves M hM hpos hbound ih

def windowBound (M : ℕ) : ℕ := (((4 * M + 1) * (4 * M + 1)) ^ 2) ^ M

private def windowCode {M : ℕ} (z : ℤ) (_hlo : -(2 * (M : ℤ)) ≤ z)
    (hhi : z ≤ 2 * (M : ℤ)) : Fin (4 * M + 1) :=
  ⟨(z + 2 * (M : ℤ)).toNat, by omega⟩

private theorem windowCode_inj {M : ℕ} {x y : ℤ}
    {hxl : -(2 * (M : ℤ)) ≤ x} {hxh : x ≤ 2 * (M : ℤ)}
    {hyl : -(2 * (M : ℤ)) ≤ y} {hyh : y ≤ 2 * (M : ℤ)}
    (h : windowCode x hxl hxh = windowCode y hyl hyh) : x = y := by
  have hv := congrArg Fin.val h
  change (x + 2 * (M : ℤ)).toNat = (y + 2 * (M : ℤ)).toNat at hv
  omega

theorem centeredWindow_repeats (moves : List ℕ) (M : ℕ) (hm : 0 < M) (hM : M ∈ moves)
    (hbound : ∀ s ∈ moves, s ≤ M) :
    ∃ a b, a < b ∧ b ≤ windowBound M ∧ centeredWindow moves M a = centeredWindow moves M b := by
  let Code := Fin M → Bool → Fin (4 * M + 1) × Fin (4 * M + 1)
  let encode : Fin (windowBound M + 1) → Code := fun start i mode =>
    let h := centered_bounds moves hm hM hbound (start.val + i.val) (mode, mode)
    (windowCode (centeredWindow moves M start.val i mode).1 h.1 h.2.1,
      windowCode (centeredWindow moves M start.val i mode).2 h.2.2.1 h.2.2.2)
  have hcard : Fintype.card Code < Fintype.card (Fin (windowBound M + 1)) := by
    rw [Fintype.card_fin]
    simp [Code, windowBound]
  obtain ⟨u, v, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt encode hcard
  have hwin : centeredWindow moves M u.val = centeredWindow moves M v.val := by
    funext i mode
    have hcode := congrFun (congrFun heq i) mode
    have hu := centered_bounds moves hm hM hbound (u.val + i.val) (mode, mode)
    have hv := centered_bounds moves hm hM hbound (v.val + i.val) (mode, mode)
    apply Prod.ext
    · exact windowCode_inj (hxl := hu.1) (hxh := hu.2.1) (hyl := hv.1) (hyh := hv.2.1)
        (congrArg Prod.fst hcode)
    · exact windowCode_inj (hxl := hu.2.2.1) (hxh := hu.2.2.2)
        (hyl := hv.2.2.1) (hyh := hv.2.2.2) (congrArg Prod.snd hcode)
  have hval : u.val ≠ v.val := fun e => hne (Fin.ext e)
  rcases lt_or_gt_of_ne hval with hlt | hgt
  · exact ⟨u.val, v.val, hlt, Nat.le_of_lt_succ v.isLt, hwin⟩
  · exact ⟨v.val, u.val, hgt, Nat.le_of_lt_succ u.isLt, hwin.symm⟩


end SubtractionPayoffs
