import Invariant
open List Residual
namespace Decoding

abbrev Symbols := List Nat
def atom (c : Nat) : W := replicate (c+1) true ++ [false]
def left (u : Symbols) : W := u.flatMap fun c => false :: atom c
def right (u : Symbols) : W := u.flatMap fun c => atom c ++ [false]

theorem shift (u : Symbols) : left u ++ [false] = false :: right u := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    simp only [left, right, flatMap_cons] at *
    simp [List.append_assoc, ih]

variable {n : Nat} (C : Fin n → Symbols)
def Unique := Function.Injective (fun xs : List (Fin n) => xs.flatMap C)

def coversBook (p : List Pair) (mark : W) : Bool :=
  p.contains ([false],[]) &&
  (List.finRange n).all fun i =>
    !(C i).isEmpty && p.contains (left (C i), []) && p.contains ([],right (C i)) &&
    (List.finRange n).all fun j =>
      i == j || !((C i).isPrefixOf (C j)) ||
      p.contains (mark, mark ++ (false :: right ((C j).drop (C i).length)))

theorem transfer {p : List Pair} {mark : W} (h : coversBook C p mark = true)
    (valid : unequal p) : Unique C := by
  simp only [coversBook, Bool.and_eq_true, contains_iff_mem, all_eq_true,
    List.mem_finRange, forall_const] at h
  have notNil (i : Fin n) : C i ≠ [] := by
    have a := (h.2 i).1.1.1
    intro he
    simp [he] at a
  let L := fun i => (left (C i), ([] : W))
  let R := fun i => (([] : W),right (C i))
  have no (i j : Fin n) (xs ys : List (Fin n)) (hne : i ≠ j)
      (z : Symbols) (cc : C j = C i ++ z)
      (eq : xs.flatMap C = z ++ ys.flatMap C) : False := by
    let start := (mark, mark ++ (false :: right z))
    have hs : start ∈ p := by
      have ht := (h.2 i).2 j
      have pref := isPrefixOf_iff_prefix.mpr (show C i <+: C j from ⟨z, cc.symm⟩)
      rw [pref] at ht
      simpa [start,hne,cc] using ht

    let witness := start :: (xs.map L ++ ys.map R ++ [([false],[])])
    apply valid witness (by simp [witness])
    · intro q hq
      simp [witness] at hq
      rcases hq with rfl|⟨k,_,rfl⟩|⟨k,_,rfl⟩|rfl
      · exact hs
      · exact (h.2 k).1.1.2
      · exact (h.2 k).1.2
      · exact h.1
    · have nils (w : List (Fin n)) : w.flatMap (fun _ => ([] : W)) = [] := by
        induction w <;> simp_all only [flatMap_cons,flatMap_nil,nil_append]
      have shifted := shift (xs.flatMap C)
      conv at shifted => rhs; rw [eq]
      simpa [witness,L,R,start,flatMap_map,append_assoc,left,right,flatMap_assoc,nils] using shifted
  intro xs ys he
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons j ys => simp [notNil] at he
  | cons i xs ih =>
    cases ys with
    | nil => simp [notNil] at he
    | cons j ys =>
      simp only [flatMap_cons] at he
      by_cases e : i = j
      · subst j; exact congrArg (List.cons i) (ih (append_cancel_left he))
      · rcases append_eq_append_iff.mp he with ⟨z,hz,eq⟩|⟨z,hz,eq⟩
        · exact (no i j xs ys e z hz eq).elim
        · exact (no j i ys xs (Ne.symm e) z hz eq).elim
#print axioms transfer
end Decoding
