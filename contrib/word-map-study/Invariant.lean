import Std

/- A Boolean certificate checker for binary word-pair equality. No assumption on the
   number of tiles or on the input length. The supplied transition tables need
   not be minimal or reachable. -/
namespace Residual
open List
abbrev W := List Bool
abbrev Pair := W × W
abbrev Sim := List (Nat × Nat)
structure DFA where
  trans : List (Nat × Nat)
  final : List Nat
deriving Repr
def DFA.go (m : DFA) (i : Nat) (c : Bool) := let t := m.trans.getD i (0,0); if c then t.2 else t.1
def DFA.run (m : DFA) (w : W) (s : Nat := 0) := w.foldl m.go s
def DFA.ok (m : DFA) (w : W) := m.final.contains (m.run w)

def safe (l r : DFA) (x y : W) : Prop :=
  (∀ z, x = y ++ z → l.ok z = true) ∧ (∀ z, y = x ++ z → r.ok z = true)
def covers (l r : DFA) (x y : W) : Bool :=
  (!(y.isPrefixOf x) || l.ok (x.drop y.length)) &&
  (!(x.isPrefixOf y) || r.ok (y.drop x.length))

theorem cover_safe {l r x y} (h : covers l r x y = true) : safe l r x y := by
  obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp h
  constructor
  · intro z e
    subst x
    have hp := isPrefixOf_iff_prefix.mpr (prefix_append y z)
    simpa [hp] using hl
  · intro z e
    subst y
    have hp := isPrefixOf_iff_prefix.mpr (prefix_append x z)
    simpa [hp] using hr

def sideCheck (l r : DFA) (a b : W) (s : Sim) : Bool :=
  s.contains (l.run b,0) &&
  (s.all fun ij =>
     s.contains (l.go ij.1 false,l.go ij.2 false) &&
     s.contains (l.go ij.1 true,l.go ij.2 true) &&
     (!l.final.contains ij.1 || l.final.contains (l.run a ij.2))) &&
  ((range (b.length+1)).all fun i =>
    let x := b.take i
    !l.ok x || covers l r (x ++ a) b)

theorem after {l r a b s} (h : sideCheck l r a b s = true) :
  ∀ z, l.ok (b ++ z) = true → l.ok (z ++ a) = true := by
  simp only [sideCheck, Bool.and_eq_true, contains_iff_mem, all_eq_true] at h
  obtain ⟨⟨start,steps⟩,_⟩ := h
  have reach : ∀ (z : W) (i j : Nat), (i,j) ∈ s → (l.run z i,l.run z j) ∈ s := by
    intro z
    induction z with
    | nil => intro i j h; exact h
    | cons c cs ih =>
      intro i j h
      cases c
      · exact ih _ _ (steps (i,j) h).1.1
      · exact ih _ _ (steps (i,j) h).1.2
  intro z hok
  have cond := (steps _ (reach z _ _ start)).2
  simp only [DFA.ok,DFA.run,foldl_append] at hok ⊢
  simp only [DFA.run,hok,Bool.not_true,Bool.false_or] at cond
  exact cond

theorem step {l r a b s} (h : sideCheck l r a b s = true)
    {x : W} (hx : l.ok x = true) : safe l r (x ++ a) b := by
  by_cases small : x <+: b
  · have ht := (Bool.and_eq_true _ _).mp h |>.2
    have hm := (all_eq_true.mp ht) x.length (mem_range.mpr (Nat.lt_succ_of_le small.length_le))
    have he := prefix_iff_eq_take.mp small
    simp only [← he,hx,Bool.not_true,Bool.false_or] at hm
    exact cover_safe hm
  constructor
  · intro z hz
    rcases append_eq_append_iff.mp hz with ⟨w,hw,_⟩|⟨w,hw,rfl⟩
    · exact (small ⟨w,hw.symm⟩).elim
    · exact after h w (hw ▸ hx)
  · intro z hz
    exact (small ⟨a++z,by simpa [append_assoc] using hz.symm⟩).elim

def tileCheck (l r : DFA) (a b : W) (s t : Sim) : Bool :=
  covers l r a b && sideCheck l r a b s && sideCheck r l b a t

theorem extendLeft {l r a b s t} (v : tileCheck l r a b s t = true)
    {x y : W} (h : safe l r x y) :
    ∀ z, (x ++ a) = (y ++ b) ++ z → l.ok z = true := by
  simp only [tileCheck,Bool.and_eq_true] at v
  intro z e
  rw [append_assoc] at e
  rcases append_eq_append_iff.mp e with ⟨u,hu,ha⟩|⟨u,hu,hb⟩
  · exact (step v.2 (h.2 u hu)).2 z (by simpa [append_assoc] using ha)
  · exact (step v.1.2 (h.1 u hu)).1 z hb.symm

theorem extend {l r a b s t} (v : tileCheck l r a b s t = true)
    {x y : W} (h : safe l r x y) : safe l r (x++a) (y++b) := by
  refine ⟨extendLeft v h, ?_⟩
  have swapped : tileCheck r l b a t s = true := by
    simp only [tileCheck,covers,Bool.and_eq_true] at v ⊢
    exact ⟨⟨⟨v.1.1.2,v.1.1.1⟩, v.2⟩,v.1.2⟩
  exact extendLeft swapped ⟨h.2,h.1⟩

def valid (p : List Pair) (l r : DFA) (sims : List (Sim × Sim)) : Bool :=
  (!l.ok []) && (!r.ok []) &&
   (p.all fun xy => sims.any fun st => tileCheck l r xy.1 xy.2 st.1 st.2)
def unequal (p : List Pair) : Prop :=
  ∀ w : List Pair, w ≠ [] → w ⊆ p → w.flatMap Prod.fst ≠ w.flatMap Prod.snd

theorem sound {p l r sims} (h : valid p l r sims = true) : unequal p := by
  simp only [valid,Bool.and_eq_true,all_eq_true,any_eq_true] at h
  have stepMany {x y : W} (initial : safe l r x y) (w : List Pair) (sub : w ⊆ p) :
      safe l r (x ++ w.flatMap Prod.fst) (y ++ w.flatMap Prod.snd) := by
    induction w generalizing x y with
    | nil => simpa using initial
    | cons a w ih =>
      obtain ⟨⟨s,t⟩,_,ok⟩ := h.2 a (sub (by simp))
      have sw : w ⊆ p := fun _ hw => sub (mem_cons_of_mem _ hw)
      simpa [append_assoc] using ih (extend ok initial) sw
  intro w nonempty sub eq
  cases w with
  | nil => contradiction
  | cons a w =>
    obtain ⟨⟨s,t⟩,_,ok⟩ := h.2 a (sub (by simp))
    simp only [tileCheck,Bool.and_eq_true] at ok
    have sw : w ⊆ p := fun _ hw => sub (mem_cons_of_mem _ hw)
    have final := stepMany (cover_safe ok.1.1) w sw
    have no := final.1 [] (by simpa using eq)
    simp [no] at h

def backward (t : Pair) : Pair := (t.1.reverse,t.2.reverse)
def certify (p : List Pair) (back : Bool) (l r : DFA) (sims : List (Sim × Sim)) :=
  valid (if back then p.map backward else p) l r sims

theorem certify_sound {p back l r sims} (h : certify p back l r sims = true) :
    unequal p := by
  unfold certify at h
  cases back with
  | false => exact sound h
  | true =>
    have hs : unequal (p.map backward) := sound h
    intro w hn sub eq
    apply hs (w.reverse.map backward) (by simpa using hn)
    · intro a ha
      obtain ⟨t, ht, rfl⟩ := mem_map.mp ha
      exact mem_map.mpr ⟨t, sub (mem_reverse.mp ht),rfl⟩
    · have result := congrArg List.reverse eq
      rw [reverse_flatMap,reverse_flatMap] at result
      simp only [flatMap_map]
      exact result

#print axioms certify_sound
end Residual
