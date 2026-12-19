module
public import Cpc.Proofs.RuleSupport.MapImages
import all Cpc.Proofs.RuleSupport.MapImages
import all Cpc.Logos
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringCase
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringReverse
import all Cpc.Proofs.RuleSupport.StrInReEvalSupport
import all Cpc.SmtEval

public section
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open Smtm SmtEval Eo RuleProofs EvaluateProofInternal
namespace MapConflict
noncomputable section

abbrev st := Term.String (native_string_lit "A")
abbrev flat (u : Term) := __str_flatten (__str_nary_intro u)
abbrev has (f i : Term) := __eo_not (__eo_is_neg (__eo_find f i))
abbrev trans (k col i : Term) :=
  let n := __eo_find k i
  __eo_requires (__eo_and (__eo_not (__eo_is_neg n)) (__eo_gt (__eo_len col) n))
    yes (__eo_extract col n n)
structure Machine where
  p : S
  k : S
  l : S
  h : S
  f : S
abbrev Machine.go (m : Machine) (i : Term) (c : Nat) :=
  trans (.String m.k)
    (__eo_ite (__eo_eq (.String [c]) (.String m.p)) (.String m.h) (.String m.l)) i
def Machine.run (m : Machine) (u : S) (i : Term := st) := u.foldl m.go i
def Machine.ok (m : Machine) (u : S) := has (.String m.f) (m.run u) = yes
abbrev Machine.read (m : Machine) (i u : Term) :=
  __wm_read (.String m.p) (.String m.k) (.String m.l) (.String m.h) i u

theorem or_true {a b : Term} (h : __eo_or a b = yes) : a = yes ∨ b = yes := by
  unfold __eo_or at h
  split at h
  · simp [yes,native_or] at h ⊢
    exact h
  · unfold __eo_requires native_ite at h
    split at h <;> first | contradiction | split at h <;> contradiction
  · contradiction

theorem imply {a b : Term} (h : __eo_or (__eo_not a) b = yes) (ha : a = yes) :
    b = yes := by
  rcases or_true h with hn|hb
  · rw [ha] at hn; contradiction
  · exact hb

theorem run_append (m : Machine) (u v : S) (q : Term) :
    m.run (u ++ v) q = m.run v (m.run u q) := List.foldl_append
theorem dead (m : Machine) (u : S) : m.run u .Stuck = .Stuck := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have e : m.go .Stuck a = .Stuck := by
      by_cases h : [a] = m.p <;>
        simp [Machine.go,trans,__eo_eq,native_teq,__eo_ite,native_ite,h,Ne.symm,
          __eo_find,__eo_is_neg,__eo_not,__eo_and,__eo_requires,__eo_gt,__eo_len,
          native_not,yes]
    simp only [Machine.run,List.foldl_cons,e]
    exact ih

private theorem read_chain (m : Machine) (u : S) (i : Term) :
    m.read i (strCharChain u) = m.run u i := by
  induction u generalizing i with
  | nil =>
    by_cases e : i = .Stuck
    · subst i; rfl
    · simp [Machine.read, __wm_read, strCharChain,e, Machine.run]
  | cons c u ih =>
    by_cases e : i = .Stuck
    · rw [e,dead]; rfl
    · change _ = m.run u (m.go i c)
      rw [← ih]
      simp only [Machine.read,strCharChain,__wm_read,e,Machine.go,trans,yes]

theorem read_word (m : Machine) (u : S) (i : Term) (hn : m.read i (flat (.String u)) ≠ .Stuck) :
    m.read i (flat (.String u)) = m.run u i := by
  have hn' : flat (.String u) ≠ .Stuck := by
    intro h
    rw [h] at hn
    apply hn
    unfold Machine.read __wm_read
    split <;> first | rfl | contradiction
  rw [flat, str_flatten_nary_intro_string_char_chain u
     (str_flatten_nary_intro_string_len_lt u hn'),read_chain]

theorem hit_read (m : Machine) (u : S) (i : Term)
    (h : has (.String m.f) (m.read i (flat (.String u))) = yes) :
    has (.String m.f) (m.run u i) = yes := by
  have hn : m.read i (flat (.String u)) ≠ .Stuck := by
    intro he
    rw [he] at h
    contradiction
  rwa [read_word m u i hn] at h

theorem pair_read (m : Machine) (u : S) (i t q : Term)
    (h : __wm_pair t (m.read i (flat (.String u))) q = yes) :
    __wm_pair t (m.run u i) q = yes := by
  have hn : m.read i (flat (.String u)) ≠ .Stuck := by
    intro he
    rw [he] at h
    unfold __wm_pair at h
    contradiction
  rwa [read_word m u i hn] at h

abbrev priority (a b : Term) := __eo_eq (__eo_find a b) (.Numeral 0)
abbrev one (m : Machine) (a b : Term) := __eo_or (__eo_not (priority a b))
    (__eo_and (__eo_gt (__eo_len a) (__eo_len b))
     (has (.String m.f) (m.read st (flat (tailOf a b)))))
abbrev covers (l r : Machine) (a b : Term) := __eo_and (one l a b) (one r b a)

def Safe (l r : Machine) (x y : S) : Prop :=
  (∀ z, x = y ++ z → l.ok z) ∧ (∀ z, y = x ++ z → r.ok z)

theorem residual {m : Machine} {a b : S} (h : one m (.String a) (.String b) = yes) :
    ∀ z, a = b ++ z → m.ok z := by
  rintro z rfl
  have hi := native_str_indexof_zero_of_prefix _ _ (pref_bool_char (List.prefix_append b z))
  have hp : priority (.String (b ++ z)) (.String b) = yes := by
    simp [priority,__eo_find,hi,__eo_eq,native_teq,yes]
  obtain ⟨hl,hr⟩ := eo_and_eq_true_both (imply h hp)
  have lt : b.length < (b ++ z).length := by
    change Term.Boolean (decide ((b.length : Int) < ((b ++ z).length : Int))) = .Boolean true at hl
    exact Int.ofNat_lt.mp (of_decide_eq_true (Term.Boolean.inj hl))
  rw [cut lt,List.drop_left] at hr
  exact hit_read m z st hr

theorem safe {l r : Machine} {a b : S} (h : covers l r (.String a) (.String b) = yes) :
    Safe l r a b :=
  ⟨residual (eo_and_eq_true_both h).1,residual (eo_and_eq_true_both h).2⟩

abbrev sim (m : Machine) (s a w : Term) :=
  __wm_sim (.String m.p) (.String m.k) (.String m.l) (.String m.h) (.String m.f) s a w

theorem sim_step (m : Machine) (s : Term) (a : S) (w i j : Term)
    (hc : sim m s (.String a) w = yes)
    (hp : __wm_pair w i j = yes) :
    (∀ c, __wm_pair s (m.go i c) (m.go j c) = yes) ∧
    (has (.String m.f) i = yes → has (.String m.f) (m.run a j) = yes) := by
  unfold sim __wm_sim at hc
  split at hc <;> try solve | cases hc
  · unfold __wm_pair at hp
    split at hp <;> contradiction
  · obtain ⟨hh,ht⟩ := eo_and_eq_true_both hc
    obtain ⟨hh,hf⟩ := eo_and_eq_true_both hh
    obtain ⟨hh,hh1⟩ := eo_and_eq_true_both hh
    obtain ⟨_,hh0⟩ := eo_and_eq_true_both hh
    subst_vars
    rw [__wm_pair] at hp
    all_goals try solve | intro e; rw [e] at hp; unfold __wm_pair at hp; first | contradiction | split at hp <;> contradiction
    rcases or_true hp with he|hr
    · obtain ⟨hi,hj⟩ := eo_and_eq_true_both he
      have ei := support_eq_of_eo_eq_true _ _ hi
      have ej := support_eq_of_eo_eq_true _ _ hj
      subst_vars
      constructor
      · intro c
        by_cases e : m.p = [c]
        · simpa only [Machine.go,__eo_eq,native_teq,e,decide_true,__eo_ite,native_ite,ite_true] using hh1
        · simpa [Machine.go,__eo_eq,native_teq,__eo_ite,native_ite,e,Ne.symm e] using hh0
      · intro hx
        exact hit_read m a _ (imply hf hx)
    · exact sim_step m _ a _ _ _ ht hr
termination_by sizeOf w
decreasing_by subst_vars; simp; omega

theorem after {m : Machine} {s : Term} {a b : S}
    (hi : __wm_pair s (m.read st (flat (.String b))) st = yes)
    (hc : sim m s (.String a) s = yes) (z : S)
    (hx : m.ok (b ++ z)) : m.ok (z ++ a) := by
  have reach (u : S) (i j : Term) (h : __wm_pair s i j = yes) :
      __wm_pair s (m.run u i) (m.run u j) = yes := by
    induction u generalizing i j with
    | nil => exact h
    | cons c u ih => exact ih _ _ ((sim_step m s a s i j hc h).1 c)
  have f := (sim_step m s a s _ _ hc (reach z _ _ (pair_read m b st s st hi))).2
  unfold Machine.ok at hx ⊢
  rw [run_append] at hx ⊢
  exact f hx

end
end MapConflict
