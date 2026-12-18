module
public import Cpc.Proofs.RuleSupport.StringResidual.Basic
import all Cpc.Proofs.RuleSupport.StringResidual.Basic
public import Cpc.Proofs.RuleSupport.StringResidual.Move
import all Cpc.Proofs.RuleSupport.StringResidual.Move
public import Cpc.Proofs.RuleSupport.StringResidual.Image
import all Cpc.Proofs.RuleSupport.StringResidual.Image
public import Cpc.Proofs.RuleSupport.StringResidual.Exclude
import all Cpc.Proofs.RuleSupport.StringResidual.Exclude
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringReplaceAll
import all Cpc.Logos
import all Cpc.Proofs.RuleSupport.RegexSupport
import all Cpc.Proofs.RuleSupport.StringPeriodic
import all Cpc.Proofs.RuleSupport.StringResidualWords
import all Cpc.SmtModel
import all Cpc.SmtTranslate
import all Cpc.SmtTyping
public import Cpc.Proofs.Rules.String_periodic
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringReplaceAllChain
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringIndexof
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringCase
public section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000
open Smtm SmtEval Eo RuleProofs Residual SR StrEqReplSupport StrReplaceAllSupport
namespace SR
noncomputable section

open EvaluateProofInternal
abbrev rep (c : native_Char) (k : Nat) := List.replicate k c

theorem neg_guard {t : Term} (h : __eo_not t = yes) : t = no := by
  unfold __eo_not at h
  split at h <;> try contradiction
  simp [yes,native_not] at h
  rw [h]

theorem overflow {l r : Term} {c : native_Char} {u v : S}
    (hl : ∀ n, Covers l (rep c (n+1)))
    (h : __eo_or (__eo_not (runTest (.String v) (.String [c])))
       (runTest (.String u) (.String [c])) = yes)
    (n : Nat) (lt : v.length < n) : Move l r (rep c n ++ u) v := by
  intro x y he
  have hh : vals (rep c n) ++ (vals u ++ x) = vals v ++ y := by
    simpa [vals,impl_native_string_to_values] using he
  have pp : vals v <+: vals (rep c n) :=
    shorter (hh.symm ▸ List.prefix_append (vals v) y : vals v <+: vals (rep c n) ++ (vals u ++ x))
      (List.prefix_append _ _) (by simpa [vals,impl_native_string_to_values,rep] using lt.le)
  have eq : v = rep c v.length := by
    apply valinj
    rw [List.prefix_iff_eq_take] at pp
    simpa [vals,impl_native_string_to_values,rep,List.take_replicate,min_eq_left lt.le] using pp
  rcases eo_or_eq_true_either h with hf|ht
  · have bad := (run_value (c := c) (u := v) (b := false) (neg_guard hf)).mpr eq
    exact Bool.false_ne_true bad |>.elim
  · have heq := (run_value (c := c) (u := u) (b := true) ht).mp rfl
    let k := n - (v.length+1) + u.length
    have hd : rep c n ++ u = v ++ rep c (k+1) := by
      calc
        _ = rep c n ++ rep c u.length := by rw [show rep c u.length = u from heq.symm]
        _ = rep c v.length ++ rep c (k+1) := by
          unfold rep; rw [← List.replicate_add,← List.replicate_add,show n+u.length = v.length+(k+1) by omega]
        _ = _ := by rw [← eq]
    rw [hd] at he
    left
    refine ⟨_,by simp [rep],hl k,List.append_cancel_left (as := vals v) ?_⟩
    simpa [vals,impl_native_string_to_values] using he

private theorem run_all {l r : Term} {c : native_Char} {u v : S} (hl : Shape l) (hr : Shape r)
    (inc : ∀ n, Covers l (rep c (n+1))) (ds : S) (k : Nat)
    (len : ds.length + k = v.length)
    (h : __sr_run_step (.String [c]) (.String (rep c (k+1))) (.String u) (.String v)
      l r (strCharChain ds) = yes) :
    ∀ i, Move l r (rep c (k+i+1) ++ u) v := by
  have nl : l ≠ .Stuck := by cases hl <;> simp [unionLiteral,unionRun,bin]
  have nr : r ≠ .Stuck := by cases hr <;> simp [unionLiteral,unionRun,bin]
  induction ds generalizing k with
  | nil =>
    rw [strCharChain] at h
    rw [__sr_run_step.eq_7] at h <;> try solve | assumption | intro hz; cases hz
    intro i
    apply overflow inc _ _ (by simp at len; omega)
    exact h
  | cons d ds ih =>
    rw [strCharChain] at h
    rw [__sr_run_step.eq_8] at h <;> try solve | assumption | intro hz; cases hz
    obtain ⟨ha,hb⟩ := eo_and_eq_true_both h
    intro i
    cases i with
    | zero => exact advance hl hr ha
    | succ i =>
      have hc : __eo_concat (.String (rep c (k+1))) (.String [c]) =
          .String (rep c (k+1+1)) := by
        change Term.String (rep c (k+1) ++ List.replicate 1 c) = _
        unfold rep;rw [← List.replicate_add]
      rw [hc] at hb
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (k+1) (by simp at len;omega) hb i

theorem shape_ok {l : Term} (hl : Shape l) : l ≠ .Stuck := by
  cases hl <;> simp [unionLiteral,unionRun,bin]

theorem runs {l r : Term} {c : native_Char} {u v : S} (hl : Shape l) (hr : Shape r)
    (inc : ∀ n, Covers l (rep c (n+1)))
    (h : __sr_run_step (.String [c]) (.String [c]) (.String u) (.String v)
      l r (__str_flatten (__str_nary_intro (.String v))) = yes) (i : Nat) :
    Move l r (rep c (i+1) ++ u) v := by
  have hv := RuleProofs.str_flatten_nary_intro_string_len_lt v (by
    intro he
    rw [he] at h
    have bad (a b d e f g : Term) : __sr_run_step a b d e f g .Stuck = .Stuck := by
      unfold __sr_run_step; split <;> first | rfl | (exfalso; simp_all only [reduceCtorEq])
    rw [bad] at h; contradiction)
  rw [str_flatten_nary_intro_string_char_chain _ hv] at h
  simpa only [Nat.zero_add] using run_all hl hr inc v 0 (by simp) h i

theorem each {l r : Term} {u v : S} (hl : Shape l) (hr : Shape r)
    {z : Term} (hz : Shape z) (inc : ∀ s, Covers z s → Covers l s)
    (h : __sr_each z (.String u) (.String v) l r = yes) :
    ∀ s, Covers z s → Move l r (s ++ u) v := by
  have nl := shape_ok hl
  have nr := shape_ok hr
  induction hz with
  | nil => intro s hs; cases hs
  | exact c ht ih =>
    rw [unionLiteral,bin,__sr_each.eq_6] at h <;> try solve | assumption | intro he; cases he
    obtain ⟨a,b⟩ := eo_and_eq_true_both h
    intro s hs
    cases hs with
    | word s t => exact advance hl hr a
    | skip t hs => exact ih (fun s g => inc _ (.skip _ g)) b _ hs
  | run c ht ih =>
    rw [unionRun,bin,__sr_each.eq_7] at h <;> try solve | assumption | intro he; cases he
    obtain ⟨a,b⟩ := eo_and_eq_true_both h
    intro s hs
    cases hs with
    | run c n t => exact runs hl hr (fun i => inc _ (.run _ _ _)) a n
    | skip t hs => exact ih (fun s g => inc _ (.skip _ g)) b _ hs

end
end SR
