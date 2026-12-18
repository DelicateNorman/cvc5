module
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
public section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000
open Smtm SmtEval Eo RuleProofs Residual SR StrEqReplSupport StrReplaceAllSupport
namespace SR
noncomputable section

open EvaluateProofInternal
abbrev strHead (a : Term) := __eo_extract a (.Numeral 0) (.Numeral 0)
abbrev tailOf (u v : Term) := __eo_extract u (__eo_len v) (__eo_add (__eo_len u) (.Numeral (-1)))
abbrev prefixTest (v u : Term) :=
  __eo_and (__eo_and (__eo_is_str v) (__eo_is_str u)) (__eo_eq (__eo_find u v) (.Numeral 0))
abbrev step (u v l r : Term) :=
  __eo_and (__eo_and (__eo_and (__eo_is_str u) (__eo_is_str v)) (__eo_not (__eo_eq u v)))
    (__eo_ite (prefixTest v u) (__sr_member (tailOf u v) l)
     (__eo_ite (prefixTest u v) (__sr_member (tailOf v u) r) yes))


theorem cutAt (u : S) (i : Nat) (h : i < u.length) :
    __eo_extract (.String u) (.Numeral (Int.ofNat i)) (__eo_add (__eo_len (.String u)) (.Numeral (-1))) =
    .String (u.drop i) := by
  have he : native_zplus (native_zplus (native_zplus (native_str_len u) (-1))
      (native_zneg (Int.ofNat i))) 1 = Int.ofNat u.length - Int.ofNat i := by
    change ((u.length : Int) + -1 + - (i:Int) + 1 = _)
    simp only [Int.ofNat_eq_natCast]; omega
  rw [__eo_len,__eo_add,__eo_extract,he]
  simp [native_str_substr,native_str_len,not_le.mpr h]
  rw [ite_eq_right (Int.natCast_nonneg i |>.not_gt)]
  exact List.take_of_length_le (by rw [List.length_drop])

theorem cut {u v : S} (h : v.length < u.length) :
    tailOf (.String u) (.String v) = .String (u.drop v.length) := cutAt u v.length h

theorem valinj : Function.Injective vals := by
  exact List.map_injective_iff.mpr (fun _ _ h => SmtValue.Char.inj h)

theorem pref_bool_char {u v : S} (h : v <+: u) : native_string_prefix_eq v u = true := by
  obtain ⟨w,rfl⟩ := h
  induction v with
  | nil => rfl
  | cons a v ih => simp [native_string_prefix_eq,ih]

theorem pref {u v : S} : prefixTest (.String v) (.String u) = yes ↔ v <+: u := by
  simp [prefixTest,__eo_and,__eo_eq,__eo_is_str,__eo_is_str_internal,__eo_find,
    native_teq,native_not,native_and,yes]
  constructor
  · intro h
    have he : native_seq_indexof (vals u) (vals v) 0 = 0 :=
      (native_seq_indexof_map_char_zero _ _).trans h.symm
    have eq := native_seq_indexof_zero_decomp_take_drop _ _ (le_of_eq he.symm)
    rw [he] at eq
    refine ⟨u.drop v.length,?_⟩
    apply valinj
    simpa [vals,impl_native_string_to_values,List.map_drop] using eq
  · exact fun hp => (native_str_indexof_zero_of_prefix _ _ (pref_bool_char hp)).symm

abbrev unionLiteral (t r : Term) := bin .re_union (.Apply (.UOp .str_to_re) t) r
abbrev unionRun (c r : Term) := bin .re_union (.Apply (.UOp .re_plus)
       (.Apply (.UOp .str_to_re) c)) r
inductive Covers : Term → S → Prop
  | word (u : S) (r : Term) : Covers (unionLiteral (.String u) r) u
  | run (c : native_Char) (n : Nat) (r : Term) :
      Covers (unionRun (.String [c]) r) (List.replicate (n+1) c)
  | skip {r u} (t : Term) : Covers r u → Covers (bin .re_union t r) u

inductive Shape : Term → Prop
  | nil : Shape (.UOp .re_none)
  | exact {r} (c : Term) : Shape r → Shape (unionLiteral c r)
  | run {r} (c : native_Char) : Shape r → Shape (unionRun (.String [c]) r)

abbrev runTest (u c : Term) :=
  __eo_and (__eo_is_str u) (__eo_eq
    (__eo_ite (__eo_and (__eo_and (__eo_is_str u) (__eo_is_str c)) yes)
      (rr u c (.String [])) (replaceAll u c (.String []))) (.String []))

theorem morph_nil {f : W → W} (h : Morph f) : f [] = [] := by
  have e := congrArg List.length (h [] [])
  simp only [List.nil_append, List.length_append] at e
  exact List.length_eq_zero_iff.mp (by omega)

theorem all_same (c : native_Char) (u : S) :
    (native_seq_replace_all (vals u) (vals [c]) [] = []) ↔
      u = List.replicate u.length c := by
  induction u with
  | nil =>
    have e := morph_nil (single_morph (.Char c) [])
    simpa [vals,impl_native_string_to_values] using e
  | cons x u ih =>
    change native_seq_replace_all (.Char x :: vals u) [.Char c] [] = [] ↔ _
    rw [single_step]
    simp [ih,vals,impl_native_string_to_values,List.replicate_succ] at *
    exact fun _ => ih

theorem rr_single {u : S} {c : native_Char} (h : rr (.String u) (.String [c]) (.String []) ≠ .Stuck) :
    ∃ t, rr (.String u) (.String [c]) (.String []) = .String t := by
  have it (z f : Term) : __eo_ite
      (__eo_and (__eo_and (__eo_is_str (.String u)) (__eo_is_str (.String [c])))
        (__eo_is_str (.String []))) z f = z := by
    simp [__eo_ite,__eo_and,__eo_is_str,__eo_is_str_internal,native_teq,native_ite,native_and,native_not]
  have he := str_replace_all_result_strings_cons u [] c [] (by rw [it];exact h)
  rw [it] at he
  exact ⟨_,he⟩

theorem run_value {u : S} {c : native_Char} {b : Bool}
    (h : runTest (.String u) (.String [c]) = .Boolean b) :
    b = true ↔ u = List.replicate u.length c := by
  have s (x : S) : __eo_is_str (.String x) = yes := by
    simp [yes,__eo_is_str,__eo_is_str_internal,native_teq,native_and,native_not]
  unfold runTest at h
  rw [s,s] at h
  rw [show ∀ z t, __eo_ite (__eo_and (__eo_and yes yes) yes) z t = z from fun _ _ => rfl] at h
  have ne : rr (.String u) (.String [c]) (.String []) ≠ .Stuck := by
    intro he; rw [he] at h; contradiction
  obtain ⟨t,ht⟩ := rr_single ne
  rw [ht] at h
  have he := rr_ok (p := [c]) (by simp) ht
  rw [← all_same]
  change b = true ↔ native_seq_replace_all (vals u) (vals [c]) (vals []) = vals []
  rw [he,valinj.eq_iff]
  simp [yes,__eo_and,__eo_eq,native_teq,native_and] at h
  simp [← h,eq_comm]

theorem member_gap {l : Term} (hl : Shape l) {u : S}
    (hne : u ≠ []) (h : __sr_member (.String u) l = yes) : Covers l u := by
  induction hl with
  | nil => rw [__sr_member.eq_2] at h <;> simp [yes] at *
  | exact t ht ih =>
    rw [unionLiteral,bin,__sr_member.eq_3] at h <;> try simp
    rcases eo_or_eq_true_either h with he|he
    · cases support_eq_of_eo_eq_true _ _ he
      exact Covers.word _ _
    · exact Covers.skip _ (ih he)
  | run c ht ih =>
    rw [unionRun,bin,__sr_member.eq_4] at h <;> try simp
    rcases eo_or_eq_true_either h with he|he
    · have eq := (run_value (u := u) (c := c) (b := true) (eo_and_eq_true_both he).2).mp rfl
      conv => arg 2; rw [eq]
      generalize hg : u.length = n
      cases n with
      | zero => simp [hne] at hg
      | succ n => exact Covers.run _ _ _
    · exact Covers.skip _ (ih he)

end
end SR
