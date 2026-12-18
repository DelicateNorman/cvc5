module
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
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringReplaceAll
public section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000
open Smtm SmtEval Eo RuleProofs Residual SR StrEqReplSupport StrReplaceAllSupport
namespace SR
noncomputable section

open EvaluateProofInternal
abbrev litS := Term.String

theorem ite_out {a b c t : Term} (ht : t ≠ .Stuck) (h : __eo_ite a b c = t) :
    (a = yes ∧ b = t) ∨ (a = no ∧ c = t) := by
  unfold __eo_ite native_ite at h
  simp only [native_teq,decide_eq_true_eq] at h
  split at h
  · exact Or.inl ⟨by assumption,h⟩
  · split at h
    · exact Or.inr ⟨by assumption,h⟩
    · exact False.elim (ht h.symm)

theorem test_ne {x y : Term} (h : __eo_eq x y = no) : x ≠ y := by
  rintro rfl
  by_cases hx : x = .Stuck
  · subst x; contradiction
  · rw [eo_eq_self_of_ne_stuck _ hx] at h
    contradiction

theorem req_out {a b c t : Term} (ht : t ≠ .Stuck) (h : __eo_requires a b c = t) :
    a = b ∧ c = t := by
  have ne : __eo_requires a b c ≠ .Stuck := h.symm ▸ ht
  exact ⟨eo_requires_args_eq ne,(eo_requires_result_eq _ _ _ ne).symm.trans h⟩

abbrev rr (s p t : Term) :=
  __eo_ite (__eo_eq p (litS [])) s
    (__str_eval_replace_all_rec (__str_flatten (__str_nary_intro s))
       (__str_flatten (__str_nary_intro p)) t (.Numeral 0) (__eo_len p))

theorem rr_ok {s p t u : S} (hp : p ≠ [])
    (h : rr (.String s) (.String p) (.String t) = .String u) :
    native_seq_replace_all (vals s) (vals p) (vals t) = vals u := by
  cases p with
  | nil => contradiction
  | cons c cs =>
    have it (z f : Term) : __eo_ite
        (__eo_and (__eo_and (__eo_is_str (.String s)) (__eo_is_str (.String (c::cs))))
          (__eo_is_str (.String t))) z f = z := by
      simp [__eo_ite,__eo_and,__eo_is_str,__eo_is_str_internal,native_teq,native_ite,native_and,native_not]
    have he := str_replace_all_result_strings_cons s t c cs (by
      rw [it]
      change rr (.String s) (.String (c::cs)) (.String t) ≠ .Stuck
      rw [h]; simp)
    rw [it] at he
    change rr (.String s) (.String (c::cs)) (.String t) = _ at he
    rw [h,← native_str_replace_all_eval_result_cons_eq_chain] at he
    have hu := Term.String.inj he
    have hh := congrArg native_unpack_seq (native_seq_replace_all_pack_string s (c :: cs) t)
    rw [hu]
    simpa only [native_pack_string,Smtm.native_unpack_pack_seq,vals,impl_native_string_to_values] using hh

def imageFn (x : Term) : Term → W → W
  | .Apply (.Apply (.Apply (.UOp .str_replace_all) t) (.String p)) (.String r), u =>
    if replaceAll t (.String p) (.String r) = x then u
    else native_seq_replace_all (imageFn x t u) (vals p) (vals r)
  | _, u => u

theorem image_self (t : Term) : imageFn t t = id := by
  funext u
  unfold imageFn
  split <;> simp_all [replaceAll,bin]

theorem from_app {s t : Term} {u : S} (h : __eo_mk_apply s t = .String u) : False := by
  have hn : __eo_mk_apply s t ≠ .Stuck := by rw [h];simp
  rw [eo_mk_apply_apply_eq_of_ne_stuck _ _ hn] at h; contradiction

def Image (x t : Term) (s u : S) :=
  Morph (imageFn x t) ∧ imageFn x t (vals s) = vals u ∧
  ∀ m z, eval m x = seq z → eval m t = seq (imageFn x t z)

theorem image_step {x t p r : Term} {s u : S}
    (e : replaceAll t p r ≠ x)
    (ih : ∀ v, __sr_image t x (.String s) = .String v → Image x t s v)
    (hp : __eo_len p = .Numeral 1) (hr : __eo_is_str r = yes)
    (h : __eo_ite (__eo_and (__eo_and (__eo_is_str (__sr_image t x (.String s))) (__eo_is_str p)) (__eo_is_str r))
      (rr (__sr_image t x (.String s)) p r)
      (__eo_mk_apply (__eo_mk_apply (__eo_mk_apply (.UOp .str_replace_all) (__sr_image t x (.String s))) p) r)
      = .String u) : Image x (replaceAll t p r) s u := by
  rcases ite_out (by simp) h with ⟨ht,hv⟩|⟨_,hf⟩
  · obtain ⟨hg,_⟩ := eo_and_eq_true_both ht
    obtain ⟨hs,hp'⟩ := eo_and_eq_true_both hg
    obtain ⟨v,ev⟩ := eo_is_str_eq_true_string _ hs
    obtain ⟨a,rfl⟩ := eo_is_str_eq_true_string _ hp'
    obtain ⟨b,rfl⟩ := eo_is_str_eq_true_string _ hr
    have hl : a.length = 1 := by simpa [__eo_len,native_str_len] using hp
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨hm,eq,he⟩ := ih v ev
    rw [ev] at hv
    have hk : imageFn x (replaceAll t (.String [c]) (.String b)) =
        fun z => native_seq_replace_all (imageFn x t z) (vals [c]) (vals b) := by
      funext z
      rw [replaceAll,bin,imageFn,ite_eq_right e]
    unfold Image
    rw [hk]
    have hm' := compose hm (single_morph (.Char c) (vals b))
    exact ⟨hm',by dsimp only; rw [eq]; exact rr_ok (p := [c]) (by simp) hv,
      fun m z hx => replaceAll_eval (he m z hx) (lit_eval m _) (lit_eval m _)⟩
  · exact False.elim (from_app hf)

theorem image_correct (t x : Term) (s u : S) (h : __sr_image t x (.String s) = .String u) :
    Image x t s u := by
  have nx : x ≠ .Stuck := by
    rintro rfl
    unfold __sr_image at h
    split at h <;> contradiction
  have nt : t ≠ .Stuck := by rintro rfl; rw [__sr_image.eq_1] at h; contradiction
  rw [__sr_image.eq_4] at h <;> try (first | assumption | simp)
  rcases ite_out (by simp) h with ⟨he,hv⟩|⟨hne,ha⟩
  · have eq := support_eq_of_eo_eq_true _ _ he
    subst x
    cases hv
    unfold Image
    rw [image_self]
    exact ⟨fun _ _ => rfl,rfl,fun _ _ hz => hz⟩
  · have ne := test_ne hne
    unfold __eo_l_1___sr_image at ha
    split at ha <;> try contradiction
    obtain ⟨hp,hr⟩ := req_out (by simp) ha
    obtain ⟨ht,hv⟩ := req_out (by simp) hr
    exact image_step ne (fun v => image_correct _ _ s v) hp ht hv
termination_by sizeOf t
decreasing_by subst_vars; simp <;> omega

end
end SR
