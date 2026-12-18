module
public import Cpc.Proofs.RuleSupport.StringResidual.Basic
import all Cpc.Proofs.RuleSupport.StringResidual.Basic
public import Cpc.Proofs.RuleSupport.StringResidual.Move
import all Cpc.Proofs.RuleSupport.StringResidual.Move
public import Cpc.Proofs.RuleSupport.StringResidual.Runs
import all Cpc.Proofs.RuleSupport.StringResidual.Runs
public import Cpc.Proofs.RuleSupport.StringResidual.Regex
import all Cpc.Proofs.RuleSupport.StringResidual.Regex
public import Cpc.Proofs.RuleSupport.StringResidual.Border
import all Cpc.Proofs.RuleSupport.StringResidual.Border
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

theorem distinct_type {a b : Term} (h : eo_has_bool_type (distinctBool a b)) :
    eo_has_bool_type a ∧ eo_has_bool_type b := by
  unfold eo_has_bool_type distinctBool bin at *
  rw [__eo_to_smt] at h
  simp only [__eo_to_smt_typed_list_elem_type] at h
  rw [show native_ite (__smtx_type_wf (__eo_to_smt_type Term.Bool)) (__eo_to_smt_type Term.Bool) SmtType.None =
      .Bool by decide +kernel] at h
  unfold native_Teq native_ite at h
  simp only [decide_eq_true_eq] at h
  split at h <;> rename_i hb
  · exact (by
      by_cases he : __smtx_typeof (__eo_to_smt a) = __smtx_typeof (__eo_to_smt b)
      · exact ⟨he.trans hb,hb⟩
      simp [he] at h)
  · generalize __smtx_typeof (__eo_to_smt a) = t at h
    by_cases he : t = .None <;> simp [he] at h <;> contradiction

theorem type_suffix {x : Term} {p t : S}
    (ht : eo_has_bool_type (bin .str_suffixof
      (.Apply (bin .str_replace x (.String p)) (.String t)) x)) : StringTerm x := by
  change __smtx_typeof (.str_suffixof (.str_replace (__eo_to_smt x) (.String p) (.String t))
    (__eo_to_smt x)) = .Bool at ht
  rw [__smtx_typeof, __smtx_typeof, __smtx_typeof, __smtx_typeof] at ht
  unfold StringTerm
  generalize __smtx_typeof (__eo_to_smt x) = T at *
  unfold __smtx_typeof_seq_op_3 at ht
  split at ht
  · rename_i a b c hp ht'
    unfold native_ite at hp ht'
    split at hp <;> try contradiction
    cases hp
    unfold native_ite native_Teq at ht
    simp only [decide_eq_true_eq] at ht
    split at ht
    · rename_i h
      rw [h]
    · contradiction
  · contradiction

theorem offset {m : SmtModel} (hm : model_wf m) {x : Term} {p t : S}
    (ne : p ≠ t) (hl : p.length = t.length)
    (h : eo_has_bool_type (distinctBool
      (bin .str_suffixof (.Apply (bin .str_replace x (.String p)) (.String t)) x)
      (neg (bin .str_contains x (.String p)))))
    (e : eval m (distinctBool
      (bin .str_suffixof (.Apply (bin .str_replace x (.String p)) (.String t)) x)
      (neg (bin .str_contains x (.String p)))) = .Boolean true) : False := by
  obtain ⟨s,hx⟩ := string_value hm (type_suffix (distinct_type h).1)
  have hp := lit_eval m p
  have ht := lit_eval m t
  have he : (vals p).length = (vals t).length := by simp [vals,impl_native_string_to_values,hl]
  have eq := equal_length (vals s) (vals p) (vals t) (fun h => ne (valinj h)) he
  rw [List.suffix_iff_eq_drop] at eq
  have H := suffix_eval (replace_eval hx hp ht) hx
    (native_seq_replace_length_eq_of_same_len _ _ _ he).le
  apply not_distinct H _ (eo_interprets_of_bool_eval _ _ _ h e)
  have h' := contains_eval hx hp
  change __smtx_model_eval m (.not (__eo_to_smt (bin .str_contains x (.String p)))) = _
  unfold eval at h'
  simp only [__smtx_model_eval,h',__smtx_model_eval_not,native_not,eq]
  cases native_seq_contains (vals s) (vals p) <;> rfl

theorem deletion {m : SmtModel} (hm : model_wf m) {x : Term} {p : S} {f : Term}
    (pn : p ≠ []) (hf : f = unsingle (borderCmd (pair x (.String p)) p))
    (h : eo_has_bool_type (distinctBool
      (bin .str_suffixof (del (pair x (.String p)) (.String p)) (pair x (.String p))) f))
    (e : eval m (distinctBool
      (bin .str_suffixof (del (pair x (.String p)) (.String p)) (pair x (.String p))) f) = .Boolean true) :
    False := by
  have ht := distinct_type h
  have hn : f ≠ .Stuck := by
    intro he; have hh := ht.2; rw [he] at hh
    exact (show ¬ eo_has_bool_type .Stuck by unfold eo_has_bool_type;decide +kernel) hh
  subst f
  have ty := type_suffix (p := p) (t := []) (x := pair x (.String p)) ht.1
  obtain ⟨s,hx⟩ := string_value hm (str_concat_args_of_seq_type x _ .Char ty).1
  have hp := lit_eval m p
  have hs := pair_eval hx hp
  obtain ⟨b,hb,hr⟩ := border_reflect (by simp [pair,cat,bin]) hs p hn
  have hi : 0 ≤ native_seq_indexof (vals s ++ vals p) (vals p) 0 :=
    of_decide_eq_true (show native_seq_contains (vals s ++ vals p) (vals p) = true by
      simpa using native_seq_contains_of_decomp (vals s) (vals p) [])
  rw [borders_match _ _ (by simpa [vals,impl_native_string_to_values] using pn) hi,
    List.suffix_iff_eq_drop] at hr
  have hd := suffix_eval (delete_eval hs hp) hs
    (native_seq_replace_length_le_of_repl_length_le _ _ _ (by simp))
  simp only [← hr, decide_eq_true_eq] at hd
  exact not_distinct hd hb (eo_interprets_of_bool_eval _ _ _ h e)

end
end SR
