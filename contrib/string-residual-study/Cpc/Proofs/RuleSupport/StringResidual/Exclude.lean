module
public import Cpc.Proofs.RuleSupport.StringResidual.Image
import all Cpc.Proofs.RuleSupport.StringResidual.Image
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

theorem neq_test {a b : Term} (h : __eo_not (__eo_eq a b) = yes) : a ≠ b := by
  rintro rfl
  by_cases e : a = .Stuck
  · subst a; contradiction
  rw [eo_eq_self_of_ne_stuck _ e] at h; contradiction

theorem absent {t s : S} (h : __eo_is_neg (__eo_find (.String t) (.String s)) = yes) :
    native_seq_contains (vals t) (vals s) ≠ true := by
  have hh : native_str_indexof t s 0 < 0 := of_decide_eq_true (Term.Boolean.inj h)
  intro g
  have hk : 0 ≤ native_seq_indexof (vals t) (vals s) 0 := of_decide_eq_true g
  rw [show native_seq_indexof (vals t) (vals s) 0 = native_str_indexof t s 0 from
    EvaluateProofInternal.native_seq_indexof_map_char_zero t s] at hk
  exact not_lt_of_ge hk hh

theorem contains_type {x : Term} {s : S}
    (h : eo_has_bool_type (bin .str_contains x (.String s))) : StringTerm x := by
  change __smtx_typeof (.str_contains (__eo_to_smt x) (.String s)) = .Bool at h
  rw [__smtx_typeof,__smtx_typeof] at h
  unfold StringTerm
  generalize __smtx_typeof (__eo_to_smt x) = T at *
  unfold __smtx_typeof_seq_op_2_ret at h
  split at h <;> try contradiction
  rename_i _ _ eq
  unfold native_ite at eq
  split at eq <;> try contradiction
  cases eq
  simp [native_ite,native_Teq] at h
  simp [h]

abbrev Intro (x s a t : Term) := __sr_introduces x s a t

theorem intro_shape {x s a t : Term} (h : Intro x s a t = yes) :
    ∃ p v u : S, s = .String p ∧ t = .String u ∧ p ≠ [] ∧
      (a = replaceAll x s (.String v) ∨ a = .Apply (bin .str_replace x s) (.String v)) ∧
      native_seq_contains (vals u) (vals v) ≠ true := by
  have bad (x s a t : Term) (hh : __eo_l_2___sr_introduces x s a t = yes) : False := by
    unfold __eo_l_2___sr_introduces at hh
    split at hh <;> contradiction
  unfold Intro __sr_introduces at h
  split at h <;> try contradiction
  · rcases ite_ok h with ⟨hh,h⟩|⟨_,h⟩
    · obtain ⟨h1,h2⟩ := eo_and_eq_true_both hh
      have e1 := support_eq_of_eo_eq_true _ _ h1
      have e2 := support_eq_of_eo_eq_true _ _ h2
      obtain ⟨h3,h4⟩ := eo_and_eq_true_both h
      obtain ⟨h5,h6⟩ := eo_and_eq_true_both h3
      obtain ⟨h7,h8⟩ := eo_and_eq_true_both h5
      obtain ⟨h9,h10⟩ := eo_and_eq_true_both h7
      obtain ⟨p,hp⟩ := eo_is_str_eq_true_string _ h9
      obtain ⟨v,hv⟩ := eo_is_str_eq_true_string _ h8
      obtain ⟨u,hu⟩ := eo_is_str_eq_true_string _ h6
      subst_vars
      exact ⟨_,v,_,rfl,rfl,fun e => neq_test h10 (congrArg Term.String e),
        by first | exact Or.inl rfl | exact Or.inr rfl, absent h4⟩
    · unfold __eo_l_1___sr_introduces at h
      split at h <;> try contradiction
      all_goals first | exact (bad _ _ _ _ h).elim | grind
  · unfold __eo_l_1___sr_introduces at h
    split at h <;> try contradiction
    · rcases ite_ok h with ⟨hh,h⟩|⟨_,h⟩
      · obtain ⟨h1,h2⟩ := eo_and_eq_true_both hh
        have e1 := support_eq_of_eo_eq_true _ _ h1
        have e2 := support_eq_of_eo_eq_true _ _ h2
        obtain ⟨h3,h4⟩ := eo_and_eq_true_both h
        obtain ⟨h5,h6⟩ := eo_and_eq_true_both h3
        obtain ⟨h7,h8⟩ := eo_and_eq_true_both h5
        obtain ⟨h9,h10⟩ := eo_and_eq_true_both h7
        obtain ⟨p,hp⟩ := eo_is_str_eq_true_string _ h9
        obtain ⟨v,hv⟩ := eo_is_str_eq_true_string _ h8
        obtain ⟨u,hu⟩ := eo_is_str_eq_true_string _ h6
        subst_vars
        exact ⟨_,v,_,rfl,rfl,fun e => neq_test h10 (congrArg Term.String e),
          by first | exact Or.inl rfl | exact Or.inr rfl, absent h4⟩
      · exact (bad _ _ _ _ h).elim
    · exact (bad _ _ _ _ h).elim

abbrev Exclude (x p a t : Term) := __eo_ite (__sr_introduces x p a t) yes
   (__eo_and (__eo_and (__eo_is_str p) (__eo_is_str t)) (__eo_is_neg (__eo_find t (__sr_image a x p))))

theorem excludes {m : SmtModel} (hm : model_wf m) {x p a t : Term}
    (ht : eo_has_bool_type (bin .str_contains x p))
    (hc : eval m (bin .str_contains x p) = .Boolean true)
    (he : eval m (equal a t) = .Boolean true)
    (h : Exclude x p a t = yes) : False := by
  rcases ite_ok h with ⟨hi,_⟩|⟨_,hf⟩
  · obtain ⟨s,v,u,rfl,rfl,ne,hv,hno⟩ := intro_shape hi
    obtain ⟨z,hz⟩ := string_value hm (contains_type ht)
    rw [contains_eval hz (lit_eval m _)] at hc
    have hs := SmtValue.Boolean.inj hc
    rcases hv with rfl|rfl
    · rw [← eq_seq (replaceAll_eval hz (lit_eval m _) (lit_eval m _)) (lit_eval m _) he] at hno
      exact hno (introduces _ _ _ (by simpa [vals,impl_native_string_to_values] using ne) hs)
    · rw [← eq_seq (replace_eval hz (lit_eval m _) (lit_eval m _)) (lit_eval m _) he] at hno
      apply hno
      have hidx : 0 ≤ native_seq_indexof (vals z) (vals s) 0 := of_decide_eq_true hs
      rw [native_seq_replace_eq_indexof,ite_eq_right (not_lt_of_ge hidx)]
      exact native_seq_contains_of_decomp _ _ _
  · obtain ⟨hp,hf⟩ := eo_and_eq_true_both hf
    obtain ⟨hs,ht'⟩ := eo_and_eq_true_both hp
    obtain ⟨s,rfl⟩ := eo_is_str_eq_true_string _ hs
    obtain ⟨u,rfl⟩ := eo_is_str_eq_true_string _ ht'
    obtain ⟨z,hz⟩ := string_value hm (contains_type ht)
    rw [contains_eval hz (lit_eval m _)] at hc
    generalize hi : __sr_image a x (.String s) = v at hf
    cases v <;> try contradiction
    obtain ⟨morph,hmap,ha⟩ := image_correct _ _ _ _ hi
    apply absent hf
    rw [← hmap,← eq_seq (ha _ _ hz) (lit_eval m _) he]
    exact preserves_contains morph _ _ (SmtValue.Boolean.inj hc)

end
end SR
