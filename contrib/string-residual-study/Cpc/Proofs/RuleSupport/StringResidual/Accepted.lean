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
public import Cpc.Proofs.RuleSupport.StringResidual.Closed
import all Cpc.Proofs.RuleSupport.StringResidual.Closed
public import Cpc.Proofs.RuleSupport.StringResidual.Deletion
import all Cpc.Proofs.RuleSupport.StringResidual.Deletion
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
import all Cpc.CmdTranslation
import all Cpc.TranslationChecks
public section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000
open Smtm SmtEval Eo RuleProofs Residual SR StrEqReplSupport StrReplaceAllSupport
namespace SR
noncomputable section

def Accepted (m : SmtModel) (ps g : Term) :=
  eo_has_bool_type g ∧ (Prem m ps → eval m g = .Boolean true)

theorem failed {m : SmtModel} {ps : Term} (h : Prem m ps → False) :
    Accepted m ps (.Boolean false) := ⟨by rfl, fun p => (h p).elim⟩

theorem four_eq {a b c d e f g h : Term}
    (t : __eo_and (__eo_and (__eo_and (__eo_eq a b) (__eo_eq c d)) (__eo_eq e f)) (__eo_eq g h) = yes) :
    b = a ∧ d = c ∧ f = e ∧ h = g := by
  obtain ⟨q,t4⟩ := eo_and_eq_true_both t
  obtain ⟨r,t3⟩ := eo_and_eq_true_both q
  obtain ⟨t1,t2⟩ := eo_and_eq_true_both r
  exact ⟨support_eq_of_eo_eq_true _ _ t1,support_eq_of_eo_eq_true _ _ t2,
     support_eq_of_eo_eq_true _ _ t3,support_eq_of_eo_eq_true _ _ t4⟩

theorem arm6 {m : SmtModel} (hm : model_wf m) {ps x g : Term}
    (h : __eo_l_6___sr_accept ps x g = yes) : Accepted m ps g := by
  unfold __eo_l_6___sr_accept at h
  split at h <;> try solve | cases h
  obtain ⟨hs,hr⟩ := req_out (by simp [yes]) h
  obtain ⟨rfl,rfl,rfl,rfl⟩ := four_eq hs
  obtain ⟨ha,hb⟩ := eo_and_eq_true_both hr
  obtain ⟨hc,hd⟩ := eo_and_eq_true_both ha
  obtain ⟨hp,ht⟩ := eo_and_eq_true_both hc
  obtain ⟨p,rfl⟩ := eo_is_str_eq_true_string _ hp
  obtain ⟨t,rfl⟩ := eo_is_str_eq_true_string _ ht
  have ne : p ≠ t := fun e => neq_test hd (congrArg Term.String e)
  have hl := support_eq_of_eo_eq_true _ _ hb
  simp [__eo_len,native_str_len] at hl
  apply failed
  intro pre
  obtain ⟨ty,ev,_⟩ := unpack pre
  exact offset hm ne hl.symm ty ev

theorem arm5 {m : SmtModel} (hm : model_wf m) {ps x g : Term}
    (h : __eo_l_5___sr_accept ps x g = yes) : Accepted m ps g := by
  unfold __eo_l_5___sr_accept at h
  split at h <;> try solve | cases h
  · rcases ite_ok h with ⟨hs,hg⟩|⟨_,ht⟩
    · apply failed
      intro pre
      obtain ⟨t1,e1,tail⟩ := unpack pre
      obtain ⟨t2,e2,_⟩ := unpack tail
      exact pcp hm t2 e2 e1 hg
    · exact arm6 hm ht
  · exact arm6 hm h

theorem arm4 {m : SmtModel} (hm : model_wf m) {ps x g : Term}
    (h : __eo_l_4___sr_accept ps x g = yes) : Accepted m ps g := by
  unfold __eo_l_4___sr_accept at h
  split at h <;> try solve | cases h
  · rcases ite_ok h with ⟨hs,hg⟩|⟨_,ht⟩
    · apply failed
      intro pre
      obtain ⟨t1,e1,tail⟩ := unpack pre
      obtain ⟨t2,e2,_⟩ := unpack tail
      exact pcp hm t1 e1 e2 hg
    · exact arm5 hm ht
  · exact arm5 hm h

theorem arm3 {m : SmtModel} (hm : model_wf m) {ps x g : Term}
    (h : __eo_l_3___sr_accept ps x g = yes) : Accepted m ps g := by
  unfold __eo_l_3___sr_accept at h
  split at h <;> try solve | cases h
  · rcases ite_ok h with ⟨hs,hg⟩|⟨_,ht⟩
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := four_eq hs
      obtain ⟨hp,hf⟩ := eo_and_eq_true_both hg
      obtain ⟨ha,hb⟩ := eo_and_eq_true_both hp
      obtain ⟨p,rfl⟩ := eo_is_str_eq_true_string _ ha
      have ne : p ≠ [] := by intro e; subst p; contradiction
      apply failed
      intro pre
      obtain ⟨ty,ev,_⟩ := unpack pre
      exact deletion hm ne (support_eq_of_eo_eq_true _ _ hf).symm ty ev
    · exact arm4 hm ht
  · exact arm4 hm h

theorem arm2 {m : SmtModel} (hm : model_wf m) {ps x g : Term}
    (h : __eo_l_2___sr_accept ps x g = yes) : Accepted m ps g := by
  unfold __eo_l_2___sr_accept at h
  split at h <;> try solve | cases h
  · rcases ite_ok h with ⟨hs,hg⟩|⟨_,ht⟩
    · apply failed
      intro pre
      obtain ⟨t1,e1,tail⟩ := unpack pre
      obtain ⟨t2,e2,_⟩ := unpack tail
      exact excludes hm t2 e2 e1 hg
    · exact arm3 hm ht
  · exact arm3 hm h

theorem arm1 {m : SmtModel} (hm : model_wf m) {ps x g : Term}
    (h : __eo_l_1___sr_accept ps x g = yes) : Accepted m ps g := by
  unfold __eo_l_1___sr_accept at h
  split at h <;> try solve | cases h
  · rcases ite_ok h with ⟨hs,hg⟩|⟨_,ht⟩
    · apply failed
      intro pre
      obtain ⟨t1,e1,tail⟩ := unpack pre
      obtain ⟨t2,e2,_⟩ := unpack tail
      exact excludes hm t1 e1 e2 hg
    · exact arm2 hm ht
  · exact arm2 hm h

theorem accept_sound {m : SmtModel} (hm : model_wf m) {ps x g : Term}
    (tr : eo_has_smt_translation g) (h : __sr_accept ps x g = yes) : Accepted m ps g := by
  unfold __sr_accept at h
  split at h <;> try solve | cases h
  · rcases ite_ok h with ⟨he,hg⟩|⟨_,ht⟩
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := four_eq he
      obtain ⟨hs,hp⟩ := eo_and_eq_true_both hg
      obtain ⟨u,rfl⟩ := eo_is_str_eq_true_string _ hs
      constructor
      · unfold eo_has_smt_translation at tr
        unfold eo_has_bool_type
        rw [__eo_to_smt,__smtx_typeof] at tr ⊢
        unfold __smtx_typeof_eq __smtx_typeof_guard native_ite at tr ⊢
        split at tr <;> try contradiction
        split at tr <;> try contradiction
        simp_all only [ite_true,ite_false]; rfl
      · intro pre
        obtain ⟨ty,ev,_⟩ := unpack pre
        exact from_re hm ty ev hp
    · exact arm1 hm ht
  · exact arm1 hm h

theorem residual_prog {m : SmtModel} (hm : model_wf m) {ps : List Term}
    (ht : AllHaveBoolType ps) (x g : Term) (tr : eo_has_smt_translation g)
    (h : __eo_prog_string_residual x g (.pf (premiseAndFormulaList ps)) ≠ .Stuck) :
    StepRuleProperties m ps (__eo_prog_string_residual x g (.pf (premiseAndFormulaList ps))) := by
  unfold __eo_prog_string_residual at h ⊢
  split at h <;> try contradiction
  rename_i heq
  cases heq
  rw [eo_requires_result_eq _ _ _ h]
  obtain ⟨ty,sem⟩ := accept_sound hm tr (eo_requires_args_eq h)
  exact ⟨fun e => eo_interprets_of_bool_eval _ _ _ ty (sem ⟨ps,rfl,ht,e.true_here⟩),tr⟩

theorem translated_goal (x g : Term) (is : CIndexList)
    (h : cmdTranslationOk (.step .string_residual (.cons x (.cons g .nil)) is)) :
    eo_has_smt_translation g := by
  change native_ite (__eo_translatable_term x) (__eo_translatable_term g) false = true at h
  intro he
  simp [native_ite,__eo_translatable_term,he,__eo_translatable_smt_type] at h

end
end SR
