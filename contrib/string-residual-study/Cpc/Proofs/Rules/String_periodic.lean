module

public import Cpc.Proofs.RuleSupport.StringPeriodic
import all Cpc.Proofs.RuleSupport.StringPeriodic

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000


public theorem cmd_step_string_periodic_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.string_periodic args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.string_periodic args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.string_periodic args premises) :=
by
  intro _ ht hb
  have hn := term_ne_stuck_of_typeof_bool hb
  cases args with
  | nil => contradiction
  | cons w more =>
    cases more with
    | cons => contradiction
    | nil =>
      change StepRuleProperties M _ (__eo_prog_string_periodic w
        (.pf (__eo_mk_premise_list (.UOp .and) premises s)))
      change __eo_prog_string_periodic w (.pf (__eo_mk_premise_list (.UOp .and) premises s)) ≠ .Stuck at hn
      rw [mk_premise_list_and_eq_premiseAndFormulaList] at hn ⊢
      exact SR.periodic_prog hM ht w hn
