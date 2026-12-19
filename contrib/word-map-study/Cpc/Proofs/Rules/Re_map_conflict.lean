module

public import Cpc.Proofs.RuleSupport.ReMapConflict
import all Cpc.Proofs.RuleSupport.ReMapConflict

open Eo
open SmtEval
open Smtm

set_option linter.unusedVariables false
set_option maxHeartbeats 10000000


public theorem cmd_step_re_map_conflict_properties
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
  cmdTranslationOk (CCmd.step CRule.re_map_conflict args premises) ->
  AllHaveBoolType (premiseTermList s premises) ->
  __eo_typeof (__eo_cmd_step_proven s CRule.re_map_conflict args premises) = Term.Bool ->
  StepRuleProperties M (premiseTermList s premises)
    (__eo_cmd_step_proven s CRule.re_map_conflict args premises) :=
by
  intro _ ht hb
  have hn := term_ne_stuck_of_typeof_bool hb
  cases args with
  | nil => contradiction
  | cons a0 args =>
  cases args with
  | nil => contradiction
  | cons a1 args =>
  cases args with
  | nil => contradiction
  | cons a2 args =>
  cases args with
  | nil => contradiction
  | cons a3 args =>
  cases args with
  | nil => contradiction
  | cons a4 args =>
  cases args with
  | nil => contradiction
  | cons a5 args =>
  cases args with
  | nil => contradiction
  | cons a6 args =>
  cases args with
  | nil => contradiction
  | cons a7 args =>
  cases args with
  | nil => contradiction
  | cons a8 args =>
  cases args with
  | nil => contradiction
  | cons a9 args =>
  cases args with
  | cons => contradiction
  | nil =>
    cases premises with
    | nil => contradiction
    | cons n1 rest =>
      cases rest with
      | nil => contradiction
      | cons n2 more =>
        cases more with
        | cons => contradiction
        | nil =>
          exact MapConflict.map_rule hM a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 ht hn
