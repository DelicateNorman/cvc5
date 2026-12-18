import Cpc.Proofs.Rules.String_periodic
import Cpc.Proofs.Rules.String_residual
open Eo SmtEval Smtm
#print axioms cmd_step_string_periodic_properties
#print axioms cmd_step_string_residual_properties

-- Simultaneous, fully quantified statement, with exactly the generated hypotheses.
theorem string_extensions_sound (r : CRule)
    (hr : r = .string_periodic ∨ r = .string_residual)
    (M : SmtModel) (hM : model_wf M)
    (s : CState) (args : CArgList) (premises : CIndexList) :
    cmdTranslationOk (CCmd.step r args premises) →
    AllHaveBoolType (premiseTermList s premises) →
    __eo_typeof (__eo_cmd_step_proven s r args premises) = Term.Bool →
    StepRuleProperties M (premiseTermList s premises)
      (__eo_cmd_step_proven s r args premises) := by
  rcases hr with rfl | rfl
  · exact cmd_step_string_periodic_properties M hM s args premises
  · exact cmd_step_string_residual_properties M hM s args premises

#print axioms string_extensions_sound
