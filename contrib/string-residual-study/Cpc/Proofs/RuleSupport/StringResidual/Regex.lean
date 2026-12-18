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
public section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000
open Smtm SmtEval Eo RuleProofs Residual SR StrEqReplSupport StrReplaceAllSupport
namespace SR
noncomputable section

def Constrained (P : S → Prop) (r : SmtRegLan) :=
  ∀ x, native_string_valid x = true → RuleProofs.nativeListInRe x r = true → P x

theorem c_concat {P : S → Prop} {r t : SmtRegLan}
    (joinP : ∀ x y, P x → P y → P (x ++ y))
    (a : Constrained P r) (b : Constrained P t) :
    Constrained P (native_re_concat r t) := by
  intro x hv h
  obtain ⟨u,v,rfl,ha,hb⟩ := (RuleProofs.nativeListInRe_mk_concat_true_iff_exists_append _ _ _).mp h
  exact joinP u v (a _ (RuleProofs.native_string_valid_append_left _ _ hv) ha)
    (b _ (RuleProofs.native_string_valid_append_right _ _ hv) hb)

theorem c_star {P : S → Prop} {r : SmtRegLan} (hn : P [])
    (joinP : ∀ x y, P x → P y → P (x ++ y))
    (a : Constrained P r) : Constrained P (native_re_mult r) := by
  have hs : Constrained P (.star r) :=
    fun x hv h => star_ind P hn (fun u v hu ha => joinP u v (a _ hu ha)) x hv h
  have he : Constrained P .epsilon := by
    rintro (_|⟨c,cs⟩) _ h
    · exact hn
    · simp [RuleProofs.nativeListInRe,native_re_deriv,RuleProofs.nativeListInRe_empty] at h
  cases r <;> first | exact he | exact a | exact hs

abbrev central (w : S) (x : S) := Period (vals w) (vals x)
theorem append_central {w : S} (x y : S) (a : central w x) (b : central w y) :
    central w (x ++ y) := by
  simpa only [central,vals,impl_native_string_to_values,List.map_append] using join a b

theorem op_period (m : SmtModel) (w : S) (r : Term)
    (h : __sr_period r (.String w) = yes) :
    ∃ v, eval m r = .RegLan v ∧ Constrained (central w) v := by
  have hn : central w [] := by simp [central,Period,vals,impl_native_string_to_values]
  unfold __sr_period at h
  split at h <;> try contradiction
  · obtain ⟨v,hv,p⟩ := op_period m w _ h
    refine ⟨native_re_mult v,?_,c_star hn append_central p⟩
    unfold eval at *
    simp only [__eo_to_smt,__smtx_model_eval,hv,__smtx_model_eval_re_mult]
  · obtain ⟨v,hv,p⟩ := op_period m w _ h
    refine ⟨_,?_,c_concat append_central p (c_star hn append_central p)⟩
    unfold eval at *
    simp only [__eo_to_smt,__smtx_model_eval,hv,__smtx_model_eval_re_plus,
      __smtx_model_eval_re_concat,__smtx_model_eval_re_mult]
  · obtain ⟨hl,hr⟩ := eo_and_eq_true_both h
    obtain ⟨u,hu,pu⟩ := op_period m w _ hl
    obtain ⟨v,hv,pv⟩ := op_period m w _ hr
    refine ⟨native_re_union u v,?_,?_⟩
    · unfold eval at *
      simp only [__eo_to_smt,__smtx_model_eval,hu,hv,__smtx_model_eval_re_union]
    · intro x hx hg
      rw [RuleProofs.nativeListInRe_mk_union,Bool.or_eq_true] at hg
      exact hg.elim (pu x hx) (pv x hx)
  · obtain ⟨hl,hr⟩ := eo_and_eq_true_both h
    obtain ⟨u,hu,pu⟩ := op_period m w _ hl
    obtain ⟨v,hv,pv⟩ := op_period m w _ hr
    refine ⟨_,?_,c_concat append_central pu pv⟩
    unfold eval at *
    simp only [__eo_to_smt,__smtx_model_eval,hu,hv,__smtx_model_eval_re_concat]
  · exact ⟨.empty,by rfl,fun x _ g => by rw [RuleProofs.nativeListInRe_empty] at g; contradiction⟩
  · obtain ⟨hs,hw⟩ := eo_and_eq_true_both h
    obtain ⟨u,rfl⟩ := eo_is_str_eq_true_string _ hs
    have he : w ++ u = u ++ w := Term.String.inj (support_eq_of_eo_eq_true _ _ hw)
    refine ⟨lit u,?_,?_⟩
    · simp [eval,__eo_to_smt,__smtx_model_eval,__smtx_model_eval_str_to_re,native_pack_string,
        Smtm.native_unpack_pack_seq,lit,vals,impl_native_string_to_values]
    · intro x hv hx
      rw [literal_mem hv hx]
      simpa [central,Period,vals,impl_native_string_to_values] using congrArg vals he.symm
termination_by sizeOf r
decreasing_by all_goals subst_vars; simp <;> omega

theorem re_string {x r : Term} (h : eo_has_bool_type (bin .str_in_re x r)) : StringTerm x := by
  change __smtx_typeof (.str_in_re (__eo_to_smt x) (__eo_to_smt r)) = _ at h
  rw [__smtx_typeof] at h
  by_contra hn
  unfold StringTerm at hn
  simp [native_ite,native_Teq,hn] at h

theorem re_mem {m : SmtModel} {x r : Term} {s : S} {v : SmtRegLan}
    (hx : eval m x = seq (vals s)) (hr : eval m r = .RegLan v)
    (h : eval m (bin .str_in_re x r) = .Boolean true) :
    native_string_valid s = true ∧ RuleProofs.nativeListInRe s v = true := by
  change __smtx_model_eval m (.str_in_re (__eo_to_smt x) (__eo_to_smt r)) = _ at h
  unfold eval at hx hr
  rw [model_eval_str_in_re_eq,hx,hr] at h
  simp only [__smtx_model_eval_str_in_re,Smtm.native_unpack_pack_seq] at h
  have ht := SmtValue.Boolean.inj h
  rw [← native_str_in_re_eq_model,RuleProofs.native_str_in_re,Bool.and_eq_true] at ht
  exact ht

theorem from_re {m : SmtModel} (hm : model_wf m) {x r : Term} {w : S}
    (ht : eo_has_bool_type (bin .str_in_re x r)) (e : eval m (bin .str_in_re x r) = .Boolean true)
    (h : __sr_period r (.String w) = yes) :
    eval m (comm x (.String w)) = .Boolean true := by
  obtain ⟨s,hx⟩ := string_value hm (re_string ht)
  obtain ⟨v,hv,p⟩ := op_period m w _ h
  obtain ⟨hs,hr⟩ := re_mem hx hv e
  exact (comm_eval hx (lit_eval m w)).mpr (p s hs hr)

end
end SR
