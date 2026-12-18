module
public import Cpc.Proofs.RuleSupport.StringResidual.Basic
import all Cpc.Proofs.RuleSupport.StringResidual.Basic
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

def Gap (l : Term) (x y : W) := ∃ s : S, s ≠ [] ∧ Covers l s ∧ vals s ++ x = y
def Move (l r : Term) (u v : S) := ∀ x y : W,
  vals u ++ x = vals v ++ y → Gap l x y ∨ Gap r y x

theorem step_strings {l r a b : Term} (h : step a b l r = yes) :
    (∃ u, a = .String u) ∧ (∃ v, b = .String v) := by
  obtain ⟨ha,hb⟩ := eo_and_eq_true_both (eo_and_eq_true_both (eo_and_eq_true_both h).1).1
  exact ⟨eo_is_str_eq_true_string _ ha,eo_is_str_eq_true_string _ hb⟩

theorem advance {u v : S} {l r : Term} (hl : Shape l) (hr : Shape r)
    (h : step (.String u) (.String v) l r = yes) : Move l r u v := by
  obtain ⟨a,b⟩ := eo_and_eq_true_both h
  have ne : u ≠ v := fun e => neq_test (eo_and_eq_true_both a).2 (congrArg Term.String e)
  intro x y e
  have forward {s t : S} {z : Term} {a b : W} (hs : Shape z) (hnt : s ≠ t)
      (hp : t <+: s) (hm : __sr_member (tailOf (.String s) (.String t)) z = yes)
      (eq : vals s ++ a = vals t ++ b) : Gap z a b := by
    have lt := lt_of_le_of_ne hp.length_le (fun eq => hnt (hp.eq_of_length eq).symm)
    rw [cut lt] at hm
    have hn : s.drop t.length ≠ [] := List.length_pos_iff.mp (by simp [lt])
    refine ⟨_,hn, member_gap hs hn hm, List.append_cancel_left (as := vals t) ?_⟩
    rw [← List.append_assoc,← eq,show vals t ++ vals (s.drop t.length) = vals s by
      simpa [vals,impl_native_string_to_values] using congrArg vals (List.prefix_iff_eq_append.mp hp)]
  rcases ite_ok b with ⟨ht,hg⟩|⟨hf,b⟩
  · exact Or.inl (forward hl ne (pref.mp ht) hg e)
  rcases ite_ok b with ⟨ht,hg⟩|⟨hf',_⟩
  · exact Or.inr (forward hr ne.symm (pref.mp ht) hg e.symm)
  have trans {s t : S} (h : vals s <+: vals t) : s <+: t := by
    rw [List.prefix_iff_eq_take] at *
    apply valinj
    simpa [vals,impl_native_string_to_values,List.map_take] using h
  rcases List.prefix_or_prefix_of_prefix (List.prefix_append (vals u) x)
      (e.symm ▸ List.prefix_append (vals v) y : vals v <+: vals u ++ x) with p|p
  · rw [pref.mpr (trans p)] at hf'; contradiction
  · rw [pref.mpr (trans p)] at hf; contradiction

theorem shape_added {z f t : Term} (old : Shape z)
    (he : __eo_mk_apply (__eo_mk_apply (.UOp .re_union) f) z = t)
    (hn : t ≠ .Stuck) :
    ∃ h, f = h ∧ t = bin .re_union h z ∧ h ≠ .Stuck := by
  have ok := he.symm ▸ hn
  have hx := eo_mk_apply_fun_ne_stuck_of_ne _ _ ok
  rw [eo_mk_apply_apply_eq_of_ne_stuck _ _ ok, eo_mk_apply_apply_eq_of_ne_stuck _ _ hx] at he
  exact ⟨_,rfl,he.symm,eo_mk_apply_arg_ne_stuck_of_ne _ _ hx⟩

theorem head_one {a b : Term} (h : __eo_and (prefixTest b a)
    (__eo_gt (__eo_len a) (__eo_len b)) = yes) :
    ∃ c, strHead (tailOf a b) = .String [c] := by
  obtain ⟨hp,hg⟩ := eo_and_eq_true_both h
  obtain ⟨hb,ha⟩ := eo_and_eq_true_both (eo_and_eq_true_both hp).1
  obtain ⟨u,rfl⟩ := eo_is_str_eq_true_string _ ha
  obtain ⟨v,rfl⟩ := eo_is_str_eq_true_string _ hb
  have lt : v.length < u.length := by
    simpa [__eo_gt,__eo_len,native_zlt,native_str_len,yes] using hg
  rw [cut lt]
  have hn : u.drop v.length ≠ [] := List.length_pos_iff.mp (by simp [lt])
  match hh : u.drop v.length with
  | [] => contradiction
  | c :: cs =>
    refine ⟨c,?_⟩
    simp [strHead,__eo_extract,native_str_substr,native_zplus,native_zneg,native_str_len]

theorem cover_shape (d x a b : Term) (hn : __sr_cover d x a b ≠ .Stuck) :
    Shape (__sr_cover d x a b) := by
  generalize he : __sr_cover d x a b = z at *
  unfold __sr_cover at he
  split at he <;> try exact (hn he.symm).elim
  · subst z; exact Shape.nil
  · dsimp only at he
    rcases ite_out hn he with ⟨hp,hg⟩|⟨_,ht⟩
    · have ok := hg.symm ▸ hn
      have ih := cover_shape _ _ _ _ (eo_mk_apply_arg_ne_stuck_of_ne _ _ ok)
      obtain ⟨w,hw,hz,hnw⟩ := shape_added ih hg hn
      rw [hz]
      rcases ite_out hnw hw with ⟨_,hr⟩|⟨_,hl⟩
      · have n := hr.symm ▸ hnw
        rw [eo_mk_apply_apply_eq_of_ne_stuck _ _ n,eo_mk_apply_apply_eq_of_ne_stuck _ _
          (eo_mk_apply_arg_ne_stuck_of_ne _ _ n)] at hr
        obtain ⟨c,hc⟩ := head_one hp
        rw [← hr]
        exact (by unfold strHead tailOf at hc; rw [hc]; exact Shape.run c ih)
      · rw [eo_mk_apply_apply_eq_of_ne_stuck _ _ (hl.symm ▸ hnw)] at hl
        rw [← hl]; exact Shape.exact _ ih
    · rw [← ht]; exact cover_shape _ _ _ _ (ht.symm ▸ hn)
termination_by sizeOf d
decreasing_by all_goals subst_vars; simp

end
end SR
