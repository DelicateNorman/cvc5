module

public import Cpc.Proofs.RuleSupport.StringResidualWords
import all Cpc.Proofs.RuleSupport.StringResidualWords

public section
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false

open Smtm SmtEval Eo RuleProofs Residual
namespace SR
noncomputable section

abbrev yes := Term.Boolean true
abbrev no := Term.Boolean false
theorem good {t : Term} (h : t = yes) : t ≠ .Stuck := by rw [h]; simp [yes]

def mass (wt : Term → Nat) : Term → Nat
  | .Apply (.Apply _ x) y => wt x + mass wt y
  | _ => 0

theorem erased (wt : Term → Nat) (s t : Term)
    (h : __eo_list_erase_rec s t ≠ .Stuck) :
    __eo_list_erase_rec s t = s ∨
      mass wt s = wt t + mass wt (__eo_list_erase_rec s t) := by
  generalize eg : __eo_list_erase_rec s t = z at *
  unfold __eo_list_erase_rec at eg
  split at eg
  · exact False.elim (h eg.symm)
  · exact False.elim (h eg.symm)
  · rename_i f x y ht
    by_cases e : x = t
    · subst x
      rw [eo_eq_self_of_ne_stuck _ ht] at eg
      change y = z at eg
      subst z
      exact Or.inr (by rw [mass])
    · have hx : x ≠ .Stuck := by
        rintro rfl
        exact h eg.symm
      rw [eo_eq_eq_false_of_distinct e hx ht] at eg
      change __eo_mk_apply (f.Apply x) (__eo_list_erase_rec y t) = z at eg
      have ha := eg.symm ▸ h
      have hy := eo_mk_apply_arg_ne_stuck_of_ne _ _ ha
      rw [eo_mk_apply_apply_eq_of_ne_stuck _ _ ha] at eg
      subst z
      rcases erased wt y t hy with he|he
      · left; rw [he]
      · right; rw [mass,mass,he]; omega
  · exact Or.inl eg.symm
termination_by sizeOf s
decreasing_by subst_vars; simp

theorem included (wt : Term → Nat) (a b flag : Term)
    (h : __eo_list_minclude_rec a b flag = yes) :
    flag = yes ∧ a ≠ .Stuck ∧ b ≠ .Stuck ∧ mass wt b ≤ mass wt a := by
  unfold __eo_list_minclude_rec at h
  split at h <;> try solve | contradiction | simp [yes] at h
  · rename_i x z ha
    obtain ⟨hf,he,_,hl⟩ := included wt _ _ _ h
    have ne : __eo_list_erase_rec a x ≠ a := by
      intro e
      rw [e,eo_eq_self_of_ne_stuck _ ha] at hf
      contradiction
    have hw := (erased wt a x he).resolve_left ne
    refine ⟨rfl,ha,by simp,?_⟩
    rw [mass,hw]; exact Nat.add_le_add_left hl _
  · exact ⟨rfl,by assumption,by simp, Nat.zero_le _⟩
termination_by sizeOf b
decreasing_by subst_vars; simp

theorem weight_elements (wt : Term → Nat) (s : Term)
    (h : __eo_get_elements_rec s ≠ .Stuck) :
    mass wt (__eo_get_elements_rec s) = mass wt s := by
  generalize he : __eo_get_elements_rec s = t at *
  unfold __eo_get_elements_rec at he
  split at he
  · exact False.elim (h he.symm)
  · rename_i f x y
    have ha := he.symm ▸ h
    rw [eo_mk_apply_apply_eq_of_ne_stuck _ _ ha] at he
    subst t
    rw [mass,mass,weight_elements wt y (eo_mk_apply_arg_ne_stuck_of_ne _ _ ha)]
  · subst t
    conv => rhs; unfold mass
    split <;> first | rfl | grind
termination_by sizeOf s
decreasing_by subst_vars; simp

theorem weight_incl (wt : Term → Nat) {f t s : Term}
    (h : __eo_list_minclude f t s = yes) :
    mass wt s ≤ mass wt t ∧ __eo_get_nil_rec f t ≠ .Stuck ∧
    __eo_get_nil_rec f s = __eo_get_nil_rec f t := by
  have he := support_eq_of_eo_eq_true _ _ (eo_list_minclude_nil_eq_of_ne_stuck (good h))
  rw [eo_list_minclude_eq_of_eq_true h] at h
  obtain ⟨_,ht,hs,hl⟩ := included wt _ _ _ h
  rw [eo_requires_result_eq _ _ _ ht,eo_requires_result_eq _ _ _ hs,
      weight_elements wt _ (eo_requires_result_ne_stuck ht),
      weight_elements wt _ (eo_requires_result_ne_stuck hs)] at hl
  exact ⟨hl, eo_get_nil_rec_ne_stuck_of_is_list _ _ (eo_requires_args_eq ht), he⟩

def width (m : SmtModel) (t : Term) : Nat :=
  match eval m t with
  | .Seq s => (native_unpack_seq s).length
  | _ => 0

theorem width_eval {m : SmtModel} {t : Term} {u : W} (h : eval m t = seq u) :
    width m t = u.length := by simp [width,h,seq,Smtm.native_unpack_pack_seq]

abbrev plusOp := Term.UOp UserOp.str_concat
theorem normal_length (m : SmtModel) (t : Term)
    (hn : __eo_get_nil_rec plusOp t ≠ .Stuck)
    (ev : ∃ x, eval m t = .Seq x) :
    width m t = mass (width m) t + width m (__eo_get_nil_rec plusOp t) := by
  generalize hg : __eo_get_nil_rec plusOp t = z at *
  unfold __eo_get_nil_rec at hg
  split at hg <;> try contradiction
  · exact (hn hg.symm).elim
  · rename_i g x y hno
    have ok := hg.symm ▸ hn
    have eq := eo_requires_args_eq ok
    subst g
    rw [eo_requires_result_eq _ _ _ ok] at hg
    obtain ⟨v,hv⟩ := ev
    change __smtx_model_eval m (.str_concat (__eo_to_smt x) (__eo_to_smt y)) = _ at hv
    rw [__smtx_model_eval] at hv
    unfold __smtx_model_eval_str_concat at hv
    split at hv <;> try contradiction
    rename_i sx sy hx hy
    have eq : width m (cat x y) = width m x + width m y := by
      change (match __smtx_model_eval m (.str_concat (__eo_to_smt x) (__eo_to_smt y)) with
        | .Seq s => (native_unpack_seq s).length | _ => 0) = _
      rw [__smtx_model_eval,hx,hy]
      simp [width,eval,hx,hy,__smtx_model_eval_str_concat,native_seq_concat,Smtm.native_unpack_pack_seq]
    subst z
    change width m (cat x y) = _
    rw [eq,mass,normal_length m y hn ⟨sy,hy⟩,Nat.add_assoc]
  · have ok := hg.symm ▸ hn
    rw [eo_requires_result_eq _ _ _ ok] at hg
    subst z
    unfold mass
    split <;> grind

termination_by sizeOf t
decreasing_by subst_vars; simp

theorem compare_width {m : SmtModel} {s t : Term} {u v : W}
    (a : __eo_list_minclude plusOp t s = yes)
    (b : eval m s = seq u) (c : eval m t = seq v) :
    u.length ≤ v.length := by
  obtain ⟨hw,hn,he⟩ := weight_incl (width m) a
  rw [← width_eval b,← width_eval c, normal_length m t hn ⟨_,c⟩,
    normal_length m s (he.symm ▸ hn) ⟨_,b⟩,he]
  omega
end
end SR

open Smtm SmtEval Eo RuleProofs Residual
namespace SR
noncomputable section

theorem ite_ok {a b c : Term} (h : __eo_ite a b c = yes) :
    (a = yes ∧ b = yes) ∨ (a = no ∧ c = yes) := by
  unfold __eo_ite native_ite at h
  simp only [native_teq,decide_eq_true_eq] at h
  split at h
  · left; exact ⟨by assumption,h⟩
  · split at h
    · right; exact ⟨by assumption,h⟩
    · contradiction

theorem find_mem {x : Term} (ps : List Term) (i : Term)
    (h : __eo_not (__eo_is_neg (__eo_list_find_rec (premiseAndFormulaList ps) x i)) = yes) :
    x ∈ ps := by
  induction ps generalizing i with
  | nil =>
    unfold premiseAndFormulaList __eo_list_find_rec at h
    split at h <;> contradiction
  | cons p ps ih =>
    rw [List.mem_cons]
    have hx : x ≠ .Stuck := by rintro rfl; rw [premiseAndFormulaList] at h; unfold __eo_list_find_rec at h; contradiction
    have hi : i ≠ .Stuck := by rintro rfl; rw [premiseAndFormulaList] at h; unfold __eo_list_find_rec at h; split at h <;> contradiction
    rw [premiseAndFormulaList, __eo_list_find_rec.eq_4] at h <;> try assumption
    by_cases e : p = x
    · exact Or.inl e.symm
    · have np : p ≠ .Stuck := by
        intro f; rw [f] at h; contradiction
      rw [eo_eq_eq_false_of_distinct e np (by assumption)] at h
      exact Or.inr (ih (__eo_add i (.Numeral 1)) h)

theorem comm_type {x w : Term} (h : eo_has_bool_type (comm x w)) : StringTerm x := by
  have nt : __smtx_typeof (__eo_to_smt (pair x w)) ≠ .None := by
    change __smtx_typeof (.eq (__eo_to_smt (pair x w)) (__eo_to_smt (pair w x))) = _ at h
    intro ne
    rw [__smtx_typeof,ne] at h
    contradiction
  obtain ⟨t,tx,tw⟩ := str_concat_args_of_non_none x (cat w (.String [])) nt
  have he := (str_concat_args_of_seq_type w (.String []) t tw).2
  have eq : SmtType.Seq .Char = .Seq t := he
  rw [← eq] at tx
  exact tx

theorem factor_eval {m : SmtModel} (hm : model_wf m) (w : S)
    (ps : List Term) (ht : AllHaveBoolType ps) (hp : AllInterpretedTrue m ps)
    (s : Term) (h : __sr_factors s (.String w) (premiseAndFormulaList ps) = yes) :
    ∃ x, eval m s = seq x ∧ Period (vals w) x := by
  have ne : premiseAndFormulaList ps ≠ .Stuck := by cases ps <;> simp [premiseAndFormulaList]
  unfold __sr_factors at h
  split at h <;> try contradiction
  · exact ⟨[],lit_eval m [],by simp [Period]⟩
  · rename_i x y _ _
    obtain ⟨a,b⟩ := eo_and_eq_true_both h
    obtain ⟨u,eu,pu⟩ := factor_eval hm w ps ht hp x a
    obtain ⟨v,ev,pv⟩ := factor_eval hm w ps ht hp y b
    exact ⟨_,cat_eval eu ev,join pu pv⟩
  · rename_i x _ _ _ _ _ _ _ _
    rcases ite_ok h with ⟨hs,hw⟩|⟨_,hf⟩
    · obtain ⟨u,rfl⟩ := eo_is_str_eq_true_string _ hs
      have he : w ++ u = u ++ w := Term.String.inj (support_eq_of_eo_eq_true _ _ hw)
      refine ⟨_,lit_eval m _,?_⟩
      simpa [Period,vals,impl_native_string_to_values] using congrArg vals he.symm
    · have hb : comm x (.String w) ∈ ps := by
        apply find_mem ps (.Numeral 0)
        rw [__eo_list_find,premiseAndFormulaList_is_and_list] at hf
        exact hf
      obtain ⟨xv,hx⟩ := string_value hm (comm_type (ht _ hb))
      exact ⟨_,hx,(comm_eval hx (lit_eval m w)).mp (truth (hp _ hb))⟩
termination_by sizeOf s
decreasing_by all_goals subst_vars; simp <;> omega
end
end SR

open Smtm SmtEval Eo RuleProofs Residual
namespace SR
noncomputable section


def Prem (m : SmtModel) (p : Term) :=
  ∃ ts, p = premiseAndFormulaList ts ∧ AllHaveBoolType ts ∧ AllInterpretedTrue m ts

theorem unpack {m : SmtModel} {x ps : Term} (h : Prem m (bin .and x ps)) :
    eo_has_bool_type x ∧ eval m x = .Boolean true ∧ Prem m ps := by
  obtain ⟨_|⟨a,ts⟩,he,ht,hp⟩ := h
  · contradiction
  simp only [bin,premiseAndFormulaList,Term.Apply.injEq, true_and] at he
  obtain ⟨rfl,rfl⟩ := he
  exact ⟨ht x (by simp),truth (hp _ (by simp)),ts,rfl,
    fun z hz => ht z (by simp [hz]),fun z hz => hp z (by simp [hz])⟩

abbrev inside (s t p w : Term) :=
  __eo_and (__eo_and (__sr_factors s w p) (__sr_factors t w p))
    (__eo_list_minclude plusOp t s)

theorem comparable {m : SmtModel} (hm : model_wf m) {s t ps : Term} {w : S}
    (p : Prem m ps) (h : inside s t ps (.String w) = yes) :
    ∃ x y, eval m s = seq x ∧ eval m t = seq y ∧
      Period (vals w) x ∧ Period (vals w) y ∧ x.length ≤ y.length := by
  obtain ⟨ts,rfl,ht,hp⟩ := p
  obtain ⟨e,hi⟩ := eo_and_eq_true_both h
  obtain ⟨a,b⟩ := eo_and_eq_true_both e
  obtain ⟨x,hx,px⟩ := factor_eval hm _ _ ht hp _ a
  obtain ⟨y,hy,py⟩ := factor_eval hm _ _ ht hp _ b
  exact ⟨_,_,hx,hy,px,py,compare_width hi hx hy⟩

theorem equivalent {m : SmtModel} (hm : model_wf m) {s t ps : Term} {w : S}
    (hw : vals w ≠ []) (p : Prem m ps)
    (h : __eo_and (inside s t ps (.String w)) (inside t s ps (.String w)) = yes) :
    ∃ x, eval m s = seq x ∧ eval m t = seq x := by
  obtain ⟨a,b⟩ := eo_and_eq_true_both h
  obtain ⟨x,y,hx,hy,px,py,le⟩ := comparable hm p a
  have ge := compare_width (eo_and_eq_true_both b).2 hy hx
  rw [common_eq hw px py (Nat.le_antisymm le ge)] at hx
  exact ⟨y,hx,hy⟩

theorem cmp_false {m : SmtModel} (hm : model_wf m) {ps : Term} {w : S}
    (hw : vals w ≠ []) (p : Prem m ps) (h : __sr_cmp ps (.String w) = yes) : False := by
  unfold __sr_cmp at h
  split at h <;> try contradiction
  · obtain ⟨_,e,tail⟩ := unpack p
    obtain ⟨x,hx,hy⟩ := equivalent hm hw tail h
    exact neg_false e (same hx hy)
  · obtain ⟨_,e,tail⟩ := unpack p
    obtain ⟨x,hx,hy⟩ := equivalent hm hw tail h
    exact diff hx hy e
  · obtain ⟨_,e,tail⟩ := unpack p
    obtain ⟨x,y,hx,hy,px,py,hl⟩ := comparable hm tail h
    apply neg_false e
    rw [contains_eval hy hx,common_contains hw px py hl]
  · obtain ⟨_,e,tail⟩ := unpack p
    obtain ⟨x,y,hx,hy,px,py,hl⟩ := comparable hm tail h
    apply neg_false e
    rw [pre_eval hx hy hl,decide_eq_true (List.prefix_iff_eq_take.mp (common_prefix hw px py hl))]
  · obtain ⟨_,e,tail⟩ := unpack p
    obtain ⟨x,y,hx,hy,px,py,hl⟩ := comparable hm tail h
    apply neg_false e
    rw [suffix_eval hx hy hl,decide_eq_true (List.suffix_iff_eq_drop.mp (common_suffix hw px py hl))]

theorem periodic_prog {m : SmtModel} (hm : model_wf m) {ps : List Term}
    (ht : AllHaveBoolType ps) (w : Term)
    (h : __eo_prog_string_periodic w (.pf (premiseAndFormulaList ps)) ≠ .Stuck) :
    StepRuleProperties m ps (__eo_prog_string_periodic w (.pf (premiseAndFormulaList ps))) := by
  unfold __eo_prog_string_periodic at h ⊢
  split at h <;> try contradiction
  rename_i heq
  cases heq
  obtain ⟨u,rfl⟩ := eo_is_str_eq_true_string _ (eo_requires_args_eq h)
  have h2 := eo_requires_result_ne_stuck h
  have h3 := eo_requires_result_ne_stuck h2
  have hw : vals u ≠ [] := by
    intro he
    have hu : u = [] := by simpa [vals, impl_native_string_to_values] using he
    subst u
    have bad := eo_requires_args_eq h2
    contradiction
  rw [eo_requires_result_eq _ _ _ h,eo_requires_result_eq _ _ _ h2,eo_requires_result_eq _ _ _ h3]
  exact refute (fun e => cmp_false hm hw ⟨ps,rfl,ht,e.true_here⟩ (eo_requires_args_eq h3))
end
end SR
