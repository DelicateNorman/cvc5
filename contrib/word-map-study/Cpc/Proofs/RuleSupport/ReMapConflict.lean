module
public import Cpc.Proofs.RuleSupport.MapStep
import all Cpc.Proofs.RuleSupport.MapStep
import all Cpc.Logos
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringCase
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringReverse
import all Cpc.Proofs.RuleSupport.StrInReEvalSupport
import all Cpc.SmtEval

public section
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open Smtm SmtEval Eo RuleProofs EvaluateProofInternal
namespace MapConflict
noncomputable section


def orient (back : Bool) (w : S) := if back then w.reverse else w
abbrev orientTerm (back : Bool) (a : Term) :=
  __eo_ite (.Boolean back) (__eo_ite (__eo_is_str a)
    (__str_nary_elim (__str_collect (__eo_list_rev (.UOp .str_concat) (flat a))))
    (__eo_mk_apply (.UOp .str_rev) a)) a

theorem orient_correct {back : Bool} {u : S}
    (hn : orientTerm back (.String u) ≠ .Stuck) :
    orientTerm back (.String u) = .String (orient back u) := by
  have tt (a b : Term) : __eo_ite (.Boolean true) a b = a := rfl
  have ff (a b : Term) : __eo_ite (.Boolean false) a b = b := rfl
  unfold orientTerm at hn ⊢
  cases back
  · rw [ff]; rfl
  · rw [tt] at hn ⊢
    exact str_rev_result_string (s:=u) hn

theorem covers_defined {l r : Machine} {a b : Term}
    (h : covers l r a b = yes) : a ≠ .Stuck ∧ b ≠ .Stuck := by
  obtain ⟨h1,h2⟩ := eo_and_eq_true_both h
  constructor
  · rintro rfl
    rcases or_true h1 with hn|hn
    · contradiction
    · have he := (eo_and_eq_true_both hn).1
      contradiction
  · rintro rfl
    rcases or_true h2 with hn|hn
    · contradiction
    · have he := (eo_and_eq_true_both hn).1
      contradiction

def Good (l r : Machine) (x a b : Term) (back : Bool) (s : S) :=
  ∃ u v, imageFn x a (vals s) = vals u ∧ imageFn x b (vals s) = vals v ∧
    Stable l r (orient back u) (orient back v) ∧ Safe l r (orient back u) (orient back v)
def Tile (l r : Machine) (x a b : Term) (back : Bool) (m : SmtModel) (z : W) (s : S) :=
  let f := imageFn x a
  let g := imageFn x b
  Morph f ∧ Morph g ∧ eval m a = seq (f z) ∧ eval m b = seq (g z) ∧ Good l r x a b back s

abbrev closedCheck (l r : Machine) (x a b : Term) (back : Bool) (d ss : Term) :=
  __wm_closed x a b (.Boolean back) (.String l.p) (.String l.k)
    (.String l.l) (.String l.h) (.String l.f) (.String r.l) (.String r.h) (.String r.f) d ss

theorem closed {m : SmtModel} {x a b : Term} {l r : Machine} {back : Bool} {z : W}
    (hx : eval m x = seq z) (ep : r.p = l.p) (ek : r.k = l.k)
    (nl : ¬ l.ok []) (nr : ¬ r.ok []) (d ss : Term)
    (h : closedCheck l r x a b back d ss = yes) :
    ∃ re, eval m d = .RegLan re ∧ Constrained (Tile l r x a b back m z) re := by
  unfold closedCheck __wm_closed at h
  split at h <;> try solve | cases h
  · exact ⟨.empty,rfl,fun s _ e => by rw [RuleProofs.nativeListInRe_empty] at e; contradiction⟩
  · obtain ⟨h,ht⟩ := eo_and_eq_true_both h
    obtain ⟨h,hb⟩ := eo_and_eq_true_both h
    obtain ⟨h,ha⟩ := eo_and_eq_true_both h
    obtain ⟨h,hs⟩ := eo_and_eq_true_both h
    obtain ⟨h,hv⟩ := eo_and_eq_true_both h
    obtain ⟨hy,hu⟩ := eo_and_eq_true_both h
    obtain ⟨s,rfl⟩ := eo_is_str_eq_true_string _ hy
    obtain ⟨u,hu⟩ := eo_is_str_eq_true_string _ hu
    obtain ⟨v,hv⟩ := eo_is_str_eq_true_string _ hv
    obtain ⟨t,het,hc⟩ := closed hx ep ek nl nr _ _ ht
    refine ⟨native_re_union (lit s) t,?_,?_⟩
    · unfold eval at *
      simp [__eo_to_smt,__smtx_model_eval,het,__smtx_model_eval_re_union,__smtx_model_eval_str_to_re,
        native_pack_string,Smtm.native_unpack_pack_seq,lit,vals,impl_native_string_to_values]
    · intro w hw hg
      rw [RuleProofs.nativeListInRe_mk_union,Bool.or_eq_true] at hg
      rcases hg with hg|hg
      · rw [literal_mem hw hg]
        obtain ⟨mf,fu,ef⟩ := image_correct _ _ _ _ hu
        obtain ⟨mg,gv,eg⟩ := image_correct _ _ _ _ hv
        refine ⟨mf,mg,ef _ _ hx,eg _ _ hx,u,v,fu,gv,?_⟩
        rw [hu,hv] at hs ha hb
        let i := orientTerm back (.String u)
        let j := orientTerm back (.String v)
        have hstep : covers l r i j = yes := by
          unfold covers one Machine.read
          rw [ep,ek]; exact hs
        have hl : ∃ t, side l r i j t = yes := ⟨_,ha⟩
        have hr : ∃ t, side r l j i t = yes := by
          unfold side short Machine.read sim
          rw [ep,ek]; exact ⟨_,hb⟩
        obtain ⟨hi,hj⟩ := covers_defined hstep
        rw [show i = _ from orient_correct hi,show j = _ from orient_correct hj] at hstep hl hr
        obtain ⟨_,hl⟩ := hl
        obtain ⟨_,hr⟩ := hr
        exact ⟨stable ep ek nl nr hl hr,safe hstep⟩
      · exact hc w hw hg
termination_by sizeOf d
decreasing_by subst_vars; simp

theorem val_append (u v : S) : vals (u ++ v) = vals u ++ vals v := by
  simp [vals,impl_native_string_to_values]

theorem good_join {l r : Machine} {x a b : Term} {back : Bool} {s t : S}
    (hf : Morph (imageFn x a)) (hg : Morph (imageFn x b))
    (hs : Good l r x a b back s) (ht : Good l r x a b back t) :
    Good l r x a b back (s ++ t) := by
  obtain ⟨u,v,hu,hv,s1,p1⟩ := hs
  obtain ⟨i,j,hi,hj,s2,p2⟩ := ht
  refine ⟨u ++ i,v ++ j,?_,?_,?_⟩
  · rw [val_append,hf,hu,hi,val_append]
  · rw [val_append,hg,hv,hj,val_append]
  · cases back
    · refine ⟨?_,s2 _ _ p1⟩
      intro a b h
      simpa only [orient,Bool.false_eq_true,ite_false,List.append_assoc] using
        s2 _ _ (s1 a b h)
    · simp only [orient,ite_true,List.reverse_append] at *
      refine ⟨?_,s1 _ _ p2⟩
      intro a b h
      simpa only [List.append_assoc] using s1 _ _ (s2 a b h)

theorem no_solution {l r : Machine} {x a b : Term} {back : Bool} {m : SmtModel} {s : S}
    {re : SmtRegLan}
    (nl : ¬ l.ok [])
    (h : Constrained (Tile l r x a b back m (vals s)) re)
    (hs : native_string_valid s = true)
    (hg : RuleProofs.nativeListInRe s (native_re_concat re (native_re_mult re)) = true)
    (eq : eval m (equal a b) = .Boolean true) : False := by
  obtain ⟨u,v,rfl,hu,hv⟩ := (RuleProofs.nativeListInRe_mk_concat_true_iff_exists_append _ _ _).mp hg
  obtain ⟨hf,hg',ea,eb,gu⟩ := h u (RuleProofs.native_string_valid_append_left _ _ hs) hu
  let P := fun t => t = [] ∨ Good l r x a b back t
  have p : Constrained P re := fun t ht e => Or.inr (h t ht e).2.2.2.2
  have join : ∀ i j, P i → P j → P (i ++ j) := by
    rintro i j (rfl|h1) h2
    · exact h2
    · rcases h2 with rfl|h2
      · simpa using (show P i from Or.inr h1)
      · exact Or.inr (good_join hf hg' h1 h2)
  have hv' := c_star (P:=P) (Or.inl rfl) join p v (RuleProofs.native_string_valid_append_right _ _ hs) hv
  have both : Good l r x a b back (u ++ v) := by
    rcases hv' with rfl|gv
    · simpa using gu
    · exact good_join hf hg' gu gv
  obtain ⟨i,j,hi,hj,_,safeij⟩ := both
  have e := eq_seq ea eb eq
  rw [hi,hj] at e
  have same := valinj e
  subst j
  exact nl (safeij.1 [] (by simp))

abbrev positive (d : Term) := bin .re_concat d
  (bin .re_concat (.Apply (.UOp .re_mult) d) (.Apply (.UOp .str_to_re) (.String [])))

theorem refuteMap {m : SmtModel} (hm : model_wf m) {x d a b ss : Term} {back : Bool}
    (l r : Machine) (ep : r.p = l.p) (ek : r.k = l.k)
    (nl : ¬ l.ok []) (nr : ¬ r.ok [])
    (ht : eo_has_bool_type (bin .str_in_re x (positive d)))
    (he : eval m (bin .str_in_re x (positive d)) = .Boolean true)
    (eq : eval m (equal a b) = .Boolean true)
    (h : closedCheck l r x a b back d ss = yes) : False := by
  obtain ⟨s,hx⟩ := string_value hm (re_string ht)
  obtain ⟨re,hre,cert⟩ := closed hx ep ek nl nr _ _ h
  have hp : eval m (positive d) = .RegLan (native_re_concat re (native_re_mult re)) := by
    have unit (a : SmtRegLan) : native_re_concat a .epsilon = a := by
      cases a <;> rfl
    unfold eval at *
    simp only [positive,bin,__eo_to_smt,__smtx_model_eval,hre,__smtx_model_eval_re_concat,
      __smtx_model_eval_re_mult,__smtx_model_eval_str_to_re,native_pack_string,
      Smtm.native_unpack_pack_seq, List.map_nil,native_str_to_re,impl_native_re_of_list,unit]
  obtain ⟨hv,hm⟩ := re_mem hx hp he
  exact no_solution nl cert hv hm eq

theorem bool_lit {u : Term} (h : __eo_is_bool u = yes) : ∃ b, u = .Boolean b := by
  cases u <;> simp_all [yes,__eo_is_bool,__eo_is_bool_internal,native_and,native_not,native_teq]

theorem neq_final {t : Term} (e : t = yes) (h : __eo_not t = yes) : False := by
  rw [e] at h
  contradiction

theorem map_rule {m : SmtModel} (hm : model_wf m) {u v : Term}
    (back p k l h f r t g ss : Term) (ht : AllHaveBoolType [u,v])
    (ok : __eo_prog_re_map_conflict back p k l h f r t g ss (.pf u) (.pf v) ≠ .Stuck) :
    StepRuleProperties m [u,v]
      (__eo_prog_re_map_conflict back p k l h f r t g ss (.pf u) (.pf v)) := by
  unfold __eo_prog_re_map_conflict at ok ⊢
  split at ok <;> try contradiction
  rename_i hv hu
  cases hu
  cases hv
  subst_vars
  have e := support_eq_of_eo_eq_true _ _ (eo_requires_args_eq ok)
  subst_vars
  have next := eo_requires_result_ne_stuck ok
  rw [eo_requires_result_eq _ _ _ ok, eo_requires_result_eq _ _ _ next]
  have hg := eo_requires_args_eq next
  obtain ⟨hg,hc⟩ := eo_and_eq_true_both hg
  obtain ⟨hg,hr⟩ := eo_and_eq_true_both hg
  obtain ⟨hg,hl⟩ := eo_and_eq_true_both hg
  obtain ⟨hg,is_g⟩ := eo_and_eq_true_both hg
  obtain ⟨hg,is_t⟩ := eo_and_eq_true_both hg
  obtain ⟨hg,is_r⟩ := eo_and_eq_true_both hg
  obtain ⟨hg,is_f⟩ := eo_and_eq_true_both hg
  obtain ⟨hg,is_h⟩ := eo_and_eq_true_both hg
  obtain ⟨hg,is_l⟩ := eo_and_eq_true_both hg
  obtain ⟨hg,is_k⟩ := eo_and_eq_true_both hg
  obtain ⟨back_is_bool,is_p⟩ := eo_and_eq_true_both hg
  obtain ⟨g0,rfl⟩ := eo_is_str_eq_true_string _ is_g
  obtain ⟨t0,rfl⟩ := eo_is_str_eq_true_string _ is_t
  obtain ⟨r0,rfl⟩ := eo_is_str_eq_true_string _ is_r
  obtain ⟨f0,rfl⟩ := eo_is_str_eq_true_string _ is_f
  obtain ⟨h0,rfl⟩ := eo_is_str_eq_true_string _ is_h
  obtain ⟨l0,rfl⟩ := eo_is_str_eq_true_string _ is_l
  obtain ⟨k0,rfl⟩ := eo_is_str_eq_true_string _ is_k
  obtain ⟨p0,rfl⟩ := eo_is_str_eq_true_string _ is_p
  obtain ⟨b0,rfl⟩ := bool_lit back_is_bool
  let left : Machine := ⟨p0,k0,l0,h0,f0⟩
  let right : Machine := ⟨p0,k0,r0,t0,g0⟩
  have nl : ¬ left.ok [] := fun e => neq_final e hl
  have nr : ¬ right.ok [] := fun e => neq_final e hr
  apply refute
  intro ev
  exact refuteMap (back:=b0) hm left right rfl rfl nl nr (ht _ (List.mem_cons_self ..))
    (truth (ev _ (List.mem_cons_self ..)))
    (truth (ev _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))) hc

end
end MapConflict
