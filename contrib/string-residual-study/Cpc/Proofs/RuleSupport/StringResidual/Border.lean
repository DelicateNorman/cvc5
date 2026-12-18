module
public import Cpc.Proofs.RuleSupport.StringResidual.Basic
import all Cpc.Proofs.RuleSupport.StringResidual.Basic
public import Cpc.Proofs.RuleSupport.StringResidual.Move
import all Cpc.Proofs.RuleSupport.StringResidual.Move
public import Cpc.Proofs.RuleSupport.StringResidual.Runs
import all Cpc.Proofs.RuleSupport.StringResidual.Runs
public import Cpc.Proofs.RuleSupport.StringResidual.Regex
import all Cpc.Proofs.RuleSupport.StringResidual.Regex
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
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringCase
public section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000
open Smtm SmtEval Eo RuleProofs Residual SR StrEqReplSupport StrReplaceAllSupport
namespace SR
noncomputable section

def First (s p u : W) : Prop :=
  u ++ p <+: s ∧ native_seq_indexof (u ++ p) p 0 = Int.ofNat u.length

theorem first_pos {s p : W} (hi : 0 ≤ native_seq_indexof s p 0) (u : W) :
    First s p u ↔ u = s.take (native_seq_indexof s p 0).toNat := by
  let i := native_seq_indexof s p 0
  have bound : i.toNat + p.length ≤ s.length := native_seq_indexof_zero_bounds_of_nonneg _ _ hi
  have le : i.toNat ≤ s.length := Nat.le_trans (Nat.le_add_right ..) bound
  have hp : s.take i.toNat ++ p <+: s := ⟨_,native_seq_indexof_zero_decomp_take_drop _ _ hi⟩
  have fit (w : W) (h : w ++ p <+: s) : native_seq_indexof (w ++ p) p 0 = i := by
    obtain ⟨r,hr⟩ := h
    have hf : w.length + p.length ≤ s.length := by rw [← hr]; simp
    have hg := (native_seq_indexof_zero_le_of_prefix_at s p w.length hf (by
      rw [← hr,List.append_assoc,List.drop_left];exact native_seq_prefix_eq_append_self _ _)).2
    have hk := indexof_take_eq_of_fit s p (w ++ p).length hi
      (by rw [List.length_append];exact Nat.add_le_add_right (Int.toNat_le.mpr hg) _)
    rw [← List.prefix_iff_eq_take.mp (show w ++ p <+: s from ⟨_,hr⟩)] at hk
    exact hk
  constructor
  · rintro ⟨h,he⟩
    rw [fit u h] at he
    have hu : u <+: s := (List.prefix_append _ _).trans h
    change u = s.take i.toNat
    rw [he]
    exact List.prefix_iff_eq_take.mp hu
  · rintro rfl
    exact ⟨hp,(fit _ hp).trans (by change i = Int.ofNat (s.take i.toNat).length; rw [List.length_take,min_eq_left le]; exact (Int.toNat_of_nonneg hi).symm)⟩

def Border (s p : W) (i : Nat) := ∃ k, 0 < k ∧ k ≤ i ∧ First s p (p.drop k)

theorem borders_match (s p : W) (ne : p ≠ []) (hi : 0 ≤ native_seq_indexof s p 0) :
    Border s p p.length ↔ native_seq_replace s p [] <:+ s := by
  have cut := delete_border s p ne hi
  dsimp only at cut
  rw [cut]
  constructor
  · rintro ⟨k,hk,hp,hf⟩
    rw [← (first_pos hi _).mp hf]
    exact ⟨List.drop_suffix _ _,by rw [List.length_drop]; omega⟩
  · rintro ⟨h,lt⟩
    rw [List.suffix_iff_eq_drop] at h
    exact ⟨_, Nat.sub_pos_of_lt lt,Nat.sub_le ..,(first_pos hi _).mpr h.symm⟩

theorem next_border (s p : W) (i : Nat) :
    Border s p (i+1) ↔ First s p (p.drop (i+1)) ∨ Border s p i := by
  constructor
  · rintro ⟨k,hk,hp,hf⟩
    rcases Nat.eq_or_lt_of_le hp with rfl|hl
    · exact Or.inl hf
    · exact Or.inr ⟨_,hk,Nat.le_of_lt_succ hl,hf⟩
  · rintro (f|⟨k,hk,hp,hf⟩)
    · exact ⟨i+1,by omega,le_refl _,f⟩
    · exact ⟨k,hk,by omega,hf⟩

def Reflect (m : SmtModel) (t : Term) (P : Prop) :=
  ∃ b, eval m t = .Boolean b ∧ (b = true ↔ P)

theorem or_reflect {m : SmtModel} {s t : Term} {P Q : Prop}
    (a : Reflect m s P) (b : Reflect m t Q) :
    Reflect m (bin .or s t) (P ∨ Q) := by
  obtain ⟨x,hx,ex⟩ := a
  obtain ⟨y,hy,ey⟩ := b
  refine ⟨x || y,?_, by rw [Bool.or_eq_true,ex,ey]⟩
  change __smtx_model_eval m (.or (__eo_to_smt s) (__eo_to_smt t)) = _
  unfold eval at *
  rw [__smtx_model_eval,hx,hy]; rfl

theorem prefix_reflect {m : SmtModel} {t : Term} {y : W} (ht : eval m t = seq y) (x : S) :
    Reflect m (bin .str_prefixof (.String x) t) (vals x <+: y) :=
  ⟨_,pref_bool (lit_eval m x) ht, by rw [List.prefix_iff_eq_take,decide_eq_true_eq]⟩

theorem border_cut {i : Nat} {p : S} (le : i ≤ p.length) :
    __eo_ite (__eo_eq (.Numeral (Int.ofNat i)) (__eo_len (.String p))) (.String [])
       (__eo_extract (.String p) (.Numeral (Int.ofNat i)) (__eo_add (__eo_len (.String p)) (.Numeral (-1)))) =
       .String (p.drop i) := by
  rcases le.eq_or_lt with he|hl
  · subst i
    simp [__eo_ite,__eo_len,__eo_eq,native_teq,native_ite,native_str_len]
  · rw [cutAt p i hl]
    simp [__eo_ite,__eo_len,__eo_eq,native_teq,native_ite,native_str_len,hl.ne,hl.ne.symm]

open EvaluateProofInternal
abbrev preNode (u p : S) (t : Term) := bin .str_prefixof (.String (u ++ p)) t
abbrev borderArm (u p : S) (t d : Term) :=
  __eo_ite (__eo_eq (__eo_find (.String (u ++ p)) (.String p)) (__eo_len (.String u)))
    (__eo_mk_apply (__eo_mk_apply (.UOp .or) (__eo_mk_apply
      (__eo_mk_apply (.UOp .str_prefixof) (.String (u ++ p))) t)) d) d

theorem border_arm {u p : S} {t d : Term} {m : SmtModel} {z : W} {P : Prop}
    (nt : t ≠ .Stuck) (ev : eval m t = seq z)
    (ne : borderArm u p t d ≠ .Stuck)
    (tail : d ≠ .Stuck → Reflect m d P) :
    Reflect m (borderArm u p t d) (First z (vals p) (vals u) ∨ P) := by
  have hp : vals (u ++ p) = vals u ++ vals p := by simp [vals,impl_native_string_to_values]
  have hf : native_seq_indexof (vals u ++ vals p) (vals p) 0 = native_str_indexof (u ++ p) p 0 :=
    hp ▸ native_seq_indexof_map_char_zero (u ++ p) p
  have hl : (vals u).length = u.length := by simp [vals,impl_native_string_to_values]
  unfold First
  rw [hf,hl]
  by_cases h : native_str_indexof (u ++ p) p 0 = Int.ofNat u.length
  · have ht : __eo_eq (__eo_find (.String (u ++ p)) (.String p)) (__eo_len (.String u)) = yes :=
      by simp [__eo_eq,__eo_find,__eo_len,yes,native_str_len,native_teq,h]
    unfold borderArm at *
    rw [ht,show ∀ x y, __eo_ite yes x y = x from fun _ _ => rfl] at ne ⊢
    have nd := eo_mk_apply_arg_ne_stuck_of_ne _ _ ne
    rw [eo_mk_apply_apply_eq_of_ne_stuck _ _ ne,
      eo_mk_apply_apply_eq_of_ne_stuck _ _ (eo_mk_apply_fun_ne_stuck_of_ne _ _ ne),
      eo_mk_apply_apply_eq (by simp [__eo_mk_apply]) nt,eo_mk_apply_apply_eq (by simp) (by simp)]
    simp only [h,and_true,← hp]
    exact or_reflect (prefix_reflect ev _) (tail nd)
  · have ht : __eo_eq (__eo_find (.String (u ++ p)) (.String p)) (__eo_len (.String u)) = no :=
      by simp [__eo_eq,__eo_find,__eo_len,no,native_str_len,native_teq]; exact Ne.symm h
    unfold borderArm at *
    rw [ht,show ∀ x y, __eo_ite no x y = y from fun _ _ => rfl] at ne ⊢
    simp only [h,and_false,false_or]
    exact tail ne

private theorem borders_aux {m : SmtModel} {t : Term} {z : W} (nt : t ≠ .Stuck)
    (ht : eval m t = seq z) (p ds : S) (h : ds.length ≤ p.length)
    (ok : __sr_borders t (.String p) (.Numeral (Int.ofNat ds.length)) (strCharChain ds) ≠ .Stuck) :
    Reflect m (__sr_borders t (.String p) (.Numeral (Int.ofNat ds.length)) (strCharChain ds))
      (Border z (vals p) ds.length) := by
  induction ds with
  | nil =>
    rw [strCharChain,__sr_borders.eq_4] <;> try solve | assumption | intro h;cases h
    exact ⟨false,rfl,by simp [Border]⟩
  | cons a ds ih =>
    rw [strCharChain,__sr_borders.eq_5] at ok ⊢ <;> try solve | assumption | intro h;cases h
    have hh : __eo_add (.Numeral (Int.ofNat (a::ds).length)) (.Numeral (-1)) =
        .Numeral (Int.ofNat ds.length) := by simp [__eo_add,native_zplus]
    rw [border_cut h,hh] at ok ⊢
    rw [List.length_cons,next_border]
    have hh' : vals (p.drop (ds.length+1)) = (vals p).drop (ds.length+1) := by
      simp [vals,impl_native_string_to_values,List.map_drop]
    rw [← hh']
    exact border_arm nt ht ok (ih (by simp at h;omega))

abbrev unsingle := __eo_list_singleton_elim (.UOp .or)
theorem single {m : SmtModel} {t : Term} {P : Prop}
    (h : unsingle t ≠ .Stuck) (p : Reflect m t P) : Reflect m (unsingle t) P := by
  unfold unsingle at *
  rw [__eo_list_singleton_elim] at h ⊢
  have le := eo_get_nil_rec_ne_stuck_of_is_list _ _ (eo_requires_args_eq h)
  rw [eo_requires_result_eq _ _ _ h]
  have hs := eo_requires_result_ne_stuck h
  unfold __eo_list_singleton_elim_2 at hs ⊢
  split at hs <;> try contradiction
  · rename_i f x y
    rw [__eo_get_nil_rec.eq_3] at le <;> try solve | intro e; cases e
    have ef := eo_requires_args_eq le
    subst f
    rcases ite_out hs (rfl : __eo_ite _ _ _ = _) with ⟨ht,e⟩|⟨_,e⟩
    · rw [← e]
      have eq : y = no := by
        unfold __eo_is_list_nil at ht
        split at ht <;> first | rfl | contradiction
      subst y
      obtain ⟨b,hb,hp⟩ := p
      refine ⟨b,?_,hp⟩
      change __smtx_model_eval m (.or (__eo_to_smt x) (.Boolean false)) = _ at hb
      rw [__smtx_model_eval,model_eval_boolean_eq] at hb
      unfold eval
      generalize __smtx_model_eval m (__eo_to_smt x) = v at *
      cases v <;> simp [__smtx_model_eval_or,native_or] at hb ⊢
      exact hb
    · rw [← e];exact p
  · exact p

abbrev borderCmd (t : Term) (p : S) := __sr_borders t (.String p)
  (__eo_len (.String p)) (__str_flatten (__str_nary_intro (.String p)))

theorem border_reflect {m : SmtModel} {t : Term} {z : W} (nt : t ≠ .Stuck)
    (ht : eval m t = seq z) (p : S)
    (ok : unsingle (borderCmd t p) ≠ .Stuck) :
    Reflect m (unsingle (borderCmd t p)) (Border z (vals p) (vals p).length) := by
  apply single ok
  have he : borderCmd t p ≠ .Stuck := by
    intro bad
    rw [bad] at ok
    exact ok rfl
  have hp := RuleProofs.str_flatten_nary_intro_string_len_lt p (by
    intro eq; unfold borderCmd at he; rw [eq] at he
    apply he;unfold __sr_borders;split <;> first | rfl | (exfalso; simp_all only [reduceCtorEq]))
  unfold borderCmd at he ⊢
  rw [str_flatten_nary_intro_string_char_chain _ hp] at he ⊢
  rw [show (vals p).length = p.length by simp [vals,impl_native_string_to_values]]
  exact borders_aux nt ht p p (le_refl _) he

end
end SR
