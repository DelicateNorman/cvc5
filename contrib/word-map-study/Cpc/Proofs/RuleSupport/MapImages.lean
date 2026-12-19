module

public import Cpc.Proofs.RuleSupport.ListGuards
import all Cpc.Proofs.RuleSupport.ListGuards
public import Cpc.Proofs.RuleSupport.StrLeqConcatSupport
import all Cpc.Proofs.RuleSupport.StrLeqConcatSupport
public import Cpc.Proofs.RuleSupport.ReInclusionSupport
import all Cpc.Proofs.RuleSupport.ReInclusionSupport
public import Cpc.Proofs.RuleSupport.StrReplaceAllSupport
import all Cpc.Proofs.RuleSupport.StrReplaceAllSupport
public import Cpc.Proofs.RuleSupport.StrContainsReplCharSupport
import all Cpc.Proofs.RuleSupport.StrContainsReplCharSupport
public import Cpc.Proofs.RuleSupport.RegexRewriteSupport
import all Cpc.Proofs.RuleSupport.RegexRewriteSupport
public import Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringReverse
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringReverse
import all Cpc.Logos
import all Cpc.Proofs.RuleSupport.RegexSupport
import all Cpc.SmtModel
import all Cpc.SmtTranslate
import all Cpc.SmtTyping
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringIndexof
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringReplaceAllChain
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringReplaceAll
import all Cpc.Proofs.RuleSupport.Evaluate.Prelude.StringCase

public section
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Smtm SmtEval Eo RuleProofs StrEqReplSupport StrReplaceAllSupport
namespace MapConflict
noncomputable section
abbrev W := List SmtValue

theorem single_step (x a : SmtValue) (xs r : W) :
    native_seq_replace_all (x :: xs) [a] r =
      (if x = a then r else [x]) ++ native_seq_replace_all xs [a] r := by
  by_cases h : x = a
  · subst x
    have hi : native_seq_indexof (a :: xs) [a] 0 = 0 := by
      have ht := native_seq_indexof_zero_le_of_prefix_at (a :: xs) [a] 0
        (by simp) (by simpa using native_seq_prefix_eq_append_self [a] xs)
      exact le_antisymm ht.2 ht.1
    rw [replace_all_step _ _ _ (by simp) (by rw [hi]), hi]
    simp
  · rw [replace_all_cons_of_not_prefix _ _ _ _ (by simp)
           (by simp [native_seq_prefix_eq, native_veq, Ne.symm h])]
    simp [h]

def Morph (f : W → W) : Prop :=
  ∀ u v, f (u ++ v) = f u ++ f v

theorem single_morph (a : SmtValue) (r : W) :
    Morph (fun x => native_seq_replace_all x [a] r) := by
  intro u v
  dsimp only
  induction u with
  | nil =>
    have hn : native_seq_replace_all [] [a] r = [] := by
      apply replace_all_eq_self_of_indexof_neg
      simp [native_seq_indexof_eq_rec]
    simp [hn]
  | cons b u ih =>
    rw [List.cons_append, single_step, single_step, ih, List.append_assoc]

theorem compose {f g : W → W} (hf : Morph f) (hg : Morph g) :
    Morph (fun s => g (f s)) := by
  intro u v
  dsimp only
  rw [hf, hg]

theorem shorter {x y z : W} (h : x <+: z) (g : y <+: z) (l : x.length ≤ y.length) :
    x <+: y := by
  rcases List.prefix_or_prefix_of_prefix h g with p|p
  · exact p
  · rw [p.eq_of_length (Nat.le_antisymm p.length_le l)]

abbrev S := native_String
abbrev vals := impl_native_string_to_values
abbrev lit (p : S) := native_str_to_re (vals p)

theorem star_ind {r : SmtRegLan} (P : S → Prop) (empty : P [])
    (cons : ∀ a b, native_string_valid a = true →
      RuleProofs.nativeListInRe a r = true → P b → P (a ++ b))
    (x : S) (hv : native_string_valid x = true)
    (hm : RuleProofs.nativeListInRe x (.star r) = true) : P x := by
  match x with
  | [] => exact empty
  | c :: cs =>
    obtain ⟨u,v,he,ha,hb⟩ := nativeListInRe_raw_star_cons_decomp hm
    have smaller : v.length < (c :: cs).length := by rw [← he]; simp; omega
    rw [← he] at hv ⊢
    have h' : native_string_valid ((c :: u) ++ v) = true := hv
    apply cons (c :: u) v (RuleProofs.native_string_valid_append_left _ _ h') ha
    exact star_ind P empty cons v (RuleProofs.native_string_valid_append_right _ _ h') hb
termination_by x.length
decreasing_by exact smaller

theorem chars (p : S) : p.flatMap (fun a => [SmtValue.Char a]) = vals p := by
  induction p with
  | nil => rfl
  | cons a p ih => simp [ih, vals, impl_native_string_to_values] at *

theorem literal_mem {a p : S} (hv : native_string_valid a = true)
    (ha : RuleProofs.nativeListInRe a (lit p) = true) : a = p := by
  apply native_str_in_re_str_to_re_eq hv
  rw [RuleProofs.native_str_in_re, Bool.and_eq_true]
  refine ⟨hv,?_⟩
  change RuleProofs.nativeListInRe a (native_str_to_re (p.flatMap (fun c => [SmtValue.Char c]))) = true
  rw [chars]
  exact ha

abbrev eval (m : SmtModel) (t : Term) := __smtx_model_eval m (__eo_to_smt t)
abbrev seq (x : W) := SmtValue.Seq (native_pack_seq SmtType.Char x)
abbrev bin (op : UserOp) (x y : Term) := Term.Apply (.Apply (.UOp op) x) y

abbrev equal := bin .eq

theorem truth {m : SmtModel} {t : Term} (h : eo_interprets m t true) :
    eval m t = .Boolean true := by
  cases h with
  | intro_true _ he => exact he

theorem lit_eval (m : SmtModel) (p : S) : eval m (.String p) = seq (vals p) := by
  exact model_eval_string_eq m p

theorem eq_eval {m : SmtModel} {s t : Term} {x y : W}
    (hs : eval m s = seq x) (ht : eval m t = seq y) :
    eval m (equal s t) = .Boolean (decide (x = y)) := by
  change __smtx_model_eval m (.eq (__eo_to_smt s) (__eo_to_smt t)) = _
  unfold eval at hs ht
  have inj : native_pack_seq .Char x = native_pack_seq .Char y ↔ x = y :=
    ⟨fun h => by simpa [Smtm.native_unpack_pack_seq] using congrArg native_unpack_seq h,
     fun h => by rw [h]⟩
  simp [__smtx_model_eval, hs, ht, seq, __smtx_model_eval_eq, native_veq, inj]

theorem refute {m : SmtModel} {ts : List Term}
    (h : RulePremiseEvidence m ts → False) :
    StepRuleProperties m ts (.Boolean false) :=
  ⟨fun e => False.elim (h e), eo_has_smt_translation_of_has_bool_type _ (by rfl)⟩

abbrev replaceAll (s p r : Term) := Term.Apply (bin .str_replace_all s p) r

theorem replaceAll_eval {m : SmtModel} {s p r : Term} {x a b : W}
    (hs : eval m s = seq x) (hp : eval m p = seq a) (hr : eval m r = seq b) :
    eval m (replaceAll s p r) = seq (native_seq_replace_all x a b) := by
  change __smtx_model_eval m (.str_replace_all (__eo_to_smt s) (__eo_to_smt p) (__eo_to_smt r)) = _
  unfold eval at hs hp hr
  simp [__smtx_model_eval,hs,hp,hr,seq,__smtx_model_eval_str_replace_all,
    Smtm.native_unpack_pack_seq,elem_typeof_pack_seq]

abbrev StringTerm (t : Term) := __smtx_typeof (__eo_to_smt t) = SmtType.Seq .Char

theorem string_value {m : SmtModel} (hm : model_wf m) {t : Term} (h : StringTerm t) :
    ∃ x : S, eval m t = seq (vals x) := by
  have ht := smt_model_eval_preserves_type m hm (__eo_to_smt t) (.Seq .Char)
    h (seq_ne_none _) (type_inhabited_seq _)
  obtain ⟨s,he⟩ := seq_value_canonical ht
  have hs : __smtx_typeof_seq_value s = .Seq .Char := by
    simpa [he,__smtx_typeof_value] using ht
  refine ⟨native_unpack_string s, ?_⟩
  change __smtx_model_eval m (__eo_to_smt t) = .Seq (native_pack_string (native_unpack_string s))
  rw [he,StrLeqConcatSupport.native_pack_string_unpack_string_of_typeof_seq_char s hs]

theorem eq_seq {m : SmtModel} {s t : Term} {x y : W}
    (hs : eval m s = seq x) (ht : eval m t = seq y)
    (he : eval m (equal s t) = .Boolean true) : x = y := by
  rw [eq_eval hs ht] at he
  exact of_decide_eq_true (SmtValue.Boolean.inj he)

abbrev yes := Term.Boolean true
abbrev no := Term.Boolean false

theorem ite_ok {a b c : Term} (h : __eo_ite a b c = yes) :
    (a = yes ∧ b = yes) ∨ (a = no ∧ c = yes) := by
  unfold __eo_ite native_ite at h
  simp only [native_teq,decide_eq_true_eq] at h
  split at h
  · left; exact ⟨by assumption,h⟩
  · split at h
    · right; exact ⟨by assumption,h⟩
    · contradiction

def Constrained (P : S → Prop) (r : SmtRegLan) :=
  ∀ x, native_string_valid x = true → RuleProofs.nativeListInRe x r = true → P x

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

theorem neq_test {a b : Term} (h : __eo_not (__eo_eq a b) = yes) : a ≠ b := by
  rintro rfl
  by_cases e : a = .Stuck
  · subst a; contradiction
  rw [eo_eq_self_of_ne_stuck _ e] at h; contradiction

open EvaluateProofInternal
abbrev litS := Term.String

theorem ite_out {a b c t : Term} (ht : t ≠ .Stuck) (h : __eo_ite a b c = t) :
    (a = yes ∧ b = t) ∨ (a = no ∧ c = t) := by
  unfold __eo_ite native_ite at h
  simp only [native_teq,decide_eq_true_eq] at h
  split at h
  · exact Or.inl ⟨by assumption,h⟩
  · split at h
    · exact Or.inr ⟨by assumption,h⟩
    · exact False.elim (ht h.symm)

theorem test_ne {x y : Term} (h : __eo_eq x y = no) : x ≠ y := by
  rintro rfl
  by_cases hx : x = .Stuck
  · subst x; contradiction
  · rw [eo_eq_self_of_ne_stuck _ hx] at h
    contradiction

theorem req_out {a b c t : Term} (ht : t ≠ .Stuck) (h : __eo_requires a b c = t) :
    a = b ∧ c = t := by
  have ne : __eo_requires a b c ≠ .Stuck := h.symm ▸ ht
  exact ⟨eo_requires_args_eq ne,(eo_requires_result_eq _ _ _ ne).symm.trans h⟩

abbrev rr (s p t : Term) :=
  __eo_ite (__eo_eq p (litS [])) s
    (__str_eval_replace_all_rec (__str_flatten (__str_nary_intro s))
       (__str_flatten (__str_nary_intro p)) t (.Numeral 0) (__eo_len p))

theorem rr_ok {s p t u : S} (hp : p ≠ [])
    (h : rr (.String s) (.String p) (.String t) = .String u) :
    native_seq_replace_all (vals s) (vals p) (vals t) = vals u := by
  cases p with
  | nil => contradiction
  | cons c cs =>
    have it (z f : Term) : __eo_ite
        (__eo_and (__eo_and (__eo_is_str (.String s)) (__eo_is_str (.String (c::cs))))
          (__eo_is_str (.String t))) z f = z := by
      simp [__eo_ite,__eo_and,__eo_is_str,__eo_is_str_internal,native_teq,native_ite,native_and,native_not]
    have he := str_replace_all_result_strings_cons s t c cs (by
      rw [it]
      change rr (.String s) (.String (c::cs)) (.String t) ≠ .Stuck
      rw [h]; simp)
    rw [it] at he
    change rr (.String s) (.String (c::cs)) (.String t) = _ at he
    rw [h,← native_str_replace_all_eval_result_cons_eq_chain] at he
    have hu := Term.String.inj he
    have hh := congrArg native_unpack_seq (native_seq_replace_all_pack_string s (c :: cs) t)
    rw [hu]
    simpa only [native_pack_string,Smtm.native_unpack_pack_seq,vals,impl_native_string_to_values] using hh

def imageFn (x : Term) : Term → W → W
  | .Apply (.Apply (.Apply (.UOp .str_replace_all) t) (.String p)) (.String r), u =>
    if replaceAll t (.String p) (.String r) = x then u
    else native_seq_replace_all (imageFn x t u) (vals p) (vals r)
  | _, u => u

theorem image_self (t : Term) : imageFn t t = id := by
  funext u
  unfold imageFn
  split <;> simp_all [replaceAll,bin]

theorem from_app {s t : Term} {u : S} (h : __eo_mk_apply s t = .String u) : False := by
  have hn : __eo_mk_apply s t ≠ .Stuck := by rw [h];simp
  rw [eo_mk_apply_apply_eq_of_ne_stuck _ _ hn] at h; contradiction

def Image (x t : Term) (s u : S) :=
  Morph (imageFn x t) ∧ imageFn x t (vals s) = vals u ∧
  ∀ m z, eval m x = seq z → eval m t = seq (imageFn x t z)

theorem image_step {x t p r : Term} {s u : S}
    (e : replaceAll t p r ≠ x)
    (ih : ∀ v, __sr_image t x (.String s) = .String v → Image x t s v)
    (hp : __eo_len p = .Numeral 1) (hr : __eo_is_str r = yes)
    (h : __eo_ite (__eo_and (__eo_and (__eo_is_str (__sr_image t x (.String s))) (__eo_is_str p)) (__eo_is_str r))
      (rr (__sr_image t x (.String s)) p r)
      (__eo_mk_apply (__eo_mk_apply (__eo_mk_apply (.UOp .str_replace_all) (__sr_image t x (.String s))) p) r)
      = .String u) : Image x (replaceAll t p r) s u := by
  rcases ite_out (by simp) h with ⟨ht,hv⟩|⟨_,hf⟩
  · obtain ⟨hg,_⟩ := eo_and_eq_true_both ht
    obtain ⟨hs,hp'⟩ := eo_and_eq_true_both hg
    obtain ⟨v,ev⟩ := eo_is_str_eq_true_string _ hs
    obtain ⟨a,rfl⟩ := eo_is_str_eq_true_string _ hp'
    obtain ⟨b,rfl⟩ := eo_is_str_eq_true_string _ hr
    have hl : a.length = 1 := by simpa [__eo_len,native_str_len] using hp
    obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hl
    obtain ⟨hm,eq,he⟩ := ih v ev
    rw [ev] at hv
    have hk : imageFn x (replaceAll t (.String [c]) (.String b)) =
        fun z => native_seq_replace_all (imageFn x t z) (vals [c]) (vals b) := by
      funext z
      rw [replaceAll,bin,imageFn,ite_eq_right e]
    unfold Image
    rw [hk]
    have hm' := compose hm (single_morph (.Char c) (vals b))
    exact ⟨hm',by dsimp only; rw [eq]; exact rr_ok (p := [c]) (by simp) hv,
      fun m z hx => replaceAll_eval (he m z hx) (lit_eval m _) (lit_eval m _)⟩
  · exact False.elim (from_app hf)

theorem image_correct (t x : Term) (s u : S) (h : __sr_image t x (.String s) = .String u) :
    Image x t s u := by
  have nx : x ≠ .Stuck := by
    rintro rfl
    unfold __sr_image at h
    split at h <;> contradiction
  have nt : t ≠ .Stuck := by rintro rfl; rw [__sr_image.eq_1] at h; contradiction
  rw [__sr_image.eq_4] at h <;> try (first | assumption | simp)
  rcases ite_out (by simp) h with ⟨he,hv⟩|⟨hne,ha⟩
  · have eq := support_eq_of_eo_eq_true _ _ he
    subst x
    cases hv
    unfold Image
    rw [image_self]
    exact ⟨fun _ _ => rfl,rfl,fun _ _ hz => hz⟩
  · have ne := test_ne hne
    unfold __eo_l_1___sr_image at ha
    split at ha <;> try contradiction
    obtain ⟨hp,hr⟩ := req_out (by simp) ha
    obtain ⟨ht,hv⟩ := req_out (by simp) hr
    exact image_step ne (fun v => image_correct _ _ s v) hp ht hv
termination_by sizeOf t
decreasing_by subst_vars; simp <;> omega

open EvaluateProofInternal

abbrev tailOf (u v : Term) := __eo_extract u (__eo_len v) (__eo_add (__eo_len u) (.Numeral (-1)))
theorem cutAt (u : S) (i : Nat) (h : i < u.length) :
    __eo_extract (.String u) (.Numeral (Int.ofNat i)) (__eo_add (__eo_len (.String u)) (.Numeral (-1))) =
    .String (u.drop i) := by
  have he : native_zplus (native_zplus (native_zplus (native_str_len u) (-1))
      (native_zneg (Int.ofNat i))) 1 = Int.ofNat u.length - Int.ofNat i := by
    change ((u.length : Int) + -1 + - (i:Int) + 1 = _)
    simp only [Int.ofNat_eq_natCast]; omega
  rw [__eo_len,__eo_add,__eo_extract,he]
  simp [native_str_substr,native_str_len,not_le.mpr h]
  rw [ite_eq_right (Int.natCast_nonneg i |>.not_gt)]
  exact List.take_of_length_le (by rw [List.length_drop])

theorem cut {u v : S} (h : v.length < u.length) :
    tailOf (.String u) (.String v) = .String (u.drop v.length) := cutAt u v.length h

theorem valinj : Function.Injective vals := by
  exact List.map_injective_iff.mpr (fun _ _ h => SmtValue.Char.inj h)

theorem pref_bool_char {u v : S} (h : v <+: u) : native_string_prefix_eq v u = true := by
  obtain ⟨w,rfl⟩ := h
  induction v with
  | nil => rfl
  | cons a v ih => simp [native_string_prefix_eq,ih]

theorem morph_nil {f : W → W} (h : Morph f) : f [] = [] := by
  have e := congrArg List.length (h [] [])
  simp only [List.nil_append, List.length_append] at e
  exact List.length_eq_zero_iff.mp (by omega)

end
end MapConflict
