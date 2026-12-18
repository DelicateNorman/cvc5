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
abbrev strHead (a : Term) := __eo_extract a (.Numeral 0) (.Numeral 0)
abbrev tailOf (u v : Term) := __eo_extract u (__eo_len v) (__eo_add (__eo_len u) (.Numeral (-1)))
abbrev prefixTest (v u : Term) :=
  __eo_and (__eo_and (__eo_is_str v) (__eo_is_str u)) (__eo_eq (__eo_find u v) (.Numeral 0))
abbrev step (u v l r : Term) :=
  __eo_and (__eo_and (__eo_and (__eo_is_str u) (__eo_is_str v)) (__eo_not (__eo_eq u v)))
    (__eo_ite (prefixTest v u) (__sr_member (tailOf u v) l)
     (__eo_ite (prefixTest u v) (__sr_member (tailOf v u) r) yes))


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

theorem pref {u v : S} : prefixTest (.String v) (.String u) = yes ↔ v <+: u := by
  simp [prefixTest,__eo_and,__eo_eq,__eo_is_str,__eo_is_str_internal,__eo_find,
    native_teq,native_not,native_and,yes]
  constructor
  · intro h
    have he : native_seq_indexof (vals u) (vals v) 0 = 0 :=
      (native_seq_indexof_map_char_zero _ _).trans h.symm
    have eq := native_seq_indexof_zero_decomp_take_drop _ _ (le_of_eq he.symm)
    rw [he] at eq
    refine ⟨u.drop v.length,?_⟩
    apply valinj
    simpa [vals,impl_native_string_to_values,List.map_drop] using eq
  · exact fun hp => (native_str_indexof_zero_of_prefix _ _ (pref_bool_char hp)).symm

abbrev unionLiteral (t r : Term) := bin .re_union (.Apply (.UOp .str_to_re) t) r
abbrev unionRun (c r : Term) := bin .re_union (.Apply (.UOp .re_plus)
       (.Apply (.UOp .str_to_re) c)) r
inductive Covers : Term → S → Prop
  | word (u : S) (r : Term) : Covers (unionLiteral (.String u) r) u
  | run (c : native_Char) (n : Nat) (r : Term) :
      Covers (unionRun (.String [c]) r) (List.replicate (n+1) c)
  | skip {r u} (t : Term) : Covers r u → Covers (bin .re_union t r) u

inductive Shape : Term → Prop
  | nil : Shape (.UOp .re_none)
  | exact {r} (c : Term) : Shape r → Shape (unionLiteral c r)
  | run {r} (c : native_Char) : Shape r → Shape (unionRun (.String [c]) r)

abbrev runTest (u c : Term) :=
  __eo_and (__eo_is_str u) (__eo_eq
    (__eo_ite (__eo_and (__eo_and (__eo_is_str u) (__eo_is_str c)) yes)
      (rr u c (.String [])) (replaceAll u c (.String []))) (.String []))

theorem morph_nil {f : W → W} (h : Morph f) : f [] = [] := by
  have e := congrArg List.length (h [] [])
  simp only [List.nil_append, List.length_append] at e
  exact List.length_eq_zero_iff.mp (by omega)

theorem all_same (c : native_Char) (u : S) :
    (native_seq_replace_all (vals u) (vals [c]) [] = []) ↔
      u = List.replicate u.length c := by
  induction u with
  | nil =>
    have e := morph_nil (single_morph (.Char c) [])
    simpa [vals,impl_native_string_to_values] using e
  | cons x u ih =>
    change native_seq_replace_all (.Char x :: vals u) [.Char c] [] = [] ↔ _
    rw [single_step]
    simp [ih,vals,impl_native_string_to_values,List.replicate_succ] at *
    exact fun _ => ih

theorem rr_single {u : S} {c : native_Char} (h : rr (.String u) (.String [c]) (.String []) ≠ .Stuck) :
    ∃ t, rr (.String u) (.String [c]) (.String []) = .String t := by
  have it (z f : Term) : __eo_ite
      (__eo_and (__eo_and (__eo_is_str (.String u)) (__eo_is_str (.String [c])))
        (__eo_is_str (.String []))) z f = z := by
    simp [__eo_ite,__eo_and,__eo_is_str,__eo_is_str_internal,native_teq,native_ite,native_and,native_not]
  have he := str_replace_all_result_strings_cons u [] c [] (by rw [it];exact h)
  rw [it] at he
  exact ⟨_,he⟩

theorem run_value {u : S} {c : native_Char} {b : Bool}
    (h : runTest (.String u) (.String [c]) = .Boolean b) :
    b = true ↔ u = List.replicate u.length c := by
  have s (x : S) : __eo_is_str (.String x) = yes := by
    simp [yes,__eo_is_str,__eo_is_str_internal,native_teq,native_and,native_not]
  unfold runTest at h
  rw [s,s] at h
  rw [show ∀ z t, __eo_ite (__eo_and (__eo_and yes yes) yes) z t = z from fun _ _ => rfl] at h
  have ne : rr (.String u) (.String [c]) (.String []) ≠ .Stuck := by
    intro he; rw [he] at h; contradiction
  obtain ⟨t,ht⟩ := rr_single ne
  rw [ht] at h
  have he := rr_ok (p := [c]) (by simp) ht
  rw [← all_same]
  change b = true ↔ native_seq_replace_all (vals u) (vals [c]) (vals []) = vals []
  rw [he,valinj.eq_iff]
  simp [yes,__eo_and,__eo_eq,native_teq,native_and] at h
  simp [← h,eq_comm]

theorem member_gap {l : Term} (hl : Shape l) {u : S}
    (hne : u ≠ []) (h : __sr_member (.String u) l = yes) : Covers l u := by
  induction hl with
  | nil => rw [__sr_member.eq_2] at h <;> simp [yes] at *
  | exact t ht ih =>
    rw [unionLiteral,bin,__sr_member.eq_3] at h <;> try simp
    rcases eo_or_eq_true_either h with he|he
    · cases support_eq_of_eo_eq_true _ _ he
      exact Covers.word _ _
    · exact Covers.skip _ (ih he)
  | run c ht ih =>
    rw [unionRun,bin,__sr_member.eq_4] at h <;> try simp
    rcases eo_or_eq_true_either h with he|he
    · have eq := (run_value (u := u) (c := c) (b := true) (eo_and_eq_true_both he).2).mp rfl
      conv => arg 2; rw [eq]
      generalize hg : u.length = n
      cases n with
      | zero => simp [hne] at hg
      | succ n => exact Covers.run _ _ _
    · exact Covers.skip _ (ih he)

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

open EvaluateProofInternal
abbrev rep (c : native_Char) (k : Nat) := List.replicate k c

theorem neg_guard {t : Term} (h : __eo_not t = yes) : t = no := by
  unfold __eo_not at h
  split at h <;> try contradiction
  simp [yes,native_not] at h
  rw [h]

theorem overflow {l r : Term} {c : native_Char} {u v : S}
    (hl : ∀ n, Covers l (rep c (n+1)))
    (h : __eo_or (__eo_not (runTest (.String v) (.String [c])))
       (runTest (.String u) (.String [c])) = yes)
    (n : Nat) (lt : v.length < n) : Move l r (rep c n ++ u) v := by
  intro x y he
  have hh : vals (rep c n) ++ (vals u ++ x) = vals v ++ y := by
    simpa [vals,impl_native_string_to_values] using he
  have pp : vals v <+: vals (rep c n) :=
    shorter (hh.symm ▸ List.prefix_append (vals v) y : vals v <+: vals (rep c n) ++ (vals u ++ x))
      (List.prefix_append _ _) (by simpa [vals,impl_native_string_to_values,rep] using lt.le)
  have eq : v = rep c v.length := by
    apply valinj
    rw [List.prefix_iff_eq_take] at pp
    simpa [vals,impl_native_string_to_values,rep,List.take_replicate,min_eq_left lt.le] using pp
  rcases eo_or_eq_true_either h with hf|ht
  · have bad := (run_value (c := c) (u := v) (b := false) (neg_guard hf)).mpr eq
    exact Bool.false_ne_true bad |>.elim
  · have heq := (run_value (c := c) (u := u) (b := true) ht).mp rfl
    let k := n - (v.length+1) + u.length
    have hd : rep c n ++ u = v ++ rep c (k+1) := by
      calc
        _ = rep c n ++ rep c u.length := by rw [show rep c u.length = u from heq.symm]
        _ = rep c v.length ++ rep c (k+1) := by
          unfold rep; rw [← List.replicate_add,← List.replicate_add,show n+u.length = v.length+(k+1) by omega]
        _ = _ := by rw [← eq]
    rw [hd] at he
    left
    refine ⟨_,by simp [rep],hl k,List.append_cancel_left (as := vals v) ?_⟩
    simpa [vals,impl_native_string_to_values] using he

private theorem run_all {l r : Term} {c : native_Char} {u v : S} (hl : Shape l) (hr : Shape r)
    (inc : ∀ n, Covers l (rep c (n+1))) (ds : S) (k : Nat)
    (len : ds.length + k = v.length)
    (h : __sr_run_step (.String [c]) (.String (rep c (k+1))) (.String u) (.String v)
      l r (strCharChain ds) = yes) :
    ∀ i, Move l r (rep c (k+i+1) ++ u) v := by
  have nl : l ≠ .Stuck := by cases hl <;> simp [unionLiteral,unionRun,bin]
  have nr : r ≠ .Stuck := by cases hr <;> simp [unionLiteral,unionRun,bin]
  induction ds generalizing k with
  | nil =>
    rw [strCharChain] at h
    rw [__sr_run_step.eq_7] at h <;> try solve | assumption | intro hz; cases hz
    intro i
    apply overflow inc _ _ (by simp at len; omega)
    exact h
  | cons d ds ih =>
    rw [strCharChain] at h
    rw [__sr_run_step.eq_8] at h <;> try solve | assumption | intro hz; cases hz
    obtain ⟨ha,hb⟩ := eo_and_eq_true_both h
    intro i
    cases i with
    | zero => exact advance hl hr ha
    | succ i =>
      have hc : __eo_concat (.String (rep c (k+1))) (.String [c]) =
          .String (rep c (k+1+1)) := by
        change Term.String (rep c (k+1) ++ List.replicate 1 c) = _
        unfold rep;rw [← List.replicate_add]
      rw [hc] at hb
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (k+1) (by simp at len;omega) hb i

theorem shape_ok {l : Term} (hl : Shape l) : l ≠ .Stuck := by
  cases hl <;> simp [unionLiteral,unionRun,bin]

theorem runs {l r : Term} {c : native_Char} {u v : S} (hl : Shape l) (hr : Shape r)
    (inc : ∀ n, Covers l (rep c (n+1)))
    (h : __sr_run_step (.String [c]) (.String [c]) (.String u) (.String v)
      l r (__str_flatten (__str_nary_intro (.String v))) = yes) (i : Nat) :
    Move l r (rep c (i+1) ++ u) v := by
  have hv := RuleProofs.str_flatten_nary_intro_string_len_lt v (by
    intro he
    rw [he] at h
    have bad (a b d e f g : Term) : __sr_run_step a b d e f g .Stuck = .Stuck := by
      unfold __sr_run_step; split <;> first | rfl | (exfalso; simp_all only [reduceCtorEq])
    rw [bad] at h; contradiction)
  rw [str_flatten_nary_intro_string_char_chain _ hv] at h
  simpa only [Nat.zero_add] using run_all hl hr inc v 0 (by simp) h i

theorem each {l r : Term} {u v : S} (hl : Shape l) (hr : Shape r)
    {z : Term} (hz : Shape z) (inc : ∀ s, Covers z s → Covers l s)
    (h : __sr_each z (.String u) (.String v) l r = yes) :
    ∀ s, Covers z s → Move l r (s ++ u) v := by
  have nl := shape_ok hl
  have nr := shape_ok hr
  induction hz with
  | nil => intro s hs; cases hs
  | exact c ht ih =>
    rw [unionLiteral,bin,__sr_each.eq_6] at h <;> try solve | assumption | intro he; cases he
    obtain ⟨a,b⟩ := eo_and_eq_true_both h
    intro s hs
    cases hs with
    | word s t => exact advance hl hr a
    | skip t hs => exact ih (fun s g => inc _ (.skip _ g)) b _ hs
  | run c ht ih =>
    rw [unionRun,bin,__sr_each.eq_7] at h <;> try solve | assumption | intro he; cases he
    obtain ⟨a,b⟩ := eo_and_eq_true_both h
    intro s hs
    cases hs with
    | run c n t => exact runs hl hr (fun i => inc _ (.run _ _ _)) a n
    | skip t hs => exact ih (fun s g => inc _ (.skip _ g)) b _ hs

def Safe (l r : Term) (x y : W) := ¬ Gap l x y ∧ ¬ Gap r y x
def Stable (l r : Term) (u v : W) :=
  ∀ x y, Safe l r x y → Safe l r (u ++ x) (v ++ y)
def Reject (l r : Term) (u v : W) :=
  ∀ x y, Safe l r x y → u ++ x ≠ v ++ y

theorem move_reject {l r : Term} {u v : S} (h : Move l r u v) :
    Reject l r (vals u) (vals v) := by
  intro x y hs eq
  exact (h x y eq).elim hs.1 hs.2

theorem stable {l r : Term} {u v : S} (hl : Shape l) (hr : Shape r)
    (a : __sr_each l (.String u) (.String v) l r = yes)
    (b : __sr_each r (.String v) (.String u) r l = yes) :
    Stable l r (vals u) (vals v) := by
  intro x y hs
  constructor
  · rintro ⟨s,_,hc,e⟩
    apply move_reject (each hl hr hl (fun _ h => h) a s hc) _ _ hs
    simpa [vals,impl_native_string_to_values] using e
  · rintro ⟨s,_,hc,e⟩
    apply move_reject (each hr hl hr (fun _ h => h) b s hc) y x ⟨hs.2,hs.1⟩
    simpa [vals,impl_native_string_to_values] using e

def Tile (l r x a b : Term) (m : SmtModel) (z : W) (s : S) :=
  let f := imageFn x a
  let g := imageFn x b
  Morph f ∧ Morph g ∧ eval m a = seq (f z) ∧ eval m b = seq (g z) ∧
    Stable l r (f (vals s)) (g (vals s)) ∧ Reject l r (f (vals s)) (g (vals s))

theorem closed {m : SmtModel} {x a b l r : Term} {z : W} (hx : eval m x = seq z)
    (hl : Shape l) (hr : Shape r) (d : Term) (h : __sr_closed d x a b l r = yes) :
    ∃ re, eval m d = .RegLan re ∧ Constrained (Tile l r x a b m z) re := by
  unfold __sr_closed at h
  split at h <;> try solve | cases h
  · exact ⟨.empty,rfl,fun s _ e => by rw [RuleProofs.nativeListInRe_empty] at e; contradiction⟩
  · obtain ⟨h1,ht⟩ := eo_and_eq_true_both h
    obtain ⟨h2,hb⟩ := eo_and_eq_true_both h1
    obtain ⟨h3,ha⟩ := eo_and_eq_true_both h2
    obtain ⟨hs,hstep⟩ := eo_and_eq_true_both h3
    obtain ⟨s,rfl⟩ := eo_is_str_eq_true_string _ hs
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := step_strings hstep
    obtain ⟨t,het,hc⟩ := closed hx hl hr _ ht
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
        change step _ _ _ _ = yes at hstep
        rw [hu,hv] at hstep ha hb
        refine ⟨mf,mg,ef _ _ hx,eg _ _ hx,?_⟩
        rw [fu,gv]
        exact ⟨stable hl hr ha hb,move_reject (advance hl hr hstep)⟩
      · exact hc w hw hg
termination_by sizeOf d
decreasing_by subst_vars; simp

theorem initial (l r : Term) : Safe l r [] [] := by
  have h (t : Term) : ¬ Gap t [] [] := by
    rintro ⟨s,hn,_,he⟩
    simp [vals,impl_native_string_to_values,hn] at he
  exact ⟨h l,h r⟩

theorem no_solution {l r x a b : Term} {m : SmtModel} {s : S} {re : SmtRegLan}
    (h : Constrained (Tile l r x a b m (vals s)) re)
    (hs : native_string_valid s = true)
    (hg : RuleProofs.nativeListInRe s (native_re_concat re (native_re_mult re)) = true)
    (eq : eval m (equal a b) = .Boolean true) : False := by
  obtain ⟨u,v,rfl,hu,hv⟩ := (RuleProofs.nativeListInRe_mk_concat_true_iff_exists_append _ _ _).mp hg
  obtain ⟨hf,hg',ea,eb,_,hr⟩ := h u (RuleProofs.native_string_valid_append_left _ _ hs) hu
  let P := fun t => Stable l r (imageFn x a (vals t)) (imageFn x b (vals t))
  have p : Constrained P re := fun t ht e => (h t ht e).2.2.2.2.1
  have base : P [] := by
    change Stable l r (imageFn x a []) (imageFn x b [])
    rw [morph_nil hf,morph_nil hg']
    exact fun _ _ h => h
  have mk : ∀ i j, P i → P j → P (i ++ j) := by
    intro i j h1 h2
    unfold P
    rw [show vals (i ++ j) = vals i ++ vals j by simp [vals,impl_native_string_to_values],hf,hg']
    intro k n hn
    rw [List.append_assoc,List.append_assoc]
    exact h1 _ _ (h2 k n hn)
  have hv' := c_star base mk p v (RuleProofs.native_string_valid_append_right _ _ hs) hv
  have last := hv' _ _ (initial _ _)
  simp only [List.append_nil] at last
  have e := eq_seq ea eb eq
  rw [show vals (u ++ v) = vals u ++ vals v by simp [vals,impl_native_string_to_values],hf,hg'] at e
  exact hr _ _ last e


abbrev positive (d : Term) := bin .re_concat d
  (bin .re_concat (.Apply (.UOp .re_mult) d) (.Apply (.UOp .str_to_re) (.String [])))

theorem pcp {m : SmtModel} (hm : model_wf m) {x d a b : Term}
    (ht : eo_has_bool_type (bin .str_in_re x (positive d)))
    (he : eval m (bin .str_in_re x (positive d)) = .Boolean true)
    (eq : eval m (equal a b) = .Boolean true)
    (h : __sr_closed d x a b (__sr_cover d x a b) (__sr_cover d x b a) = yes) : False := by
  obtain ⟨s,hx⟩ := string_value hm (re_string ht)
  have ok (x a b l r d : Term) (hl : __sr_closed d x a b l r = yes) :
      l ≠ .Stuck ∧ r ≠ .Stuck := by
    constructor <;> rintro rfl <;> unfold __sr_closed at hl <;> split at hl <;> first | solve | cases hl | contradiction
  obtain ⟨nl,nr⟩ := ok _ _ _ _ _ _ h
  obtain ⟨re,hre,cert⟩ := closed hx (cover_shape _ _ _ _ nl) (cover_shape _ _ _ _ nr) d h
  have hp : eval m (positive d) = .RegLan (native_re_concat re (native_re_mult re)) := by
    have unit (a : SmtRegLan) : native_re_concat a .epsilon = a := by
      cases a <;> rfl
    unfold eval at *
    simp only [positive,bin,__eo_to_smt,__smtx_model_eval,hre,__smtx_model_eval_re_concat,
      __smtx_model_eval_re_mult,__smtx_model_eval_str_to_re,native_pack_string,
      Smtm.native_unpack_pack_seq, List.map_nil,native_str_to_re,impl_native_re_of_list,unit]
  obtain ⟨hv,hm⟩ := re_mem hx hp he
  exact no_solution cert hv hm eq

theorem map_rule {m : SmtModel} (hm : model_wf m) {p q : Term}
    (ht : AllHaveBoolType [p,q])
    (ok : __eo_prog_re_map_conflict (.pf p) (.pf q) ≠ .Stuck) :
    StepRuleProperties m [p,q] (__eo_prog_re_map_conflict (.pf p) (.pf q)) := by
  unfold __eo_prog_re_map_conflict at ok ⊢
  split at ok <;> try contradiction
  rename_i hp hq
  cases hp
  cases hq
  have eq := support_eq_of_eo_eq_true _ _ (eo_requires_args_eq ok)
  subst_vars
  have next := eo_requires_result_ne_stuck ok
  rw [eo_requires_result_eq _ _ _ ok, eo_requires_result_eq _ _ _ next]
  apply refute
  intro ev
  exact pcp hm (ht _ (List.mem_cons_self ..))
    (truth (ev _ (List.mem_cons_self ..)))
    (truth (ev _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))))
    (eo_requires_args_eq next)

end
end MapConflict
