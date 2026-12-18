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

public section
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
open Smtm SmtEval Eo RuleProofs StrEqReplSupport StrReplaceAllSupport
namespace Residual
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

theorem preserves_contains {f : W → W} (hf : Morph f) (s t : W)
    (h : native_seq_contains s t = true) :
    native_seq_contains (f s) (f t) = true := by
  obtain ⟨u,v,rfl⟩ := (native_seq_contains_iff_decomp s t).mp h
  rw [hf, hf]
  exact native_seq_contains_of_decomp _ _ _

theorem introduces (s p r : W) (hne : p ≠ [])
    (h : native_seq_contains s p = true) :
    native_seq_contains (native_seq_replace_all s p r) r = true := by
  have hi : 0 ≤ native_seq_indexof s p 0 := of_decide_eq_true h
  rw [replace_all_step _ _ _ hne hi]
  exact native_seq_contains_of_decomp _ _ _

/-- The left context of the first occurrence cannot already contain the pattern. -/
theorem first_absent (x p : W) (ne : p ≠ [])
    (h : 0 ≤ native_seq_indexof x p 0) :
    native_seq_contains (x.take (native_seq_indexof x p 0).toNat) p = false := by
  let k := (native_seq_indexof x p 0).toNat
  have hk : k ≤ x.length := Nat.le_trans (Nat.le_add_right ..) (native_seq_indexof_zero_bounds_of_nonneg x p h)
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨u,v,hv⟩ := (native_seq_contains_iff_decomp _ _).mp bad
  have hx : x = u ++ p ++ (v ++ x.drop k) := by
    rw [← List.append_assoc, ← hv]
    exact (List.take_append_drop k x).symm
  have bound : u.length + p.length ≤ x.length := by
    apply Nat.le_trans _ hk
    have hl : (x.take k).length = k := by simp [hk]
    rw [hv, List.length_append, List.length_append] at hl
    omega
  have pre : native_seq_prefix_eq p (x.drop u.length) = true := by
    rw [hx, List.append_assoc, List.drop_left]
    exact native_seq_prefix_eq_append_self _ _
  have le := (native_seq_indexof_zero_le_of_prefix_at x p u.length bound pre).2
  have hl : (x.take k).length = k := by simp [hk]
  rw [hv, List.length_append, List.length_append] at hl
  have hp := List.length_pos_iff.mpr ne
  have hle : k ≤ u.length := Int.toNat_le.mpr le
  omega

def Period (w x : W) := x ++ w = w ++ x

theorem join {w x y : W} (hx : Period w x) (hy : Period w y) :
    Period w (x ++ y) := by
  unfold Period at *
  rw [List.append_assoc, hy, ← List.append_assoc, hx, List.append_assoc]

def power (w : W) : Nat → W
  | 0 => []
  | n+1 => w ++ power w n

theorem long {w : W} (h : w ≠ []) (n : Nat) : n ≤ (power w n).length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have := List.length_pos_iff.mpr h
    rw [power, List.length_append]
    omega

theorem periodic_power {w x : W} (h : Period w x) (n : Nat) :
    Period (power w n) x := by
  induction n with
  | zero => simp [power, Period]
  | succ n ih => exact Eq.symm (join (w := x) (Eq.symm h) (Eq.symm ih))

theorem shorter {x y z : W} (h : x <+: z) (g : y <+: z) (l : x.length ≤ y.length) :
    x <+: y := by
  rcases List.prefix_or_prefix_of_prefix h g with p|p
  · exact p
  · rw [p.eq_of_length (Nat.le_antisymm p.length_le l)]

theorem common_prefix {w x y : W} (hn : w ≠ []) (hx : Period w x) (hy : Period w y)
    (le : x.length ≤ y.length) : x <+: y := by
  let z := power w y.length
  have aux : ∀ t, Period w t → t.length ≤ y.length → t <+: z := by
    intro t ht lt
    have hp : t ++ z = z ++ t := periodic_power ht _
    exact shorter (List.prefix_append t z) (hp.symm ▸ List.prefix_append z t : z <+: t ++ z)
      (Nat.le_trans lt (long hn _))
  exact shorter (aux x hx le) (aux y hy (le_refl _)) le

theorem common_eq {w x y : W} (hn : w ≠ []) (hx : Period w x) (hy : Period w y)
    (eq : x.length = y.length) : x = y :=
  (common_prefix hn hx hy eq.le).eq_of_length eq

theorem commute {w x y : W} (hn : w ≠ []) (hx : Period w x) (hy : Period w y) :
    x ++ y = y ++ x :=
  common_eq hn (join hx hy) (join hy hx) (by simp [Nat.add_comm])

theorem common_suffix {w x y : W} (hn : w ≠ []) (hx : Period w x) (hy : Period w y)
    (le : x.length ≤ y.length) : x <:+ y := by
  have hc := commute hn hx hy
  rcases List.suffix_or_suffix_of_suffix (List.suffix_append y x)
      (hc ▸ List.suffix_append x y : y <:+ y ++ x) with p|p
  · exact p
  · rw [p.eq_of_length (Nat.le_antisymm p.length_le le)]

theorem common_contains {w x y : W} (hn : w ≠ []) (hx : Period w x) (hy : Period w y)
    (le : x.length ≤ y.length) : native_seq_contains y x = true := by
  obtain ⟨r, rfl⟩ := common_prefix hn hx hy le
  simpa using native_seq_contains_of_decomp [] x r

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

theorem matches_star {w : W} {p x : S} (hp : Period w (vals p))
    (h : Smtm.native_str_in_re (vals x) (.star (lit p)) = true) :
    Period w (vals x) := by
  rw [← native_str_in_re_eq_model, RuleProofs.native_str_in_re, Bool.and_eq_true] at h
  refine star_ind (r := lit p) (fun y => Period w (vals y))
     (by simp [Period, vals, impl_native_string_to_values]) ?_ x h.1 h.2
  intro a b hv ha hb
  have he : a = p := literal_mem hv ha
  subst a
  simpa only [vals, impl_native_string_to_values, List.map_append] using join hp hb

abbrev eval (m : SmtModel) (t : Term) := __smtx_model_eval m (__eo_to_smt t)
abbrev seq (x : W) := SmtValue.Seq (native_pack_seq SmtType.Char x)
abbrev bin (op : UserOp) (x y : Term) := Term.Apply (.Apply (.UOp op) x) y
abbrev cat := bin .str_concat
abbrev equal := bin .eq
abbrev neg (x : Term) := Term.Apply (.UOp .not) x
abbrev pair (s t : Term) := cat s (cat t (.String []))
abbrev comm (x w : Term) := equal (pair x w) (pair w x)
abbrev starTerm (p : S) :=
  Term.Apply (.UOp .re_mult) (.Apply (.UOp .str_to_re) (.String p))

theorem truth {m : SmtModel} {t : Term} (h : eo_interprets m t true) :
    eval m t = .Boolean true := by
  cases h with
  | intro_true _ he => exact he

theorem lit_eval (m : SmtModel) (p : S) : eval m (.String p) = seq (vals p) := by
  exact model_eval_string_eq m p

theorem cat_eval {m : SmtModel} {s t : Term} {x y : W}
    (hs : eval m s = seq x) (ht : eval m t = seq y) :
    eval m (cat s t) = seq (x ++ y) := by
  change __smtx_model_eval m (.str_concat (__eo_to_smt s) (__eo_to_smt t)) = _
  unfold eval at hs ht
  simp [__smtx_model_eval, hs,ht,seq,__smtx_model_eval_str_concat,
        Smtm.native_unpack_pack_seq,elem_typeof_pack_seq,native_seq_concat]

theorem pair_eval {m : SmtModel} {s t : Term} {x y : W}
    (hs : eval m s = seq x) (ht : eval m t = seq y) :
    eval m (pair s t) = seq (x ++ y) := by
  have h : eval m (.String []) = seq [] := lit_eval m []
  simpa using cat_eval hs (cat_eval ht h)

theorem eq_eval {m : SmtModel} {s t : Term} {x y : W}
    (hs : eval m s = seq x) (ht : eval m t = seq y) :
    eval m (equal s t) = .Boolean (decide (x = y)) := by
  change __smtx_model_eval m (.eq (__eo_to_smt s) (__eo_to_smt t)) = _
  unfold eval at hs ht
  have inj : native_pack_seq .Char x = native_pack_seq .Char y ↔ x = y :=
    ⟨fun h => by simpa [Smtm.native_unpack_pack_seq] using congrArg native_unpack_seq h,
     fun h => by rw [h]⟩
  simp [__smtx_model_eval, hs, ht, seq, __smtx_model_eval_eq, native_veq, inj]

theorem comm_eval {m : SmtModel} {s t : Term} {x w : W}
    (hs : eval m s = seq x) (ht : eval m t = seq w) :
    eval m (comm s t) = .Boolean true ↔ Period w x := by
  rw [eq_eval (pair_eval hs ht) (pair_eval ht hs)]
  simp [Period]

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

theorem contains_eval {m : SmtModel} {s t : Term} {x y : W}
    (hs : eval m s = seq x) (ht : eval m t = seq y) :
    eval m (bin .str_contains s t) = .Boolean (native_seq_contains x y) := by
  change __smtx_model_eval m (.str_contains (__eo_to_smt s) (__eo_to_smt t)) = _
  unfold eval at hs ht
  simp [__smtx_model_eval,hs,ht,seq,__smtx_model_eval_str_contains,Smtm.native_unpack_pack_seq]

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

theorem typed_comm {s t : Term} (hs : StringTerm s) (ht : StringTerm t) :
    eo_has_bool_type (comm s t) := by
  change __smtx_typeof (.eq (.str_concat (__eo_to_smt s) (.str_concat (__eo_to_smt t) (.String [])))
      (.str_concat (__eo_to_smt t) (.str_concat (__eo_to_smt s) (.String [])))) = .Bool
  unfold StringTerm at hs ht
  simp only [__smtx_typeof,hs,ht]
  rfl

theorem delete_border (s p : W) (hne : p ≠ [])
    (hi : 0 ≤ native_seq_indexof s p 0) :
    let u := s.take (native_seq_indexof s p 0).toNat
    native_seq_replace s p [] <:+ s ↔ u <:+ p ∧ u.length < p.length := by
  let u := s.take (native_seq_indexof s p 0).toNat
  let v := s.drop ((native_seq_indexof s p 0).toNat + p.length)
  have hs : u ++ p ++ v = s := native_seq_indexof_zero_decomp_take_drop _ _ hi
  have hr : native_seq_replace s p [] = u ++ v := by
    rw [native_seq_replace_eq_indexof, ite_eq_right (not_lt_of_ge hi), List.append_nil]
  have absent : ¬ (p <:+ u) := by
    rintro ⟨a,h⟩
    have no : native_seq_contains u p = false := first_absent s p hne hi
    rw [← h] at no
    have yes := native_seq_contains_of_decomp a p []
    simp [no] at yes
  change native_seq_replace s p [] <:+ s ↔ u <:+ p ∧ _
  rw [hr]
  constructor
  · rintro ⟨a,ha⟩
    have hl : u <:+ u ++ p :=
      ⟨a,List.append_cancel_right ((List.append_assoc a u v).trans (ha.trans hs.symm))⟩
    have g := (List.suffix_or_suffix_of_suffix hl (List.suffix_append u p)).resolve_right absent
    refine ⟨g,lt_of_le_of_ne g.length_le ?_⟩
    intro eq
    exact absent (by rw [g.eq_of_length eq])
  · rintro ⟨h,_⟩
    obtain ⟨a,ha⟩ := (List.suffix_append_of_suffix (l₂ := u) h)
    exact ⟨a, (List.append_assoc a u v).symm.trans (by rw [ha,hs])⟩

theorem equal_length (s p t : W) (hne : p ≠ t) (hlen : p.length = t.length) :
    native_seq_replace s p t <:+ s ↔ native_seq_contains s p = false := by
  rw [← native_seq_replace_eq_self_iff_contains_false _ _ _ hne]
  exact ⟨fun h => h.eq_of_length (native_seq_replace_length_eq_of_same_len _ _ _ hlen),
    fun h => by rw [h]⟩

theorem cut_end (y : W) (n : Nat) (h : n ≤ y.length) :
    native_seq_extract y (Int.ofNat y.length - Int.ofNat n) (Int.ofNat n) =
      y.drop (y.length - n) := by
  by_cases hn : n = 0
  · subst n
    simp [native_seq_extract]
  have e : Int.ofNat y.length - (Int.ofNat y.length - Int.ofNat n) = Int.ofNat n := by omega
  have e' : (Int.ofNat y.length - Int.ofNat n).toNat = y.length - n := by simp
  unfold native_seq_extract
  dsimp only
  rw [ite_eq_right (by simp; omega),e,e',min_self,show (Int.ofNat n).toNat = n by rfl]
  exact List.take_of_length_le (by rw [List.length_drop]; omega)

theorem suffix_test (x y : W) (h : x.length ≤ y.length) :
    __smtx_model_eval_str_suffixof (seq x) (seq y) =
      .Boolean (decide (x = y.drop (y.length - x.length))) := by
  have inj : ∀ z : W, native_pack_seq .Char x = native_pack_seq .Char z ↔ x = z :=
    fun z => ⟨fun h => by simpa [Smtm.native_unpack_pack_seq] using congrArg native_unpack_seq h,
     fun h => by rw [h]⟩
  simp only [__smtx_model_eval_str_suffixof, seq, __smtx_model_eval_str_len, native_seq_len,
    Smtm.native_unpack_pack_seq, __smtx_model_eval__, native_zplus,native_zneg,
    ← sub_eq_add_neg, __smtx_model_eval_str_substr, elem_typeof_pack_seq]
  rw [cut_end y x.length h]
  simp [__smtx_model_eval_eq,native_veq,inj]

-- CPC represents distinct arguments as an internal typed list.
set_option linter.internalConstructors false in
abbrev distinctBool (s t : Term) :=
  Term.Apply (.UOp .distinct) (bin UserOp._at__at_TypedList_cons s
    (bin UserOp._at__at_TypedList_cons t (.Apply (.UOp UserOp._at__at_TypedList_nil) .Bool)))

theorem not_distinct {m : SmtModel} {s t : Term} {b : Bool}
    (hs : eval m s = .Boolean b) (ht : eval m t = .Boolean b) :
    ¬ eo_interprets m (distinctBool s t) true := by
  intro h
  have e := truth h
  unfold eval distinctBool bin at e
  rw [__eo_to_smt] at e
  unfold native_ite at e
  split at e
  · simp [__smtx_model_eval] at e
  · unfold eval at hs ht
    simp [__eo_to_smt_distinct,__eo_to_smt_distinct_pairs,__smtx_model_eval,hs,ht,
          __smtx_model_eval_and,__smtx_model_eval_not,__smtx_model_eval_eq,native_veq,
          native_and,native_not] at e

abbrev del (s p : Term) := Term.Apply (bin .str_replace s p) (.String [])

theorem delete_eval {m : SmtModel} {s p : Term} {x a : W}
    (hs : eval m s = seq x) (hp : eval m p = seq a) :
    eval m (del s p) = seq (native_seq_replace x a []) := by
  have he := strReplace_eval_eq m s p (.String []) _ _ _ hs hp (lit_eval m [])
  simpa [eval,del,bin,seq,Smtm.native_unpack_pack_seq,elem_typeof_pack_seq,vals,
    impl_native_string_to_values] using he

theorem pre_cut (x y : W) (h : x.length ≤ y.length) :
    native_seq_extract y 0 (Int.ofNat x.length) = y.take x.length := by
  cases x with
  | nil => simp [native_seq_extract]
  | cons a x =>
    have ne : y ≠ [] := List.length_pos_iff.mp (lt_of_lt_of_le (by simp) h)
    have hi : ((a :: x).length : Int) ≤ (y.length : Int) := by exact_mod_cast h
    simp [native_seq_extract,ne]
    have pos : ¬ ((x.length : Int) + 1 ≤ 0) := by omega
    rw [ite_eq_right pos, min_eq_left (by simpa using hi)]
    simp

theorem pre_eval {m : SmtModel} {s t : Term} {x y : W}
    (hs : eval m s = seq x) (ht : eval m t = seq y) (le : x.length ≤ y.length) :
    eval m (bin .str_prefixof s t) = .Boolean (decide (x = y.take x.length)) := by
  change __smtx_model_eval m (.str_prefixof (__eo_to_smt s) (__eo_to_smt t)) = _
  unfold eval at hs ht
  have inj : ∀ z : W, native_pack_seq .Char x = native_pack_seq .Char z ↔ x = z :=
    fun z => ⟨fun h => by simpa [Smtm.native_unpack_pack_seq] using congrArg native_unpack_seq h,
     fun h => by rw [h]⟩
  simp only [__smtx_model_eval,hs,ht,__smtx_model_eval_str_prefixof,seq,__smtx_model_eval_str_len,
    native_seq_len,Smtm.native_unpack_pack_seq,__smtx_model_eval_str_substr,elem_typeof_pack_seq]
  rw [pre_cut x y le]
  simp [__smtx_model_eval_eq,native_veq,inj]

theorem suffix_eval {m : SmtModel} {s t : Term} {x y : W}
    (hs : eval m s = seq x) (ht : eval m t = seq y) (le : x.length ≤ y.length) :
    eval m (bin .str_suffixof s t) = .Boolean (decide (x = y.drop (y.length - x.length))) := by
  change __smtx_model_eval m (.str_suffixof (__eo_to_smt s) (__eo_to_smt t)) = _
  unfold eval at hs ht
  simp only [__smtx_model_eval,hs,ht]
  exact suffix_test _ _ le

theorem replace_eval {m : SmtModel} {s p t : Term} {x a b : W}
    (hs : eval m s = seq x) (hp : eval m p = seq a) (ht : eval m t = seq b) :
    eval m (.Apply (bin .str_replace s p) t) = seq (native_seq_replace x a b) := by
  have he := strReplace_eval_eq m s p t _ _ _ hs hp ht
  simpa [eval,bin,seq,Smtm.native_unpack_pack_seq,elem_typeof_pack_seq] using he

theorem pref_bool {x y : W} {m : SmtModel} {s t : Term}
    (hs : eval m s = seq x) (ht : eval m t = seq y) :
    eval m (bin .str_prefixof s t) = .Boolean (decide (x = y.take x.length)) := by
  by_cases le : x.length ≤ y.length
  · exact pre_eval hs ht le
  change __smtx_model_eval m (.str_prefixof (__eo_to_smt s) (__eo_to_smt t)) = _
  unfold eval at hs ht
  have inj : ∀ z : W, native_pack_seq .Char x = native_pack_seq .Char z ↔ x = z :=
    fun z => ⟨fun h => by simpa [Smtm.native_unpack_pack_seq] using congrArg native_unpack_seq h,
     fun h => by rw [h]⟩
  have cut : native_seq_extract y 0 (Int.ofNat x.length) = y.take x.length := by
    cases y with
    | nil => simp [native_seq_extract]
    | cons a y =>
      have hi : (y.length : Int) + 1 ≤ (x.length : Int) := by simp at le; omega
      have hn : x ≠ [] := List.length_pos_iff.mp (by omega)
      simp [native_seq_extract,hn,min_eq_right hi,List.take_of_length_le (le_of_not_ge le)]
  simp only [__smtx_model_eval,hs,ht,__smtx_model_eval_str_prefixof,seq,__smtx_model_eval_str_len,
    native_seq_len,Smtm.native_unpack_pack_seq,__smtx_model_eval_str_substr,elem_typeof_pack_seq]
  rw [cut]
  simp [__smtx_model_eval_eq,native_veq,inj]

def distinctStr (s t : Term) :=
  Term.Apply (.UOp .distinct) (bin UserOp._at__at_TypedList_cons s
    (bin UserOp._at__at_TypedList_cons t (.Apply (.UOp UserOp._at__at_TypedList_nil)
      (.Apply (.UOp .Seq) (.UOp .Char)))))

theorem diff {m : SmtModel} {s t : Term} {x : W}
    (hs : eval m s = seq x) (ht : eval m t = seq x) :
    eval m (distinctStr s t) ≠ .Boolean true := by
  intro e
  unfold eval at hs ht
  unfold eval distinctStr bin at e
  rw [__eo_to_smt] at e
  unfold native_ite at e
  split at e
  · simp [__smtx_model_eval] at e
  · simp [__eo_to_smt_distinct,__eo_to_smt_distinct_pairs,__smtx_model_eval,hs,ht,seq,
          __smtx_model_eval_and,__smtx_model_eval_not,__smtx_model_eval_eq,native_veq,
          native_and,native_not] at e

theorem neg_false {m : SmtModel} {s : Term}
    (h : eval m (neg s) = .Boolean true) (e : eval m s = .Boolean true) : False := by
  change __smtx_model_eval m (.not (__eo_to_smt s)) = _ at h
  unfold eval at e
  simp [__smtx_model_eval,e,__smtx_model_eval_not,native_not] at h

theorem eq_seq {m : SmtModel} {s t : Term} {x y : W}
    (hs : eval m s = seq x) (ht : eval m t = seq y)
    (he : eval m (equal s t) = .Boolean true) : x = y := by
  rw [eq_eval hs ht] at he
  exact of_decide_eq_true (SmtValue.Boolean.inj he)

theorem same {m : SmtModel} {a b : Term} {x : W}
    (ha : eval m a = seq x) (hb : eval m b = seq x) :
    eval m (equal a b) = .Boolean true := by rw [eq_eval ha hb]; simp

end
end Residual
