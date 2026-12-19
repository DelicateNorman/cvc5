module
public import Cpc.Proofs.RuleSupport.MapDfa
import all Cpc.Proofs.RuleSupport.MapDfa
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


-- A residual shorter than b: test only proper prefixes. Non-prefixes
-- disagree on a letter and cannot become comparable by appending a.
abbrev short (l r : Machine) (a b u w : Term) :=
 __wm_short (.String l.p) (.String l.k) (.String l.l) (.String l.h) (.String l.f)
   (.String r.l) (.String r.h) (.String r.f) a b u w

private theorem short_step {l r : Machine} (ep : r.p = l.p) (ek : r.k = l.k)
    {a b : S} (u v : S) (h : short l r (.String a) (.String b) (.String u) (strCharChain v) = yes)
    (hlen : b.length < 4294967296) (hv : b = u ++ v)
    (z : S) (hz : z <+: v) (lt : z.length < v.length)
    (ok : l.ok (u ++ z)) : Safe l r ((u ++ z) ++ a) b := by
  induction v generalizing u z with
  | nil => simp at lt
  | cons c cs ih =>
    unfold short at h
    rw [strCharChain,__wm_short] at h <;> try solve | simp
    obtain ⟨ht,tail⟩ := eo_and_eq_true_both h
    cases z with
    | nil =>
      have len : u.length < 4294967296 := by rw [hv,List.length_append] at hlen; omega
      have e : has (.String l.f) (l.read st (flat (.String u))) = yes := by
        rw [flat,str_flatten_nary_intro_string_char_chain u len,read_chain]
        simpa [Machine.ok] using ok
      have t := imply ht e
      rw [List.append_nil]
      apply safe
      unfold covers one Machine.read
      rw [ep,ek]
      exact t
    | cons d ds =>
      obtain ⟨e,pre⟩ := List.cons_prefix_cons.mp hz
      subst d
      simpa only [List.append_assoc,List.singleton_append] using
        ih (u ++ [c]) tail (by simpa using hv) ds pre
          (by simpa using lt) (by simpa using ok)

abbrev side (l r : Machine) (a b s : Term) :=
  __eo_and (__eo_and (__eo_and (__eo_is_str s)
    (short l r a b (.String []) (flat b)))
    (__wm_pair (flat s) (l.read st (flat b)) st))
    (sim l (flat s) a (flat s))

theorem side_step {l r : Machine} (ep : r.p = l.p) (ek : r.k = l.k)
    {a b : S} {s : Term} (ne : ¬ l.ok []) (h : side l r (.String a) (.String b) s = yes)
    {x : S} (hx : l.ok x) : Safe l r (x ++ a) b := by
  obtain ⟨h,hc⟩ := eo_and_eq_true_both h
  obtain ⟨h,hi⟩ := eo_and_eq_true_both h
  obtain ⟨_,hs⟩ := eo_and_eq_true_both h
  have grow := after (m:=l) (a:=a) (b:=b) hi hc
  by_cases small : x <+: b
  · by_cases lt : x.length < b.length
    · have hn : flat (.String b) ≠ .Stuck := by
        intro e
        change short l r _ _ _ (flat (.String b)) = yes at hs
        rw [e] at hs
        unfold short __wm_short at hs
        contradiction
      have len := str_flatten_nary_intro_string_len_lt _ hn
      change short l r (.String a) (.String b) (.String []) (flat (.String b)) = yes at hs
      rw [flat,str_flatten_nary_intro_string_char_chain b len] at hs
      exact short_step ep ek [] b hs len rfl x small lt hx
    · have eq := small.eq_of_length (Nat.le_antisymm small.length_le (Nat.le_of_not_gt lt))
      subst x
      have good := grow [] (by simpa using hx)
      constructor
      · intro z e
        rw [← List.append_cancel_left e]
        exact good
      · intro z e
        have ez : [] = a ++ z := List.append_cancel_left (as:=b) (by simpa using e)
        obtain ⟨ha,hz⟩ := List.append_eq_nil_iff.mp ez.symm
        subst a
        -- If a is empty the first language would have to contain epsilon.
        exact False.elim (ne good)
  constructor
  · intro z hz
    rcases List.append_eq_append_iff.mp hz with ⟨w,hw,_⟩|⟨w,hw,rfl⟩
    · exact (small ⟨w,hw.symm⟩).elim
    · exact grow w (hw ▸ hx)
  · intro z hz
    exact (small ⟨a++z,by simpa [List.append_assoc] using hz.symm⟩).elim

def Stable (l r : Machine) (a b : S) :=
  ∀ x y, Safe l r x y → Safe l r (x ++ a) (y ++ b)

theorem extend_left {l r : Machine} {a b : S}
    (hl : ∀ u, l.ok u → Safe l r (u ++ a) b)
    (hr : ∀ u, r.ok u → Safe r l (u ++ b) a)
    {x y : S} (h : Safe l r x y) :
    ∀ z, x ++ a = y ++ b ++ z → l.ok z := by
  intro z e
  rw [List.append_assoc] at e
  rcases List.append_eq_append_iff.mp e with ⟨u,hu,ha⟩|⟨u,hu,hb⟩
  · exact (hr u (h.2 u hu)).2 z (by simpa [List.append_assoc] using ha)
  · exact (hl u (h.1 u hu)).1 z hb.symm

theorem stable {l r : Machine} (ep : r.p = l.p) (ek : r.k = l.k)
    (nl : ¬ l.ok []) (nr : ¬ r.ok []) {a b : S} {s t : Term}
    (ha : side l r (.String a) (.String b) s = yes)
    (hb : side r l (.String b) (.String a) t = yes) :
    Stable l r a b := by
  have hl : ∀ u, l.ok u → Safe l r (u ++ a) b := fun _ => side_step ep ek nl ha
  have hr : ∀ u, r.ok u → Safe r l (u ++ b) a := fun _ => side_step ep.symm ek.symm nr hb
  intro x y h
  exact ⟨extend_left hl hr h,extend_left hr hl ⟨h.2,h.1⟩⟩

end
end MapConflict
