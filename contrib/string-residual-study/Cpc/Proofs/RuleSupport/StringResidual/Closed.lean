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
public section
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000
open Smtm SmtEval Eo RuleProofs Residual SR StrEqReplSupport StrReplaceAllSupport
namespace SR
noncomputable section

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

theorem pcp {m : SmtModel} (hm : model_wf m) {x d a b : Term}
    (ht : eo_has_bool_type (bin .str_in_re x (.Apply (.UOp .re_plus) d)))
    (he : eval m (bin .str_in_re x (.Apply (.UOp .re_plus) d)) = .Boolean true)
    (eq : eval m (equal a b) = .Boolean true)
    (h : __sr_closed d x a b (__sr_cover d x a b) (__sr_cover d x b a) = yes) : False := by
  obtain ⟨s,hx⟩ := string_value hm (re_string ht)
  have ok (x a b l r d : Term) (hl : __sr_closed d x a b l r = yes) :
      l ≠ .Stuck ∧ r ≠ .Stuck := by
    constructor <;> rintro rfl <;> unfold __sr_closed at hl <;> split at hl <;> first | solve | cases hl | contradiction
  obtain ⟨nl,nr⟩ := ok _ _ _ _ _ _ h
  obtain ⟨re,hre,cert⟩ := closed hx (cover_shape _ _ _ _ nl) (cover_shape _ _ _ _ nr) d h
  have hp : eval m (.Apply (.UOp .re_plus) d) = .RegLan (native_re_concat re (native_re_mult re)) := by
    unfold eval at *
    simp only [__eo_to_smt,__smtx_model_eval,hre,__smtx_model_eval_re_plus,
      __smtx_model_eval_re_concat,__smtx_model_eval_re_mult]
  obtain ⟨hv,hm⟩ := re_mem hx hp he
  exact no_solution cert hv hm eq

end
end SR
