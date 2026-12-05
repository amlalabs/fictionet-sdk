import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::rules_ok`, the one place proofs read it

`rules_ok` checks a new record of TYPE `kind` at the name `x` against the
data of zone `zone`, in order: nothing below a DNAME (`dname_above`); one
DNAME per owner and nothing below it (`RulesOk.Dname`); CNAME exclusivity
(`RulesOk.Cname`); one NXT per owner (`RulesOk.Nxt`). The first check that
fails refuses as `Conflict`. `rules_ok_effect` states it as `RulesOk.Run`.

The translation repeats the CNAME and NXT checks after each way of reaching
them; each is one relation here. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

set_option linter.unusedSimpArgs false

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The DNAME rule (RFC 6672 2.4): whether a new record of TYPE `kind` passes. -/
inductive RulesOk.Dname (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8)
    (kind : U16) : Bool → Prop
  | notDname (notDname : ¬ kind = responder.store.DNAME) : RulesOk.Dname s zone x kind true
  | taken {i : Usize} (isDname : kind = responder.store.DNAME)
      (first : responder.store.Server.first_at MI s zone x 0#usize (some responder.store.DNAME) =
        ok (some i)) :
      RulesOk.Dname s zone x kind false
  | below (isDname : kind = responder.store.DNAME)
      (first : responder.store.Server.first_at MI s zone x 0#usize (some responder.store.DNAME) =
        ok none)
      (below : responder.store.Server.below_owner MI s zone x = ok true) :
      RulesOk.Dname s zone x kind false
  | clear (isDname : kind = responder.store.DNAME)
      (first : responder.store.Server.first_at MI s zone x 0#usize (some responder.store.DNAME) =
        ok none)
      (below : responder.store.Server.below_owner MI s zone x = ok false) :
      RulesOk.Dname s zone x kind true

/-- CNAME exclusivity (RFC 1034 3.6.2, RFC 2181 10.1): whether a new record
of TYPE `kind` passes. -/
inductive RulesOk.Cname (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8)
    (kind : U16) : Bool → Prop
  | others (isCname : kind = responder.store.CNAME)
      (others : responder.store.Server.other_than_cname MI s zone x = ok true) :
      RulesOk.Cname s zone x kind false
  | twice {i : Usize} (isCname : kind = responder.store.CNAME)
      (others : responder.store.Server.other_than_cname MI s zone x = ok false)
      (first : responder.store.Server.first_at MI s zone x 0#usize (some responder.store.CNAME) =
        ok (some i)) :
      RulesOk.Cname s zone x kind false
  | alone (isCname : kind = responder.store.CNAME)
      (others : responder.store.Server.other_than_cname MI s zone x = ok false)
      (first : responder.store.Server.first_at MI s zone x 0#usize (some responder.store.CNAME) =
        ok none) :
      RulesOk.Cname s zone x kind true
  | beside (notCname : ¬ kind = responder.store.CNAME)
      (beside : responder.store.beside_cname kind = ok true) : RulesOk.Cname s zone x kind true
  | taken {i : Usize} (notCname : ¬ kind = responder.store.CNAME)
      (beside : responder.store.beside_cname kind = ok false)
      (first : responder.store.Server.first_at MI s zone x 0#usize (some responder.store.CNAME) =
        ok (some i)) :
      RulesOk.Cname s zone x kind false
  | free (notCname : ¬ kind = responder.store.CNAME)
      (beside : responder.store.beside_cname kind = ok false)
      (first : responder.store.Server.first_at MI s zone x 0#usize (some responder.store.CNAME) =
        ok none) :
      RulesOk.Cname s zone x kind true

/-- One NXT per owner (RFC 2181 5.3.2): whether a new record of TYPE `kind` passes. -/
inductive RulesOk.Nxt (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8)
    (kind : U16) : Bool → Prop
  | notNxt (notNxt : ¬ kind = responder.store.NXT) : RulesOk.Nxt s zone x kind true
  | taken {i : Usize} (isNxt : kind = responder.store.NXT)
      (first : responder.store.Server.first_at MI s zone x 0#usize (some responder.store.NXT) =
        ok (some i)) :
      RulesOk.Nxt s zone x kind false
  | clear (isNxt : kind = responder.store.NXT)
      (first : responder.store.Server.first_at MI s zone x 0#usize (some responder.store.NXT) =
        ok none) :
      RulesOk.Nxt s zone x kind true

/-- What `rules_ok` answers: the first check that fails, or `Ok`. -/
inductive RulesOk.Run (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8)
    (kind : U16) : core.result.Result Unit responder.Refusal → Prop
  | above {i : Usize} (above : responder.store.Server.dname_above MI s zone x 0#usize = ok (some i)) :
      RulesOk.Run s zone x kind (core.result.Result.Err responder.Refusal.Conflict)
  | dname (above : responder.store.Server.dname_above MI s zone x 0#usize = ok none)
      (dname : RulesOk.Dname MI s zone x kind false) :
      RulesOk.Run s zone x kind (core.result.Result.Err responder.Refusal.Conflict)
  | cname (above : responder.store.Server.dname_above MI s zone x 0#usize = ok none)
      (dname : RulesOk.Dname MI s zone x kind true) (cname : RulesOk.Cname MI s zone x kind false) :
      RulesOk.Run s zone x kind (core.result.Result.Err responder.Refusal.Conflict)
  | nxt (above : responder.store.Server.dname_above MI s zone x 0#usize = ok none)
      (dname : RulesOk.Dname MI s zone x kind true) (cname : RulesOk.Cname MI s zone x kind true)
      (nxt : RulesOk.Nxt MI s zone x kind false) :
      RulesOk.Run s zone x kind (core.result.Result.Err responder.Refusal.Conflict)
  | pass (above : responder.store.Server.dname_above MI s zone x 0#usize = ok none)
      (dname : RulesOk.Dname MI s zone x kind true) (cname : RulesOk.Cname MI s zone x kind true)
      (nxt : RulesOk.Nxt MI s zone x kind true) :
      RulesOk.Run s zone x kind (core.result.Result.Ok ())

-- The NXT check, after the CNAME check passed (`hcn`), read off `h`.
set_option hygiene false in
local macro "nxt_leaf" : tactic => `(tactic| (
  by_cases hn : kind = responder.store.NXT
  · rw [ite_yes hn] at h
    obtain ⟨o3, ho3, h⟩ := bind_ok_iff.mp h
    cases o3 with
    | some j =>
      have e : ok (core.result.Result.Err responder.Refusal.Conflict) = ok r := h
      rw [← DnsEffect.Lib.ok_inj e]
      exact RulesOk.Run.nxt habove hdn hcn (RulesOk.Nxt.taken hn ho3)
    | none =>
      have e : ok (core.result.Result.Ok ()) = ok r := h
      rw [← DnsEffect.Lib.ok_inj e]
      exact RulesOk.Run.pass habove hdn hcn (RulesOk.Nxt.clear hn ho3)
  · rw [ite_no hn] at h
    rw [← DnsEffect.Lib.ok_inj h]
    exact RulesOk.Run.pass habove hdn hcn (RulesOk.Nxt.notNxt hn)))

-- The CNAME and NXT checks, after the DNAME checks passed (`hdn`), read off `h`.
set_option hygiene false in
local macro "cname_leaf" : tactic => `(tactic| (
  by_cases hc : kind = responder.store.CNAME
  · rw [ite_yes hc] at h
    obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
    cases b3
    · obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      cases o2 with
      | some j =>
        have e : ok (core.result.Result.Err responder.Refusal.Conflict) = ok r := h
        rw [← DnsEffect.Lib.ok_inj e]
        exact RulesOk.Run.cname habove hdn (RulesOk.Cname.twice hc hb3 ho2)
      | none =>
        have hcn := RulesOk.Cname.alone hc hb3 ho2
        change (if kind = responder.store.NXT then _ else _) = ok r at h
        nxt_leaf
    · have e : ok (core.result.Result.Err responder.Refusal.Conflict) = ok r := h
      rw [← DnsEffect.Lib.ok_inj e]
      exact RulesOk.Run.cname habove hdn (RulesOk.Cname.others hc hb3)
  · rw [ite_no hc] at h
    obtain ⟨b3, hb3, h⟩ := bind_ok_iff.mp h
    cases b3
    · obtain ⟨o2, ho2, h⟩ := bind_ok_iff.mp h
      cases o2 with
      | some j =>
        have e : ok (core.result.Result.Err responder.Refusal.Conflict) = ok r := h
        rw [← DnsEffect.Lib.ok_inj e]
        exact RulesOk.Run.cname habove hdn (RulesOk.Cname.taken hc hb3 ho2)
      | none =>
        have hcn := RulesOk.Cname.free hc hb3 ho2
        change (if kind = responder.store.NXT then _ else _) = ok r at h
        nxt_leaf
    · have hcn : RulesOk.Cname MI s zone x kind true := RulesOk.Cname.beside hc hb3
      change (if kind = responder.store.NXT then _ else _) = ok r at h
      nxt_leaf))

-- Running the checks from a run's facts: the DNAME, CNAME and NXT checks
-- that pass (`*_pass`, leaving the next check) or fail (`*_fail`).
set_option hygiene false in
local macro "dname_pass " t:tactic : tactic => `(tactic| (
  cases hdn with
  | notDname hd => (rw [ite_no hd]; $t)
  | clear hd h1 h2 =>
    (simp only [ite_yes hd, h1, bind_ok, core.option.Option.is_some, Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte, h2]; $t)))

set_option hygiene false in
local macro "dname_fail" : tactic => `(tactic| (
  cases hdn with
  | taken hd h1 => simp only [ite_yes hd, h1, bind_ok, core.option.Option.is_some, Option.isSome_some, Option.isSome_none, ↓reduceIte]
  | below hd h1 h2 =>
    simp only [ite_yes hd, h1, bind_ok, core.option.Option.is_some, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      h2]))

set_option hygiene false in
local macro "cname_pass " t:tactic : tactic => `(tactic| (
  cases hcn with
  | alone hc h1 h2 =>
    (simp only [ite_yes hc, h1, bind_ok, Bool.false_eq_true, ↓reduceIte, h2,
      core.option.Option.is_some, Option.isSome_some, Option.isSome_none]; $t)
  | beside hc h1 => (simp only [ite_no hc, h1, bind_ok, ↓reduceIte]; $t)
  | free hc h1 h2 =>
    (simp only [ite_no hc, h1, bind_ok, Bool.false_eq_true, ↓reduceIte, h2,
      core.option.Option.is_some, Option.isSome_some, Option.isSome_none]; $t)))

set_option hygiene false in
local macro "cname_fail" : tactic => `(tactic| (
  cases hcn with
  | others hc h1 => simp only [ite_yes hc, h1, bind_ok, ↓reduceIte]
  | twice hc h1 h2 =>
    simp only [ite_yes hc, h1, bind_ok, Bool.false_eq_true, ↓reduceIte, h2,
      core.option.Option.is_some, Option.isSome_some, Option.isSome_none]
  | taken hc h1 h2 =>
    simp only [ite_no hc, h1, bind_ok, Bool.false_eq_true, ↓reduceIte, h2,
      core.option.Option.is_some, Option.isSome_some, Option.isSome_none]))

set_option hygiene false in
local macro "nxt_pass" : tactic => `(tactic| (
  cases hnx with
  | notNxt hn => simp only [ite_no hn]
  | clear hn h1 =>
    simp only [ite_yes hn, h1, bind_ok, core.option.Option.is_some, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]))

set_option hygiene false in
local macro "nxt_fail" : tactic => `(tactic| (
  cases hnx with
  | taken hn h1 => simp only [ite_yes hn, h1, bind_ok, core.option.Option.is_some, Option.isSome_some, Option.isSome_none, ↓reduceIte]))

/-- The effect of `Server::rules_ok`. -/
theorem rules_ok_effect (s : responder.Server M Z R B O S X) (zone : Usize) (x : Slice U8)
    (kind : U16) (r : core.result.Result Unit responder.Refusal) :
    responder.store.Server.rules_ok MI s zone x kind = ok r ↔ RulesOk.Run MI s zone x kind r := by
  unfold responder.store.Server.rules_ok
  constructor
  · intro h
    obtain ⟨o, habove, h⟩ := bind_ok_iff.mp h
    cases o with
    | some i =>
      have e : ok (core.result.Result.Err responder.Refusal.Conflict) = ok r := h
      rw [← DnsEffect.Lib.ok_inj e]
      exact RulesOk.Run.above habove
    | none =>
      change (if kind = responder.store.DNAME then _ else _) = ok r at h
      by_cases hd : kind = responder.store.DNAME
      · rw [ite_yes hd] at h
        obtain ⟨o1, ho1, h⟩ := bind_ok_iff.mp h
        cases o1 with
        | some j =>
          have e : ok (core.result.Result.Err responder.Refusal.Conflict) = ok r := h
          rw [← DnsEffect.Lib.ok_inj e]
          exact RulesOk.Run.dname habove (RulesOk.Dname.taken hd ho1)
        | none =>
          obtain ⟨b2, hb2, h⟩ := bind_ok_iff.mp h
          cases b2
          · have hdn := RulesOk.Dname.clear hd ho1 hb2
            change (if kind = responder.store.CNAME then _ else _) = ok r at h
            cname_leaf
          · have e : ok (core.result.Result.Err responder.Refusal.Conflict) = ok r := h
            rw [← DnsEffect.Lib.ok_inj e]
            exact RulesOk.Run.dname habove (RulesOk.Dname.below hd ho1 hb2)
      · rw [ite_no hd] at h
        have hdn : RulesOk.Dname MI s zone x kind true := RulesOk.Dname.notDname hd
        cname_leaf
  · intro hr
    cases hr with
    | above ho => simp only [ho, bind_ok, core.option.Option.is_some, Option.isSome_some, Option.isSome_none, ↓reduceIte]
    | dname ho hdn =>
      simp only [ho, bind_ok, core.option.Option.is_some, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      dname_fail
    | cname ho hdn hcn =>
      simp only [ho, bind_ok, core.option.Option.is_some, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      dname_pass (cname_fail)
    | nxt ho hdn hcn hnx =>
      simp only [ho, bind_ok, core.option.Option.is_some, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      dname_pass (cname_pass (nxt_fail))
    | pass ho hdn hcn hnx =>
      simp only [ho, bind_ok, core.option.Option.is_some, Option.isSome_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      dname_pass (cname_pass (nxt_pass))

end DnsEffect.Responder.Store
