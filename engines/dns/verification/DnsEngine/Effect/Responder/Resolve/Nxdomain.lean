import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic

/-! # `Server::nxdomain`, the one place proofs read it

A name with no data and no wildcard: NXDOMAIN with the zone's SOA (RFC 2308
2.1, `negative`), with the Blocked error for a blocked name; otherwise, when
the caller asks to be asked (`Ask::Missing`), the name handed back as
`Missing`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {M Z R B O S X : Type}

namespace Nxdomain

/-- What a run of `nxdomain` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z at_ len : Usize) (ask : responder.Ask) :
    core.result.Result responder.resolve.Step responder.resolve.Full →
      responder.Server M Z R B O S X → responder.write.Reply → Prop
  | blocked {st : Slice U8} {r : core.result.Result Unit responder.resolve.Full}
      {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (isBlocked : responder.store.Server.is_blocked MI s st at_ = ok true)
      (neg : responder.resolve.Server.negative MI s { reply with blocked := true } z
        responder.write.NXDOMAIN = ok (r, s1, reply1)) :
      Run MI s reply z at_ len ask (doneOr r) s1 reply1
  | missing {st : Slice U8}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (notBlocked : responder.store.Server.is_blocked MI s st at_ = ok false)
      (asks : ask = .Missing) :
      Run MI s reply z at_ len ask (.Ok (.Missing at_ len)) s reply
  | negative {st : Slice U8} {r : core.result.Result Unit responder.resolve.Full}
      {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (notBlocked : responder.store.Server.is_blocked MI s st at_ = ok false)
      (never : ask = .Never)
      (neg : responder.resolve.Server.negative MI s reply z responder.write.NXDOMAIN =
        ok (r, s1, reply1)) :
      Run MI s reply z at_ len ask (doneOr r) s1 reply1

variable {MI : responder.Memory M Z R B O S X}

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ len : Usize}
    {ask : responder.Ask} {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (run : Run MI s reply z at_ len ask res s' reply') :
    responder.resolve.Server.nxdomain MI s reply z at_ len ask = ok (res, s', reply') := by
  unfold responder.resolve.Server.nxdomain
  cases run with
  | @blocked st r s1 reply1 view isBlocked neg =>
    simp only [view, isBlocked, bind_ok, ↓reduceIte, neg, uncurry_apply_pair]
    cases r with
    | Ok u => simp only [branch_ok, bind_ok, doneOr]
    | Err u => cases u; simp only [branch_err, bind_ok, residual_err, doneOr]
  | missing view notBlocked asks =>
    subst asks
    simp only [view, notBlocked, bind_ok, Bool.false_eq_true, ↓reduceIte]
  | @negative st r s1 reply1 view notBlocked never neg =>
    subst never
    simp only [view, notBlocked, bind_ok, Bool.false_eq_true, ↓reduceIte, neg, uncurry_apply_pair]
    cases r with
    | Ok u => simp only [branch_ok, bind_ok, doneOr]
    | Err u => cases u; simp only [branch_err, bind_ok, residual_err, doneOr]

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z at_ len : Usize}
    {ask : responder.Ask} {res : core.result.Result responder.resolve.Step responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.nxdomain MI s reply z at_ len ask = ok (res, s', reply')) :
    Run MI s reply z at_ len ask res s' reply' := by
  unfold responder.resolve.Server.nxdomain at h
  obtain ⟨st, view, h⟩ := bind_inv h
  obtain ⟨b, hb, h⟩ := bind_inv h
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases ask with
    | Missing =>
      simp only [bind_ok, ↓reduceIte] at h
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
      exact .missing view hb rfl
    | Never =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨r, s1, reply1, hbind⟩ := bind_inv3 h
      have neg := hbind.run; have h := hbind.rest
      simp only [uncurry_apply_pair] at h
      cases r with
      | Ok u =>
        simp only [branch_ok, bind_ok] at h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .negative (r := .Ok u) view hb rfl neg
      | Err u =>
        cases u
        simp only [branch_err, bind_ok, residual_err] at h
        obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
        exact .negative (r := .Err ()) view hb rfl neg
  · simp only [↓reduceIte] at h
    obtain ⟨r, s1, reply1, hbind⟩ := bind_inv3 h
    have neg := hbind.run; have h := hbind.rest
    simp only [uncurry_apply_pair] at h
    cases r with
    | Ok u =>
      simp only [branch_ok, bind_ok] at h
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
      exact .blocked (r := .Ok u) view hb neg
    | Err u =>
      cases u
      simp only [branch_err, bind_ok, residual_err] at h
      obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
      exact .blocked (r := .Err ()) view hb neg

end Nxdomain

/-- The effect lemma of `nxdomain`. -/
theorem nxdomain_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z at_ len : Usize) (ask : responder.Ask)
    (res : core.result.Result responder.resolve.Step responder.resolve.Full)
    (s' : responder.Server M Z R B O S X) (reply' : responder.write.Reply) :
    responder.resolve.Server.nxdomain MI s reply z at_ len ask = ok (res, s', reply') ↔
      Nxdomain.Run MI s reply z at_ len ask res s' reply' :=
  ⟨Nxdomain.to_run, Nxdomain.of_run⟩

end DnsEffect.Responder.Resolve
