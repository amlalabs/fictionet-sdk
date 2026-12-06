import DhcpEngine.Effect.Client.Elapsed
import DhcpEngine.Effect.Send.Defs

/-! # `Client::message`, the one place proofs read it

Form: one outcome, `message_eq`: `message` always answers `messageOf`, the
send `expectedSend` builds from the client and the kind, with the seconds
`Client::elapsed` answers (`elapsedOf`). `message_eq` is the only proof that
unfolds `Client.message`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineSend

variable {B M V D W S : Type _}

/-- The send `Client::message` builds for `kind`. -/
def messageOf {OFFERS OUT : Usize} (self : Client B M V D W S OFFERS OUT) (kind : Kind) : Send :=
  expectedSend self (DhcpEffect.elapsedOf self.now self.started_at) kind

/-- The effect lemma of `Client::message`. -/
theorem message_eq
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) :
    Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind =
      ok (messageOf self kind) := by
  unfold Client.message
  dsimp only
  cases hkt : self.known_tried with
  | true =>
    simp only [↓reduceIte, bind_ok, DhcpEffect.elapsed_eq]
    cases kind with
    | Discover => simp [messageOf, expectedSend, knownDest, hkt]
    | Select xid server address =>
      by_cases ht : self.tries = 1#u64
      · simp [messageOf, expectedSend, selectDest, hkt, ht]
      · by_cases hgt : 1 < self.tries.val <;>
          simp [messageOf, expectedSend, selectDest, hkt, ht, hgt]
    | Reboot address => simp [messageOf, expectedSend, knownDest, hkt]
    | Renew address server => simp [messageOf, expectedSend]
    | Rebind address => simp [messageOf, expectedSend]
    | Inform address =>
      cases hds : self.discover_sent <;> simp [messageOf, expectedSend, knownDest, hkt, hds]
    | Decline address server => simp [messageOf, expectedSend]
    | Release address server => simp [messageOf, expectedSend]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hks : self.config.known_server with
    | none =>
      simp only [bind_ok, DhcpEffect.elapsed_eq]
      cases kind with
      | Discover => simp [messageOf, expectedSend, knownDest, hkt, hks]
      | Select xid server address =>
        by_cases ht : self.tries = 1#u64 <;> simp [messageOf, expectedSend, selectDest, hkt, ht]
      | Reboot address => simp [messageOf, expectedSend, knownDest, hkt, hks]
      | Renew address server => simp [messageOf, expectedSend]
      | Rebind address => simp [messageOf, expectedSend]
      | Inform address =>
        cases hds : self.discover_sent <;>
          simp [messageOf, expectedSend, knownDest, hkt, hks, hds]
      | Decline address server => simp [messageOf, expectedSend]
      | Release address server => simp [messageOf, expectedSend]
    | some s =>
      simp only [bind_ok, DhcpEffect.elapsed_eq]
      cases kind with
      | Discover => simp [messageOf, expectedSend, knownDest, hkt, hks]
      | Select xid server address =>
        by_cases ht : self.tries = 1#u64 <;> simp [messageOf, expectedSend, selectDest, hkt, ht]
      | Reboot address => simp [messageOf, expectedSend, knownDest, hkt, hks]
      | Renew address server => simp [messageOf, expectedSend]
      | Rebind address => simp [messageOf, expectedSend]
      | Inform address =>
        cases hds : self.discover_sent <;>
          simp [messageOf, expectedSend, knownDest, hkt, hks, hds]
      | Decline address server => simp [messageOf, expectedSend]
      | Release address server => simp [messageOf, expectedSend]

end DhcpEngineSend
