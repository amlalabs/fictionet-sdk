import DhcpEngine.Effect.Client.Elapsed
import DhcpEngine.Effect.Send.Defs

/-! # `Client::message`, the one place proofs read it

Form: one exact statement of the answer (`message_spec`): `message` always
answers, and its answer is `expectedSend`, filled from the client, the kind
and the seconds `Client::elapsed` answers. `message_spec` is the only proof
that unfolds `Client.message`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineSend

variable {B M V D W S : Type _}

/-- `Client.message` always succeeds for any client state and `Kind`, producing
a send with exactly the fields `expectedSend` fixes. -/
theorem message_spec
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (kind : Kind) :
    ∃ secs send,
      Client.elapsed coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self = ok secs ∧
      Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send ∧
      (secs.val = 0 ∨ secs.val = (self.now.val - self.started_at.val) / 1000) ∧
      send = expectedSend self secs send kind := by
  obtain ⟨secs, hsecs, hsecs_val, -⟩ :=
    DhcpEffect.elapsed_ok coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self
  suffices h : ∃ send,
      Client.message coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self kind = ok send ∧
      send = expectedSend self secs send kind by
    obtain ⟨send, h1, h2⟩ := h
    exact ⟨secs, send, hsecs, ⟨h1, hsecs_val, h2⟩⟩
  unfold Client.message
  dsimp only
  have hel : ∀ (s' : Client B M V D W S OFFERS OUT), s'.now = self.now → s'.started_at = self.started_at →
      Client.elapsed coreconvertAsRefBSliceU8Inst corecloneCloneInst inst s' = ok secs :=
    fun s' h1 h2 => (DhcpEffect.elapsed_congr _ _ _ self s' h1 h2).trans hsecs
  cases hkt : self.known_tried with
  | true =>
    simp only [↓reduceIte, bind_ok, hel]
    cases kind with
    | Discover => simp [expectedSend, knownDest, hkt]
    | Select xid server address =>
      by_cases ht : self.tries = 1#u64
      · simp [expectedSend, selectDest, hkt, ht]
      · by_cases hgt : 1 < self.tries.val <;>
          simp [expectedSend, selectDest, hkt, ht, hgt]
    | Reboot address => simp [expectedSend, knownDest, hkt]
    | Renew address server => simp [expectedSend]
    | Rebind address => simp [expectedSend]
    | Inform address => cases hds : self.discover_sent <;> simp [expectedSend, knownDest, hkt, hds]
    | Decline address server => simp [expectedSend]
    | Release address server => simp [expectedSend]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hks : self.config.known_server with
    | none =>
      simp only [bind_ok, hel]
      cases kind with
      | Discover => simp [expectedSend, knownDest, hkt, hks]
      | Select xid server address =>
        by_cases ht : self.tries = 1#u64 <;> simp [expectedSend, selectDest, hkt, ht]
      | Reboot address => simp [expectedSend, knownDest, hkt, hks]
      | Renew address server => simp [expectedSend]
      | Rebind address => simp [expectedSend]
      | Inform address =>
        cases hds : self.discover_sent <;> simp [expectedSend, knownDest, hkt, hks, hds]
      | Decline address server => simp [expectedSend]
      | Release address server => simp [expectedSend]
    | some s =>
      simp only [bind_ok, hel]
      cases kind with
      | Discover => simp [expectedSend, knownDest, hkt, hks]
      | Select xid server address =>
        by_cases ht : self.tries = 1#u64 <;> simp [expectedSend, selectDest, hkt, ht]
      | Reboot address => simp [expectedSend, knownDest, hkt, hks]
      | Renew address server => simp [expectedSend]
      | Rebind address => simp [expectedSend]
      | Inform address =>
        cases hds : self.discover_sent <;> simp [expectedSend, knownDest, hkt, hks, hds]
      | Decline address server => simp [expectedSend]
      | Release address server => simp [expectedSend]

end DhcpEngineSend
