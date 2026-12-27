import FictionetEngineDhcp.Groups.Client_known_or_broadcast
import DhcpEngine.Effect.Send.Defs

/-! # `Client::known_or_broadcast`, the one place proofs read it

Form: one outcome, `known_or_broadcast_eq`: the configured server, or
`BROADCAST` with none. It is the only proof that unfolds
`Client.known_or_broadcast`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineSend

variable {B M V D W S : Type _}

/-- `Client.known_or_broadcast` returns the configured server or `BROADCAST`. -/
theorem known_or_broadcast_eq
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.known_or_broadcast coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
      ok (knownDest false self.config.known_server) := by
  unfold Client.known_or_broadcast knownDest
  cases self.config.known_server <;> rfl

end DhcpEngineSend
