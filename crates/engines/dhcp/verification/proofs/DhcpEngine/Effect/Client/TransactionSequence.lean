import FictionetEngineDhcp.Groups.Client_transaction_sequence

/-! # `Client::transaction_sequence`, the one place proofs read it

Form: one equation lemma (`transaction_sequence_eq`), since the call always answers.

With sequential identifiers the next 'xid' follows the last one picked;
with random ones there is none to follow. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEngineSend

variable {B M O Q V W S : Type _}

/-- Exact behavior of `Client.transaction_sequence`. -/
theorem transaction_sequence_eq
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (self : Client B M O Q V W S) :
    Client.transaction_sequence coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
      ok (if self.config.sequential_identifiers then self.last_xid else none) := by
  unfold Client.transaction_sequence
  cases self.config.sequential_identifiers <;> rfl

end DhcpEngineSend
