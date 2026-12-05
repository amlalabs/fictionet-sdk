import FictionetEngineDhcp.Groups.Client_transaction_sequence

/-! # `Client::transaction_sequence`, the one place proofs read it

Form: one equation lemma (`transaction_sequence_spec`), since the call always answers.

With sequential identifiers the next 'xid' follows the last one picked;
with random or reused ones there is none to follow. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEngineSend

variable {B M V D W S : Type _}

/-- Exact behavior of `Client.transaction_sequence`. -/
theorem transaction_sequence_spec
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.transaction_sequence coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
      ok (match self.config.transaction_identifiers with
          | .Sequential => self.last_xid
          | .Random | .Reuse => none) := by
  unfold Client.transaction_sequence
  cases self.config.transaction_identifiers <;> rfl

end DhcpEngineSend
