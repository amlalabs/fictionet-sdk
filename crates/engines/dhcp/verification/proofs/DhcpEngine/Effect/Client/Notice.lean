import FictionetEngineDhcp.Groups.Client_push
import FictionetEngineDhcp.Groups.Client_notice

/-! # `Client::notice`, the one place proofs read it

Form: one equation lemma (`notice_eq`), since the call always answers.

`notice` pushes the notice on the output queue (`Client.push`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S : Type}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- The effect lemma of `Client::notice`. -/
theorem notice_eq (c : Client B M O Q V W S) (n : Notice B) :
    Client.notice asRef cl inst c n = Client.push asRef cl inst c (Output.Notice n) := by
  unfold Client.notice
  rfl

end DhcpEffect
