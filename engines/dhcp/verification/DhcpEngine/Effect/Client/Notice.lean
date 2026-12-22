import FictionetEngineDhcp.Groups.Client_push
import FictionetEngineDhcp.Groups.Client_notice

/-! # `Client::notice`, the one place proofs read it

Form: one equation lemma (`notice_eq`), since the call always answers.

`notice` pushes the notice on the output queue (`Client.push`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The effect lemma of `Client::notice`. -/
theorem notice_eq (c : Client B M V D W S OFFERS OUT) (n : Notice B) :
    Client.notice asRef cl inst c n = Client.push asRef cl inst c (Output.Notice n) := by
  unfold Client.notice
  rfl

end DhcpEffect
