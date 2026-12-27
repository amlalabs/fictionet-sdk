import FictionetEngineDhcp.Groups.Client_hold_candidate

/-! # `Client::hold_candidate`, the one place proofs read it

Form: one equation lemma (`hold_candidate_eq`), since the call always answers.

`hold_candidate` holds the lease for its address check, with no timer
running, and queues the check (`Client.push`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M V D W S : Type _} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S)

/-- The effect lemma of `Client::hold_candidate`. -/
theorem hold_candidate_eq (c : Client B M V D W S OFFERS OUT) (l : Lease B) :
    Client.hold_candidate asRef cl inst c l =
      Client.push asRef cl inst { c with next_at := none, candidate := some l }
        (.CheckAddress l.configuration.address) := by
  unfold Client.hold_candidate
  rfl

end DhcpEffect
