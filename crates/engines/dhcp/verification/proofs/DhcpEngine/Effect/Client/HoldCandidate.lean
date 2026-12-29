import FictionetEngineDhcp.Groups.Client_hold_candidate

/-! # `Client::hold_candidate`, the one place proofs read it

Form: one equation lemma (`hold_candidate_eq`), since the call always answers.

`hold_candidate` holds the lease for its address check, with no timer
running, and queues the check (`Client.push`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S)

/-- The effect lemma of `Client::hold_candidate`. -/
theorem hold_candidate_eq (c : Client B M O Q V W S) (l : Lease B) :
    Client.hold_candidate asRef cl inst c l =
      Client.push asRef cl inst { c with next_at := none, candidate := some l }
        (.CheckAddress l.configuration.address) := by
  unfold Client.hold_candidate
  rfl

end DhcpEffect
