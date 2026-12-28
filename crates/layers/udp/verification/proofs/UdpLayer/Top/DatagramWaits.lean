import FictionetLayerUdp
import RfcFormUdp.ResolutionForm
import Library

/-! # The neighbour lookup a queued datagram waits for

An entry of a send queue keeps the lookup its datagram waits for (`waitingFor`), and what a failed lookup makes of it
(`failedV6`). `EntryResolution` matches it with the resolution the run keeps for the same packet. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpQueue

/-- The entry `m`, its datagram waiting for `wait`. -/
def waitingFor (wait : WaitV6) (m : Meta) : Meta := { m with wait_v6 := wait }

/-- The wait once the lookup `hop` failed. -/
def failedWait (hop : U128) : WaitV6 → WaitV6
  | .Resolving waiting => if waiting = hop then .Failed else .Resolving waiting
  | wait => wait

/-- The entry `m` once the lookup `hop` failed. -/
def failedV6 (hop : U128) (m : Meta) : Meta := waitingFor (failedWait hop m.wait_v6) m

end UdpQueue

namespace UdpLayerSim

open UdpQueue
open Udp.Host (SendResolution)

/-- An entry's wait and the resolution recorded for the same datagram. -/
inductive EntryResolution : WaitV6 → SendResolution → Prop where
  | ready : EntryResolution .None .ready
  | waiting (token : U128) : EntryResolution (.Resolving token) (.waiting token.val)
  | failed (token : Nat) : EntryResolution .Failed (.failed token)

/-- A lookup's failure is recorded on both sides. -/
theorem EntryResolution.record_failure {wait : WaitV6} {status : SendResolution}
    (matched : EntryResolution wait status) (token : U128) :
    EntryResolution (failedWait token wait) (status.recordFailure token.val) := by
  cases matched with
  | ready => exact .ready
  | failed earlier => exact .failed earlier
  | waiting other =>
    by_cases this_ : other = token
    · simpa [failedWait, SendResolution.recordFailure, this_] using EntryResolution.failed token.val
    · have : other.val ≠ token.val := fun e => this_ (UScalar.eq_of_val_eq e)
      simpa [failedWait, SendResolution.recordFailure, this_, this] using EntryResolution.waiting other

/-- A failed entry's packet records the lookup that failed. -/
theorem EntryResolution.failed_token {status : SendResolution} (matched : EntryResolution .Failed status) :
    ∃ token, status = .failed token := by
  cases matched with
  | failed token => exact ⟨token, rfl⟩

/-- The packet of an entry whose lookup has not failed records no failure. -/
theorem EntryResolution.clean {wait : WaitV6} {status : SendResolution} (matched : EntryResolution wait status)
    (not_failed : wait ≠ .Failed) : status.isFailed = false := by
  cases matched with
  | failed => exact (not_failed rfl).elim
  | ready | waiting => rfl

end UdpLayerSim
