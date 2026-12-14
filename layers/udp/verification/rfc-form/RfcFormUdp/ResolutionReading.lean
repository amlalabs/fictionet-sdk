import RfcFormUdp.ResolutionFailure
import RfcFormUdpReading

/-! # Reading resolution inputs in UDP's call history -/

open Aeneas.Std
open Machines Machines.Calls

set_option autoImplicit false

namespace Udp.Host

/-- Extend the UDP reading with recorded waits and failures. Packet
records, ordinary SEND refusals, and UDP outputs keep their reading. -/
def withResolution {B U W D B' U' W' D' : Type}
    (rd : Reading B U W D B' U' W' D') : Reading (Sum B ResolutionInput) U W D B' U' W' D' where
  below down value := .inl (rd.below down value)
  above := rd.above
  up := rd.up
  down := rd.down
  released := rd.released
  deferred time := (rd.deferred time).map Sum.inl
  failed token := some (.inr (.failed token))
  waiting token := some (.inr (.waiting token))

/-- UDP's translated interface with the resolution inputs retained. -/
abbrev udpResolutionReading := withResolution udpReading

section Calls

variable {B U W D Bl Ab Rq Ur Rd Rf Q A N : Type}
variable (rd : Reading B U W D (Took Bl N) (Told Ab A N) (Asked Rq Ur Q) (Item Rd Rf))
variable (history : List (Machines.Calls.Ev Bl Ab Rq Ur Rd Rf Q A N))

theorem tookBelow_resolution_waiting (token : U64) :
    tookBelow (withResolution rd) history [.waiting token] = [.inr (.waiting token)] := rfl

theorem tookBelow_resolution_failed (token : U64) :
    tookBelow (withResolution rd) history [.failed token] = [.inr (.failed token)] := rfl

end Calls

end Udp.Host
