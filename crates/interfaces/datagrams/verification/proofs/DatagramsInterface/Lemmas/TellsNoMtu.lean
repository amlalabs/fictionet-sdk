import DatagramsInterface.Effect.ErroredIpv6
import DatagramsInterface.Effect.TooBig

/-! # An ICMP error that says nothing of the size of a path -/

open Aeneas Aeneas.Std
open fictionet_interface_datagrams

set_option autoImplicit false

namespace DatagramsEffect

/-- The error is no Packet Too Big and no Fragmentation Needed. -/
def TellsNoMtu (e : Errored (Slice U8)) : Prop := isTooBigMessage e.icmp (erroredIsIpv6 e) = false

end DatagramsEffect
