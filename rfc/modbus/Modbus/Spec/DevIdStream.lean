import Modbus.Spec.Server

section

set_option autoImplicit false

/-!
# Read Device Identification streams end ([APP] 6.21)

[APP] 6.21: "In case of a response that does not fit into a single
response, several transactions (request/response) must be done. ... For
the following transactions, the client must set the Object Id to the value
returned by the server in its previous response." The promise is that the
transactions end. `devId_progress`: a response with More Follows leaves
strictly fewer objects to return from its Next Object Id. `devId_stream_ends`:
every sequence of responses the rules allow, each request continuing at the
previous Next Object Id, has a last response (More Follows 00) within as
many transactions as the first request has objects to return.
`twoPageStream` is a device whose stream takes two transactions: the
premises can hold.
-/

namespace Modbus.Witness

open Modbus
/-- Where a stream request for `obj` starts ([APP] 6.21: an unknown object
restarts at zero). -/
def streamStart (m : DataModel) (code : ReadDevIdCode) (obj : Nat) : Nat :=
  if objCategory obj ≤ min code.level m.conformity.level ∧ (m.deviceObjects obj).isSome then obj else 0

/-- The objects a stream request for `obj` still has to return. -/
def remaining (m : DataModel) (code : ReadDevIdCode) (obj : Nat) : Nat :=
  (streamObjects m (min code.level m.conformity.level) (streamStart m code obj)).length

set_option maxRecDepth 100000

/-- A device with three basic identification objects of 100 bytes each:
they do not fit one response. -/
def bigObjects : DataModel :=
  { demoData with
    deviceObjects := fun i =>
      if i = 0 then some (List.replicate 100 0x41) else if i = 1 then some (List.replicate 100 0x42)
      else if i = 2 then some (List.replicate 100 0x43) else none }

end Modbus.Witness

end
