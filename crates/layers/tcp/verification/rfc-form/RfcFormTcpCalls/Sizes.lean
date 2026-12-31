import RfcFormTcpCalls
import RfcFormTcpUniqOwnExt

/-! # The form reads the buffers of the connections in the log only

Two configurations that differ in the buffer of a connection the log does not name allow the same log. -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

variable {Message Secret : Type} {a b : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
  {cookies : Option Cookie.Tag}

/-- The configurations `a` and `b` are the same but for the buffers of connections that are not in `nms`. -/
structure SameFor (nms : List Nat) (a b : Secret → NamedConfig) : Prop where
  host : ∀ secret, (a secret).host = (b secret).host
  buffer : ∀ nm ∈ nms, ∀ secret, (a secret).buffer nm = (b secret).buffer nm

namespace SameFor

variable {log : List (CallsEv Message)}

variable {runs runs' : Nat → Nat} {settled : Nat → Nat → Prop}

end SameFor

end TcpProtoSpec.HostCalls
