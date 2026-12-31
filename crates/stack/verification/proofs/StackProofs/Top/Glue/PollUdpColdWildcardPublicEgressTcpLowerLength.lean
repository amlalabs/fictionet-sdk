import StackProofs.Top.Glue.TcpPrepare
import TcpLayer.Top.Calls.EmitLength

/-! # The pair's TCP `emit` gives back as many octets as it was given -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackGlue (tcpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {T B G C O : Type}

theorem tcp_emit_length {mem : memory.Memory T B G C O} {host next : Tcp T B G C O} {now : U64}
    {body wire : Slice U8} (emitted : (tcpLayer mem).emit host now body = ok (next, wire)) :
    wire.length = body.length :=
  TcpTop.emit_length emitted

#print axioms tcp_emit_length

end StackGlue.Poll
