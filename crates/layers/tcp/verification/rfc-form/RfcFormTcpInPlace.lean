import FictionetLayerTcp

/-! # SEND and RECEIVE in place, as one host call each

The TCP host's SEND and RECEIVE are made in place (`crates/layers/tcp/src/stream.rs`):
a sender writes the octets it sends at the start of the send room
(`Tcp::send_room`, one or two runs) and says how many with
`TcpHostCall::SendWritten`; a receiver reads the ready octets where they lie
(`Tcp::readable`, one or two runs) and says how many it read with
`TcpHostCall::ReceiveRead`.

`inPlaceCall` is one call of a caller of that interface: for a SEND it writes
the octets `q.2` into the send room as a caller does and makes the
`SendWritten` call for all of them; for a RECEIVE it reads the ready octets
and makes the `ReceiveRead` call; every other call is the host call as it is.
The answer carries the octets a RECEIVE read. The top theorem's user API is
this call, so the octets of every SEND and RECEIVE it covers are the ones
the caller wrote and read in place.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls

/-- The run `r` after a caller wrote `w` at its start: as much of `w` as fits,
then the rest of `r` as it was. -/
def writtenOver (r : Slice U8) (w : List U8) : Slice U8 :=
  Slice.from (w.take r.val.length ++ r.val.drop w.length) (by
    have hr := r.property
    simp only [List.length_append, List.length_take, List.length_drop]
    omega)

/-- One call of a caller of the in-place interface on the host `s` at `now`:
SEND writes the octets `q.2` at the start of the send room, the first run
then the second, and makes `SendWritten` for all of them; RECEIVE reads the
ready octets, both runs in order, and makes `ReceiveRead`; any other call is
`Tcp::host_call` as it is. The answer's octets are what a RECEIVE read. -/
def inPlaceCall {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8) :
    Result ((fictionet_interface_streams.tcp.TcpHostAnswer × List U8) × Tcp M Bf Rn Rw Ow) :=
  match q.1 with
  | .SendWritten nm _ urgent => do
    let (room, back) ← stream.Tcp.send_room mem s nm
    let s₁ := match room with
      | none => back none
      | some (a, b) => back (some (writtenOver a q.2.val, writtenOver b (q.2.val.drop a.length)))
    let (ans, s') ← Tcp.host_call mem s₁ now (.SendWritten nm (Slice.len q.2) urgent)
    ok ((ans, []), s')
  | .ReceiveRead nm count => do
    let (a, b) ← stream.Tcp.readable mem s nm
    let (ans, s') ← Tcp.host_call mem s now (.ReceiveRead nm count)
    ok ((ans, a.val ++ b.val), s')
  | c => do
    let (ans, s') ← Tcp.host_call mem s now c
    ok ((ans, []), s')

end HostCalls
end TcpProtoSpec
