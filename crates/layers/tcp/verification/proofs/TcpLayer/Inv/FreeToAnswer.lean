import TcpLayer.Effect.Cookie.CookieOf
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Effect.Tcp.ResetsBeforeAnswer
import TcpLayer.Effect.Tcp.TickRowForTake
import TcpLayer.Effect.Tcp.TransportNetwork
import TcpLayer.Inv.OrphansShut

/-! # A host that may answer a segment that opens a connection

The resets owed for the pair of a SYN, or of an ACK that confirms a cookie, go to the queue before its answer. So when it is
answered no row owes a reset for that pair, before the row's due timers and after them. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type}

/-- `b` is a segment that asks to open a connection between the sockets `ends`. -/
def AsksFor : Bl → conn.Ends → Prop
  | .Upward (.Transport _ d), ends => ∃ bytes source destination,
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes ∧ asks_to_open bytes = ok true ∧
      TcpEffect.portsOf bytes = ok (source, destination) ∧
      ends_of (TcpEffect.endpointsNetwork d.endpoints) source destination = ok ends
  | _, _ => False

/-- `b` is a segment that a row of `s` takes and that confirms a cookie for a connection between the sockets `ends`. -/
def ConfirmsFor (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64) : Bl → conn.Ends → Prop
  | .Upward (.Transport _ d), ends => ∃ bytes decoded seg i token,
      fictionet_interface_datagrams.DatagramSharedASliceU8.datagram d = ok bytes ∧
      fictionet_proto_tcp.segment.decode_received (TcpEffect.endpointsNetwork d.endpoints) bytes = ok (.Ok decoded) ∧
      arrive.seg_of decoded (Slice.len bytes) = ok seg ∧
      ends_of (TcpEffect.endpointsNetwork d.endpoints) decoded.fields.source_port decoded.fields.destination_port = ok ends ∧
      Tcp.find_for mem s (TcpEffect.endpointsNetwork d.endpoints) decoded.fields.source_port decoded.fields.destination_port =
        ok (some i) ∧
      cookie.Tcp.cookie_of mem s ends seg now = ok (some token)
  | _, _ => False

/-- Every released row is shut, and no row owes a reset for the pair that `b` asks to open. -/
structure FreeToAnswer (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (b : Bl) : Prop where
  shut : OrphansShut mem s
  gone : ∀ ends, AsksFor b ends → ∀ i row, SlotSome mem s i row → TcpEffect.resetEnds row.reset ≠ some ends

/-- The same, also for the pair of a cookie that `b` confirms, and also after the timers of a row that are due at `now`. -/
structure FreeToTick (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64) (b : Bl) : Prop
    extends FreeToAnswer mem s b where
  ticked : ∀ ends, AsksFor b ends ∨ ConfirmsFor mem s now b ends → ∀ i row next, SlotSome mem s i row → next = row ∨
    TcpLayerTickRowForTake.TickRun mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst row now next →
    TcpEffect.resetEnds next.reset ≠ some ends

end TcpLayerTopInv
