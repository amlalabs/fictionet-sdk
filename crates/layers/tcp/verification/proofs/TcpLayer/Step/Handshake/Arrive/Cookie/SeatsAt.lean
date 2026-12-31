import TcpLayer.Step.Handshake.Arrive.Cookie.SeatStep

/-!
# An arrival the confirm hook seats

`takeGeneral` steps the clock, looks the segment's pair up (`find_for`),
ticks the row it found and runs the confirm hook `open_cookie_listener` on it.
`SeatsAt` says of an arrival `(proto, dg)` on `s` that the first lookup names a
LISTEN row, its tick leaves it open, the hook seats the connection the cookie
stood for there (RFC 4987 §3.6, `SeatedRun`), and that general path at the
device MTU is the take `arrive` makes of the datagram.

Only a seated confirmation adds a row from a non-SYN arrival on a LISTEN row,
so the arrival evidence (`V6Device`) is read only where `SeatsAt` holds.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopHandshakeRowSpecs

set_option autoImplicit false

namespace TcpLayerCookieListenSplit

variable {M Bf Rn Rw Ow : Type}

/-- The arrival `(proto, dg)` on `s`, whose datagram reads as `bytes` on `net`
decoding to `decoded`, is a confirmation the hook seats on the LISTEN row the
first lookup names, at the device MTU `mtu`. See the module comment. -/
def SeatsAt (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow) (now : U64)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (decoded : fictionet_proto_tcp.segment.Decoded) (mtu : U32) : Prop :=
  ∃ (sy : Syns) (traffic : U8) (at_ : Usize) (row : conn.Conn Bf Rn) (eff : U64)
    (s0 s2 : Tcp M Bf Rn Rw Ow) (sg : arrive.Seg),
    Tcp.find_for mem s net decoded.fields.source_port decoded.fields.destination_port =
      ok (some at_) ∧
    SlotSome mem s at_ row ∧ row.state = .Listen ∧
    Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
    TcpRowsEquiv mem s0 { s with clock := eff } ∧
    Tcp.tick_row_for_take mem s0 at_ eff = ok (false, s2) ∧
    arrive.seg_of decoded (Slice.len bytes) = ok sg ∧
    syn_ignored sg.flags sy net = ok false ∧
    SeatedRun mem s2 at_ net decoded sg sy eff mtu ∧
    (∀ r final, TcpEffect.takeGeneral mem s0 net bytes sy traffic eff mtu = ok (r, final) →
      Tcp.arrive_ready mem s now (.Upward (.Transport proto dg)) = ok (.Done, final))

end TcpLayerCookieListenSplit
