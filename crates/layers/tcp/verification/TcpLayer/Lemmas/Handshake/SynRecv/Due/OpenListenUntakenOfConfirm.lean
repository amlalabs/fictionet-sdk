import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Effect.Tcp.TimeWaitHandoff
import TcpLayer.Inv.TopInv.TaggedList

/-!
# A full reply ring on a listener the tick left open, from the confirm hook

`take_general` runs the confirm hook `open_cookie_listener` on the row the
lookup named before it reads the reply ring. When the hook leaves the host as
it was, a full ring and a reset owed (an <ACK>, or a <SYN> the listener would
answer with a reset) leave the offer untaken.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvDue

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp.take_general` answers `(.Untaken, after)` when the open tick leaves
slot `slot` (not in TIME-WAIT), the confirm hook leaves `after` as it was, the
reply ring is full and a reset is owed. -/
theorem take_general_open_listen_untaken_of_confirm
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s0 after : Tcp M Bf Rn Rw Ow} {net : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {sy : Syns} {ce : Bool} {eff : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {slot : Usize} {wr ow : Bool} {current : conn.Conn Bf Rn}
    (hs0_clk : Tcp.step_clock mem s0 eff = ok (eff, s0))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem s0 net decoded.fields.source_port decoded.fields.destination_port =
      ok (some slot))
    (htick : Tcp.tick_row_for_take mem s0 slot eff = ok (false, after))
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row after.rows slot =
      ok (some current))
    (hnotTw : current.incarnation.state ≠ .TimeWait)
    (hfull : after.owed_len = Slice.len ((owedLaw laws).view after.owed))
    (hwr : Tcp.row_would_owe_reset mem after slot sg = ok wr)
    (how : TcpEffect.synResetWithoutDevice mem after slot sg decoded.options.mss = ok ow)
    (hor : (wr || ow) = true)
    (confirm : fictionet_layer_tcp.cookie.Tcp.confirm_cookie mem after slot net decoded sg sy eff 0#u32 = ok after) :
    Tcp.take_general mem s0 net bytes sy ce eff = ok (.Untaken, after) := by
  have view := (owedLaw laws).as_ref after.owed
  have handoff := TcpEffect.time_wait_handoff_non_tw_eq mem after slot net
    decoded.fields.source_port decoded.fields.destination_port sg decoded.options.mss 0#u32
    current hrow hnotTw
  refine TcpLayerTakeGeneral.of_run mem (.kept hs0_clk hdec hseg hign (.row hfind htick confirm ?_))
  cases wr with
  | true => exact .refused handoff view hfull hwr
  | false =>
    simp only [Bool.false_or] at hor
    subst hor
    exact .refusedSyn handoff view hfull hwr how

end TcpLayerTopHandshakeSynRecvDue
