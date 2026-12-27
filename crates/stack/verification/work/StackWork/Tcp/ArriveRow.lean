import TcpWork.Calls.ArriveRowWithMtu
import TcpWork.Calls.ArriveRowWith
import StackWork.Tcp.Bounds

/-! # The work of an arrival's row step

The row step of an arrival (`arrive_row_with`, `arrive_row_with_mtu`), on a
row holding at most `E` early runs, `R` scoreboard runs and `F` flight
groups (`StackWork.Tcp.row_step_sizes` gives these of a seated row under the
invariant), and a segment of at most `L` octets: its counted run takes at
most `arriveRowBound R E F S V L` steps. The host's
`tcp_arrive_work` reads the row step by these two lemmas.

The twins' bounds (`arrive_row_with_mtu.work`) are stated at sizes with
room for the step's growth: an arrival adds at most one early run (the text
it holds) and four scoreboard runs (its SACK blocks), so the sizes are
`E + 1`, `R + 4` and `F`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace StackWork.Tcp

/-- `arrive_row_with_mtu.K` at the sizes of a row and its segment is at most
`arriveRowBound`. -/
theorem arrive_row_with_mtu_K_le (R E F S V L : Nat) :
    fictionet_layer_tcp.Counted.arrive_row_with_mtu.K (E + 1) (R + 4) F L ≤ arriveRowBound R E F S V L := by
  explore_unfold
  unfold arriveRowBound
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
  ring_nf
  all_goals omega

theorem arrive_row_with_K_le (R E F S V L : Nat) :
    fictionet_layer_tcp.Counted.arrive_row_with.K (E + 1) (R + 4) F L ≤ arriveRowBound R E F S V L := by
  explore_unfold
  unfold arriveRowBound
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero]
  ring_nf
  all_goals omega

/-- The row step of an arrival, with the device's MTU. -/
theorem arrive_row_with_mtu_bounded {B E' : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E' (Slice fictionet_layer_tcp.assemble.Run))
    (i4 : core.convert.AsMut E' (Slice fictionet_layer_tcp.assemble.Run)) (row : fictionet_layer_tcp.conn.Conn B E')
    (key : Array Std.U8 32#usize) {micros : Std.U64} (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : fictionet_layer_tcp.arrive.Seg) (bytes : Slice Std.U8) (network : fictionet_proto_tcp.segment.Network)
    (source_port destination_port : Std.U16) (ce tw_offers : Bool) (now : Std.U64)
    (mtu : Std.U32) {R E F S V L : Nat} (hE : row.early.len.val ≤ E)
    (hR : row.sacked.len.val ≤ R) (hF : row.flight.len.val ≤ F) (hL : bytes.length ≤ L) :
    Bounded (fictionet_layer_tcp.Counted.arrive_row_with_mtu i1 i2 i3 i4 row key micros decoded seg bytes network source_port
      destination_port ce tw_offers now mtu) (arriveRowBound R E F S V L) :=
  (fictionet_layer_tcp.Counted.arrive_row_with_mtu.work i1 i2 i3 i4 row key decoded seg bytes network source_port
    destination_port ce tw_offers now mtu (E + 1) (R + 4) F L (by omega) (by omega) (by omega)
    hL).mono (arrive_row_with_mtu_K_le R E F S V L)

/-- The row step of an arrival. -/
theorem arrive_row_with_bounded {B E' : Type _}
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E' (Slice fictionet_layer_tcp.assemble.Run))
    (i4 : core.convert.AsMut E' (Slice fictionet_layer_tcp.assemble.Run)) (row : fictionet_layer_tcp.conn.Conn B E')
    (key : Array Std.U8 32#usize) {micros : Std.U64} (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : fictionet_layer_tcp.arrive.Seg) (bytes : Slice Std.U8) (network : fictionet_proto_tcp.segment.Network)
    (source_port destination_port : Std.U16) (ce tw_offers : Bool) (now : Std.U64)
    {R E F S V L : Nat} (hE : row.early.len.val ≤ E)
    (hR : row.sacked.len.val ≤ R) (hF : row.flight.len.val ≤ F) (hL : bytes.length ≤ L) :
    Bounded (fictionet_layer_tcp.Counted.arrive_row_with i1 i2 i3 i4 row key micros decoded seg bytes network source_port
      destination_port ce tw_offers now) (arriveRowBound R E F S V L) :=
  (fictionet_layer_tcp.Counted.arrive_row_with.work i1 i2 i3 i4 row key decoded seg bytes network source_port
    destination_port ce tw_offers now (E + 1) (R + 4) F L (by omega) (by omega) (by omega)
    hL).mono (arrive_row_with_K_le R E F S V L)

end StackWork.Tcp
