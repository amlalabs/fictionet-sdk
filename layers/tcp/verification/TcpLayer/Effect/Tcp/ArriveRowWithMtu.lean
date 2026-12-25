import FictionetLayerTcp.Groups.seat_syn_iss
import FictionetLayerTcp.Groups.arrive_row_with_mtu
import TcpLayer.Effect.Output.StartWait
import TcpLayer.Effect.Result.BindCongrOk

/-! # `arrive_row_with_mtu`, the one place proofs read it

`arrive_row_with_mtu` hands a segment to its row by the row's state, after the
row's due timers run: CLOSED answers a reset, LISTEN `listen` (or
`listen_with_mtu` with a device MTU), SYN-SENT `arrive_syn_sent` (after
seating the ISS of a simultaneous open), TIME-WAIT at the far end of time
ticks and resets, every other state `arrive_open_with`. Then what waits on the
row starts to wait (`start_wait`), in every state: `thenWaits`.

`arrive_row_with_mtu_eq` states the call as these two steps. It is the only
proof that unfolds `fictionet_layer_tcp.arrive_row_with_mtu`. -/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- The answer of a segment's handling, and its row once what waits there has started to wait. -/
def thenWaits {A B E : Type _} (handled : Result (A × conn.Conn B E)) : Result (A × conn.Conn B E) :=
  do
  let (answer, row) ← handled
  ok (answer, waitedRow row)

@[simp] theorem thenWaits_ok {A B E : Type _} (answer : A) (row : conn.Conn B E) :
    thenWaits (ok (answer, row)) = ok (answer, waitedRow row) := by
  simp only [thenWaits, bind_ok, uncurry_apply_pair]

theorem thenWaits_inv {A B E : Type _} {handled : Result (A × conn.Conn B E)} {answer : A}
    {next : conn.Conn B E} (run : thenWaits handled = ok (answer, next)) :
    ∃ row, handled = ok (answer, row) ∧ next = waitedRow row := by
  obtain ⟨⟨_, row⟩, handled_, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  exact ⟨row, handled_, rfl⟩

/-- A step after one that answers a pair, as one step on the pair. -/
private theorem bind_uncurry {A B C D : Type _} (first : Result (A × B)) (next : A → B → Result C) (last : C → Result D) :
    (Std.bind first fun pair => Std.bind (uncurry next pair) last) =
      Std.bind first (uncurry fun a b => Std.bind (next a b) last) := rfl

/-- `arrive_row_with_mtu` handles the segment by the row's state; then what waits starts to wait. -/
theorem arrive_row_with_mtu_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E) (key : Array Std.U8 32#usize) (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice Std.U8) (network : fictionet_proto_tcp.segment.Network) (source_port : Std.U16) (destination_port : Std.U16) (ce : Bool) (tw_offers : Bool) (now : Std.U64) (mtu : Std.U32) :
    fictionet_layer_tcp.arrive_row_with_mtu coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row key decoded seg bytes network source_port destination_port ce tw_offers now mtu =
      thenWaits (do
      let i ← if now > row.now
                then ok now
                else ok row.now
      let b ← seq.reached row.incarnation.timers.wake now
      let row1 ←
        if b
        then
          output.Conn.tick coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst { row with now := i } now
        else ok { row with now := i }
      match row1.incarnation.state with
      | conn.State.Closed => let r ← arrive.reset_for seg
                             ok (r, row1)
      | conn.State.Listen =>
        let ends ← ends_of network source_port destination_port
        if mtu = 0#u32
        then
          listen coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
            coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row1 key
            decoded.options.mss decoded.options.window_scale
            decoded.options.sack_permitted seg ends now
        else
          listen_with_mtu coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
            coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row1 key
            decoded.options.mss decoded.options.window_scale
            decoded.options.sack_permitted seg ends now mtu
      | conn.State.SynSent =>
        let b1 ←
          user.Conn.syn_unsent coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst row1
        let b2 ← arrive.has seg.flags arrive.ACK
        let b3 ← arrive.has seg.flags arrive.RST
        let b4 ← arrive.has seg.flags arrive.SYN
        let row2 ←
          if ((b1 && (¬ b2)) && (¬ b3)) && b4
          then
            seat_syn_iss coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
              coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row1 key
              now
          else ok row1
        arrive.Conn.arrive_syn_sent coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row2 decoded.options.mss
          decoded.options.window_scale decoded.options.sack_permitted seg bytes
          row2.incarnation.agreed.receive_shift
      | conn.State.SynReceived =>
        arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1 decoded seg bytes ce tw_offers
      | conn.State.Established =>
        arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1 decoded seg bytes ce tw_offers
      | conn.State.FinWait1 =>
        arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1 decoded seg bytes ce tw_offers
      | conn.State.FinWait2 =>
        arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1 decoded seg bytes ce tw_offers
      | conn.State.CloseWait =>
        arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1 decoded seg bytes ce tw_offers
      | conn.State.Closing =>
        arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1 decoded seg bytes ce tw_offers
      | conn.State.LastAck =>
        arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1 decoded seg bytes ce tw_offers
      | conn.State.TimeWait =>
        if (now = seq.FAR) && row1.incarnation.tw_at_far
        then
          let row2 ←
            output.Conn.tick coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst row1 now
          let r ← arrive.reset_for seg
          ok (r, row2)
        else
          arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
            coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
            coreconvertAsMutESliceRunInst row1 decoded seg bytes ce tw_offers) := by
  unfold fictionet_layer_tcp.arrive_row_with_mtu thenWaits
  simp only [Std.bind_assoc]
  refine bind_congr_of_ok _ _ _ fun _ _ => bind_congr_of_ok _ _ _ fun _ _ => bind_congr_of_ok _ _ _ fun row1 _ => ?_
  cases row1.incarnation.state <;>
    first
    | simp only [Std.bind_assoc, bind_uncurry, bind_ok, uncurry_apply_pair, start_wait_eq]; done
    | simp only [Std.bind_assoc]
      refine bind_congr_of_ok _ _ _ fun _ _ => ?_
      split <;> simp only [Std.bind_assoc, bind_uncurry, bind_ok, uncurry_apply_pair, start_wait_eq]
    | split <;> simp only [Std.bind_assoc, bind_uncurry, bind_ok, uncurry_apply_pair, start_wait_eq]

end TcpEffect
