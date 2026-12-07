import FictionetLayerTcp.Groups.seat_syn_iss

/-! # `arrive_row_with`, the one place proofs read it

`arrive_row_with_eq` states the call as the translation writes it. It is the
only proof that unfolds `fictionet_layer_tcp.arrive_row_with`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `arrive_row_with` as the translation writes it. -/
theorem arrive_row_with_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E) (key : Array Std.U8 32#usize) (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice Std.U8) (network : fictionet_proto_tcp.segment.Network) (source_port : Std.U16) (destination_port : Std.U16) (ce : Bool) (now : Std.U64) :
    fictionet_layer_tcp.arrive_row_with coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row key decoded seg bytes network source_port destination_port ce now =
      ((do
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
        listen coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
          coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row1 key
          decoded.options.mss decoded.options.window_scale
          decoded.options.sack_permitted seg ends now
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
        let ends ← ends_of network source_port destination_port
        arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1 decoded seg bytes ends ce now
      | conn.State.Established =>
        let ends ← ends_of network source_port destination_port
        arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1 decoded seg bytes ends ce now
      | conn.State.FinWait1 =>
        let ends ← ends_of network source_port destination_port
        arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1 decoded seg bytes ends ce now
      | conn.State.FinWait2 =>
        let ends ← ends_of network source_port destination_port
        arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1 decoded seg bytes ends ce now
      | conn.State.CloseWait =>
        let ends ← ends_of network source_port destination_port
        arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1 decoded seg bytes ends ce now
      | conn.State.Closing =>
        let ends ← ends_of network source_port destination_port
        arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1 decoded seg bytes ends ce now
      | conn.State.LastAck =>
        let ends ← ends_of network source_port destination_port
        arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
          coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
          coreconvertAsMutESliceRunInst row1 decoded seg bytes ends ce now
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
          let ends ← ends_of network source_port destination_port
          let (reply, row2) ←
            arrive.Conn.arrive_open_with coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst row1 decoded seg bytes ends ce now
          let b1 ←
            arrive.Conn.reopened_offering_timestamps coreconvertAsRefBSliceU8Inst
              coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
              coreconvertAsMutESliceRunInst row2
          if b1
          then
            let i1 ← ts_offset key row2.incarnation.ends
            ok (reply,
              {
                row2
                  with
                  incarnation :=
                    {
                      row2.incarnation
                        with
                        send_cold :=
                          { row2.incarnation.send_cold with ts_offset := i1 }
                    }
              })
          else ok (reply, row2)
      ) : Result (arrive.Reply × (conn.Conn B E))) := rfl

end TcpEffect
