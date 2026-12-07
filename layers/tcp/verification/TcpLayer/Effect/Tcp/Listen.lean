import FictionetLayerTcp.Groups.listen

/-! # `listen`, the one place proofs read it

A segment for a row in LISTEN (section 3.10.7.2): a reset ignored, an ACK
answered with a reset, a SYN taken.

`listen_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.listen`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `listen` as the translation writes it. -/
theorem listen_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E) (key : Array Std.U8 32#usize) (mss : Option Std.U16) (window_scale : Option Std.U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends) (now : Std.U64) :
    fictionet_layer_tcp.listen coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row key mss window_scale sack_permitted seg ends now =
      ((do
      let b ← arrive.has seg.flags arrive.RST
      if b
      then ok (arrive.Reply.None, row)
      else
        let b1 ← arrive.has seg.flags arrive.ACK
        if b1
        then ok (arrive.Reply.Reset seg.ack, row)
        else
          let b2 ← arrive.has seg.flags arrive.SYN
          let b3 ← arrive.has seg.flags arrive.FIN
          if b2 && (¬ b3)
          then
            let ts_off ← ts_offset key ends
            let row1 ←
              user.Conn.accept_syn coreconvertAsRefBSliceU8Inst
                coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                coreconvertAsMutESliceRunInst row mss window_scale sack_permitted
                seg ends now
            if row1.incarnation.agreed.send_mss = 0#u64
            then
              let row2 ←
                arrive.Conn.reset coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst
                  {
                    row1
                      with
                      incarnation :=
                        {
                          row1.incarnation
                            with
                            send_cold :=
                              { row1.incarnation.send_cold with ts_offset := ts_off
                              }
                        }
                  }
              let r ← arrive.reset_for seg
              ok (r, row2)
            else
              ok (arrive.Reply.None,
                {
                  row1
                    with
                    incarnation :=
                      {
                        row1.incarnation
                          with
                          send_cold :=
                            { row1.incarnation.send_cold with ts_offset := ts_off }
                      }
                })
          else ok (arrive.Reply.None, row)
      ) : Result (arrive.Reply × (conn.Conn B E))) := rfl

end TcpEffect
