import FictionetLayerTcp.Groups.user_Conn_accept_syn
import FictionetLayerTcp.Groups.listen
import FictionetLayerTcp.Groups.listen_with_mtu

/-! # `listen` and `listen_with_mtu`, the one place proofs read them

A segment for a row in LISTEN (section 3.10.7.2): a reset ignored, an ACK
answered with a reset, a SYN taken, unless its peer is an IPv4-mapped IPv6
address (`mapped_peer`), when it is dropped.

`listen_with_mtu_eq` and `listen_eq` state the calls as the translation writes
them. They are the only proofs that unfold `fictionet_layer_tcp.listen_with_mtu`
and `fictionet_layer_tcp.listen`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `listen_with_mtu` as the translation writes it. -/
theorem listen_with_mtu_eq
    {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice assemble.Run)) (row : conn.Conn B E) (key : Array Std.U8 32#usize) (mss : Option Std.U16) (window_scale : Option Std.U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (ends : conn.Ends) (now : Std.U64) (mtu : Std.U32) :
    fictionet_layer_tcp.listen_with_mtu coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row key mss window_scale sack_permitted seg ends now mtu =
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
            let b4 ← mapped_peer ends
            if b4
            then ok (arrive.Reply.None, row)
            else
              let row1 ←
                user.Conn.accept_syn_with_mtu coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst row mss window_scale sack_permitted
                  seg ends now mtu
              let i ←
                if row1.settings.offer_timestamps
                then
                  do
                  let i1 ← ts_offset key ends
                  ok
                    {
                      row1.incarnation
                        with
                        send_cold :=
                          { row1.incarnation.send_cold with ts_offset := i1 }
                    }
                else ok row1.incarnation
              if i.agreed.send_mss = 0#u64
              then
                let row2 ←
                  arrive.Conn.reset coreconvertAsRefBSliceU8Inst
                    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                    coreconvertAsMutESliceRunInst { row1 with incarnation := i }
                let r ← arrive.reset_for seg
                ok (r, row2)
              else ok (arrive.Reply.None, { row1 with incarnation := i })
          else ok (arrive.Reply.None, row)
      ) : Result (arrive.Reply × (conn.Conn B E))) := by
  by_cases h : mtu = 0#u32
  · subst mtu; rfl
  · unfold fictionet_layer_tcp.listen_with_mtu
    simp only [h, ↓reduceIte]

/-- `listen` (standalone `mtu = 0`) as the translation writes it. -/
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
            let b4 ← mapped_peer ends
            if b4
            then ok (arrive.Reply.None, row)
            else
              let row1 ←
                user.Conn.accept_syn coreconvertAsRefBSliceU8Inst
                  coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                  coreconvertAsMutESliceRunInst row mss window_scale sack_permitted
                  seg ends now
              let i ←
                if row1.settings.offer_timestamps
                then
                  do
                  let i1 ← ts_offset key ends
                  ok
                    {
                      row1.incarnation
                        with
                        send_cold :=
                          { row1.incarnation.send_cold with ts_offset := i1 }
                    }
                else ok row1.incarnation
              if i.agreed.send_mss = 0#u64
              then
                let row2 ←
                  arrive.Conn.reset coreconvertAsRefBSliceU8Inst
                    coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst
                    coreconvertAsMutESliceRunInst { row1 with incarnation := i }
                let r ← arrive.reset_for seg
                ok (r, row2)
              else ok (arrive.Reply.None, { row1 with incarnation := i })
          else ok (arrive.Reply.None, row)
      ) : Result (arrive.Reply × (conn.Conn B E))) :=
  listen_with_mtu_eq coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst
    coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst row key mss window_scale
    sack_permitted seg ends now 0#u32


end TcpEffect
