import FictionetLayerTcp.Groups.bound_to
import FictionetLayerTcp.Groups.Tcp_connection_loop
import FictionetLayerTcp.Groups.Tcp_report

/-! # `Tcp::report`, the one place proofs read it

An ICMP error `e` about a segment this host sent, read in the packet it came
in: for the connection that sent it (RFC 1122 section 4.2.3.9: "TCP MUST act
on an ICMP error message passed up from the IP layer, directing it to the
connection that created the error"), found by the quoted header's addresses
and the quoted segment's ports. The quote must hold the ports and the
sequence number (RFC 792 quotes eight octets).

`Tcp.report_eq` states the call as the translation writes it. It is the only
proof that unfolds `fictionet_layer_tcp.Tcp.report`.
-/

open Aeneas Aeneas.Std Result ControlFlow Error
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- `Tcp::report` as the translation writes it. -/
theorem Tcp.report_eq
    {M : Type _} {Clause0_Buffer : Type _} {Clause0_Runs : Type _} {Clause0_Rows : Type _} {Clause0_Owed : Type _} (memoryMemoryInst : memory.Memory M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (self : Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed) (e : fictionet_interface_datagrams.Errored (Slice Std.U8)) :
    fictionet_layer_tcp.Tcp.report memoryMemoryInst self e =
      (do
      if e.protocol != 6#u8
      then ok { self with too_big := none }
      else
        let s ← fictionet_interface_datagrams.ErroredSharedASliceU8.bytes e
        let i := Slice.len s
        if i < 2#usize
        then ok { self with too_big := none }
        else
          let quoted ←
            fictionet_interface_datagrams.ErroredSharedASliceU8.quoted e
          let i1 := Slice.len quoted
          if i1 < 8#usize
          then ok { self with too_big := none }
          else
            let network ← transport_network e.quoted_endpoints
            let v6 ← fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e
            let b ←
              match network with
              | fictionet_proto_tcp.segment.Network.V4 _ _ => ok false
              | fictionet_proto_tcp.segment.Network.V6 _ _ => ok true
            if v6 != b
            then ok { self with too_big := none }
            else
              let i2 ← lift (e.quoted_header_len &&& 3#u16)
              if (¬ v6) && (((i2 != 0#u16) || (e.quoted_header_len < 20#u16)) ||
                (e.quoted_header_len > 60#u16))
              then ok { self with too_big := none }
              else
                let (quoted_total_len, quoted_ihl_bytes) ←
                  if v6
                  then ok (0#u16, 0#u16)
                  else ok (e.quoted_ip_len, e.quoted_header_len)
                let i3 ← Slice.index_usize quoted 0#usize
                let i4 ← lift (core.convert.num.FromU16U8.from i3)
                let i5 ← i4 <<< 8#i32
                let i6 ← Slice.index_usize quoted 1#usize
                let i7 ← lift (core.convert.num.FromU16U8.from i6)
                let i8 ← lift (i5 ||| i7)
                let i9 ← Slice.index_usize quoted 2#usize
                let i10 ← lift (core.convert.num.FromU16U8.from i9)
                let i11 ← i10 <<< 8#i32
                let i12 ← Slice.index_usize quoted 3#usize
                let i13 ← lift (core.convert.num.FromU16U8.from i12)
                let i14 ← lift (i11 ||| i13)
                let i15 ← Slice.index_usize quoted 4#usize
                let i16 ← lift (core.convert.num.FromU32U8.from i15)
                let i17 ← i16 <<< 24#i32
                let i18 ← Slice.index_usize quoted 5#usize
                let i19 ← lift (core.convert.num.FromU32U8.from i18)
                let i20 ← i19 <<< 16#i32
                let i21 ← lift (i17 ||| i20)
                let i22 ← Slice.index_usize quoted 6#usize
                let i23 ← lift (core.convert.num.FromU32U8.from i22)
                let i24 ← i23 <<< 8#i32
                let i25 ← lift (i21 ||| i24)
                let i26 ← Slice.index_usize quoted 7#usize
                let i27 ← lift (core.convert.num.FromU32U8.from i26)
                let quoted_seq ← lift (i25 ||| i27)
                let o ←
                  Tcp.connection memoryMemoryInst { self with too_big := none }
                    { network, local_port := i8, remote_port := i14 }
                match o with
                | none => ok { self with too_big := none }
                | some «at» =>
                  let message ←
                    fictionet_interface_datagrams.ErroredSharedASliceU8.message e
                  let (o1, row_mut_back) ←
                    memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
                      self.rows «at»
                  match o1 with
                  | none =>
                    let t := row_mut_back none
                    ok { self with rows := t, too_big := none }
                  | some row =>
                    let b1 ←
                      fictionet_interface_datagrams.IcmpMessage.too_big message v6
                    let b2 ←
                      icmp.Conn.sent_unacknowledged
                        memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                        memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                        memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                        memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row
                        quoted_seq
                    let o2 ←
                      if b1 && b2
                      then
                        fictionet_interface_datagrams.ErroredSharedASliceU8.too_big
                          e
                      else ok none
                    let (effect, row1) ←
                      icmp.Conn.icmp_error_with_quote
                        memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                        memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                        memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                        memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst row
                        message v6 quoted_seq quoted_total_len quoted_ihl_bytes
                    let b3 ←
                      match effect with
                      | icmp.Effect.Kept => ok false
                      | icmp.Effect.Advise => ok false
                      | icmp.Effect.Abort => ok true
                    let row2 ←
                      if b3
                      then
                        icmp.Conn.hard_icmp_close
                          memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                          memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                          memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                          memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                          row1
                      else ok row1
                    let b4 ←
                      if row2.reports.pending
                      then ok true
                      else ok self.reports_owed
                    let b5 ←
                      match effect with
                      | icmp.Effect.Kept => ok false
                      | icmp.Effect.Advise => ok true
                      | icmp.Effect.Abort => ok false
                    if b5
                    then
                      let t := row_mut_back (some row2)
                      ok
                        {
                          self
                            with
                            rows := t,
                            reports_owed := b4,
                            advice_owed := true,
                            too_big := o2
                        }
                    else
                      let t := row_mut_back (some row2)
                      ok { self with rows := t, reports_owed := b4, too_big := o2 }) := rfl

end TcpEffect
