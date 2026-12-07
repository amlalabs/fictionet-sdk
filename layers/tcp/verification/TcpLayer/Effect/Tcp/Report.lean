import FictionetLayerTcp.Groups.Tcp_connection_loop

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
      ((do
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
            let orig ←
              fictionet_interface_datagrams.ErroredSharedASliceU8.original_header e
            let o ← quoted_ends orig
            match o with
            | none => ok { self with too_big := none }
            | some p =>
              let (source, destination) := p
              let o1 ← network_of source destination
              match o1 with
              | none => ok { self with too_big := none }
              | some network =>
                let v6 ←
                  fictionet_interface_datagrams.ErroredSharedASliceU8.ipv6 e
                let b ←
                  match network with
                  | fictionet_proto_tcp.segment.Network.V4 _ _ => ok false
                  | fictionet_proto_tcp.segment.Network.V6 _ _ => ok true
                if v6 != b
                then ok { self with too_big := none }
                else
                  let (quoted_total_len, quoted_ihl_bytes) ←
                    if v6
                    then ok (0#u16, 0#u16)
                    else
                      let i2 := Slice.len orig
                      if i2 >= 4#usize
                      then
                        do
                        let i3 ← Slice.index_usize orig 2#usize
                        let i4 ← lift (core.convert.num.FromU16U8.from i3)
                        let i5 ← i4 <<< 8#i32
                        let i6 ← Slice.index_usize orig 3#usize
                        let i7 ← lift (core.convert.num.FromU16U8.from i6)
                        let i8 ← lift (i5 ||| i7)
                        let i9 ← Slice.index_usize orig 0#usize
                        let i10 ← lift (i9 &&& 15#u8)
                        let i11 ← lift (core.convert.num.FromU16U8.from i10)
                        let i12 ← i11 * 4#u16
                        ok (i8, i12)
                      else ok (0#u16, 0#u16)
                  let i2 ← Slice.index_usize quoted 0#usize
                  let i3 ← lift (core.convert.num.FromU16U8.from i2)
                  let i4 ← i3 <<< 8#i32
                  let i5 ← Slice.index_usize quoted 1#usize
                  let i6 ← lift (core.convert.num.FromU16U8.from i5)
                  let i7 ← lift (i4 ||| i6)
                  let i8 ← Slice.index_usize quoted 2#usize
                  let i9 ← lift (core.convert.num.FromU16U8.from i8)
                  let i10 ← i9 <<< 8#i32
                  let i11 ← Slice.index_usize quoted 3#usize
                  let i12 ← lift (core.convert.num.FromU16U8.from i11)
                  let i13 ← lift (i10 ||| i12)
                  let i14 ← Slice.index_usize quoted 4#usize
                  let i15 ← lift (core.convert.num.FromU32U8.from i14)
                  let i16 ← i15 <<< 24#i32
                  let i17 ← Slice.index_usize quoted 5#usize
                  let i18 ← lift (core.convert.num.FromU32U8.from i17)
                  let i19 ← i18 <<< 16#i32
                  let i20 ← lift (i16 ||| i19)
                  let i21 ← Slice.index_usize quoted 6#usize
                  let i22 ← lift (core.convert.num.FromU32U8.from i21)
                  let i23 ← i22 <<< 8#i32
                  let i24 ← lift (i20 ||| i23)
                  let i25 ← Slice.index_usize quoted 7#usize
                  let i26 ← lift (core.convert.num.FromU32U8.from i25)
                  let quoted_seq ← lift (i24 ||| i26)
                  let o2 ←
                    Tcp.connection memoryMemoryInst { self with too_big := none }
                      { network, local_port := i7, remote_port := i13 }
                  match o2 with
                  | none => ok { self with too_big := none }
                  | some «at» =>
                    let message ←
                      fictionet_interface_datagrams.ErroredSharedASliceU8.message e
                    let (o3, row_mut_back) ←
                      memoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut
                        self.rows «at»
                    match o3 with
                    | none =>
                      let t := row_mut_back none
                      ok { self with rows := t, too_big := none }
                    | some row =>
                      let b1 ←
                        fictionet_interface_datagrams.IcmpMessage.too_big message
                          v6
                      let b2 ←
                        icmp.Conn.sent_unacknowledged
                          memoryMemoryInst.coreconvertAsRefSelf_BufferSliceU8Inst
                          memoryMemoryInst.coreconvertAsMutSelf_BufferSliceU8Inst
                          memoryMemoryInst.coreconvertAsRefSelf_RunsSliceRunInst
                          memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                          row quoted_seq
                      let o4 ←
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
                          memoryMemoryInst.coreconvertAsMutSelf_RunsSliceRunInst
                          row message v6 quoted_seq quoted_total_len
                          quoted_ihl_bytes
                      let b3 ←
                        match effect with
                        | icmp.Effect.Kept => ok false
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
                      if row2.reports.pending
                      then
                        let t := row_mut_back (some row2)
                        ok
                          {
                            self
                              with
                              rows := t, reports_owed := true, too_big := o4
                          }
                      else
                        let t := row_mut_back (some row2)
                        ok { self with rows := t, too_big := o4 }
      ) : Result (Tcp M Clause0_Buffer Clause0_Runs Clause0_Rows Clause0_Owed)) := rfl

end TcpEffect
