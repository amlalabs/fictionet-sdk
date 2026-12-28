import FictionetLayerTcp
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Cookie.ConfirmQuietOf

/-! # A `take_general` run whose row answers no reply

`row_quiet`: a run that finds the row at `at_`, not a listener, whose tick leaves it there,
and whose arrival answers no reply: the row is written back, and the host owes reports when the row
does. Built from `TcpLayerTakeGeneral.of_run_with_mtu`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTakeGeneralRowQuiet

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- A run at the device MTU `mtu` that finds the row at `at_`, not a listener, whose tick leaves it
there, and whose arrival answers no reply: the row is written back and the host owes
reports when the row does. -/
theorem row_quiet_with_mtu {s s1 s2 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {ce : Bool} {now eff : U64} {mtu : U32}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize}
    {offers : Bool} {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} {owed : Slice Owed}
    (clock : Tcp.step_clock mem s now = ok (eff, s1))
    (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (keep : syn_ignored sg.flags syns network = ok false)
    (find : Tcp.find_for mem s1 network decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (false, s2))
    (handoff : Tcp.time_wait_handoff mem s2 at_ network decoded.fields.source_port
      decoded.fields.destination_port sg decoded.options.mss mtu = ok (offers, none))
    (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok owed)
    (room : s2.owed_len = Slice.len owed →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false ∧
      Tcp.syn_would_owe_reset mem s2 at_ sg decoded.options.mss network mtu = ok false)
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row, back))
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (arrived : arrive_row_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s2.key s2.micros decoded sg bytes network
      decoded.fields.source_port decoded.fields.destination_port ce offers eff mtu = ok (.None, row'))
    (notListening : row.incarnation.state ≠ .Listen) :
    Tcp.take_general_with_mtu mem s network bytes syns ce now mtu =
      ok (.Row at_, if row'.reports.pending then
          { s2 with rows := back (some row'), reports_owed := true }
        else { s2 with rows := back (some row') }) := by
  exact TcpLayerTakeGeneral.of_run_with_mtu mem (.kept clock decode seg keep (.row find tick
    (TcpLayerCookieQuiet.open_cookie_listener_quiet mem (TcpLayerCookieQuiet.row_of_row_mut lawful slot)
      (TcpLayerCookieQuiet.quiet_of_state notListening))
    (.taken handoff view room (.none rfl) (.live slot arrived (TcpEffect.settle_taken_syn_same (.inl notListening))
      (.quiet (.inl rfl)) (.none rfl)))))

/-- `row_quiet_with_mtu` at MTU 0. -/
theorem row_quiet {s s1 s2 : Tcp M Bf Rn Rw Ow} {network : fictionet_proto_tcp.segment.Network}
    {bytes : Slice U8} {syns : Syns} {ce : Bool} {now eff : U64}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} {at_ : Usize}
    {offers : Bool} {row row' : conn.Conn Bf Rn} {back : Option (conn.Conn Bf Rn) → Rw} {owed : Slice Owed}
    (clock : Tcp.step_clock mem s now = ok (eff, s1))
    (decode : fictionet_proto_tcp.segment.decode_received network bytes = ok (.Ok decoded))
    (seg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (keep : syn_ignored sg.flags syns network = ok false)
    (find : Tcp.find_for mem s1 network decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (tick : Tcp.tick_row_for_take mem s1 at_ eff = ok (false, s2))
    (handoff : Tcp.time_wait_handoff mem s2 at_ network decoded.fields.source_port
      decoded.fields.destination_port sg decoded.options.mss 0#u32 = ok (offers, none))
    (view : mem.coreconvertAsRefSelf_OwedSliceOwedInst.as_ref s2.owed = ok owed)
    (room : s2.owed_len = Slice.len owed →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok false ∧
      TcpEffect.synResetWithoutDevice mem s2 at_ sg decoded.options.mss = ok false)
    (slot : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row, back))
    (lawful : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (arrived : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s2.key s2.micros decoded sg bytes network
      decoded.fields.source_port decoded.fields.destination_port ce offers eff = ok (.None, row'))
    (notListening : row.incarnation.state ≠ .Listen) :
    Tcp.take_general mem s network bytes syns ce now =
      ok (.Row at_, if row'.reports.pending then
          { s2 with rows := back (some row'), reports_owed := true }
        else { s2 with rows := back (some row') }) := by
  unfold Tcp.take_general
  exact row_quiet_with_mtu mem clock decode seg keep find tick handoff view
    (fun full => ⟨(room full).1, by
      rw [TcpEffect.syn_would_owe_reset_at_zero]; exact (room full).2⟩)
    slot lawful arrived notListening

end TcpLayerTakeGeneralRowQuiet
