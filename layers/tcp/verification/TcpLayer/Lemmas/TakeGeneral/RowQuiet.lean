import FictionetLayerTcp
import TcpLayer.Effect.Tcp.TakeGeneral
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Cookie.NoKeyTactic
import TcpLayer.Lemmas.Cookie.ConfirmQuietOf

/-! # A `take_general` run whose row answers no reply

`resetFields_exists`: every row has the reset marks `ResetFields` names (the
run reads them whether or not it owes a reset).

`row_quiet`: a run that finds the row at `at_`, whose tick leaves it there,
and whose arrival answers no reply: the row is written back, and the host owes reports when the row
does. Built from `TcpLayerTakeGeneral.of_run`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTakeGeneralRowQuiet

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- Every row has reset marks after an arrival that gave `reply`: none for no
reply or a row `CLOSED` or `LISTEN`, else its TOS, hop limit and TSval. -/
theorem resetFields_exists (row : conn.Conn Bf Rn) (reply : arrive.Reply) :
    ∃ tos hop tsVal, TcpLayerTakeGeneral.ResetFields mem row reply tos hop tsVal := by
  by_cases quiet : reply = .None ∨ row.incarnation.state = .Closed ∨
      row.incarnation.state = .Listen
  · exact ⟨_, _, _, .quiet quiet⟩
  · obtain ⟨tos, readTos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row 0#u64 0#u64 arrive.RST
    exact ⟨_, _, _, .live (fun h => quiet (.inl h)) (fun h => quiet (.inr (.inl h)))
      (fun h => quiet (.inr (.inr h))) readTos
      (TcpLayerTopCloseSpec.reset_tsval_spec _ _ _ _ row)⟩

/-- A run that finds the row at `at_`, whose tick leaves it there, and whose
arrival answers no reply: the row is written back and the host owes reports when the row does. -/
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
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s2.key decoded sg bytes network
      decoded.fields.source_port decoded.fields.destination_port ce offers eff = ok (.None, row'))
    (quiet : TcpLayerCookieQuiet.ConfirmQuiet s row sg := by confirm_quiet) :
    Tcp.take_general mem s network bytes syns ce now =
      ok (.Row at_, if row'.reports.pending then
          { s2 with rows := back (some row'), reports_owed := true }
        else { s2 with rows := back (some row') }) := by
  obtain ⟨tos, hop, tsVal, fields⟩ := resetFields_exists mem row' .None
  exact TcpLayerTakeGeneral.take_general_row_eq mem s s1 s2 s2 network bytes syns ce now eff
    decoded sg at_ offers owed row row' back .None tos hop tsVal clock decode seg keep find tick
    (TcpLayerCookieQuiet.open_cookie_listener_quiet mem
      (TcpLayerCookieQuiet.row_of_row_mut lawful slot) (quiet.after_tick mem clock tick))
    handoff view room slot arrived fields

end TcpLayerTakeGeneralRowQuiet
