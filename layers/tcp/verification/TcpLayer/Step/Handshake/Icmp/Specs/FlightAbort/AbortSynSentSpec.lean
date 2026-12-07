import CodecMeaning
import TcpLayer.Effect.Ring.Clear
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Icmp.Specs.FlightAbort.IcmpOpeningHardActiveResult
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Specs
import TcpLayer.Lemmas.Timers.Tick.Row.IdleDueTrueRfc
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Icmp.HardIcmpClose
import TcpLayer.Effect.User.AbortRefusal
import TcpLayer.Effect.User.Abort

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs
open TcpLayerTopHandshakeHostSpecs
open TcpLayerTopHandshakeHostLog
open TcpLayerTopHandshakeArriveDispatch
open TcpLayerTopHandshakeIcmpTrace
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeIcmpSpecs

/-- Read the complete row written by a native SYN-SENT abort. -/
theorem abort_syn_sent_exact {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (hst : row.state = .SynSent) (hrst : row.reset = .None) :
    ∃ rs : conn.ReopenState, conn.ReopenState.NONE = rs ∧ rs.from_tw = false ∧
      user.Conn.abort bR bM eR eM row = ok (.Ok (), synSentAbortedRow row rs) ∧
      ((synSentAbortedRow row rs).cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  simp only [TcpEffect.abort_eq, TcpEffect.abortPayload, TcpEffect.abortSendsReset, TcpEffect.abortPrepared]; simp only [TcpEffect.abort_refusal_eq, TcpEffect.abortRefusal]
  simp only [hst, bind_ok, Bool.false_eq_true, ↓reduceIte, uncurry_apply_pair]
  have unchanged : ({ row with incarnation.state := .SynSent } : conn.Conn B E) = row := by
    rw [← hst]
  rw [unchanged]
  obtain ⟨rs, closed, empty, run, shape, noDeferred, _, fromTw, _⟩ :=
    TcpLayerTopTimersTickRow.close_row_spec bR bM eR eM row
  refine ⟨rs, empty, fromTw, ?_, ?_⟩
  · rw [run, bind_ok, shape, hrst]
    simp only [TcpEffect.ring_clear_eq]
    simp only [TcpEffect.runs_clear_eq, bind_ok, synSentAbortedRow, hrst]
  · rw [shape] at noDeferred
    exact noDeferred

theorem abort_syn_sent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (hst : row.state = .SynSent) (hrst : row.reset = .None) :
    ∃ row2 : conn.Conn B E,
      user.Conn.abort bR bM eR eM row = ok (.Ok (), row2) ∧
      row2.state = .Closed ∧
      row2.owes = false ∧
      row2.ack_owed = false ∧
      row2.reset = .None ∧
      row2.timers = conn.Timers.NONE ∧
      row2.reports = row.reports ∧
      row2.generation = row.generation ∧
      row2.now = row.now ∧
      row2.ends = row.ends ∧
      row2.bound = row.bound ∧
      row2.ack_delay_ms = row.ack_delay_ms ∧
      row2.challenge = row.challenge ∧
      row2.keep_alive_ms = row.keep_alive_ms ∧
      row2.user_timeout_ms = row.user_timeout_ms ∧
      row2.idle = row.idle ∧
      row2.keep_alive_owed = conn.KeepAlive.No ∧
      row2.keep_alive_at = seq.FAR ∧
      row2.user_timeout_at = seq.FAR ∧
      row2.tw_at_far = false ∧
      row2.rtt_config = row.rtt_config ∧
      row2.send_buffer.storage = row.send_buffer.storage ∧
      row2.send_buffer.start = 0#usize ∧
      row2.send_buffer.len = 0#usize ∧
      row2.send.fin = conn.Fin.None ∧
      row2.recv_buffer.storage = row.recv_buffer.storage ∧
      row2.recv_buffer.start = 0#usize ∧
      row2.recv_buffer.len = 0#usize ∧
      row2.recv.next = row.recv.next ∧
      row2.recv.edge = row.recv.edge ∧
      row2.early.rows = row.early.rows ∧
      row2.early.len = 0#usize ∧
      row2.sacked = row.sacked ∧
      (row2.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
      row2.cold_mask = (row.cold_mask &&& ~~~(conn.COLD_DEFERRED ||| conn.COLD_IW)) := by
  obtain ⟨rs, _, _, run, noDeferred⟩ := abort_syn_sent_exact bR bM eR eM row hst hrst
  exact ⟨synSentAbortedRow row rs, run, rfl, rfl, rfl, hrst, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    noDeferred, rfl⟩

#print axioms abort_syn_sent_exact

end TcpLayerTopHandshakeIcmpSpecs
