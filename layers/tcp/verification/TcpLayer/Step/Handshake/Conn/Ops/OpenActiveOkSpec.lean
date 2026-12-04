import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynSpec
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv
open TcpLayerTopHandshakeSpecs
open TcpLayerTopHandshakeRowSpecs
open TcpLayerTopHandshakeConnSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeConnOps

/-- The actual shared sender initializer resets its initial segment counter. -/
theorem start_sending_initial_count {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c row : conn.Conn B E)
    (run : user.Conn.start_sending bR bM eR eM c = ok row) :
    row.send_cold.iw_sent = 0#u64 := by
  obtain ⟨actual, ⟨selected, _⟩, _, count, _, _⟩ := start_sending_with_initial_count_spec bR bM eR eM lw c
  rw [run] at selected
  obtain rfl := Result.ok_injective selected
  exact count

#print axioms start_sending_initial_count

/-- The actual initializer's empty estimator contains the fresh user-call
history's unmeasured estimator. -/
theorem start_sending_initial_containment {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c row : conn.Conn B E)
    (run : user.Conn.start_sending bR bM eR eM c = ok row)
    (agreed : Agreed) (time : Nat) (call : UserCall) :
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp row.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto agreed ([.user time call] : List (Entry Msg))).estimate := by
  obtain ⟨actual, ⟨selected, _⟩, empty⟩ := start_sending_full_spec bR bM eR eM lw c
  rw [run] at selected
  obtain rfl := Result.ok_injective selected
  have emptyMapped : (RttProofs.tcp row.rtt).estimate = none := by
    simp only [RttProofs.tcp, empty, Option.map_none]
  rw [emptyMapped]
  change RttSpec.Precision.ContainsEstimate none none
  trivial

#print axioms start_sending_initial_containment

theorem open_active_ok_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (ends : conn.Ends) (now : U64)
    (href : user.Conn.open_active_refusal c ends = ok none) :
    ∃ c' : conn.Conn B E,
      user.Conn.open_active bR bM eR eM c ends now = ok (.Ok (), c') ∧
      c'.state = .SynSent ∧
      c'.generation = core.num.U64.wrapping_add c.generation 1#u64 ∧
      c'.ends = ends ∧
      c'.opened = .Active ∧
      c'.now = now ∧
      c'.owes = true ∧
      c'.changed = true ∧
      TxChecksumAndMtuOk c' ∧
      c'.ack_owed = false ∧
      c'.isn = .Due ∧
      c'.reset = c.reset ∧
      c'.reports.pending = false ∧
      c'.send.iss = seq.CYCLE ∧
      c'.send.una = seq.CYCLE ∧
      c'.send.next = seq.CYCLE ∧
      c'.send.max = seq.CYCLE ∧
      c'.send.window = 0#u64 ∧
      c'.send.max_window = 0#u64 ∧
      c'.send.fin = .None ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.send_buffer.start = 0#usize ∧
      c'.send_buffer.len = 0#usize ∧
      c'.recv.irs = seq.CYCLE ∧
      c'.recv.next = seq.CYCLE ∧
      c'.recv.edge = seq.CYCLE ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.recv_buffer.start = 0#usize ∧
      c'.recv_buffer.len = 0#usize ∧
      c'.early.rows = c.early.rows ∧
      c'.early.len = 0#usize ∧
      c'.recv.fin = false ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      c'.nagle = conn.Nagle.On ∧
      c'.idle = conn.Idle.Off ∧
      c'.ack_delay_ms = 0#u64 ∧
      c'.keep_alive_ms = seq.FAR ∧
      c'.user_timeout_ms = seq.FAR ∧
      c'.keep_alive_at = seq.FAR ∧
      c'.user_timeout_at = seq.FAR ∧
      c'.retrans.retransmissions = 0#u8 ∧
      c'.settings.r2_ms = conn.Settings.DEFAULT.r2_ms ∧
      c'.retrans.r2_syn_ms = conn.RetransLimits.DEFAULT.r2_syn_ms ∧
      c'.retrans.una_since = now ∧
      c'.retrans.r1_advised = false ∧
      c'.retrans.negative_advice_owed = false ∧
      c'.tos = 0#u8 ∧
      c'.hop_limit = none ∧
      c'.settings.reports = conn.ReportSwitch.On ∧
      c'.challenge = conn.ChallengeLimit.DEFAULT ∧
      c'.ecn = conn.EcnState.OFF ∧
      c'.cc = conn.Cc.DEFAULT ∧
      c'.offer_timestamps = false ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val = tcpShiftFor (lw.view c.recv_buffer.storage).length ∧
      0 < c'.congestion.mss.val ∧
      0 < c'.congestion.cwnd.val ∧
      c'.timers.retransmit = seq.FAR ∧
      c'.timers.persist = seq.FAR ∧
      c'.timers.time_wait = seq.FAR ∧
      c'.timers.ack = seq.FAR ∧
      c'.timers.wake.val =
        min c'.timers.retransmit.val (min c'.timers.persist.val
          (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val))) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  obtain ⟨row, facts, _⟩ := open_active_full_spec bR bM eR eM lw c ends now href
  exact ⟨row, facts⟩

end TcpLayerTopHandshakeConnOps
