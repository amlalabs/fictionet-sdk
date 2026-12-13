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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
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

/-- The native negotiation selects SACK repair from the same option that
enables SACK in the connection agreement. -/
theorem agree_repair_sack_sync {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c c' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {stamps : Option (U32 × U32)} {sackPerm : fictionet_proto_tcp.segment.Permitted}
    {offeredShift : U8} (shiftBound : offeredShift.val ≤ 14)
    (run : arrive.Conn.agree bR bM eR eM c mss ws stamps sackPerm offeredShift = ok c') :
    c'.congestion.repair = .Sack → c'.agreed.sack = .On := by
  obtain ⟨row, facts, _, _, sync, _⟩ :=
    agree_full_spec bR bM eR eM c mss ws stamps sackPerm offeredShift shiftBound
  obtain rfl := TcpLayerArrive.ok_inj (run.symm.trans facts.1)
  exact sync.mp

/-- The native negotiation agrees SACK only with SACK repair (RFC 2018 section 2, `opened`). -/
theorem agree_sack_repair_sync {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c c' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {stamps : Option (U32 × U32)} {sackPerm : fictionet_proto_tcp.segment.Permitted}
    {offeredShift : U8} (shiftBound : offeredShift.val ≤ 14)
    (run : arrive.Conn.agree bR bM eR eM c mss ws stamps sackPerm offeredShift = ok c') :
    c'.agreed.sack = .On → c'.congestion.repair = .Sack := by
  obtain ⟨row, facts, _, _, sync, _⟩ :=
    agree_full_spec bR bM eR eM c mss ws stamps sackPerm offeredShift shiftBound
  obtain rfl := TcpLayerArrive.ok_inj (run.symm.trans facts.1)
  exact sync.mpr

theorem agree_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (stamps : Option (U32 × U32)) (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (offered_shift : U8) (hof : offered_shift.val ≤ 14) :
    ∃ c' : conn.Conn B E,
      arrive.Conn.agree bR bM eR eM c mss ws stamps sack_perm offered_shift = ok c' ∧
      c'.state = c.state ∧
      c'.generation = c.generation ∧
      c'.ends = c.ends ∧
      c'.bound = c.bound ∧
      c'.opened = c.opened ∧
      c'.reopen = c.reopen ∧
      c'.now = c.now ∧
      c'.owes = c.owes ∧
      c'.tx_base_sum = c.tx_base_sum ∧
      c'.tx_max_len = c.tx_max_len ∧
      c'.ack_owed = c.ack_owed ∧
      c'.isn = c.isn ∧
      c'.reset = c.reset ∧
      c'.send = c.send ∧
      c'.recv = c.recv ∧
      c'.sacked = c.sacked ∧
      c'.timers = c.timers ∧
      c'.reports = c.reports ∧
      c'.ecn = c.ecn ∧
      c'.agreed.send_mss.val ≤ 65535 ∧
      c'.agreed.receive_mss = c.agreed.receive_mss ∧
      c'.agreed.send_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.congestion.mss = c'.agreed.send_mss ∧
      c'.congestion.recover = c.send.iss ∧
      c'.congestion.recovery = .None ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.send_buffer = c.send_buffer ∧ c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early := by
  obtain ⟨c', facts, _⟩ := agree_full_spec bR bM eR eM c mss ws stamps sack_perm offered_shift hof
  exact ⟨c', facts⟩

/-- An active open starts in partial ACK repair before negotiation. -/
theorem open_active_repair_partial {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) {c c' : conn.Conn B E} {ends : conn.Ends} {now generation : U64}
    (href : user.Conn.open_active_refusal c ends = ok none)
    (run : user.Conn.open_active bR bM eR eM c ends now generation = ok (.Ok (), c')) :
    c'.congestion.repair = .Partial := by
  obtain ⟨row, facts, _, _, repair⟩ := open_active_ecn_spec bR bM eR eM lw c ends now generation href
  obtain same := (Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans facts.1))).2
  rw [same]
  exact repair

theorem open_active_full_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (ends : conn.Ends) (now generation : U64)
    (href : user.Conn.open_active_refusal c ends = ok none) :
    ∃ c' : conn.Conn B E,
      (user.Conn.open_active bR bM eR eM c ends now generation = ok (.Ok (), c') ∧
      c'.state = .SynSent ∧
      c'.generation = generation ∧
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
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
      c'.rtt.estimate = none := by
  obtain ⟨row, facts, empty, _⟩ := open_active_ecn_spec bR bM eR eM lw c ends now generation href
  exact ⟨row, facts, empty⟩

#print axioms open_active_full_spec

theorem accept_syn_with_mtu_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) (mtu : U32) :
    ∃ c' : conn.Conn B E,
      user.Conn.accept_syn_with_mtu bR bM eR eM c mss ws sack_perm seg ends now mtu = ok c' ∧
      c'.state = .SynReceived ∧
      c'.generation = c.generation ∧
      c'.ends = ends ∧
      c'.bound = c.bound ∧
      c'.now = now ∧
      c'.owes = true ∧
      c'.changed = true ∧
      TxChecksumAndMtuOk c' ∧
      c'.ack_owed = false ∧
      c'.isn = .Due ∧
      c'.reset = c.reset ∧
      c'.reports = c.reports ∧
      c'.send.iss = seq.CYCLE ∧
      c'.send.una = seq.CYCLE ∧
      c'.send.next = seq.CYCLE ∧
      c'.send.max = seq.CYCLE ∧
      c'.send.window.val = seg.window.val ∧
      c'.send.fin = .None ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.send_buffer.start = 0#usize ∧
      c'.send_buffer.len = 0#usize ∧
      c'.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
      c'.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
      c'.recv.next.val ≤ c'.recv.edge.val ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.recv_buffer.start = 0#usize ∧
      c'.recv_buffer.len = 0#usize ∧
      c'.early.rows = c.early.rows ∧
      c'.early.len = 0#usize ∧
      c'.recv.fin = false ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      c'.agreed.send_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.timers.retransmit = seq.FAR ∧
      c'.timers.persist = seq.FAR ∧
      c'.timers.time_wait = seq.FAR ∧
      c'.timers.ack = seq.FAR ∧
      c'.timers.wake.val =
        min c'.timers.retransmit.val (min c'.timers.persist.val
          (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val))) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  obtain ⟨c', facts, _⟩ := accept_syn_with_mtu_full_spec bR bM eR eM lw c mss ws sack_perm seg ends now mtu
  exact ⟨c', facts⟩

theorem accept_syn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    ∃ c' : conn.Conn B E,
      user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c' ∧
      c'.state = .SynReceived ∧
      c'.generation = c.generation ∧
      c'.ends = ends ∧
      c'.bound = c.bound ∧
      c'.now = now ∧
      c'.owes = true ∧
      c'.changed = true ∧
      TxChecksumAndMtuOk c' ∧
      c'.ack_owed = false ∧
      c'.isn = .Due ∧
      c'.reset = c.reset ∧
      c'.reports = c.reports ∧
      c'.send.iss = seq.CYCLE ∧
      c'.send.una = seq.CYCLE ∧
      c'.send.next = seq.CYCLE ∧
      c'.send.max = seq.CYCLE ∧
      c'.send.window.val = seg.window.val ∧
      c'.send.fin = .None ∧
      c'.send_buffer.storage = c.send_buffer.storage ∧
      c'.send_buffer.start = 0#usize ∧
      c'.send_buffer.len = 0#usize ∧
      c'.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
      c'.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
      c'.recv.next.val ≤ c'.recv.edge.val ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.recv_buffer.start = 0#usize ∧
      c'.recv_buffer.len = 0#usize ∧
      c'.early.rows = c.early.rows ∧
      c'.early.len = 0#usize ∧
      c'.recv.fin = false ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      c'.agreed.send_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.timers.retransmit = seq.FAR ∧
      c'.timers.persist = seq.FAR ∧
      c'.timers.time_wait = seq.FAR ∧
      c'.timers.ack = seq.FAR ∧
      c'.timers.wake.val =
        min c'.timers.retransmit.val (min c'.timers.persist.val
          (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val))) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 :=
  accept_syn_with_mtu_spec (mtu := 0#u32) bR bM eR eM lw c mss ws sack_perm seg ends now

/-- `accept_syn` takes SND.WND and the largest window from the SYN, and seats SND.WL1 at IRS
and SND.WL2 at ISS (user.rs `accept_syn`, `start_sending`). -/
theorem accept_syn_with_mtu_send_sync {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) (mtu : U32)
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM c mss ws sack_perm seg ends now mtu = ok c') :
    c'.send.max_window.val = seg.window.val ∧ c'.send.wl1 = c'.recv.irs ∧
      c'.send.wl2 = c'.send.iss := by
  obtain ⟨actual, ⟨selected, -⟩, -, -, f1, f2, f3, -⟩ :=
    accept_syn_with_mtu_full_spec bR bM eR eM lw c mss ws sack_perm seg ends now mtu
  rw [run] at selected
  obtain rfl := Result.ok_injective selected
  exact ⟨f1, f2, f3⟩

theorem accept_syn_send_sync {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c') :
    c'.send.max_window.val = seg.window.val ∧ c'.send.wl1 = c'.recv.irs ∧
      c'.send.wl2 = c'.send.iss :=
  accept_syn_with_mtu_send_sync (mtu := 0#u32) bR bM eR eM lw c c' mss ws sack_perm seg ends now run

/-- The fresh row retains the initialized advice field. -/
theorem accept_syn_with_mtu_advice_false {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) (mtu : U32)
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM c mss ws sack_perm seg ends now mtu = ok c') :
    c'.retrans.negative_advice_owed = false := by
  obtain ⟨actual, ⟨selected, -⟩, -, -, -, -, -, -, -, -, advice⟩ :=
    accept_syn_with_mtu_full_spec bR bM eR eM lw c mss ws sack_perm seg ends now mtu
  rw [run] at selected
  obtain rfl := Result.ok_injective selected
  exact advice

theorem accept_syn_advice_false {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c') :
    c'.retrans.negative_advice_owed = false :=
  accept_syn_with_mtu_advice_false (mtu := 0#u32) bR bM eR eM lw c c' mss ws sack_perm seg ends now run

/-- `accept_syn` keeps how the row was opened (the LISTEN row's passive OPEN). -/
theorem accept_syn_with_mtu_opened {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) (mtu : U32)
    (run : user.Conn.accept_syn_with_mtu bR bM eR eM c mss ws sack_perm seg ends now mtu = ok c') :
    c'.opened = c.opened := by
  obtain ⟨actual, ⟨selected, -⟩, -, -, -, -, -, hop, -⟩ :=
    accept_syn_with_mtu_full_spec bR bM eR eM lw c mss ws sack_perm seg ends now mtu
  rw [run] at selected
  obtain rfl := Result.ok_injective selected
  exact hop

theorem accept_syn_opened {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c') :
    c'.opened = c.opened :=
  accept_syn_with_mtu_opened (mtu := 0#u32) bR bM eR eM lw c c' mss ws sack_perm seg ends now run

#print axioms accept_syn_opened
end TcpLayerTopHandshakeConnOps
