import TcpLayer.Effect.Arrive.SendMssFor
import TcpLayer.Effect.Arrive.Agree
import FictionetLayerTcp
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Ring.Clear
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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFirstHandoffNone
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Alive.StartIdle
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.User.ResetSettings
import TcpLayer.Effect.User.OpenActive
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ReceiveMss
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.Conn.DeviceMss
import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.User.OpenActiveRefusal
import TcpLayer.Effect.User.StartSending
import TcpLayer.Effect.Flight.Clear
import TcpLayer.Effect.Conn.CcDefault
import TcpLayer.Effect.Conn.EcnStateOff
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Effect.Conn.SettingsDefault
import TcpLayer.Effect.Conn.SynTimestampOffer
import TcpLayer.Effect.Conn.TimersNone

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

/-! # Phase 1 connection-operation `*_spec` lemmas

Total, exact `*_spec` lemmas for the connection-level operations used by Phase 1
(`Set`, `OpenActive`, `OpenPassive`, `Listen` → `accept_syn`, `SynSent` → `agree`,
and fast-path bypass for `SYN` segments):

* `quads_spec`, `pseudo_const_spec`, `max_segment_len_spec`
* `initial_window_spec`, `congestion_new_spec`, `congestion_opened_spec`
* `start_sending_spec`, `window_offered_spec`, `offer_window_spec`, `agree_spec`
* `open_active_ok_spec`, `accept_syn_spec`
-/

private theorem cold_mask_val_and_eq {m1 m2 : U8}
    (h : (m1 &&& conn.COLD_DEFERRED) = (m2 &&& conn.COLD_DEFERRED)) :
    (m1.val &&& conn.COLD_DEFERRED.val) = (m2.val &&& conn.COLD_DEFERRED.val) := by
  simpa only [UScalar.val_and] using congrArg UScalar.val h

theorem start_sending_with_initial_count_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) :
    ∃ c' : conn.Conn B E,
      (user.Conn.start_sending bR bM eR eM c = ok c' ∧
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
      c'.ack_owed = false ∧
      c'.isn = .Due ∧
      c'.reset = c.reset ∧
      c'.reports = c.reports ∧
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
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.recv_buffer.start = 0#usize ∧
      c'.recv_buffer.len = 0#usize ∧
      c'.early.rows = c.early.rows ∧
      c'.early.len = 0#usize ∧
      c'.recv.fin = false ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val = tcpShiftFor (lw.view c.recv_buffer.storage).length ∧
      c'.agreed.send_shift = 0#u8 ∧
      c'.agreed.stamps = .Off ∧
      c'.agreed.scaling = .Off ∧
      c'.agreed.sack = .Off ∧
      c'.agreed.ecn = .Off ∧
      c'.timers.retransmit = seq.FAR ∧
      c'.timers.persist = seq.FAR ∧
      c'.timers.time_wait = seq.FAR ∧
      c'.timers.ack = seq.FAR ∧
      c'.timers.wake.val =
        min c'.timers.retransmit.val (min c'.timers.persist.val
          (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val))) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
      c'.rtt.estimate = none ∧ c'.send_cold.iw_sent = 0#u64 ∧
      c'.send_cold = conn.SendCold.EMPTY ∧ c'.send.wl2 = seq.CYCLE ∧
      c'.retrans.negative_advice_owed = false := by
  simp only [TcpEffect.start_sending_eq, TcpEffect.initializedSendRow]
  obtain ⟨start, urg, hs1, hstartv, -⟩ := seat_iss_spec bR bM eR eM c 0#u32
  have hstart_eq : start = seq.CYCLE :=
    UScalar.eq_of_val_eq (by have hz : (0#u32 : U32).val = 0 := rfl; rw [hstartv, hz, Nat.add_zero])
  rw [hs1, bind_ok]
  simp only [TcpEffect.runs_clear_eq, TcpEffect.ring_clear_eq, TcpEffect.flight_clear_eq, bind_ok,
      TcpEffect.capacity_lawful lw]
  obtain ⟨sh, hsh, hsh_le, hsh_eq⟩ := shift_for_spec (Slice.len (lw.view c.recv_buffer.storage))
  rw [hsh, bind_ok]
  have hrtt : ∃ t, fictionet_core.rtt.Tcp.new c.next_rtt_config = ok t ∧ t.estimate = none := by
    unfold fictionet_core.rtt.Tcp.new; simp only [lift, bind_ok]; exact ⟨_, rfl, rfl⟩
  obtain ⟨t, ht, empty⟩ := hrtt
  rw [ht, bind_ok]
  obtain ⟨cg, hcg, -, -, -, -, -, -, -⟩ := congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
    (by simp [conn.DEFAULT_MSS_V4_eq])
  rw [hcg, bind_ok]
  simp only [lift, bind_ok]
  rw [settle_idle_spec, bind_ok]
  obtain ⟨ka, ut, idle1, w, hs2, -, hw, -, -⟩ := start_idle_spec bR bM eR eM _
  rw [hs2, bind_ok]
  obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM _
  rw [hm]
  have hcd0 : ((c.cold_mask &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) = 0 := by
    have hbv : ((c.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).bv = 0#8 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [UScalar.bv_and, UScalar.bv_not]
    have hval : ((c.cold_mask &&& ~~~conn.COLD_DEFERRED) &&& conn.COLD_DEFERRED).val = 0 :=
      congrArg BitVec.toNat hbv
    rwa [UScalar.val_and] at hval
  refine ⟨_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    hstart_eq, hstart_eq, hstart_eq, hstart_eq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, hsh_le, by rw [hsh_eq, Slice.len_val],
    rfl, rfl, rfl, rfl, rfl,
    by simp [conn.Timers.NONE_eq], by simp [conn.Timers.NONE_eq],
    by simp [conn.Timers.NONE_eq], by simp [conn.Timers.NONE_eq],
    by simpa [conn.Timers.NONE_eq] using hw, (cold_mask_val_and_eq hcd).trans hcd0⟩, empty, by simp only [conn.SendCold.EMPTY_eq],
    rfl, hstart_eq, rfl⟩

theorem start_sending_full_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) :
    ∃ c' : conn.Conn B E,
      (user.Conn.start_sending bR bM eR eM c = ok c' ∧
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
      c'.ack_owed = false ∧
      c'.isn = .Due ∧
      c'.reset = c.reset ∧
      c'.reports = c.reports ∧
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
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.recv_buffer.start = 0#usize ∧
      c'.recv_buffer.len = 0#usize ∧
      c'.early.rows = c.early.rows ∧
      c'.early.len = 0#usize ∧
      c'.recv.fin = false ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val = tcpShiftFor (lw.view c.recv_buffer.storage).length ∧
      c'.agreed.send_shift = 0#u8 ∧
      c'.agreed.stamps = .Off ∧
      c'.agreed.scaling = .Off ∧
      c'.agreed.sack = .Off ∧
      c'.agreed.ecn = .Off ∧
      c'.timers.retransmit = seq.FAR ∧
      c'.timers.persist = seq.FAR ∧
      c'.timers.time_wait = seq.FAR ∧
      c'.timers.ack = seq.FAR ∧
      c'.timers.wake.val =
        min c'.timers.retransmit.val (min c'.timers.persist.val
          (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val))) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
      c'.rtt.estimate = none := by
  obtain ⟨row, facts, empty, _, _, _⟩ := start_sending_with_initial_count_spec bR bM eR eM lw c
  exact ⟨row, facts, empty⟩

/-- `start_sending` clears the cold send fields (`SendCold::EMPTY`, user.rs), the crossing
marker among them. -/
theorem start_sending_send_cold {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c row : conn.Conn B E)
    (run : user.Conn.start_sending bR bM eR eM c = ok row) :
    row.send_cold = conn.SendCold.EMPTY := by
  obtain ⟨actual, ⟨selected, _⟩, _, _, cold, _⟩ := start_sending_with_initial_count_spec bR bM eR eM lw c
  rw [run] at selected
  obtain rfl := Result.ok_injective selected
  exact cold

#print axioms start_sending_send_cold

/-- `start_sending` seats SND.WL2 at the ISS (`seat_iss`, user.rs). -/
theorem start_sending_send_wl2 {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c row : conn.Conn B E)
    (run : user.Conn.start_sending bR bM eR eM c = ok row) :
    row.send.wl2 = seq.CYCLE := by
  obtain ⟨actual, ⟨selected, _⟩, _, _, _, wl2, _⟩ := start_sending_with_initial_count_spec bR bM eR eM lw c
  rw [run] at selected
  obtain rfl := Result.ok_injective selected
  exact wl2

#print axioms start_sending_send_wl2

/-- Initializing send state clears the advice field. -/
private theorem start_sending_advice_false {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c row : conn.Conn B E)
    (run : user.Conn.start_sending bR bM eR eM c = ok row) :
    row.retrans.negative_advice_owed = false := by
  obtain ⟨actual, ⟨selected, _⟩, _, _, _, _, advice⟩ :=
    start_sending_with_initial_count_spec bR bM eR eM lw c
  rw [run] at selected
  obtain rfl := Result.ok_injective selected
  exact advice

/-- Option negotiation preserves the advice field. -/
private theorem agree_advice_eq {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {row row' : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {stamps : Option (U32 × U32)} {sack : fictionet_proto_tcp.segment.Permitted} {shift : U8}
    (run : arrive.Conn.agree bR bM eR eM row mss ws stamps sack shift = ok row') :
    row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed := by
  match TcpEffect.agree_to_run bR bM eR eM run with
  | .agreed (refresh_ok := refresh) .. =>
    obtain ⟨_, mask⟩ := TcpLayerTier1.refresh_cold_mask_eq bR bM eR eM _
    rw [mask] at refresh
    obtain rfl := Result.ok_injective refresh
    rfl

theorem start_sending_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) :
    ∃ c' : conn.Conn B E,
      user.Conn.start_sending bR bM eR eM c = ok c' ∧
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
      c'.ack_owed = false ∧
      c'.isn = .Due ∧
      c'.reset = c.reset ∧
      c'.reports = c.reports ∧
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
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.recv_buffer.start = 0#usize ∧
      c'.recv_buffer.len = 0#usize ∧
      c'.early.rows = c.early.rows ∧
      c'.early.len = 0#usize ∧
      c'.recv.fin = false ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val = tcpShiftFor (lw.view c.recv_buffer.storage).length ∧
      c'.agreed.send_shift = 0#u8 ∧
      c'.agreed.stamps = .Off ∧
      c'.agreed.scaling = .Off ∧
      c'.agreed.sack = .Off ∧
      c'.agreed.ecn = .Off ∧
      c'.timers.retransmit = seq.FAR ∧
      c'.timers.persist = seq.FAR ∧
      c'.timers.time_wait = seq.FAR ∧
      c'.timers.ack = seq.FAR ∧
      c'.timers.wake.val =
        min c'.timers.retransmit.val (min c'.timers.persist.val
          (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val))) ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  obtain ⟨row, facts, _⟩ := start_sending_full_spec bR bM eR eM lw c
  exact ⟨row, facts⟩

#print axioms start_sending_full_spec

/-- `agree_spec`, and `agree` keeps the cold send fields (it reads the path MSS and the
timestamp offer, and writes none of them). -/
theorem agree_full_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (stamps : Option (U32 × U32)) (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (offered_shift : U8) (hof : offered_shift.val ≤ 14) :
    ∃ c' : conn.Conn B E,
      (arrive.Conn.agree bR bM eR eM c mss ws stamps sack_perm offered_shift = ok c' ∧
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
      c'.send_buffer = c.send_buffer ∧ c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early) ∧
      c'.send_cold = c.send_cold ∧
      -- RFC 5681 section 3.1: the window opens at the initial window, and at one SMSS on a
      -- SYN-SENT row whose SYN was resent (in timeout recovery)
      (c'.congestion.cwnd.val ≤ TcpProtoSpec.initialWindow c'.congestion.mss.val ∧
        (c.incarnation.state = .SynSent → c.incarnation.congestion.recovery = .Timeout →
          c'.congestion.cwnd.val ≤ c'.congestion.mss.val) ∧
        (¬ (c.incarnation.state = .SynSent ∧ c.incarnation.congestion.recovery = .Timeout) →
          c'.congestion.cwnd.val = TcpProtoSpec.initialWindow c'.congestion.mss.val)) ∧
      (c'.congestion.repair = .Sack ↔ c'.agreed.sack = .On) ∧
      -- `Congestion::new`: ssthresh starts at the largest window
      c'.congestion.ssthresh.val = 65535 * 2 ^ 14 ∧
      c'.cold_mask.val &&& conn.COLD_LIMITED.val = c.cold_mask.val &&& conn.COLD_LIMITED.val ∧
      -- the window is at least one SMSS
      c'.congestion.mss.val ≤ c'.congestion.cwnd.val := by
  unfold arrive.Conn.agree
  let o : U64 := c.agreed.receive_mss
  have ho_eq : o = c.agreed.receive_mss := rfl
  have hours : arrive.Conn.receive_mss bR bM eR eM c = ok o :=
    TcpEffect.receive_mss_eq bR bM eR eM c
  rw [hours, bind_ok]
  let peer := TcpEffect.sendMssPeer c.ends.network mss
  have hpeer_le : peer.val ≤ 65535 := by
    cases mss with
    | none =>
      dsimp only [peer, TcpEffect.sendMssPeer]
      cases c.ends.network <;> simp [conn.DEFAULT_MSS_V4_eq, conn.DEFAULT_MSS_V6_eq]
    | some m =>
      dsimp only [peer, TcpEffect.sendMssPeer]
      rw [UScalar.cast_val_eq]
      have hm := m.hBounds
      simp only [UScalarTy.numBits] at hm ⊢
      exact Nat.le_of_lt_succ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  let ss : U8 := match ws with | none => 0#u8 | some sh => if sh > 14#u8 then 14#u8 else sh
  let rs : U8 := match ws with | none => 0#u8 | some _ => offered_shift
  let sc : conn.Scaling := match ws with | none => .Off | some _ => .On
  have hss_le : ss.val ≤ 14 := by
    cases ws with
    | none => simp [ss]
    | some sh =>
      by_cases hgt : sh > 14#u8
      · simp [ss, hgt]
      · simp only [ss, hgt, ↓reduceIte]; scalar_tac
  have hrs_le : rs.val ≤ 14 := by
    cases ws <;> simp [rs, hof]
  rw [bind_eq_ok (v := (ss, rs, sc)) (by
    dsimp only [ss, rs, sc]
    cases ws with
    | none => rfl
    | some sh =>
      by_cases hgt : sh > 14#u8 <;> simp [hgt, bind_ok])]
  simp only [uncurry_apply_pair]
  let tsOffer : Bool := match c.incarnation.send_cold.active_ts_offer with
    | .Current => c.settings.offer_timestamps
    | .Off => false
    | .On => true
  simp only [conn.Conn.syn_timestamp_offer_eq]
  rw [bind_eq_ok (v := tsOffer) (by unfold tsOffer; cases c.incarnation.send_cold.active_ts_offer <;> rfl)]
  let tsTuple : U32 × conn.Stamps × conn.RecvCold :=
    if tsOffer then
      match stamps with
      | none => (c.ts_recent, conn.Stamps.Off, c.recv_cold)
      | some p =>
        (p.1, conn.Stamps.On, { c.recv_cold with ts_recent_at := c.now })
    else (c.ts_recent, conn.Stamps.Off, c.recv_cold)
  rw [bind_eq_ok (v := (tsTuple.1, tsTuple.2.1, tsTuple.2.2, stamps)) (by
    cases ho : tsOffer
    · simp [tsTuple, ho]
    · cases hst : stamps with
      | none => simp [tsTuple, ho, hst]
      | some pair =>
        obtain ⟨v, echo⟩ := pair
        simp [tsTuple, ho, hst])]
  simp only [uncurry_apply_pair]
  let bs1 : Bool := match sack_perm with | .No => false | .Yes => true
  rw [bind_eq_ok (v := bs1) (by dsimp only [bs1]; cases sack_perm <;> rfl)]
  let sk : conn.Sack := if bs1 then .On else .Off
  rw [bind_eq_ok (v := sk) (by dsimp only [sk]; cases hbs : bs1 <;> rfl)]
  let options : U64 :=
    if tsOffer && stamps.isSome then arrive.TIMESTAMPS_LEN else 0#u64
  obtain ⟨i3, hi3, hi3v⟩ := TcpEffect.min64_exists peer o
  obtain ⟨i4, hi4, hi4v⟩ := TcpEffect.min64_exists i3 c.send_cold.path_mss
  let outgoingMss := core.num.U64.saturating_sub i4 options
  have hsend : arrive.Conn.send_mss_for bR bM eR eM
      { c with
        incarnation.ts_recent := tsTuple.1,
        incarnation.agreed := { c.agreed with
          receive_mss := o, send_shift := ss, receive_shift := rs, stamps := tsTuple.2.1,
          scaling := sc, sack := sk },
        incarnation.recv_cold := tsTuple.2.2 }
      mss (core.option.Option.is_some stamps) = ok outgoingMss := by
    have hmin := TcpLayerArrive.ok_inj ((TcpEffect.min64_eq _ _).symm.trans hi3)
    have hcap := TcpLayerArrive.ok_inj ((TcpEffect.min64_eq _ _).symm.trans hi4)
    rw [TcpEffect.send_mss_for_eq]
    change ok (core.num.U64.saturating_sub
      (TcpEffect.lesser (TcpEffect.lesser peer o) c.send_cold.path_mss) options) = ok outgoingMss
    rw [hmin, hcap]

  rw [hsend, bind_ok]
  rw [bind_eq_ok (v := bs1) (by dsimp only [bs1]; cases sack_perm <;> rfl)]
  let rep : congestion.Repair := if bs1 then .Sack else .Partial
  rw [bind_eq_ok (v := rep) (by dsimp only [rep]; cases hbs : bs1 <;> rfl)]
  have hi5_le : outgoingMss.val ≤ 65535 := by
    dsimp only [outgoingMss]
    rw [TcpLayerScoreboard.sat_val]
    omega
  rw [bind_eq_ok (v := (c.incarnation.state,
    (match c.incarnation.state with | .SynSent => true | _ => false)))
    (by cases c.incarnation.state <;> rfl)]
  simp only [uncurry_apply_pair]
  rw [bind_eq_ok (v := (match c.incarnation.congestion.recovery with | .Timeout => true | _ => false))
    (by cases c.incarnation.congestion.recovery <;> rfl)]
  obtain ⟨cg, hcg, hcg_mss, -, hcg_ss, hcg_rec, hcg_ry, hcg_rep, -, hcg_cw⟩ :=
    congestion_opened_spec outgoingMss c.send.iss rep (by omega)
  have hrepair : cg.repair = .Sack ↔ sk = .On := by
    rw [hcg_rep]
    cases hbs : bs1 <;> simp [rep, sk, hbs]
  rw [hcg, bind_ok]
  have hiw_ge : outgoingMss.val ≤ TcpProtoSpec.initialWindow outgoingMss.val := by
    unfold TcpProtoSpec.initialWindow TcpProtoSpec.initialWindowSegments
    split_ifs <;> omega
  -- After a lost SYN the initial window is one SMSS (RFC 5681 section 3.1);
  -- either way the congestion state keeps the SMSS, recover point and phase.
  split_ifs with hlost
  · rw [bind_ok]
    obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM _
    rw [hm]
    refine ⟨_, ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, hi5_le, ho_eq, hss_le, hrs_le, hcg_mss, hcg_rec, hcg_ry,
      cold_mask_val_and_eq hcd, rfl, rfl, rfl⟩, rfl, ⟨?_, fun _ _ => ?_, fun hn => ?_⟩, hrepair, hcg_ss,
      (by have l := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_lim bR bM eR eM _ _ hm; exact l), ?_⟩
    · cases c.ends; rfl
    · show outgoingMss.val ≤ TcpProtoSpec.initialWindow cg.mss.val
      rw [hcg_mss]
      exact hiw_ge
    · show outgoingMss.val ≤ cg.mss.val
      rw [hcg_mss]
    · exfalso
      apply hn
      revert hlost
      cases c.incarnation.state <;> cases c.incarnation.congestion.recovery <;> simp
    · show cg.mss.val ≤ outgoingMss.val
      rw [hcg_mss]
  · rw [bind_ok]
    obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM _
    rw [hm]
    refine ⟨_, ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, hi5_le, ho_eq, hss_le, hrs_le, hcg_mss, hcg_rec, hcg_ry,
      cold_mask_val_and_eq hcd, rfl, rfl, rfl⟩, rfl, ⟨?_, fun hss htm => ?_, fun _ => ?_⟩, hrepair,
      hcg_ss, (by have l := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_lim bR bM eR eM _ _ hm; exact l), ?_⟩
    · cases c.ends; rfl
    · show cg.cwnd.val ≤ TcpProtoSpec.initialWindow cg.mss.val
      rw [hcg_cw, hcg_mss]
    · exfalso
      rw [hss, htm] at hlost
      exact hlost rfl
    · show cg.cwnd.val = TcpProtoSpec.initialWindow cg.mss.val
      rw [hcg_cw, hcg_mss]
    · show cg.mss.val ≤ cg.cwnd.val
      rw [hcg_cw, hcg_mss]
      unfold TcpProtoSpec.initialWindow TcpProtoSpec.initialWindowSegments
      split_ifs <;> omega

/-- `open_active_full_spec`, and the agreed options keep ECN off (`start_sending` clears
them; `open_active` sets only the MSS fields). -/
theorem open_active_ecn_spec {B E : Type}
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
      c'.rtt.estimate = none ∧ c'.agreed.ecn = .Off ∧ c'.congestion.repair = .Partial := by
  let c0 := TcpEffect.settingsReset { c with orphaned := false }
  have hres := TcpEffect.reset_settings_eq bR bM eR eM { c with orphaned := false }
  obtain ⟨pc, hpc, hpc_le⟩ := pseudo_const_spec ends.network
  have hlp := fromU64U16_val ends.local_port
  have hrp := fromU64U16_val ends.remote_port
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
    (UScalar.add_spec (x := pc) (y := core.convert.num.FromU64U16.from ends.local_port) (by scalar_tac))
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec
    (UScalar.add_spec (x := i2) (y := core.convert.num.FromU64U16.from ends.remote_port) (by scalar_tac))
  obtain ⟨ml, hml, -⟩ := max_segment_len_spec ends.network
  obtain ⟨s1, h1facts, h1empty⟩ := start_sending_full_spec bR bM eR eM lw
    (TcpEffect.activeRow c0 ends i4 ml now generation)
  obtain ⟨hs1, -, h1_gen, h1_ends, -, h1_op, -, h1_now, h1_owes, h1_txb, h1_txm,
      h1_ack, h1_isn, h1_rst, -, h1_iss, h1_una, h1_nxt, h1_max, h1_wnd, h1_mwnd,
      h1_fin, h1_sbs, h1_sbst, h1_sbl, h1_rbs, h1_rbst, h1_rbl, h1_er, h1_el, h1_rf,
      h1_sr, h1_sl, h1_shle, h1_sheq, -, -, -, -, h1_aecn, h1_tr, h1_tp, h1_ttw, h1_ta, h1_tw, h1_cd⟩ := h1facts
  have hc_cl : c.state = .Closed ∨ c.state = .Listen := by
    simp only [TcpEffect.open_active_refusal_eq, TcpEffect.openActiveRefusal] at href
    cases hst : c.state <;> simp [hst] at href
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h1_set : s1.nagle = conn.Nagle.On ∧ s1.idle = conn.Idle.Off ∧
      s1.ack_delay_ms = 0#u64 ∧ s1.keep_alive_ms = seq.FAR ∧
      s1.user_timeout_ms = seq.FAR ∧ s1.keep_alive_at = seq.FAR ∧
      s1.user_timeout_at = seq.FAR ∧
      s1.retrans.retransmissions = 0#u8 ∧
      s1.settings.r2_ms = conn.Settings.DEFAULT.r2_ms ∧
      s1.retrans.r2_syn_ms = conn.RetransLimits.DEFAULT.r2_syn_ms ∧
      s1.retrans.una_since = now ∧
      s1.retrans.r1_advised = false ∧
      s1.retrans.negative_advice_owed = false ∧
      s1.tos = 0#u8 ∧ s1.hop_limit = none ∧ s1.challenge = conn.ChallengeLimit.DEFAULT ∧
      s1.ecn = conn.EcnState.OFF ∧ s1.cc = conn.Cc.DEFAULT ∧ s1.offer_timestamps = false ∧
      s1.settings.reports = conn.ReportSwitch.On := by
    simp only [TcpEffect.start_sending_eq, TcpEffect.initializedSendRow] at hs1
    obtain ⟨start, urg, hst, -, -⟩ := seat_iss_spec bR bM eR eM _ 0#u32
    rw [hst, bind_ok] at hs1
    simp only [TcpEffect.runs_clear_eq, TcpEffect.ring_clear_eq, TcpEffect.flight_clear_eq, bind_ok,
      TcpEffect.capacity_lawful lw] at hs1
    obtain ⟨sh, hsh, -, -⟩ := shift_for_spec (Slice.len (lw.view c0.recv_buffer.storage))
    rw [hsh, bind_ok] at hs1
    have hrtt : ∃ t, fictionet_core.rtt.Tcp.new c0.next_rtt_config = ok t := by
      unfold fictionet_core.rtt.Tcp.new; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
    obtain ⟨t, ht⟩ := hrtt
    rw [ht, bind_ok] at hs1
    obtain ⟨cg, hcg, -, -, -, -, -, -, -⟩ := congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
      (by simp [conn.DEFAULT_MSS_V4_eq])
    rw [hcg, bind_ok] at hs1
    simp only [lift, bind_ok] at hs1
    rw [settle_idle_spec, bind_ok] at hs1
    rw [TcpEffect.start_idle_arm] at hs1
    obtain ⟨ka, ut, idle1, w, harm, -, -, hcl_far, -, -⟩ := arm_idle_spec bR bM eR eM _
    rw [harm, bind_ok] at hs1
    obtain ⟨hka, hut, -⟩ := hcl_far hc_cl
    obtain ⟨m1, hm1, -⟩ := refresh_cold_mask_spec bR bM eR eM _
    rw [hm1] at hs1
    obtain rfl := TcpLayerScoreboard.ok_inj hs1
    refine ⟨?_, ?_, ?_, ?_, ?_, hka, hut, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl,
      ?_, ?_, ?_, ?_⟩
    · change conn.Settings.DEFAULT.nagle = .On
      simp [conn.Settings.DEFAULT_eq]
    · have farAnd : (seq.FAR &&& seq.FAR) = seq.FAR := by
        apply UScalar.eq_of_val_eq
        simp only [UScalar.val_and, Nat.and_self]
      simp [c0, TcpEffect.settingsReset, conn.Settings.DEFAULT_eq, farAnd]
    · change conn.Settings.DEFAULT.ack_delay_ms = 0#u64
      simp [conn.Settings.DEFAULT_eq]
    · change conn.Settings.DEFAULT.keep_alive_ms = seq.FAR
      simp [conn.Settings.DEFAULT_eq]
    · change conn.Settings.DEFAULT.user_timeout_ms = seq.FAR
      simp [conn.Settings.DEFAULT_eq]
    · change conn.Settings.DEFAULT.tos = 0#u8
      simp [conn.Settings.DEFAULT_eq]
    · change conn.Settings.DEFAULT.hop_limit = none
      simp [conn.Settings.DEFAULT_eq]
    · simp [c0, TcpEffect.settingsReset, conn.Settings.DEFAULT_eq, conn.EcnState.OFF_eq]
    · simp [c0, TcpEffect.settingsReset, conn.Cc.DEFAULT_eq]
    · change conn.Settings.DEFAULT.offer_timestamps = false
      simp [conn.Settings.DEFAULT_eq]
    · change conn.Settings.DEFAULT.reports = .On
      simp [conn.Settings.DEFAULT_eq]
  obtain ⟨nagle, idle, ackDelay, keepAlive, userTimeout, keepAliveAt, userTimeoutAt,
    retries, r2, r2Syn, unaSince, r1, negativeAdvice, tos, hop, challenge, ecn, cc,
    timestamps, reports⟩ := h1_set
  have hmss : ∃ r_mss s_mss : U64,
      (r_mss, s_mss) = TcpEffect.defaultMssPair ends.network ∧
      0 < s_mss.val ∧ s_mss.val ≤ 65535 := by
    simp only [TcpEffect.defaultMssPair]
    cases ends.network with
    | V4 _ _ => exact ⟨conn.MSS_V4, conn.DEFAULT_MSS_V4, rfl, by simp [conn.DEFAULT_MSS_V4_eq], by simp [conn.DEFAULT_MSS_V4_eq]⟩
    | V6 _ _ => exact ⟨conn.MSS_V6, conn.DEFAULT_MSS_V6, rfl, by simp [conn.DEFAULT_MSS_V6_eq], by simp [conn.DEFAULT_MSS_V6_eq]⟩
  obtain ⟨r_mss, s_mss, hmss, hsm_pos, hsm_le⟩ := hmss
  obtain ⟨cg, hcg, hcg_mss, hcg_cwnd, -, -, -, repair, -⟩ := congestion_opened_spec s_mss s1.send.iss .Partial hsm_le
  obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM
    (TcpEffect.synSentRow s1 r_mss s_mss cg)
  refine ⟨_, ⟨(TcpEffect.open_active_effect _ _ _ _ _ _ _ _ _).mpr
      (.opened href hres hpc hi2 hi4 hml hs1 hmss hcg hm), rfl, h1_gen, h1_ends, h1_op, h1_now, h1_owes, rfl,
    ⟨⟨pc, by rw [h1_ends]; exact hpc, by rw [h1_txb, h1_ends, hi4v, hi2v, hlp, hrp]⟩,
     by rw [h1_ends, h1_txm]; exact hml⟩,
    h1_ack, h1_isn, h1_rst, rfl, h1_iss, h1_una, h1_nxt, h1_max, h1_wnd, h1_mwnd,
    h1_fin, h1_sbs, h1_sbst, h1_sbl, rfl, rfl, rfl, h1_rbs, h1_rbst, h1_rbl, h1_er, h1_el, h1_rf,
    h1_sr, h1_sl,
    nagle, idle, ackDelay, keepAlive, userTimeout, keepAliveAt, userTimeoutAt, retries,
    r2, r2Syn, unaSince, r1, negativeAdvice, tos, hop, reports, challenge, ecn, cc, timestamps,
    h1_shle, h1_sheq,
    by rw [hcg_mss]; exact hsm_pos, hcg_cwnd hsm_pos,
    h1_tr, h1_tp, h1_ttw, h1_ta, h1_tw, (cold_mask_val_and_eq hcd).trans h1_cd⟩, h1empty, h1_aecn, repair⟩

#print axioms open_active_ecn_spec

/-- At any device MTU `mtu`: `accept_syn_spec`, and the row `accept_syn` makes offers an unscaled window
(`offer_syn_window`: `RCV.NXT + min(room, 65535)`, RFC 7323 section 2.2) and has the
cold send fields `start_sending` clears (`SendCold::EMPTY`: no awaited crossing). -/
theorem accept_syn_with_mtu_full_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) (mtu : U32) :
    ∃ c' : conn.Conn B E,
      (user.Conn.accept_syn_with_mtu bR bM eR eM c mss ws sack_perm seg ends now mtu = ok c' ∧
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
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
      c'.recv.edge.val ≤ c'.recv.next.val + 65535 ∧
      c'.send_cold = conn.SendCold.EMPTY ∧
      c'.send.max_window.val = seg.window.val ∧ c'.send.wl1 = c'.recv.irs ∧
      c'.send.wl2 = c'.send.iss ∧ c'.opened = c.opened ∧
      (c'.congestion.repair = .Sack ↔ c'.agreed.sack = .On) ∧
      c'.congestion.recovery = .None ∧
      c'.retrans.negative_advice_owed = false := by
  simp only [TcpEffect.accept_syn_with_mtu_eq, TcpEffect.synRow, TcpEffect.irsRowMtu, TcpEffect.synReceivedRow]
  obtain ⟨pc, hpc, hpc_le⟩ := pseudo_const_spec ends.network
  rw [hpc, bind_ok]
  simp only [lift, bind_ok]
  have hlp := fromU64U16_val ends.local_port
  have hrp := fromU64U16_val ends.remote_port
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
    (UScalar.add_spec (x := pc) (y := core.convert.num.FromU64U16.from ends.local_port) (by scalar_tac))
  rw [hi2, bind_ok]
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec
    (UScalar.add_spec (x := i2) (y := core.convert.num.FromU64U16.from ends.remote_port) (by scalar_tac))
  rw [hi4, bind_ok]
  obtain ⟨ml, hml, -⟩ := max_segment_len_spec ends.network
  rw [hml, bind_ok]
  obtain ⟨s1, hs1, -, h1_gen, h1_ends, h1_bnd, h1_op, -, h1_now, h1_owes, h1_txb, h1_txm,
      h1_ack, h1_isn, h1_rst, h1_rep, h1_iss, h1_una, h1_nxt, h1_max, -, -,
      h1_fin, h1_sbs, h1_sbst, h1_sbl, h1_rbs, h1_rbst, h1_rbl, h1_er, h1_el, h1_rf,
      h1_sr, h1_sl, h1_shle, -, -, -, -, -, -, h1_tr, h1_tp, h1_ttw, h1_ta, h1_tw, h1_cd⟩ :=
    start_sending_spec bR bM eR eM lw
      { c with owes := true, now := now, incarnation.ends := ends, incarnation.tx_base_sum := i4, incarnation.tx_max_len := ml }
  have h1_cold := start_sending_send_cold bR bM eR eM lw _ s1 hs1
  rw [hs1, bind_ok]
  have hcap_eq : ring.Ring.capacity bR bM s1.recv_buffer = ok (Slice.len (lw.view s1.recv_buffer.storage)) :=
    TcpEffect.capacity_lawful lw _
  rw [hcap_eq, bind_ok]
  obtain ⟨sh, hsh, hsh_le, -⟩ := shift_for_spec (Slice.len (lw.view s1.recv_buffer.storage))
  rw [hsh, bind_ok]
  have hsq := fromU64U32_val seg.seq
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.seq) (by scalar_tac))
  rw [hi7, bind_ok]
  obtain ⟨i8, hi8, hi8v⟩ := ok_of_spec (UScalar.add_spec (x := i7) (y := 1#u64) (by scalar_tac))
  rw [hi8, bind_ok]
  obtain ⟨s2, ⟨hs2, -, h2_gen, h2_ends, h2_bnd, h2_op, -, h2_now, h2_owes, h2_txb, h2_txm,
      h2_ack, h2_isn, h2_rst, h2_snd, h2_rcv, h2_sck, h2_tm, h2_rep, -, h2_smss, -,
      h2_ss, h2_rs, -, -, h2_ry, h2_cd, h2_send_buffer, h2_recv_buffer, h2_early⟩, h2_cold,
      ⟨-, h2_sackIff, -⟩⟩ :=
    agree_full_spec bR bM eR eM
      { s1 with
        incarnation.last_ack_sent := i8,
        incarnation.agreed := { s1.agreed with receive_mss := TcpEffect.deviceMss ends.network mtu },
        incarnation.retrans := { s1.retrans with first_handoff := .None },
        incarnation.challenge := conn.ChallengeLimit.DEFAULT,
        incarnation.recv := { s1.recv with next := i8, edge := i8, irs := i7, urgent := i8 },
        incarnation.recv_cold := { s1.recv_cold with consumed := i8 } }
      mss ws seg.stamps sack_perm sh hsh_le
  rw [hs2, bind_ok]
  let b : Bool := match s2.ecn.enabled with | .Off => false | .On => true
  rw [bind_eq_ok (v := b) (by dsimp only [b]; cases s2.ecn.enabled <;> rfl)]
  have hece : ∃ b1 : Bool, arrive.has seg.flags arrive.ECE = ok b1 :=
    ⟨_, TcpLayerHas.has_eq _ _⟩
  have hcwr : ∃ b2 : Bool, arrive.has seg.flags arrive.CWR = ok b2 :=
    ⟨_, TcpLayerHas.has_eq _ _⟩
  obtain ⟨b1, hb1⟩ := hece
  obtain ⟨b2, hb2⟩ := hcwr
  rw [hb1, bind_ok, hb2, bind_ok]
  let a : conn.Agreed := if (b && b1) && b2 then { s2.agreed with ecn := .On } else s2.agreed
  have ha_mss : a.send_mss = s2.agreed.send_mss := by dsimp only [a]; split <;> rfl
  have ha_ss : a.send_shift = s2.agreed.send_shift := by dsimp only [a]; split <;> rfl
  have ha_rs : a.receive_shift = s2.agreed.receive_shift := by dsimp only [a]; split <;> rfl
  rw [bind_eq_ok (v := a) (by dsimp only [a]; split <;> rfl)]
  let i9 := core.convert.num.FromU64U16.from seg.window
  have hi9 : i9.val = seg.window.val := fromU64U16_val seg.window
  obtain ⟨m, hm, hcd3⟩ := refresh_cold_mask_spec bR bM eR eM
    { s2 with
      incarnation.state := .SynReceived, incarnation.agreed := a,
      incarnation.send := { s2.send with window := i9, wl1 := s2.recv.irs, max_window := i9 } }
  rw [hm, bind_ok]
  have hbuf0 : s2.recv_buffer.len.val ≤ (lw.view s2.recv_buffer.storage).length := by
    rw [h2_recv_buffer]; dsimp only; rw [h1_rbl]; exact Nat.zero_le _
  have hkept0 : (s2.recv.edge.val - s2.recv.next.val) + a.send_mss.val ≤ U64.max := by
    rw [h2_rcv]; dsimp only; rw [ha_mss]
    have : U64.max = 18446744073709551615 := by rw [U64.max_eq]
    omega
  have h1u64 : (1#u64).val = 1 := rfl
  have hnxt0 : s2.recv.next.val + 65535 * 2 ^ 14 ≤ U64.max := by
    rw [h2_rcv]; dsimp only
    have : U64.max = 18446744073709551615 := by rw [U64.max_eq]
    have : seg.seq.val < 2 ^ 32 := by scalar_tac
    omega
  obtain ⟨edge', hoff, hnxt_le_ed, hed_le⟩ :=
    offer_syn_window_spec bR bM eR eM lw
      { s2 with
        incarnation.agreed := a, incarnation.cold_mask := m, incarnation.state := .SynReceived,
        incarnation.send := { s2.send with window := i9, wl1 := s2.recv.irs, max_window := i9 } }
      hbuf0 (by
        show s2.recv.next.val + 65535 ≤ U64.max
        have h14 : (65535 : Nat) ≤ 65535 * 2 ^ 14 := by decide
        exact Nat.le_trans (Nat.add_le_add_left h14 _) hnxt0)
  rw [hoff, bind_ok]
  refine ⟨_, ⟨rfl, rfl, h2_gen.trans h1_gen, h2_ends.trans h1_ends, h2_bnd.trans h1_bnd,
    h2_now.trans h1_now, h2_owes.trans h1_owes, rfl,
    ⟨⟨pc, by rw [h2_ends, h1_ends]; exact hpc,
      by rw [h2_txb, h1_txb, h2_ends, h1_ends, hi4v, hi2v, hlp, hrp]⟩,
     by rw [h2_ends, h1_ends, h2_txm, h1_txm]; exact hml⟩,
    h2_ack.trans h1_ack, h2_isn.trans h1_isn, h2_rst.trans h1_rst,
    by rw [h2_rep]; exact h1_rep,
    by rw [h2_snd]; exact h1_iss, by rw [h2_snd]; exact h1_una,
    by rw [h2_snd]; exact h1_nxt, by rw [h2_snd]; exact h1_max,
    hi9, by rw [h2_snd]; exact h1_fin,
    by rw [h2_send_buffer]; exact h1_sbs, by rw [h2_send_buffer]; exact h1_sbst, by rw [h2_send_buffer]; exact h1_sbl,
    by rw [h2_rcv]; dsimp only; omega,
    by rw [h2_rcv]; dsimp only; omega,
    hnxt_le_ed,
    by rw [h2_recv_buffer]; exact h1_rbs, by rw [h2_recv_buffer]; exact h1_rbst, by rw [h2_recv_buffer]; exact h1_rbl,
    by rw [h2_early]; exact h1_er, by rw [h2_early]; exact h1_el, by rw [h2_rcv]; exact h1_rf,
    by rw [h2_sck]; exact h1_sr, by rw [h2_sck]; exact h1_sl,
    by rw [ha_ss]; exact h2_ss, by rw [ha_rs]; exact h2_rs,
    by rw [h2_tm]; exact h1_tr, by rw [h2_tm]; exact h1_tp,
    by rw [h2_tm]; exact h1_ttw, by rw [h2_tm]; exact h1_ta,
    by rw [h2_tm]; exact h1_tw,
    (cold_mask_val_and_eq hcd3).trans (h2_cd.trans h1_cd)⟩, hed_le, h2_cold.trans h1_cold,
    hi9, rfl, by
      show s2.send.wl2 = s2.send.iss
      rw [h2_snd, h1_iss]; exact start_sending_send_wl2 bR bM eR eM lw _ s1 hs1,
    h2_op.trans h1_op, by
      show s2.congestion.repair = .Sack ↔ a.sack = .On
      have hsk : a.sack = s2.agreed.sack := by dsimp only [a]; split <;> rfl
      rw [hsk]; exact h2_sackIff,
    h2_ry, (agree_advice_eq bR bM eR eM hs2).trans
      (start_sending_advice_false bR bM eR eM lw _ s1 hs1)⟩

#print axioms accept_syn_with_mtu_full_spec
#print axioms agree_full_spec


/-- `accept_syn_spec`, and the row `accept_syn` makes offers an unscaled window
(`offer_syn_window`: `RCV.NXT + min(room, 65535)`, RFC 7323 section 2.2) and has the
cold send fields `start_sending` clears (`SendCold::EMPTY`: no awaited crossing). -/
theorem accept_syn_full_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    ∃ c' : conn.Conn B E,
      (user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c' ∧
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
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
      c'.recv.edge.val ≤ c'.recv.next.val + 65535 ∧
      c'.send_cold = conn.SendCold.EMPTY ∧
      c'.send.max_window.val = seg.window.val ∧ c'.send.wl1 = c'.recv.irs ∧
      c'.send.wl2 = c'.send.iss ∧ c'.opened = c.opened ∧
      (c'.congestion.repair = .Sack ↔ c'.agreed.sack = .On) ∧
      c'.congestion.recovery = .None ∧
      c'.retrans.negative_advice_owed = false :=
  accept_syn_with_mtu_full_spec bR bM eR eM lw c mss ws sack_perm seg ends now 0#u32
end TcpLayerTopHandshakeConnOps
