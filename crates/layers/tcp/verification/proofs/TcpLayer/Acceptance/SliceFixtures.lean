import FictionetLayerTcp.Groups.output_Plan
import Pool
import TcpLayer.Effect.Flight.New
import TcpSegmentCheck
import FictionetLayerTcp.Groups.assemble_Run
import FictionetLayerTcp.Groups.assemble_Runs
import FictionetLayerTcp.Groups.congestion_Algorithm
import FictionetLayerTcp.Groups.congestion_Cubic
import FictionetLayerTcp.Groups.congestion_HyStart
import FictionetLayerTcp.Groups.congestion_HyStart_INITIAL
import FictionetLayerTcp.Groups.conn_ChallengeLimit
import FictionetLayerTcp.Groups.conn_CloseReport
import FictionetLayerTcp.Groups.conn_Ecn
import FictionetLayerTcp.Groups.conn_FirstHandoff
import FictionetLayerTcp.Groups.conn_IcmpReport
import FictionetLayerTcp.Groups.conn_KarnRtt
import FictionetLayerTcp.Groups.conn_RecvCold
import FictionetLayerTcp.Groups.conn_ReopenState
import FictionetLayerTcp.Groups.conn_SendCold_EMPTY
import FictionetLayerTcp.Groups.conn_Stamps
import FictionetLayerTcp.Groups.conn_SynTimestampOffer
import FictionetLayerTcp.Groups.conn_TCP_FIN_TIMEOUT_MS
import FictionetLayerTcp.Groups.conn_TCP_KEEPALIVE_INTVL_MS
import FictionetLayerTcp.Groups.conn_TCP_KEEPALIVE_PROBES
import FictionetLayerTcp.Groups.seq_FAR

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpSegmentCheck

namespace TcpLayerAcceptance

/-- The send and receive buffers of the example rows: slices. -/
def asRef : core.convert.AsRef (Slice U8) (Slice U8) := ⟨fun x => ok x⟩
def asMut : core.convert.AsMut (Slice U8) (Slice U8) := ⟨fun x => ok (x, fun y => y)⟩

/-- An ACK segment with no data: sequence and acknowledgment numbers 0, the
checksum right for IPv4 between 0.0.0.0 and 0.0.0.0. -/
def ackBytes : List U8 := [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
  80#u8, 16#u8, 0#u8, 0#u8, 175#u8, 213#u8, 0#u8, 0#u8]

/-- What `rfc/tcp` decodes `ackBytes` to. -/
def ackSeg : TcpProtoSpec.Segment :=
  { header :=
      { srcPort := 0, dstPort := 0, seq := 0, ack := 0, dataOffset := 5, reserved := 0,
        flags := TcpProtoSpec.Flags.ofNat 16, window := 0, checksum := 0xAFD5, urgent := 0 },
    options := [], data := [] }

theorem ack_decodes : TcpProtoSpec.decode (TcpProtoSpec.Network.ipv4 (UScalar.bv (0#u32)) (UScalar.bv (0#u32)))
    ((sl ackBytes).val.map (fun b : U8 => UInt8.ofNat (UScalar.val b))) = .ok ackSeg := by
  rw [sl_val]; decide +kernel

def defRetrans : conn.RetransLimits :=
  { r2_syn_ms := 0#u64, una_since := 0#u64, retry_since := 0#u64,
    probe_since := 0#u64, probe_ms := 0#u64, probe_owed := .No, retransmissions := 0#u8, first_handoff := .None,
    r1_advised := false, probe_seen := false, negative_advice_owed := false }
def defKarn : conn.KarnRtt := { seq := 0#u64, sent_at := 0#u64, active := false, measured := 0#u64 }
def defIcmpRep : conn.IcmpReport := { active := false, ipv6 := false, kind := 0#u8, code := 0#u8 }
def defReports : conn.Reports :=
  { close := .None, urgent := false, urgent_remaining := 0#u64,
    icmp := defIcmpRep, r1 := false, abandoned := 0#u64, pending := false }
def defChallenge : conn.ChallengeLimit := { window_ms := 0#u64, count := 0#u32 }
def defAgreed : conn.Agreed :=
  { send_mss := 536#u64, receive_mss := 1460#u64, send_shift := 0#u8, receive_shift := 0#u8,
    stamps := .Off, scaling := .Off, sack := .Off, ecn := .Off }
def defEcn : conn.EcnState :=
  { enabled := .Off, ece_owed := false, cwr_owed := false, reduced_until := 0#u64, timer_hold := false,
    hold_end := 0#u64 }
def defSendCold : conn.SendCold :=
  { conn.SendCold.EMPTY with urgent := 0#u64, path_mss := 536#u64 }
def defCong : congestion.Congestion :=
  { cwnd := 0#u64, ssthresh := 0#u64, mss := 0#u64, duplicate_acks := 0#u64,
    recovery := .None, round_end := 0#u64, recover := 0#u64, repair := .Partial,
    hystart := congestion.HyStart.INITIAL }
def defRtt : fictionet_core.rtt.Tcp :=
  { estimate := none, rto := 0#u128, backoffs := 0#u8, short_syn_timeout := false }
def defReopen : conn.ReopenState :=
  { from_tw := false, prev_max := 0#u64 }
/-- The run tables of the example rows: slices of rows, read and written
in place. -/
def asRefRuns : core.convert.AsRef (Slice assemble.Run) (Slice assemble.Run) := ⟨fun x => ok x⟩
def asMutRuns : core.convert.AsMut (Slice assemble.Run) (Slice assemble.Run) :=
  ⟨fun x => ok (x, fun y => y)⟩

def lawfulRuns : PoolProofs.Lawful asRefRuns asMutRuns where
  view := id
  as_ref := fun _ => rfl
  as_mut := fun _ => ⟨id, rfl, fun _ _ => rfl⟩

/-- Rows of a run table. -/
def runRows (l : List assemble.Run) (h : l.length ≤ 4294967295 := by decide) : Slice assemble.Run :=
  Slice.from l (by have := h; scalar_tac)

@[simp] theorem runRows_val (l : List assemble.Run) (h : l.length ≤ 4294967295) : (runRows l h).val = l :=
  Slice.from_val _ _

/-- A table of no runs on four places. -/
def noRuns : assemble.Runs (Slice assemble.Run) :=
  { rows := runRows (List.replicate 4 { start := 0#u64, «end» := 0#u64 }), len := 0#usize,
    dropped := 0#u64 }
def defRecvCold : conn.RecvCold :=
  { consumed := 0#u64, urgent_signaled := false, early_fin := 0#u64,
    early_last := 0#usize, ts_recent_at := 0#u64,
    sack_recent := Array.repeat 4#usize 0#u64, sack_recent_len := 0#usize,
    invalid_ack_at := seq.FAR }
def defCubic : congestion.Cubic :=
  { w_max := 0#u64, cwnd_prior := 0#u64, cwnd_epoch := 0#u64, w_est := 0#u64,
    k_ms := 0#u64, t_epoch := 0#u64, limited_since := seq.FAR, epoch_active := false,
    fast_convergence := false,
    cwnd_cnt := 0#u64, est_rem := 0#u64 }
def defCc : conn.Cc := { cubic := defCubic }
def defSettings : conn.Settings :=
  { nagle := .On, r2_ms := 0#u64, user_timeout_ms := 0#u64, keep_alive_ms := 0#u64,
    keep_alive_intvl_ms := conn.TCP_KEEPALIVE_INTVL_MS, keep_alive_probes := conn.TCP_KEEPALIVE_PROBES,
    fin_timeout_ms := conn.TCP_FIN_TIMEOUT_MS,
    reports := .Off, tos := 0#u8, listener_tos := 0#u8, hop_limit := none, offer_timestamps := false,
    offer_ecn := .Off, ack_delay_ms := 0#u64, algorithm := .Reno,
    challenge_limit := 0#u32, challenge_interval_ms := 1000#u64 }

/-- An established row that had its SYN acknowledged and sent nothing after it. RCV.NXT is the position of
sequence number 1 and the receive window is closed; nothing else read. -/
def row : conn.Conn (Slice U8) (Slice assemble.Run) where
  incarnation :=
    { state := .Established
      ack_owed := false
      idle := .Off
      resend := .No
      keep_alive_owed := .No
      ts_recent := 0#u32
      cold_mask := 0#u8
      has_rx_ack_window := false
      last_rx_ack_window := 0#u16
      last_ack_sent := 4294967297#u64
      last_send := 0#u64
      ends := { network := v4, local_port := 0#u16, remote_port := 0#u16 }
      tx_base_sum := 6#u64
      tx_max_len := 65515#usize
      agreed :=
        { send_mss := 536#u64, receive_mss := 1460#u64, send_shift := 0#u8, receive_shift := 0#u8,
          stamps := .Off, scaling := .Off, sack := .Off, ecn := .Off }
      timers := { retransmit := 0#u64, persist := 0#u64, time_wait := 0#u64, ack := 0#u64, idle := 0#u64, wake := 0#u64 }
      send :=
        { iss := 4294967296#u64, una := 4294967297#u64, «next» := 4294967297#u64,
          «max» := 4294967297#u64, window := 0#u64, wl1 := 4294967296#u64, wl2 := 4294967297#u64,
          max_window := 0#u64, taken := 0#u64, edge := 4294967297#u64, fin := .None }
      recv :=
        { irs := 4294967296#u64, «next» := 4294967297#u64, edge := 4294967297#u64,
          urgent := 4294967297#u64, fin := false, unacknowledged := 0#u8 }
      congestion :=
        { cwnd := 0#u64, ssthresh := 0#u64, mss := 0#u64, duplicate_acks := 0#u64,
          recovery := .None, round_end := 0#u64, recover := 0#u64, repair := .Partial,
          hystart := congestion.HyStart.INITIAL }
      rtt := { estimate := none, rto := 0#u128, backoffs := 0#u8, short_syn_timeout := false }
      min_rtt_sample := none
      rtt_config := { granularity := 0#u64, initial_rto := 0#u64, minimum := 0#u64, maximum := none }
      opened := .Active
      isn := .Seated
      probes_unanswered := 0#u8
      probe_answered := .No
      last_heard := 0#u64
      idle_timeout_from := 0#u64
      keep_alive_from := 0#u64
      last_keep_alive := 0#u64
      keep_alive_at := 0#u64
      user_timeout_at := 0#u64
      ended := none
      soft_error := none
      wait_v6 := 0#u128
      retrans := defRetrans
      karn := defKarn
      challenge := defChallenge
      ecn := defEcn
      send_cold := defSendCold
      recv_cold := defRecvCold
      cc := defCc
      tw_at_far := false, isn_chosen_at := 0#u64 }
  recovery_exit := none
  settings := defSettings
  next_rtt_config := fictionet_core.rtt.TcpConfig.DEFAULT
  orphaned := false
  owes := false
  changed := false
  now := 0#u64
  bound := .Any
  listener_port := none
  reset := .None
  generation := 0#u64
  reports := defReports
  reopen := defReopen
  flight := TcpEffect.flightNew none
  sacked := noRuns
  send_buffer := { storage := sl [], size := 0#usize, start := 0#usize, len := 0#usize }
  recv_buffer := { storage := sl [], size := 0#usize, start := 0#usize, len := 0#usize }
  early := noRuns

def rowA : conn.Conn (Slice U8) (Slice assemble.Run) where
  incarnation :=
    { state := .Established
      ack_owed := true
      idle := .Off
      resend := .No
      keep_alive_owed := .No
      ts_recent := 0#u32
      cold_mask := 0#u8
      has_rx_ack_window := false
      last_rx_ack_window := 0#u16
      last_ack_sent := 4294967297#u64
      last_send := 0#u64
      ends := { network := v4, local_port := 0#u16, remote_port := 0#u16 }
      tx_base_sum := 6#u64
      tx_max_len := 65515#usize
      agreed :=
        { send_mss := 536#u64, receive_mss := 1460#u64, send_shift := 0#u8, receive_shift := 0#u8,
          stamps := .Off, scaling := .Off, sack := .Off, ecn := .Off }
      timers := { retransmit := 0#u64, persist := 0#u64, time_wait := 0#u64, ack := 0#u64, idle := 0#u64, wake := 0#u64 }
      send :=
        { iss := 4294967296#u64, una := 4294967297#u64, «next» := 4294967297#u64,
          «max» := 4294967297#u64, window := 0#u64, wl1 := 4294967296#u64, wl2 := 4294967296#u64,
          max_window := 0#u64, taken := 0#u64, edge := 4294967297#u64, fin := .None }
      recv :=
        { irs := 4294967296#u64, «next» := 4294967297#u64, edge := 4294967297#u64,
          urgent := 4294967297#u64, fin := false, unacknowledged := 0#u8 }
      congestion :=
        { cwnd := 0#u64, ssthresh := 0#u64, mss := 0#u64, duplicate_acks := 0#u64,
          recovery := .None, round_end := 0#u64, recover := 0#u64, repair := .Partial,
          hystart := congestion.HyStart.INITIAL }
      rtt := { estimate := none, rto := 0#u128, backoffs := 0#u8, short_syn_timeout := false }
      min_rtt_sample := none
      rtt_config := { granularity := 0#u64, initial_rto := 0#u64, minimum := 0#u64, maximum := none }
      opened := .Active
      isn := .Seated
      probes_unanswered := 0#u8
      probe_answered := .No
      last_heard := 0#u64
      idle_timeout_from := 0#u64
      keep_alive_from := 0#u64
      last_keep_alive := 0#u64
      keep_alive_at := 0#u64
      user_timeout_at := 0#u64
      ended := none
      soft_error := none
      wait_v6 := 0#u128
      retrans := defRetrans
      karn := defKarn
      challenge := defChallenge
      ecn := defEcn
      send_cold := defSendCold
      recv_cold := defRecvCold
      cc := defCc
      tw_at_far := false, isn_chosen_at := 0#u64 }
  recovery_exit := none
  settings := defSettings
  next_rtt_config := fictionet_core.rtt.TcpConfig.DEFAULT
  orphaned := false
  owes := true
  changed := false
  now := 0#u64
  bound := .Any
  listener_port := none
  reset := .None
  generation := 0#u64
  reports := defReports
  reopen := defReopen
  flight := TcpEffect.flightNew none
  sacked := noRuns
  send_buffer := { storage := sl [], size := 0#usize, start := 0#usize, len := 0#usize }
  recv_buffer := { storage := sl [], size := 0#usize, start := 0#usize, len := 0#usize }
  early := noRuns

def rowT : conn.Conn (Slice U8) (Slice assemble.Run) :=
  { rowA with incarnation := { rowA.incarnation with state := .TimeWait } }

def ackPlan : output.Plan := { flags := 16#u8, seq := 4294967297#u64, text := 0#u64 }

end TcpLayerAcceptance
