import FictionetLayerTcp
import TcpLayer.Effect.Seq.Sub0
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Start.ResetClosedInPlaceSpec
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Ring.Capacity
import TcpLayer.Effect.User.AcceptSyn
import TcpLayer.Effect.Conn.CcDefault
import TcpLayer.Effect.Conn.KarnRttOff
import TcpLayer.Effect.Conn.SendColdEmpty
import TcpLayer.Effect.Output.ShiftFor

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopCloseSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveSpec

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private def optSndShift (ws : Option U8) : U8 :=
  match ws with | none => 0#u8 | some s => if s > 14#u8 then 14#u8 else s

private def optRcvShift (ws : Option U8) (sh : U8) : U8 :=
  match ws with | none => 0#u8 | some _ => sh

private def optScaling (ws : Option U8) : conn.Scaling :=
  match ws with | none => .Off | some _ => .On

private def optSack (sp : fictionet_proto_tcp.segment.Permitted) : conn.Sack :=
  match sp with | .Yes => .On | .No => .Off

private def netOursMss (net : fictionet_proto_tcp.segment.Network) : U64 :=
  match net with | .V4 _ _ => conn.MSS_V4 | .V6 _ _ => conn.MSS_V6

private def netDefMss (net : fictionet_proto_tcp.segment.Network) : U64 :=
  match net with | .V4 _ _ => conn.DEFAULT_MSS_V4 | .V6 _ _ => conn.DEFAULT_MSS_V6

private theorem agree_reopen_spec (c : conn.Conn B E)
    (hrec : c.incarnation.congestion.recovery ≠ .Timeout)
    (hpath : c.incarnation.send_cold.path_mss = seq.FAR)
    (hoffer : TcpLayerUser.connSynTimestampOffer c = c.settings.offer_timestamps)
    (hiss_lo : seq.CYCLE.val ≤ c.incarnation.send.iss.val) (hiss_hi : c.incarnation.send.iss.val < seq.LIMIT.val)
    (mss : Option U16) (window_scale : Option U8) (stamps : Option (U32 × U32))
    (sack_permitted : fictionet_proto_tcp.segment.Permitted) (offered_shift : U8) :
    let ours : U64 := netOursMss c.incarnation.ends.network
    let defMss : U64 := netDefMss c.incarnation.ends.network
    let peer : Nat := match mss with | none => defMss.val | some m => m.val
    let stamp := negotiatedStamp c.settings.offer_timestamps stamps
    let sendMss : Nat := min peer ours.val - (stampBytes stamp).val
    let repair : congestion.Repair := match sack_permitted with | .Yes => .Sack | .No => .Partial
    ∃ mssU64 : U64, ∃ cg : congestion.Congestion, ∃ cm2 : U8,
      arrive.Conn.agree iR iM eR eM c mss window_scale stamps sack_permitted offered_shift =
        ok { c with
          incarnation.cold_mask := cm2,
          incarnation.ts_recent := stamp.getD c.incarnation.ts_recent,
          incarnation.recv_cold := if stamp.isSome then { c.incarnation.recv_cold with ts_recent_at := c.now } else c.incarnation.recv_cold,
          incarnation.agreed := { c.incarnation.agreed with
            send_mss := mssU64,
            receive_mss := ours,
            send_shift := optSndShift window_scale,
            receive_shift := optRcvShift window_scale offered_shift,
            stamps := stampMode stamp,
            scaling := optScaling window_scale,
            sack := optSack sack_permitted },
          incarnation.congestion := cg } ∧
      mssU64.val = sendMss ∧
      CongestionWf cg congestion.Cubic.INITIAL ∧
      cg.mss = mssU64 ∧ cg.recover = c.incarnation.send.iss ∧ cg.repair = repair ∧
      cg.recovery = congestion.Recovery.None ∧ cg.duplicate_acks = 0#u64 ∧
      cg.ssthresh.val = 1073725440 ∧
      cg.cwnd.val = (if sendMss > 2190 then 2 * sendMss else if sendMss > 1095 then 3 * sendMss else 4 * sendMss) ∧
      (cm2.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  intro ours defMss peer stamp sendMss repair
  have hours_le : ours.val ≤ 1460 := by
    dsimp only [ours, netOursMss]; cases c.incarnation.ends.network <;> simp only [conn.MSS_V4_eq, conn.MSS_V6_eq] <;> decide
  set peerU64 : U64 := match mss with | none => defMss | some m => UScalar.cast .U64 m
  have hpeer_v : peerU64.val = peer := by
    dsimp only [peerU64, peer]
    cases hm : mss with
    | none => rfl
    | some m =>
      have hb := m.hBounds; change m.val < 2 ^ 16 at hb
      rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
      exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨boundedMss, hmss_min, hmss_v⟩ := TcpEffect.min64_exists peerU64 ours
  have hmss_path : seq.min64 boundedMss c.incarnation.send_cold.path_mss = ok boundedMss := by
    rw [hpath]; simp only [TcpEffect.min64_eq, TcpEffect.lesser]
    have hfar : seq.FAR.val = 18446744073709551615 := by simp [seq.FAR_eq, core.num.U64.MAX, U64.rMax]
    have hlt : boundedMss < seq.FAR := by change boundedMss.val < seq.FAR.val; omega
    simp [hlt]
  let mssU64 := core.num.U64.saturating_sub boundedMss (stampBytes stamp)
  have hmss_sub : seq.sub0 boundedMss (stampBytes stamp) = ok mssU64 := TcpEffect.sub0_eq _ _
  have hmss_eq : mssU64.val = sendMss := by
    change (core.num.U64.saturating_sub boundedMss (stampBytes stamp)).val =
      min peer ours.val - (stampBytes stamp).val
    rw [TcpLayerScoreboard.sat_val, hmss_v, hpeer_v]
  have hmss_le : mssU64.val ≤ 1460 := by
    rw [hmss_eq]; dsimp only [sendMss]; omega
  obtain ⟨cg, hcg, hcg_wf, hcg_mss, hcg_rec, hcg_rep, hcg_ry, hcg_da, hcg_ss, hcg_cw⟩ :=
    congestion_opened_ok mssU64 c.incarnation.send.iss repair (by omega) hiss_lo hiss_hi
  let c_pre_cm : conn.Conn B E := { c with
    incarnation.ts_recent := stamp.getD c.incarnation.ts_recent,
    incarnation.recv_cold := if stamp.isSome then { c.incarnation.recv_cold with ts_recent_at := c.now } else c.incarnation.recv_cold,
    incarnation.agreed := { c.incarnation.agreed with
      send_mss := mssU64,
      receive_mss := ours,
      send_shift := optSndShift window_scale,
      receive_shift := optRcvShift window_scale offered_shift,
      stamps := stampMode stamp,
      scaling := optScaling window_scale,
      sack := optSack sack_permitted },
    incarnation.congestion := cg }
  obtain ⟨cm2, hrcm2, hdef2, _⟩ := refresh_cold_mask_spec iR iM eR eM c_pre_cm
  have hrun : arrive.Conn.agree iR iM eR eM c mss window_scale stamps sack_permitted offered_shift =
      ok { c_pre_cm with incarnation.cold_mask := cm2 } := by
    have hmss_run (d : conn.Conn B E)
        (hnet : d.incarnation.ends.network = c.incarnation.ends.network)
        (hoff : TcpLayerUser.connSynTimestampOffer d = c.settings.offer_timestamps)
        (hcap : d.incarnation.send_cold.path_mss = c.incarnation.send_cold.path_mss) :
        arrive.Conn.send_mss_for iR iM eR eM d mss stamps.isSome = ok mssU64 := by
      unfold arrive.Conn.send_mss_for arrive.Conn.receive_mss
      have hGet (n : fictionet_proto_tcp.segment.Network) :
          conn.Conn.syn_timestamp_offer iR iM eR eM { d with incarnation.ends := { d.incarnation.ends with network := n } }
            = ok c.settings.offer_timestamps :=
        (TcpLayerUser.syn_timestamp_offer_readback iR iM eR eM _).trans (congrArg ok hoff)
      rw [hnet, hcap]
      cases hn : c.incarnation.ends.network <;> cases hm : mss <;>
        simp only [peerU64, defMss, ours, netDefMss, netOursMss, hn, hm] at hmss_min <;>
        simp only [hn, hm, bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte]
      all_goals
        rw [hGet, bind_ok]
        have hbytes : (if c.settings.offer_timestamps && stamps.isSome then arrive.TIMESTAMPS_LEN else 0#u64) =
            stampBytes stamp := by
          cases h : c.settings.offer_timestamps <;> cases hst : stamps <;>
            simp [stamp, negotiatedStamp, stampBytes, h, hst]
        rw [← hbytes] at hmss_sub
        split <;> simp_all only [bind_ok, Bool.false_eq_true, ↓reduceIte, hmss_min, hmss_path]
    let sh1 := optSndShift window_scale
    let sh2 := optRcvShift window_scale offered_shift
    let scale := optScaling window_scale
    have hreceive : arrive.Conn.receive_mss iR iM eR eM c = ok ours := by
      cases hc : c.incarnation.ends.network <;> simp [arrive.Conn.receive_mss, ours, netOursMss, hc, bind_ok]
    unfold arrive.Conn.agree
    rw [hreceive, bind_ok]
    rw [exactBind (a := (sh1, sh2, scale)) (by
      cases window_scale with
      | none => rfl
      | some shift =>
        by_cases hb : shift > 14#u8 <;>
          simp [sh1, sh2, scale, optSndShift, optRcvShift, optScaling, hb, bind_ok])]
    simp only [uncurry_apply_pair]
    have hGet :
        conn.Conn.syn_timestamp_offer iR iM eR eM
          { c with incarnation.agreed := {
              c.incarnation.agreed with
              receive_mss := ours
              send_shift := sh1
              receive_shift := sh2
              scaling := scale } } = ok c.settings.offer_timestamps :=
      (TcpLayerUser.syn_timestamp_offer_readback iR iM eR eM _).trans (congrArg ok hoffer)
    rw [hGet, bind_ok]
    rw [exactBind (a := (stamp.getD c.incarnation.ts_recent, stampMode stamp,
        if stamp.isSome then { c.incarnation.recv_cold with ts_recent_at := c.now } else c.incarnation.recv_cold, stamps)) (by
      cases hoff : c.settings.offer_timestamps
      all_goals
        cases hst : stamps with
        | none => simp [stamp, negotiatedStamp, stampMode, hoff, hst]
        | some pair =>
          obtain ⟨value, echo⟩ := pair
          simp [stamp, negotiatedStamp, stampMode, hoff, hst])]
    simp only [uncurry_apply_pair]
    have hmss_updated (sk : conn.Sack) :
        arrive.Conn.send_mss_for iR iM eR eM
          { c with
            incarnation.ts_recent := stamp.getD c.incarnation.ts_recent,
            incarnation.recv_cold := if stamp.isSome then { c.incarnation.recv_cold with ts_recent_at := c.now } else c.incarnation.recv_cold,
            incarnation.agreed := { c.incarnation.agreed with
              receive_mss := ours, send_shift := sh1, receive_shift := sh2,
              stamps := stampMode stamp, scaling := scale, sack := sk } }
          mss (core.option.Option.is_some stamps) = ok mssU64 :=
      hmss_run _ rfl hoffer rfl
    cases hsp : sack_permitted
    all_goals
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte, hmss_updated]
      rw [exactBind (a := (c.incarnation.state, match c.incarnation.state with | .SynSent => true | _ => false))
        (by cases c.incarnation.state <;> rfl)]
      simp only [uncurry_apply_pair]
      rw [exactBind (a := false) (by revert hrec; cases c.incarnation.congestion.recovery <;> simp)]
      simp only [repair, hsp] at hcg
      rw [hcg, bind_ok]
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
      simpa only [c_pre_cm, sh1, sh2, scale, optSack, hsp] using hrcm2
  exact ⟨mssU64, cg, cm2, hrun, hmss_eq, hcg_wf, hcg_mss, hcg_rec, hcg_rep, hcg_ry, hcg_da, hcg_ss,
    by rw [hcg_cw, hmss_eq], hdef2⟩

def reopenEcn (settings : conn.Settings) (seg : arrive.Seg) : conn.Ecn :=
  if (match settings.offer_ecn with | .On => true | .Off => false) &&
      ((seg.flags &&& arrive.ECE) != 0#u8) && ((seg.flags &&& arrive.CWR) != 0#u8)
  then .On else .Off

private def acceptedReopenRow (c : conn.Conn B E) (windowScale : Option U8)
    (sackPermitted : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg)
    (ends : conn.Ends) (now txSum : U64) (txMaxLen : Usize) (shift : U8)
    (mss : U64) (congestionState : congestion.Congestion) (mask : U8)
    (irs next edge : U64) : conn.Conn B E :=
  let stamp := negotiatedStamp c.settings.offer_timestamps seg.stamps
  { c with
    incarnation.state := conn.State.SynReceived,
    owes := true,
    incarnation.ack_owed := false,
    changed := true,
    incarnation.keep_alive_owed := conn.KeepAlive.No,
    incarnation.cold_mask := mask,
    incarnation.ts_recent := stamp.getD c.incarnation.ts_recent,
    now := now,
    incarnation.last_ack_sent := next,
    incarnation.ends := ends,
    incarnation.tx_base_sum := txSum,
    incarnation.tx_max_len := txMaxLen,
    incarnation.agreed := { c.incarnation.agreed with
      send_mss := mss,
      receive_mss := netOursMss ends.network,
      send_shift := optSndShift windowScale,
      receive_shift := optRcvShift windowScale shift,
      stamps := stampMode stamp,
      scaling := optScaling windowScale,
      sack := optSack sackPermitted,
      ecn := reopenEcn c.settings seg },
    incarnation.timers := conn.Timers.NONE,
    incarnation.send := { c.incarnation.send with
      iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
      window := core.convert.num.FromU64U16.from seg.window,
      max_window := core.convert.num.FromU64U16.from seg.window,
      wl1 := irs,
      fin := conn.Fin.None },
    incarnation.recv := { c.incarnation.recv with
      irs := irs,
      next := next,
      edge := edge,
      urgent := next,
      unacknowledged := 0#u8, fin := false },
    early := { c.early with len := 0#usize, dropped := 0#u64 },
    send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
    recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
    incarnation.congestion := congestionState,
    incarnation.rtt := { estimate := none, rto := core.convert.num.FromU128U64.from c.next_rtt_config.initial_rto, backoffs := 0#u8, short_syn_timeout := false },
    incarnation.rtt_config := c.next_rtt_config,
    incarnation.min_rtt_sample := none,
    incarnation.isn := conn.Isn.Due, incarnation.soft_error := none, incarnation.idle := TcpLayerSettleIdle.idleOf c.settings,
    incarnation.probes_unanswered := 0#u8,
    incarnation.probe_answered := conn.Answered.No,
    incarnation.last_heard := now,
    incarnation.keep_alive_from := now,
    incarnation.outstanding_since := now,
    incarnation.keep_alive_at := seq.FAR,
    incarnation.user_timeout_at := seq.FAR,
    incarnation.retrans := { c.incarnation.retrans with
      una_since := now, retry_since := now, probe_since := seq.FAR, retransmissions := 0#u8, probe_seen := false,
      r1_advised := false, probe_at := seq.FAR, negative_advice_owed := false, first_handoff := .None },
    incarnation.challenge := conn.ChallengeLimit.DEFAULT,
    incarnation.karn := { c.incarnation.karn with active := false },
    incarnation.ecn := { conn.EcnState.OFF with enabled := c.settings.offer_ecn },
    incarnation.send_cold := conn.SendCold.EMPTY,
    incarnation.has_rx_ack_window := false,
    incarnation.last_rx_ack_window := 0#u16,
    sacked := { c.sacked with len := 0#usize, dropped := 0#u64 },
    incarnation.recv_cold := { conn.RecvCold.EMPTY with
      consumed := next, ts_recent_at := if stamp.isSome then now else conn.RecvCold.EMPTY.ts_recent_at },
    incarnation.cc := { cubic := congestion.Cubic.INITIAL } }

private theorem accept_syn_reopen_spec (lwB : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E)
    (hclosed : c.incarnation.state = .Closed)
    (mss : Option U16) (window_scale : Option U8) (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    let cap := (lwB.view c.recv_buffer.storage).length
    let sh := TcpProtoSpec.HostCalls.tcpShiftFor cap
    let ours : U64 := netOursMss ends.network
    let defMss : U64 := netDefMss ends.network
    let peer : Nat := match mss with | none => defMss.val | some m => m.val
    let stamp := negotiatedStamp c.settings.offer_timestamps seg.stamps
    let sendMss : Nat := min peer ours.val - (stampBytes stamp).val
    ∃ txSum txMaxLen shU8 mssU64 cg cm3 irsU64 nxtU64 edge,
      user.Conn.accept_syn iR iM eR eM c mss window_scale sack_permitted seg ends now =
        ok (acceptedReopenRow c window_scale sack_permitted seg ends now txSum txMaxLen
          shU8 mssU64 cg cm3 irsU64 nxtU64 edge) ∧
      (∃ pc, fictionet_proto_tcp.segment.pseudo_const ends.network = ok pc ∧
        txSum.val = pc.val + ends.local_port.val + ends.remote_port.val) ∧
      fictionet_proto_tcp.segment.max_segment_len ends.network = ok txMaxLen ∧
      shU8.val = sh ∧ shU8.val ≤ 14 ∧
      mssU64.val = sendMss ∧
      CongestionWf cg congestion.Cubic.INITIAL ∧
      cg.mss = mssU64 ∧ cg.recover = seq.CYCLE ∧
      (cg.repair = .Sack ↔ optSack sack_permitted = .On) ∧
      cg.recovery = congestion.Recovery.None ∧ cg.duplicate_acks = 0#u64 ∧
      cg.ssthresh.val = 1073725440 ∧
      cg.cwnd.val = (if sendMss > 2190 then 2 * sendMss else if sendMss > 1095 then 3 * sendMss else 4 * sendMss) ∧
      irsU64.val = seq.CYCLE.val + seg.seq.val ∧
      nxtU64.val = seq.CYCLE.val + seg.seq.val + 1 ∧
      nxtU64.val ≤ edge.val ∧
      edge.val - nxtU64.val ≤ 1073725440 ∧
      edge.val < seq.LIMIT.val - 1 ∧
      edge.val - nxtU64.val ≤ 65535 * 2 ^ (optRcvShift window_scale shU8).val ∧
      edge.val - nxtU64.val ≤ cap ∧
      (cm3.val &&& conn.COLD_DEFERRED.val) = 0 := by
  intro cap sh ours defMss peer stamp sendMss
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨pc, hpc, hpcv⟩ := pseudo_const_ok ends.network
  have hlpv : (core.convert.num.FromU64U16.from ends.local_port).val = ends.local_port.val := by
    have hb := ends.local_port.hBounds; change ends.local_port.val < 2 ^ 16 at hb
    change (BitVec.setWidth 64 ends.local_port.bv).toNat = ends.local_port.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hrpv : (core.convert.num.FromU64U16.from ends.remote_port).val = ends.remote_port.val := by
    have hb := ends.remote_port.hBounds; change ends.remote_port.val < 2 ^ 16 at hb
    change (BitVec.setWidth 64 ends.remote_port.bv).toNat = ends.remote_port.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hlp_lt : ends.local_port.val < 65536 := ends.local_port.hBounds
  have hrp_lt : ends.remote_port.val < 65536 := ends.remote_port.hBounds
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := pc)
    (y := core.convert.num.FromU64U16.from ends.local_port) (by rw [hmax64, hlpv]; omega))
  obtain ⟨txSum, htxSum, htxSumv⟩ := ok_of_spec (UScalar.add_spec (x := i2)
    (y := core.convert.num.FromU64U16.from ends.remote_port) (by rw [hmax64, hi2v, hlpv, hrpv]; omega))
  obtain ⟨txMaxLen, htxMaxLen⟩ : ∃ ml, fictionet_proto_tcp.segment.max_segment_len ends.network = ok ml := by
    cases ends.network <;> simp [fictionet_proto_tcp.segment.max_segment_len]
  have hseqv : (core.convert.num.FromU64U32.from seg.seq).val = seg.seq.val := by
    have hb := seg.seq.hBounds; change seg.seq.val < 2 ^ 32 at hb
    change (BitVec.setWidth 64 seg.seq.bv).toNat = seg.seq.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hseq_lt : seg.seq.val < 2 ^ 32 := seg.seq.hBounds
  obtain ⟨irsU64, hirs, hirsv⟩ := ok_of_spec (UScalar.add_spec (x := seq.CYCLE)
    (y := core.convert.num.FromU64U32.from seg.seq) (by rw [hmax64, hcyc, hseqv]; omega))
  obtain ⟨nxtU64, hnxt, hnxtv⟩ := ok_of_spec (UScalar.add_spec (x := irsU64) (y := 1#u64)
    (by rw [hmax64, hirsv, hcyc, hseqv]; change _ + 1 ≤ _; omega))
  let c1 : conn.Conn B E := { c with owes := true, incarnation.ends := ends, incarnation.tx_base_sum := txSum, incarnation.tx_max_len := txMaxLen, now := now }
  obtain ⟨shU8, cm1, cg0, hss_ok, hsh_eq, hsh_le, hdef1_zero, hcg0_ry⟩ :=
    start_sending_reset_spec iR iM eR eM lwB c1 hclosed
  let c2 : conn.Conn B E := { c with
    owes := true, incarnation.ack_owed := false, incarnation.keep_alive_owed := conn.KeepAlive.No,
    incarnation.cold_mask := cm1, now := now, incarnation.last_ack_sent := nxtU64,
    incarnation.ends := ends, incarnation.tx_base_sum := txSum, incarnation.tx_max_len := txMaxLen,
    incarnation.agreed := { c.incarnation.agreed with
      send_shift := 0#u8, receive_shift := shU8,
      stamps := conn.Stamps.Off, scaling := conn.Scaling.Off, sack := conn.Sack.Off, ecn := conn.Ecn.Off },
    incarnation.timers := conn.Timers.NONE,
    incarnation.send := { c.incarnation.send with
      iss := seq.CYCLE, una := seq.CYCLE, next := seq.CYCLE, max := seq.CYCLE, wl2 := seq.CYCLE,
      window := 0#u64, max_window := 0#u64,
            fin := conn.Fin.None },
    incarnation.recv := { c.incarnation.recv with
      irs := irsU64, next := nxtU64, edge := nxtU64, urgent := nxtU64,
      unacknowledged := 0#u8, fin := false },
    early := { c.early with len := 0#usize, dropped := 0#u64 },
    send_buffer := { c.send_buffer with start := 0#usize, len := 0#usize },
    recv_buffer := { c.recv_buffer with start := 0#usize, len := 0#usize },
    incarnation.congestion := cg0,
    incarnation.rtt := { estimate := none, rto := core.convert.num.FromU128U64.from c.next_rtt_config.initial_rto, backoffs := 0#u8, short_syn_timeout := false },
    incarnation.rtt_config := c.next_rtt_config,
    incarnation.min_rtt_sample := none,
    incarnation.isn := conn.Isn.Due, incarnation.soft_error := none, incarnation.idle := TcpLayerSettleIdle.idleOf c.settings, incarnation.probes_unanswered := 0#u8, incarnation.probe_answered := conn.Answered.No,
    incarnation.last_heard := now, incarnation.keep_alive_from := now, incarnation.outstanding_since := now,
    incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
    incarnation.retrans := { c.incarnation.retrans with
      una_since := now, retry_since := now, probe_since := seq.FAR, retransmissions := 0#u8, probe_seen := false,
      r1_advised := false, probe_at := seq.FAR, negative_advice_owed := false, first_handoff := .None },
    incarnation.challenge := conn.ChallengeLimit.DEFAULT,
    incarnation.karn := { c.incarnation.karn with active := false }, incarnation.ecn := { conn.EcnState.OFF with enabled := c.settings.offer_ecn },
    incarnation.send_cold := conn.SendCold.EMPTY, incarnation.has_rx_ack_window := false, incarnation.last_rx_ack_window := 0#u16,
    sacked := { c.sacked with len := 0#usize, dropped := 0#u64 },
    incarnation.recv_cold := { conn.RecvCold.EMPTY with consumed := nxtU64 },
    incarnation.cc := { cubic := congestion.Cubic.INITIAL } }
  obtain ⟨mssU64, cg, cm2, hagree_ok, hmss_eq, hcg_wf, hcg_mss, hcg_rec, hcg_repair,
    hcg_ry, hcg_da, hcg_ss, hcg_cw, hdef2⟩ :=
    agree_reopen_spec iR iM eR eM c2 (by simp [c2, hcg0_ry])
      (by simp [c2, conn.SendCold.EMPTY_eq])
      (by simp [TcpLayerUser.connSynTimestampOffer, c2, hclosed, conn.SendCold.EMPTY_eq]) (Nat.le_refl _)
      (by change seq.CYCLE.val < seq.LIMIT.val; omega)
      mss window_scale seg.stamps sack_permitted shU8
  let c3 : conn.Conn B E := { c2 with
    incarnation.state := conn.State.SynReceived,
    incarnation.ts_recent := stamp.getD c.incarnation.ts_recent,
    incarnation.recv_cold := if stamp.isSome then { c2.incarnation.recv_cold with ts_recent_at := now } else c2.incarnation.recv_cold,
    incarnation.cold_mask := cm2,
    incarnation.agreed := { c.incarnation.agreed with
      send_mss := mssU64, receive_mss := ours,
      send_shift := optSndShift window_scale, receive_shift := optRcvShift window_scale shU8,
      stamps := stampMode stamp, scaling := optScaling window_scale,
      sack := optSack sack_permitted, ecn := reopenEcn c.settings seg },
    incarnation.send := { c2.incarnation.send with
      window := core.convert.num.FromU64U16.from seg.window,
      max_window := core.convert.num.FromU64U16.from seg.window,
      wl1 := irsU64 },
    incarnation.congestion := cg }
  obtain ⟨cm3, hrcm3, hdef3, _⟩ := refresh_cold_mask_spec iR iM eR eM c3
  let c4 : conn.Conn B E := { c3 with incarnation.cold_mask := cm3 }
  have hnxt_lt34 : nxtU64.val < 2 ^ 34 := by
    have h1v : (1#u64).val = 1 := rfl; omega
  obtain ⟨edge, hedge_ok, hedge_ge, hedge_diff, hedge_lim, hedge_sh, hedge_cap⟩ :=
    offer_window_fresh_ok iR iM eR eM lwB c4 rfl hnxt_lt34
  let c_out : conn.Conn B E := { c4 with incarnation.recv := { c2.incarnation.recv with edge := edge }, changed := true }
  have hrun : user.Conn.accept_syn iR iM eR eM c mss window_scale sack_permitted seg ends now = ok c_out := by
    simp only [TcpEffect.accept_syn_eq, TcpEffect.synRow, TcpEffect.irsRow, TcpEffect.synReceivedRow]
    rw [hpc, bind_ok, lift, bind_ok, hi2, bind_ok, lift, bind_ok, htxSum, bind_ok, htxMaxLen, bind_ok]
    change Std.bind (user.Conn.start_sending iR iM eR eM c1) _ = _
    have hcap_ok : ring.Ring.capacity iR iM { c.recv_buffer with start := 0#usize, len := 0#usize } =
        ok (Slice.len (lwB.view c.recv_buffer.storage)) := by
      exact TcpEffect.capacity_lawful lwB _
    have hsf_ok : output.shift_for (Slice.len (lwB.view c.recv_buffer.storage)) = ok shU8 := by
      have hsh2_ok := TcpEffect.shift_for_eq (Slice.len (lwB.view c.recv_buffer.storage))
      have hsh2_eq := TcpLayerTopStart.output_shift_for_spec
        (Slice.len (lwB.view c.recv_buffer.storage)) _ hsh2_ok
      rw [Slice.len_val] at hsh2_eq
      have hEq : TcpEffect.shiftForValue (Slice.len (lwB.view c.recv_buffer.storage)) = shU8 :=
        UScalar.eq_of_val_eq (hsh2_eq.trans hsh_eq.symm)
      rwa [← hEq]
    rw [hss_ok, bind_ok, hcap_ok, bind_ok, hsf_ok, bind_ok, lift, bind_ok, hirs, bind_ok, hnxt, bind_ok]
    have hss_eq : ({ c1 with
      incarnation.ack_owed := false, incarnation.cold_mask := cm1, incarnation.keep_alive_owed := conn.KeepAlive.No,
      incarnation.probes_unanswered := 0#u8, incarnation.probe_answered := conn.Answered.No,
      incarnation.last_heard := now, incarnation.keep_alive_from := now, incarnation.outstanding_since := now,
      incarnation.keep_alive_at := seq.FAR, incarnation.user_timeout_at := seq.FAR,
      incarnation.agreed := c2.incarnation.agreed, incarnation.timers := conn.Timers.NONE, incarnation.send := c2.incarnation.send,
      incarnation.recv := c2.incarnation.recv, early := c2.early, send_buffer := c2.send_buffer,
      recv_buffer := c2.recv_buffer, incarnation.congestion := cg0, incarnation.rtt := c2.incarnation.rtt, incarnation.min_rtt_sample := c2.incarnation.min_rtt_sample, incarnation.rtt_config := c2.incarnation.rtt_config,
      incarnation.isn := conn.Isn.Due, incarnation.soft_error := none, incarnation.idle := TcpLayerSettleIdle.idleOf c.settings, reset := c.reset, incarnation.retrans := c2.incarnation.retrans, incarnation.karn := c2.incarnation.karn,
      incarnation.ecn := { conn.EcnState.OFF with enabled := c.settings.offer_ecn },
      incarnation.challenge := conn.ChallengeLimit.DEFAULT,
      incarnation.send_cold := conn.SendCold.EMPTY, incarnation.has_rx_ack_window := false, incarnation.last_rx_ack_window := 0#u16,
      sacked := c2.sacked,
      incarnation.recv_cold := c2.incarnation.recv_cold, incarnation.last_ack_sent := nxtU64, incarnation.cc := c2.incarnation.cc } : conn.Conn B E) = c2 := by
      rfl
    change Std.bind (arrive.Conn.agree iR iM eR eM _ mss window_scale seg.stamps sack_permitted shU8) _ = _
    rw [hss_eq, hagree_ok, bind_ok]
    simp only [c2, TcpLayerHas.has_eq, lift, bind_ok]
    cases hecn : c.settings.offer_ecn <;>
      by_cases hflags : (((seg.flags &&& arrive.ECE) != 0#u8) &&
        ((seg.flags &&& arrive.CWR) != 0#u8)) = true <;>
      simp only [hecn, bind_ok, Bool.false_and, Bool.true_and, Bool.false_eq_true, hflags, ↓reduceIte]
    all_goals
      simp only [c4, c3, c2, reopenEcn, hecn, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, hflags, ↓reduceIte] at hrcm3 hedge_ok
      rw [hrcm3, bind_ok, hedge_ok, bind_ok]
      simp only [c_out, c4, c3, c2, reopenEcn, hecn, Bool.true_and, Bool.false_and,
        Bool.false_eq_true, hflags, ↓reduceIte]
  have hdef_zero : (cm3.val &&& conn.COLD_DEFERRED.val) = 0 := by
    rw [hdef3, hdef2]; exact hdef1_zero
  have hrepair : cg.repair = .Sack ↔ optSack sack_permitted = .On := by
    rw [hcg_repair]
    cases sack_permitted <;> simp [optSack]
  refine ⟨txSum, txMaxLen, shU8, mssU64, cg, cm3, irsU64, nxtU64, edge,
    ?_, ⟨pc, hpc, by omega⟩, htxMaxLen, hsh_eq, hsh_le, hmss_eq, hcg_wf, hcg_mss, hcg_rec, hrepair,
    hcg_ry, hcg_da, hcg_ss, hcg_cw, by omega, by have h1v : (1#u64).val = 1 := rfl; omega,
    hedge_ge, hedge_diff, hedge_lim, hedge_sh, hedge_cap, hdef_zero⟩
  rw [hrun]
  cases hh : (negotiatedStamp c.settings.offer_timestamps seg.stamps).isSome <;>
    simp [c_out, c4, c3, c2, acceptedReopenRow, ours, stamp, hh]

/-- The complete native frame of a newly accepted TIME-WAIT SYN. -/
structure ReopenNativeFacts
    {read : core.convert.AsRef B (Slice U8)} {write : core.convert.AsMut B (Slice U8)}
    (lwB : PoolProofs.Lawful read write)
    (c c' : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) : Prop where
  state : c'.state = conn.State.SynReceived
  owes : c'.owes = true
  ack_owed : c'.ack_owed = false
  changed : c'.changed = true
  ends_eq : c'.ends = ends
  now_eq : c'.now = now
  generation : c'.generation = c.generation
  bound : c'.bound = c.bound
  opened : c'.opened = conn.Opened.Active
  isn : c'.isn = conn.Isn.Due
  reset : c'.reset = c.reset
  timers : c'.timers = conn.Timers.NONE
  settings : c'.settings = c.settings
  orphaned : c'.orphaned = c.orphaned
  idle : c'.idle = TcpLayerSettleIdle.idleOf c.settings
  keep_alive_at : c'.keep_alive_at = seq.FAR
  user_timeout_at : c'.user_timeout_at = seq.FAR
  keep_alive_owed : c'.keep_alive_owed = conn.KeepAlive.No
  r2_syn_ms : c'.retrans.r2_syn_ms = 180000#u64
  retransmissions : c'.retrans.retransmissions = 0#u8
  r1_advised : c'.retrans.r1_advised = false
  neg_adv : c'.retrans.negative_advice_owed = false
  una_since : c'.retrans.una_since = now
  probe_since : c'.retrans.probe_since = seq.FAR
  probe_seen : c'.retrans.probe_seen = false
  probe_at : c'.retrans.probe_at = seq.FAR
  reports : c'.reports = c.reports
  challenge : c'.challenge = conn.ChallengeLimit.DEFAULT
  ecn : c'.ecn = { conn.EcnState.OFF with enabled := c.settings.offer_ecn }
  cc : c'.cc = conn.Cc.DEFAULT
  send_iss : c'.send.iss = seq.CYCLE
  send_una : c'.send.una = seq.CYCLE
  send_next : c'.send.next = seq.CYCLE
  send_max : c'.send.max = seq.CYCLE
  send_wl2 : c'.send.wl2 = seq.CYCLE
  send_window : c'.send.window.val = seg.window.val
  send_max_window : c'.send.max_window.val = seg.window.val
  send_wl1 : c'.send.wl1.val = seq.CYCLE.val + seg.seq.val
  send_fin : c'.send.fin = conn.Fin.None
  send_buffer : c'.send_buffer = { c.send_buffer with start := 0#usize, len := 0#usize }
  /-- The send cold state starts empty; the timestamp offset is seated after the reopen
  (`reopenStamp`). -/
  send_cold : c'.send_cold = { conn.SendCold.EMPTY with ts_offset := c'.send_cold.ts_offset }
  sacked : c'.sacked = { c.sacked with len := 0#usize, dropped := 0#u64 }
  recv_irs : c'.recv.irs.val = seq.CYCLE.val + seg.seq.val
  recv_next : c'.recv.next.val = seq.CYCLE.val + seg.seq.val + 1
  recv_urgent : c'.recv.urgent = c'.recv.next
  recv_cold :
    c'.recv_cold = { conn.RecvCold.EMPTY with
      consumed := c'.recv.next
      ts_recent_at := if c.settings.offer_timestamps && seg.stamps.isSome then
        now else conn.RecvCold.EMPTY.ts_recent_at }
  ts_recent : c'.ts_recent = (negotiatedStamp c.settings.offer_timestamps seg.stamps).getD 0#u32
  last_ack_sent : c'.last_ack_sent = c'.recv.next
  recv_fin : c'.recv.fin = false
  recv_unack : c'.recv.unacknowledged = 0#u8
  no_rx_ack_window : c'.has_rx_ack_window = false
  last_rx_ack_window : c'.last_rx_ack_window = 0#u16
  recv_buffer : c'.recv_buffer = { c.recv_buffer with start := 0#usize, len := 0#usize }
  recv_early : c'.early = { c.early with len := 0#usize, dropped := 0#u64 }
  edge_ge : c'.recv.next.val ≤ c'.recv.edge.val
  edge_diff : c'.recv.edge.val - c'.recv.next.val ≤ 1073725440
  edge_scaled : c'.recv.edge.val - c'.recv.next.val ≤ 65535 * 2 ^ c'.agreed.receive_shift.val
  edge_capacity : c'.recv.edge.val - c'.recv.next.val ≤ (lwB.view c.recv_buffer.storage).length
  edge_lim : c'.recv.edge.val < seq.LIMIT.val - 1
  agreed_send_mss : c'.agreed.send_mss.val =
    min (TcpLayerTier1.peerSendMss ends.network decoded.options.mss) (TcpLayerTier1.ownMss ends.network) -
      (if c.settings.offer_timestamps && seg.stamps.isSome then 12 else 0)
  agreed_recv_mss : c'.agreed.receive_mss =
    (match ends.network with | .V4 _ _ => conn.MSS_V4 | .V6 _ _ => conn.MSS_V6)
  agreed_send_shift : c'.agreed.send_shift.val =
    (match decoded.options.window_scale with | none => 0 | some s => min s.val 14)
  agreed_recv_shift : c'.agreed.receive_shift.val =
    (match decoded.options.window_scale with
      | none => 0
      | some _ => TcpProtoSpec.HostCalls.tcpShiftFor (lwB.view c.recv_buffer.storage).length)
  agreed_recv_shift_le : c'.agreed.receive_shift.val ≤ 14
  agreed_stamps : c'.agreed.stamps =
    (if c.settings.offer_timestamps && seg.stamps.isSome then .On else .Off)
  agreed_scaling : c'.agreed.scaling =
    (match decoded.options.window_scale with | none => conn.Scaling.Off | some _ => conn.Scaling.On)
  agreed_sack : c'.agreed.sack =
    (match decoded.options.sack_permitted with | .Yes => conn.Sack.On | .No => conn.Sack.Off)
  repair_sack_sync : c'.congestion.repair = .Sack → c'.agreed.sack = .On
  /-- SACK agreed: the row repairs by the scoreboard (`agree`). -/
  sack_repair : c'.agreed.sack = .On → c'.congestion.repair = .Sack
  agreed_ecn : c'.agreed.ecn = reopenEcn c.settings seg
  karn : c'.karn = conn.KarnRtt.OFF
  keep_alive_from : c'.keep_alive_from = now
  outstanding_since : c'.outstanding_since = now
  last_heard : c'.last_heard = now
  probes_unanswered : c'.probes_unanswered = 0#u8
  probe_answered : c'.probe_answered = conn.Answered.No
  tx_ok : TxChecksumAndMtuOk c'
  cg_wf : CongestionWf c'.congestion c'.cc.cubic
  cong_mss : c'.congestion.mss = c'.agreed.send_mss
  cong_recover : c'.congestion.recover = c'.send.iss
  cong_recovery : c'.congestion.recovery = congestion.Recovery.None
  cong_duplicate_acks : c'.congestion.duplicate_acks = 0#u64
  cong_ssthresh : c'.congestion.ssthresh.val = 1073725440
  cong_cwnd : c'.congestion.cwnd.val =
    (if c'.agreed.send_mss.val > 2190 then 2 * c'.agreed.send_mss.val
     else if c'.agreed.send_mss.val > 1095 then 3 * c'.agreed.send_mss.val else 4 * c'.agreed.send_mss.val)
  next_rtt_config : c'.next_rtt_config = c.next_rtt_config
  rtt_cfg_valid : c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → (RttProofs.config c'.rtt_config).Valid
  rtt_min : c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → 1000 ≤ c'.rtt_config.minimum.val
  rtt_config : c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT →
    c'.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 }
  rtt_bounded : c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → (RttProofs.tcp c'.rtt).Bounded
  rtt : c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT →
    c'.rtt = { estimate := none, rto := 1000#u128, backoffs := 0#u8, short_syn_timeout := false }
  rto_ge : c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → 1000 ≤ c'.rtt.rto.val
  rto_le : c.next_rtt_config = fictionet_core.rtt.TcpConfig.DEFAULT → c'.rtt.rto.val ≤ 60000
  cold_def0 : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0
  cold_sound : ColdMaskSound c'
  reopen : c'.reopen = { saved := some c.incarnation, from_tw := true, prev_max := c.send.max }
  tw_at_far : c'.tw_at_far = false
  soft_error : c'.soft_error = none

/-- The actual native reopen produces fresh transport state and retains the saved row and settings. -/
theorem reopen_from_time_wait_frame_spec (lwB : PoolProofs.Lawful iR iM)
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    ∃ c', arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok c' ∧
      ReopenNativeFacts lwB c c' decoded seg ends now := by
  obtain ⟨fresh, hEmpty, hClosed, hTs, hKarn, _, hR2, hFar, hPa⟩ := empty_reopen_incarnation
  let base := { c with incarnation := fresh, recovery_exit := none }
  obtain ⟨txSum, txMaxLen, shift, mss, cg, mask, irs, next, edge, hAccept, hPc, hLen,
    hShift, hShiftLe, hMss, hCwnd, hCgMss, hRec, hRepair, hRecovery, hDups, hThresh, hWindow,
    hIrs, hNext, hEdgeGe, hEdgeDiff, hEdgeLim, hEdgeScaled, hEdgeCap, hDef⟩ :=
    accept_syn_reopen_spec iR iM eR eM lwB base hClosed decoded.options.mss
      decoded.options.window_scale decoded.options.sack_permitted seg ends now
  let accepted := acceptedReopenRow base decoded.options.window_scale decoded.options.sack_permitted
    seg ends now txSum txMaxLen shift mss cg mask irs next edge
  let resumed := { accepted with
    incarnation.opened := conn.Opened.Active,
    reopen := { saved := some c.incarnation, from_tw := true, prev_max := c.incarnation.send.max } }
  obtain ⟨cold, hRefresh, hDefCold, hSound⟩ := refresh_cold_mask_spec iR iM eR eM resumed
  let d := { resumed with incarnation.cold_mask := cold }
  have hRun : arrive.Conn.reopen_from_time_wait iR iM eR eM c decoded seg ends now = ok d := by
    unfold arrive.Conn.reopen_from_time_wait
    rw [hEmpty, bind_ok, hAccept, bind_ok]
    exact hRefresh
  have hWin : (core.convert.num.FromU64U16.from seg.window).val = seg.window.val := by
    have hb := seg.window.hBounds
    change (BitVec.setWidth 64 seg.window.bv).toNat = seg.window.bv.toNat
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hStamp : (negotiatedStamp c.settings.offer_timestamps seg.stamps).isSome =
      (c.settings.offer_timestamps && seg.stamps.isSome) := by
    cases c.settings.offer_timestamps <;> cases seg.stamps <;> rfl
  have hMssExact : mss.val =
      min (TcpLayerTier1.peerSendMss ends.network decoded.options.mss) (TcpLayerTier1.ownMss ends.network) -
        (if c.settings.offer_timestamps && seg.stamps.isSome then 12 else 0) := by
    change mss.val = _ at hMss
    rw [hMss]
    unfold stampBytes
    change _ - (if (negotiatedStamp c.settings.offer_timestamps seg.stamps).isSome then
      arrive.TIMESTAMPS_LEN else 0#u64).val = _
    rw [hStamp]
    rewrite [arrive.TIMESTAMPS_LEN_eq]
    cases ends.network <;> cases decoded.options.mss <;> cases c.settings.offer_timestamps <;>
      cases seg.stamps <;> rfl
  have hSndShift : (optSndShift decoded.options.window_scale).val =
      (match decoded.options.window_scale with | none => 0 | some s => min s.val 14) := by
    cases decoded.options.window_scale with
    | none => rfl
    | some s =>
      unfold optSndShift
      by_cases h : s > 14#u8
      · have hv : 14 < s.val := h
        simp only [h, ↓reduceIte]
        change 14 = min s.val 14
        omega
      · have hv : ¬ 14 < s.val := h
        simp only [h, ↓reduceIte]
        omega
  have hRcvShift : (optRcvShift decoded.options.window_scale shift).val =
      (match decoded.options.window_scale with
        | none => 0
        | some _ => TcpProtoSpec.HostCalls.tcpShiftFor (lwB.view c.recv_buffer.storage).length) := by
    cases decoded.options.window_scale with
    | none => rfl
    | some _ => exact hShift
  have hRcvShiftLe : (optRcvShift decoded.options.window_scale shift).val ≤ 14 := by
    cases decoded.options.window_scale with
    | none => change 0 ≤ 14; decide
    | some _ => exact hShiftLe
  let config : fictionet_core.rtt.TcpConfig :=
    { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64, maximum := some 60000#u64 }
  have hConfig : (RttProofs.config config).Valid := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro mx hmx
    simp [config, RttProofs.config] at hmx
    subst mx
    decide
  have hRepresentable : (RttProofs.config config).Representable := by
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro mx hmx
    simp [config, RttProofs.config] at hmx
    subst mx
    decide
  refine ⟨d, hRun, ?_⟩
  exact {
    state := rfl
    owes := rfl
    ack_owed := rfl
    changed := rfl
    ends_eq := rfl
    now_eq := rfl
    generation := rfl
    bound := rfl
    opened := rfl
    isn := rfl
    reset := rfl
    timers := rfl
    settings := rfl
    orphaned := rfl
    idle := rfl
    keep_alive_at := rfl
    user_timeout_at := rfl
    keep_alive_owed := rfl
    r2_syn_ms := hR2
    retransmissions := rfl
    r1_advised := rfl
    neg_adv := rfl
    una_since := rfl
    probe_since := rfl
    probe_seen := rfl
    probe_at := rfl
    reports := rfl
    challenge := rfl
    ecn := rfl
    cc := by rewrite [conn.Cc.DEFAULT_eq]; rfl
    send_iss := rfl
    send_una := rfl
    send_next := rfl
    send_max := rfl
    send_wl2 := rfl
    send_window := hWin
    send_max_window := hWin
    send_wl1 := hIrs
    send_fin := rfl
    send_buffer := rfl
    send_cold := rfl
    sacked := rfl
    recv_irs := hIrs
    recv_next := hNext
    recv_urgent := rfl
    recv_cold := by simp only [d, resumed, accepted, acceptedReopenRow, base, hStamp]
    ts_recent := by simp only [d, resumed, accepted, acceptedReopenRow, base, hTs]
    last_ack_sent := rfl
    recv_fin := rfl
    recv_unack := rfl
    no_rx_ack_window := rfl
    last_rx_ack_window := rfl
    recv_buffer := rfl
    recv_early := rfl
    edge_ge := hEdgeGe
    edge_diff := hEdgeDiff
    edge_scaled := hEdgeScaled
    edge_capacity := hEdgeCap
    edge_lim := hEdgeLim
    agreed_send_mss := hMssExact
    agreed_recv_mss := rfl
    agreed_send_shift := hSndShift
    agreed_recv_shift := hRcvShift
    agreed_recv_shift_le := hRcvShiftLe
    agreed_stamps := by simp only [d, resumed, accepted, acceptedReopenRow, base, stampMode, hStamp]
    agreed_scaling := by
      change optScaling decoded.options.window_scale = _
      cases decoded.options.window_scale <;> rfl
    agreed_sack := by
      change optSack decoded.options.sack_permitted = _
      cases decoded.options.sack_permitted <;> rfl
    repair_sack_sync := hRepair.1
    sack_repair := hRepair.2
    agreed_ecn := rfl
    karn := by simp [d, resumed, accepted, acceptedReopenRow, base, hKarn, conn.KarnRtt.OFF_eq]
    keep_alive_from := rfl
    outstanding_since := rfl
    last_heard := rfl
    probes_unanswered := rfl
    probe_answered := rfl
    tx_ok := ⟨hPc, hLen⟩
    cg_wf := hCwnd
    cong_mss := hCgMss
    cong_recover := hRec
    cong_recovery := hRecovery
    cong_duplicate_acks := hDups
    cong_ssthresh := hThresh
    cong_cwnd := by
      change cg.cwnd.val = _
      have ready : d.agreed.send_mss.val = mss.val := rfl
      rw [ready, hMss]
      exact hWindow
    next_rtt_config := rfl
    rtt_cfg_valid := fun hnext => by
      change (RttProofs.config c.next_rtt_config).Valid
      rw [hnext]; unfold fictionet_core.rtt.TcpConfig.DEFAULT; exact hConfig
    rtt_min := fun hnext => by
      change 1000 ≤ c.next_rtt_config.minimum.val
      rw [hnext]; unfold fictionet_core.rtt.TcpConfig.DEFAULT; decide
    rtt_config := fun hnext => by
      change c.next_rtt_config = _
      rw [hnext]; unfold fictionet_core.rtt.TcpConfig.DEFAULT; rfl
    rtt_bounded := fun hnext => by
      change (RttProofs.tcp { estimate := none, rto := core.convert.num.FromU128U64.from c.next_rtt_config.initial_rto, backoffs := 0#u8, short_syn_timeout := false }).Bounded
      rw [hnext]; unfold fictionet_core.rtt.TcpConfig.DEFAULT
      exact RttSpec.FiniteTcp.initial_bounded ⟨_, hConfig⟩ hRepresentable
    rtt := fun hnext => by
      change ({ estimate := none, rto := core.convert.num.FromU128U64.from c.next_rtt_config.initial_rto, backoffs := 0#u8, short_syn_timeout := false } : fictionet_core.rtt.Tcp) = _
      rw [hnext]; unfold fictionet_core.rtt.TcpConfig.DEFAULT; rfl
    rto_ge := fun hnext => by
      change 1000 ≤ (core.convert.num.FromU128U64.from c.next_rtt_config.initial_rto).val
      rw [hnext]; unfold fictionet_core.rtt.TcpConfig.DEFAULT; decide
    rto_le := fun hnext => by
      change (core.convert.num.FromU128U64.from c.next_rtt_config.initial_rto).val ≤ 60000
      rw [hnext]; unfold fictionet_core.rtt.TcpConfig.DEFAULT; decide
    cold_def0 := hDefCold.trans hDef
    cold_sound := hSound
    reopen := rfl
    tw_at_far := hFar
    soft_error := rfl }

end conn

#print axioms TcpLayerTopCloseArriveSpec.reopen_from_time_wait_frame_spec
end TcpLayerTopCloseArriveSpec
