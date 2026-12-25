import TcpLayer.Effect.Arrive.SendMssFor
import FictionetLayerTcp
import TcpLayer.Effect.Arrive.ReceiveMss
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.SynSent.Est.Facts.ArmIdleResult
import TcpLayer.Lemmas.Arrive.SampleFromAckRow
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.SynAckedKept
import TcpLayer.Lemmas.Handshake.SynSent.Est.Row.TakeGeneralSynSentSynAckBare
import TcpLayer.Lemmas.Handshake.SynSent.Specs
import TcpLayer.Lemmas.NewReno.CubicTimeoutNewrenoRfc
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Lemmas.Timers.Waited
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Congestion.Opened
import TcpLayer.Lemmas.Frame.Outer.ArriveConnOfferWindow
import TcpLayer.Lemmas.Frame.Outer.ArriveConnSynAcked
import TcpLayer.Lemmas.Frame.Outer.ConnConnRefreshColdMask
import TcpLayer.Lemmas.Frame.Outer.ArriveConnAgree
import TcpLayer.Lemmas.Frame.Outer.AliveConnHeard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynSentEstFacts

/-! # SYN-SENT `<SYN,ACK>` to ESTABLISHED: the row the native steps leave

`TcpLayerTopHandshakeSynSentEstRow.arrive_syn_sent_synAck_steps` splits the
acceptable-ACK branch of `arrive.Conn.arrive_syn_sent` (RFC 9293 section
3.10.7.3, fourth check) into `heard`, `agree`, the ECN agreement,
`refresh_cold_mask`, `syn_acked` and `offer_window`. This module gives the
row those steps leave, field by field:

* `agree_synSent_shape`: `agree` on a SYN-SENT row as one record update
  (the receive MSS, the window shifts and scaling, Timestamps with TS.Recent,
  the time it was recorded and Karn's flag, SACK, the send MSS, and the
  congestion state `Congestion.opened` gives, with one SMSS of window after
  a retransmitted SYN, RFC 5681 section 3.1).
-/

/-- The Timestamps outcome of `agree`: TS.Recent, the Timestamps option, Karn's
flag and the receive cold fields. With a Timestamps offer of ours and a TSopt
on the segment, Timestamps are on and TS.Recent is SEG.TSval, recorded now
(RFC 7323 sections 3.2 and 4.1). -/
def agreeTs {B E : Type} (offer : Bool) (x : conn.Conn B E) (stamps : Option (U32 × U32)) :
    U32 × conn.Stamps × conn.KarnRtt × conn.RecvCold :=
  if offer then
    match stamps with
    | none => (x.incarnation.ts_recent, .Off, x.incarnation.karn, x.incarnation.recv_cold)
    | some (value, _) =>
      (value, .On, x.incarnation.karn,
        { x.incarnation.recv_cold with ts_recent_at := x.now })
  else (x.incarnation.ts_recent, .Off, x.incarnation.karn, x.incarnation.recv_cold)

/-- The repair mode `agree` opens the congestion state with. -/
def repairOf (sack : fictionet_proto_tcp.segment.Permitted) : congestion.Repair :=
  match sack with
  | .Yes => .Sack
  | .No => .Partial

/-- The SACK option `agree` sets from SACK-permitted (RFC 2018 section 2). -/
def sackOf (sack : fictionet_proto_tcp.segment.Permitted) : conn.Sack :=
  match sack with
  | .Yes => .On
  | .No => .Off

/-- The window-scale outcome of `agree`: send shift, receive shift, scaling. -/
def agreeWs (ws : Option U8) (shift : U8) : U8 × U8 × conn.Scaling :=
  match ws with
  | none => (0#u8, 0#u8, .Off)
  | some sh => (if sh > 14#u8 then 14#u8 else sh, shift, .On)

/-- `agree` on a SYN-SENT row as one record update. -/
theorem agree_synSent_shape {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (mss : Option U16) (ws : Option U8) (stamps : Option (U32 × U32))
    (sack : fictionet_proto_tcp.segment.Permitted) (shift : U8) (r : conn.Conn B E)
    (offer : Bool)
    (hst : x.incarnation.state = .SynSent)
    (hoff : TcpLayerUser.connSynTimestampOffer x = offer)
    (h : arrive.Conn.agree bR bM eR eM x mss ws stamps sack shift = ok r) :
    ∃ (ours smss : U64) (cg : congestion.Congestion) (mask : U8),
      arrive.Conn.receive_mss bR bM eR eM x = ok ours ∧
      arrive.Conn.send_mss_for bR bM eR eM x mss stamps.isSome = ok smss ∧
      congestion.Congestion.opened smss x.incarnation.send.iss (repairOf sack) = ok cg ∧
      r = { x with incarnation := { x.incarnation with
        ts_recent := (agreeTs offer x stamps).1,
        agreed := { x.incarnation.agreed with
          send_mss := smss,
          receive_mss := ours,
          send_shift := (agreeWs ws shift).1,
          receive_shift := (agreeWs ws shift).2.1,
          stamps := (agreeTs offer x stamps).2.1,
          scaling := (agreeWs ws shift).2.2,
          sack := sackOf sack },
        congestion := (match x.incarnation.congestion.recovery with
          | .Timeout => { cg with cwnd := smss }
          | _ => cg),
        karn := (agreeTs offer x stamps).2.2.1,
        recv_cold := (agreeTs offer x stamps).2.2.2,
        cold_mask := mask } } ∧
      (mask.val &&& conn.COLD_DEFERRED.val) = (x.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (mask.val &&& conn.COLD_LIMITED.val) = (x.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) := by
  unfold arrive.Conn.agree at h
  obtain ⟨ours, hours, h⟩ := bind_ok_inv h
  obtain ⟨⟨i, i1, s⟩, hws, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [TcpLayerUser.syn_timestamp_offer_readback, bind_ok] at h
  obtain ⟨⟨i2, s1, rc, stamps1⟩, hts, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b1, hb1, h⟩ := bind_ok_inv h
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv h
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  obtain ⟨repair, hrep, h⟩ := bind_ok_inv h
  obtain ⟨⟨s3, b4⟩, hs3, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨b5, hb5, h⟩ := bind_ok_inv h
  obtain ⟨cg, hcg, h⟩ := bind_ok_inv h
  obtain ⟨cg1, hcg1, h⟩ := bind_ok_inv h
  obtain ⟨mask, hmask, hmaskd, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_stored_bits bR bM eR eM _
  have hmaskl := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bR bM eR eM _ mask hmask
  rw [hmask] at h
  obtain rfl := ok_inj h
  rw [hst] at hs3
  simp only [ok.injEq, Prod.mk.injEq] at hs3
  obtain ⟨hs3a, rfl⟩ := hs3
  rw [← hst] at hs3a
  subst hs3a
  subst hoff
  have hts' : (i2, s1, x.incarnation.karn, rc) = agreeTs (TcpLayerUser.connSynTimestampOffer x) x stamps ∧
      stamps1 = stamps := by
    unfold agreeTs
    split at hts
    · rename_i hoff
      have hoff' : TcpLayerUser.connSynTimestampOffer x = true := hoff
      simp only [hoff', ↓reduceIte]
      cases hs : stamps with
      | none =>
        rw [hs] at hts
        simp only [ok.injEq, Prod.mk.injEq] at hts
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hts
        exact ⟨rfl, rfl⟩
      | some p =>
        rcases p with ⟨v, e⟩
        rw [hs] at hts
        dsimp only at hts
        have h' := ok_inj hts
        simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h'
        exact ⟨rfl, rfl⟩
    · rename_i hoff
      have hoff' : ¬ TcpLayerUser.connSynTimestampOffer x = true := hoff
      simp only [hoff']
      simp only [ok.injEq, Prod.mk.injEq] at hts
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hts
      exact ⟨rfl, rfl⟩
  obtain ⟨hts1, rfl⟩ := hts'
  have hws' : (i, i1, s) = agreeWs ws shift := by
    unfold agreeWs
    cases ws with
    | none => simp only [ok.injEq] at hws; exact hws.symm
    | some sh =>
      dsimp only at hws
      obtain ⟨i4, hi4, hws⟩ := bind_ok_inv hws
      simp only [ok.injEq] at hws
      rw [← hws]
      split at hi4 <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;>
        rw [ok_inj hi4]
  have hsack : s2 = sackOf sack := by
    unfold sackOf
    cases sack <;> simp only [ok.injEq] at hb1 <;> subst hb1 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hs2 <;> exact hs2.symm
  have hrepair : repair = repairOf sack := by
    unfold repairOf
    cases sack <;> simp only [ok.injEq] at hb3 <;> subst hb3 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at hrep <;> exact hrep.symm
  rw [hrepair] at hcg
  have hcg1' : cg1 = (match x.incarnation.congestion.recovery with
      | .Timeout => { cg with cwnd := i3 }
      | _ => cg) := by
    cases hr : x.incarnation.congestion.recovery <;> rw [hr] at hb5 <;>
      simp only [ok.injEq] at hb5 <;> subst hb5 <;>
      simp only [Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hcg1 <;>
      exact hcg1.symm
  refine ⟨ours, i3, cg, mask, hours, ?_, hcg, ?_, hmaskd, hmaskl⟩
  · have hoursEq : ours = x.incarnation.agreed.receive_mss :=
      ok_inj (hours.symm.trans (TcpEffect.receive_mss_eq bR bM eR eM x))
    subst hoursEq
    rw [TcpEffect.send_mss_for_eq] at hi3 ⊢
    exact hi3
  · rw [← hts1, ← hws']
    simp only [hsack, hcg1']

#print axioms agree_synSent_shape

/-- The row `heard` leaves: unchanged while the idle timers are off; with them
on, the keep-alive bookkeeping restarts at `now` and `arm_idle` runs. -/
def HeardShape {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (now : U64) (r : conn.Conn B E) : Prop :=
  match x.incarnation.idle with
  | .Off => r = { x with incarnation.last_keep_alive := seq.FAR }
  | .On => alive.Conn.arm_idle bR bM eR eM
      { x with incarnation := { x.incarnation with
          keep_alive_owed := conn.KeepAlive.No, probes_unanswered := 0#u8,
          last_heard := now, keep_alive_from := now, last_keep_alive := seq.FAR } } = ok r

theorem heard_shape {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (now : U64) (r : conn.Conn B E)
    (h : alive.Conn.heard bR bM eR eM x now = ok r) : HeardShape bR bM eR eM x now r := by
  unfold HeardShape
  cases (TcpLayerHeard.heard_effect _ _ _ _ _ _ _).mp h with
  | on idleOn arm => rw [TcpLayerIdleOn.on_of_idle_on _ _ _ _ idleOn]; exact arm
  | off idleOn => rw [TcpLayerIdleOn.off_of_idle_on _ _ _ _ idleOn]

/-- `heard` keeps our Timestamps offer (it touches only the idle bookkeeping). -/
theorem heard_offer {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (now : U64) (r : conn.Conn B E)
    (h : alive.Conn.heard bR bM eR eM x now = ok r) :
    TcpLayerUser.connSynTimestampOffer r = TcpLayerUser.connSynTimestampOffer x := by
  have hs := heard_shape bR bM eR eM x now r h
  unfold HeardShape at hs
  split at hs
  · subst hs; rfl
  · obtain ⟨ka, ut, idle1, w, harm, -⟩ := TcpLayerTopHandshakeConnSpecs.arm_idle_spec bR bM eR eM
      { x with incarnation := { x.incarnation with
          keep_alive_owed := conn.KeepAlive.No, probes_unanswered := 0#u8,
          last_heard := now, keep_alive_from := now, last_keep_alive := seq.FAR } }
    rw [harm] at hs
    obtain rfl := ok_inj hs
    rfl

/-- The row `syn_acked` leaves when nothing past SND.UNA is outstanding: the
estimator in its data phase with the ACK's RTT sample (RFC 6298 section 2,
RFC 7323 section 4.1), the retransmission count and R1 advice cleared and no
probe running, the initial-window bit set, the retransmission timer stopped
(RFC 6298 section 5.2), and `arm_idle` run while the idle timers are on. -/
def SynAckedShape {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (seg : arrive.Seg) (r : conn.Conn B E) : Prop :=
  ∃ (dataRtt rtt' : fictionet_core.rtt.Tcp) (minRtt : Option U64) (kact : Bool) (pass : Bool) (rs : Option U64)
    (m : U8) (w : U64),
    fictionet_core.rtt.Tcp.begin_data x.incarnation.rtt = ok dataRtt ∧
    (kact = true →
      x.incarnation.karn.active = true ∧ x.incarnation.send.una.val < x.incarnation.karn.seq.val) ∧
    arrive.Conn.sample_from_ack bR bM eR eM
        { x with incarnation := { x.incarnation with rtt := dataRtt } } seg.stamps
        x.incarnation.send.una =
      ok { x with incarnation := { x.incarnation with
        rtt := rtt',
        min_rtt_sample := minRtt,
        karn := { x.incarnation.karn with active := kact },
        congestion := TcpEffect.hyAcked x.incarnation.congestion x.incarnation.send.una
          x.incarnation.send.max pass rs } } ∧
    conn.Conn.refresh_cold_mask bR bM eR eM
        { x with incarnation := { x.incarnation with
          rtt := rtt',
          min_rtt_sample := minRtt,
          karn := { x.incarnation.karn with active := kact },
          congestion := TcpEffect.hyAcked x.incarnation.congestion x.incarnation.send.una
            x.incarnation.send.max pass rs,
          cold_mask := x.incarnation.cold_mask ||| conn.COLD_IW,
          retrans := { x.incarnation.retrans with
            una_since := x.now, probe_since := seq.FAR, retransmissions := 0#u8, r1_advised := false } } } =
      ok { x with incarnation := { x.incarnation with
          rtt := rtt',
          min_rtt_sample := minRtt,
          karn := { x.incarnation.karn with active := kact },
          congestion := TcpEffect.hyAcked x.incarnation.congestion x.incarnation.send.una
            x.incarnation.send.max pass rs,
          cold_mask := m,
          retrans := { x.incarnation.retrans with
            una_since := x.now, probe_since := seq.FAR, retransmissions := 0#u8, r1_advised := false } } } ∧
    (m.val &&& conn.COLD_DEFERRED.val) = (x.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    (m.val &&& conn.COLD_IW.val) = conn.COLD_IW.val ∧
    w.val = min seq.FAR.val (min x.incarnation.timers.persist.val
      (min x.incarnation.timers.time_wait.val
        (min x.incarnation.timers.ack.val x.incarnation.timers.idle.val))) ∧
    let y : conn.Conn B E := { x with incarnation := { x.incarnation with
      rtt := rtt',
      min_rtt_sample := minRtt,
      karn := { x.incarnation.karn with active := kact },
      congestion := TcpEffect.hyAcked x.incarnation.congestion x.incarnation.send.una
        x.incarnation.send.max pass rs,
      cold_mask := m,
      retrans := { x.incarnation.retrans with
        una_since := x.now, probe_since := seq.FAR, retransmissions := 0#u8, r1_advised := false },
      timers := { x.incarnation.timers with retransmit := seq.FAR, wake := w } } }
    match x.incarnation.idle with
    | .Off => r = y
    | .On => alive.Conn.arm_idle bR bM eR eM y = ok r

theorem syn_acked_shape {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (seg : arrive.Seg) (r : conn.Conn B E)
    (hmax : x.incarnation.send.max.val ≤ x.incarnation.send.una.val)
    (h : arrive.Conn.syn_acked bR bM eR eM x seg = ok r) : SynAckedShape bR bM eR eM x seg r := by
  unfold arrive.Conn.syn_acked at h
  obtain ⟨t, ht, h⟩ := bind_ok_inv h
  obtain ⟨s1, hs1, h⟩ := bind_ok_inv h
  have hs1' := hs1
  have ⟨rtt', minRtt, kact, pass, rs, hs1run, hkact⟩ :=
    TcpLayerArriveSample.sample_from_ack_row bR bM eR eM _ s1 seg.stamps x.incarnation.send.una hs1
  have hkk : kact = true →
      x.incarnation.karn.active = true ∧ x.incarnation.send.una.val < x.incarnation.karn.seq.val :=
    fun hk => ⟨(hkact.mp hk).1, (hkact.mp hk).2⟩
  subst hs1run
  simp only [lift, bind_ok] at h
  obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
  obtain ⟨m, hm, hmd, hmiw⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_stored_bits bR bM eR eM _
  rw [hm] at hs2
  obtain rfl := ok_inj hs2
  have hge : x.incarnation.send.una ≥ x.incarnation.send.max := hmax
  obtain ⟨s3, hs3, h⟩ := bind_ok_inv h
  simp only [hge, ↓reduceIte] at hs3
  obtain ⟨w, hw, hwv⟩ := TcpLayerTopHandshakeSynSentSpecs.set_retransmit_spec bR bM eR eM _ seq.FAR
  rw [hw] at hs3
  obtain rfl := ok_inj hs3
  refine ⟨t, rtt', minRtt, kact, pass, rs, m, w, ht, hkk, hs1', hm, hmd.trans (or_iw_deferred _), hmiw.trans (or_iw_iw _),
    hwv, ?_⟩
  simp only [TcpLayerIdleOn.idle_on_eq, TcpLayerIdleOn.idleOn] at h
  cases hi : x.incarnation.idle <;> rw [hi] at h <;>
    simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at h <;> dsimp only
  · rw [hi]; exact (ok_inj h).symm
  · rw [hi]; exact h

#print axioms syn_acked_shape

/-- The row a SYN-SENT `<SYN,ACK>` with an acceptable ACK leaves before its
text, against the SYN-SENT row `c`: every field but the receive side
(`recv`, `recv_buffer`, `early`, `recv_cold.consumed`), which
`synAck_offered_facts` and the text step give. `ours`, `smss`, `cg`, `rtt`
and `kact` are the receive MSS, the send MSS, the opened congestion state,
the estimator after the ACK's sample and Karn's flag after it. -/
structure SynAckRowFacts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack : fictionet_proto_tcp.segment.Permitted) (seg : arrive.Seg) (shift : U8)
    (ack irs nxt : U64) (ours smss : U64) (cg : congestion.Congestion)
    (rtt : fictionet_core.rtt.Tcp) (kact : Bool) (row : conn.Conn B E) : Prop where
  receive_mss : arrive.Conn.receive_mss bR bM eR eM c = ok ours
  send_mss : arrive.Conn.send_mss_for bR bM eR eM c mss seg.stamps.isSome = ok smss
  /-- SYN-SENT takes the segment only with a nonzero send MSS (arrive.rs `arrive_syn_sent`). -/
  send_room : smss ≠ 0#u64
  opened : congestion.Congestion.opened smss c.incarnation.send.iss (repairOf sack) = ok cg
  state : row.incarnation.state = .Established
  send : row.incarnation.send = { c.incarnation.send with
    una := ack,
    next := (if c.incarnation.send.next < ack then ack else c.incarnation.send.next),
    window := core.convert.num.FromU64U16.from seg.window,
    wl1 := irs,
    wl2 := ack,
    max_window := core.convert.num.FromU64U16.from seg.window,
    taken := core.convert.num.FromU64U16.from seg.window,
    edge := core.num.U64.saturating_add ack (core.convert.num.FromU64U16.from seg.window) }
  has_rx_ack_window : row.incarnation.has_rx_ack_window = true
  last_rx_ack_window : row.incarnation.last_rx_ack_window = seg.window
  last_ack_sent : row.incarnation.last_ack_sent = nxt
  agreed : row.incarnation.agreed = TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
    { c.incarnation.agreed with
      send_mss := smss,
      receive_mss := ours,
      send_shift := (agreeWs ws shift).1,
      receive_shift := (agreeWs ws shift).2.1,
      stamps := if stampedBy c seg then .On else .Off,
      scaling := (agreeWs ws shift).2.2,
      sack := sackOf sack }
    c.incarnation.ecn.enabled seg.flags
  ts_recent : row.incarnation.ts_recent =
    (if stampedBy c seg then (seg.stamps.map Prod.fst).getD c.incarnation.ts_recent
     else c.incarnation.ts_recent)
  ts_recent_at : row.incarnation.recv_cold.ts_recent_at =
    (if stampedBy c seg then c.now else c.incarnation.recv_cold.ts_recent_at)
  recv_cold_rest : { row.incarnation.recv_cold with
      consumed := c.incarnation.recv_cold.consumed,
      ts_recent_at := c.incarnation.recv_cold.ts_recent_at } = c.incarnation.recv_cold
  /-- The opened congestion state, with HyStart++'s state as the ACK's RTT
  sample leaves it (`hyAcked`, RFC 9406 section 4.2); `ssthresh` stays at its
  initial value because CSS has not begun. -/
  congestion : row.incarnation.congestion =
    { (match c.incarnation.congestion.recovery with
       | .Timeout => { cg with cwnd := smss }
       | _ => cg) with
      hystart := row.incarnation.congestion.hystart }
  karn : row.incarnation.karn = { c.incarnation.karn with active := kact }
  /-- Karn's marker stays on only when it was on and is past SEG.ACK
  (`sample_from_ack` clears it once SEG.ACK reaches it). -/
  karn_kept : kact = true →
    c.incarnation.karn.active = true ∧ ack.val < c.incarnation.karn.seq.val
  rtt : row.incarnation.rtt = rtt
  rtt_bounded : (RttProofs.tcp row.incarnation.rtt).Bounded
  retrans : row.incarnation.retrans = { c.incarnation.retrans with
    una_since := c.now, probe_since := seq.FAR, retransmissions := 0#u8, r1_advised := false }
  retransmit : row.incarnation.timers.retransmit = seq.FAR
  /-- Text or a FIN queued before the handshake that the window does not let out starts the persist
  timer (`start_wait`). -/
  persist : TcpLayerTopInv.PersistWaited c row
  time_wait : row.incarnation.timers.time_wait = c.incarnation.timers.time_wait
  ack_timer : row.incarnation.timers.ack = c.incarnation.timers.ack
  wake : row.incarnation.timers.wake.val = min seq.FAR.val (min row.incarnation.timers.persist.val
    (min row.incarnation.timers.time_wait.val
      (min row.incarnation.timers.ack.val row.incarnation.timers.idle.val)))
  /-- `heard` forgot the last keep-alive. -/
  last_keep_alive : row.incarnation.last_keep_alive = seq.FAR
  idle_off : c.incarnation.idle = .Off →
    row.incarnation.last_heard = c.incarnation.last_heard ∧
    row.incarnation.probes_unanswered = c.incarnation.probes_unanswered ∧
    row.incarnation.keep_alive_owed = c.incarnation.keep_alive_owed ∧
    row.incarnation.keep_alive_from = c.incarnation.keep_alive_from ∧
    row.incarnation.keep_alive_at = c.incarnation.keep_alive_at ∧
    row.incarnation.user_timeout_at = c.incarnation.user_timeout_at ∧
    row.incarnation.timers.idle = c.incarnation.timers.idle
  idle_on : c.incarnation.idle = .On →
    row.incarnation.last_heard = c.now ∧
    row.incarnation.probes_unanswered = 0#u8 ∧
    row.incarnation.keep_alive_owed = .No ∧
    row.incarnation.keep_alive_from = c.now ∧
    row.incarnation.timers.idle.val =
      min row.incarnation.keep_alive_at.val row.incarnation.user_timeout_at.val ∧
    row.incarnation.keep_alive_at.val = keepAliveDeadline row ∧
    ((row.incarnation.probe_answered = .Yes →
        row.incarnation.send.iss.val ≤ row.incarnation.send.una.val) →
      row.incarnation.user_timeout_at.val = userTimeoutDeadline row)
  cold_deferred : (row.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val)
  cold_iw : (row.incarnation.cold_mask.val &&& conn.COLD_IW.val) = conn.COLD_IW.val
  cold_limited : (row.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val) =
    (c.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val)
  ack_owed : row.incarnation.ack_owed = true
  owes : row.owes = true
  changed : row.changed = true
  now : row.now = c.now
  settings : row.settings = c.settings
  bound : row.bound = c.bound
  listener_port : row.listener_port = c.listener_port
  generation : row.generation = c.generation
  reset : row.reset = c.reset
  reports : row.reports = c.reports
  reopen : row.reopen = c.reopen
  sacked : row.sacked = c.sacked
  send_buffer : row.send_buffer = c.send_buffer
  ends : row.incarnation.ends = c.incarnation.ends
  tx_base_sum : row.incarnation.tx_base_sum = c.incarnation.tx_base_sum
  tx_max_len : row.incarnation.tx_max_len = c.incarnation.tx_max_len
  opened_by : row.incarnation.opened = c.incarnation.opened
  isn : row.incarnation.isn = c.incarnation.isn
  probe_answered : row.incarnation.probe_answered = c.incarnation.probe_answered
  outstanding_since : row.incarnation.outstanding_since = c.incarnation.outstanding_since
  soft_error : row.incarnation.soft_error = c.incarnation.soft_error
  challenge : row.incarnation.challenge = c.incarnation.challenge
  ecn : row.incarnation.ecn = c.incarnation.ecn
  send_cold : row.incarnation.send_cold = c.incarnation.send_cold
  cc : row.incarnation.cc = c.incarnation.cc
  tw_at_far : row.incarnation.tw_at_far = c.incarnation.tw_at_far
  rtt_config : row.incarnation.rtt_config = c.incarnation.rtt_config
  next_rtt_config : row.next_rtt_config = c.next_rtt_config
  orphaned : row.orphaned = c.orphaned
  ended : row.incarnation.ended = c.incarnation.ended
  resend : row.incarnation.resend = c.incarnation.resend
  last_send : row.incarnation.last_send = c.incarnation.last_send
  idle : row.incarnation.idle = c.incarnation.idle
  /-- The flight table is untouched: no step of the SYN,ACK's arrival reads it. -/
  flight : row.flight = c.flight := by rfl
  /-- The ACK's RTT sample (`syn_acked`'s `sample_from_ack`, RFC 6298 section
  3, RFC 7323 section 4.1) runs on the row after `agree`: the estimator in its
  data phase, Timestamps as agreed, Karn's marker as `agree` leaves it, SND.UNA
  at SEG.ACK, the clock and the TSval offset as they were, and leaves the
  row's estimator. -/
  sample_run : ∃ (pre : conn.Conn B E) (kact' : Bool),
    arrive.Conn.sample_from_ack bR bM eR eM pre seg.stamps ack =
      ok { pre with incarnation := { pre.incarnation with
        rtt := row.incarnation.rtt, min_rtt_sample := row.incarnation.min_rtt_sample,
        karn := { pre.incarnation.karn with active := kact' },
        congestion := row.incarnation.congestion } } ∧
    (∀ dr, fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dr → pre.incarnation.rtt = dr) ∧
    pre.incarnation.rtt_config = c.incarnation.rtt_config ∧
    pre.now = c.now ∧
    pre.incarnation.agreed.stamps = (if stampedBy c seg then .On else .Off) ∧
    pre.incarnation.karn.seq = c.incarnation.karn.seq ∧
    pre.incarnation.karn.sent_at = c.incarnation.karn.sent_at ∧
    pre.incarnation.karn.active = c.incarnation.karn.active ∧
    pre.incarnation.send_cold = c.incarnation.send_cold

/-- SACK repair on the newly established row follows the peer's SACK permission. -/
theorem SynAckRowFacts.repair_sack_sync {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c row : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg : congestion.Congestion}
    {rtt : fictionet_core.rtt.Tcp} {kact : Bool}
    (h : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cg rtt kact row) :
    row.congestion.repair = .Sack → row.agreed.sack = .On := by
  have mode : row.congestion.repair = cg.repair := by
    change row.incarnation.congestion.repair = _
    rw [h.congestion]
    cases c.incarnation.congestion.recovery <;> rfl
  have agreed : row.agreed.sack = sackOf sack := by
    change row.incarnation.agreed.sack = _
    rw [h.agreed]
    unfold TcpLayerTopHandshakeSynSentEstRow.synAckAgreed
    exact (apply_ite conn.Agreed.sack _ _ _).trans (ite_self _)
  rw [mode, agreed, (TcpLayerNewReno.opened_rfc _ _ _ _ h.opened).2]
  cases sack <;> simp [repairOf, sackOf]

private theorem opened_hystart {mss iss : U64} {rep : congestion.Repair} {cg : congestion.Congestion}
    (h : congestion.Congestion.opened mss iss rep = ok cg) :
    cg.hystart = congestion.HyStart.INITIAL := by
  obtain ⟨_, -, rfl⟩ := TcpEffect.Congestion.opened_state h
  rfl

private theorem hyAcked_of_initial_hystart {c : congestion.Congestion} (ack next : U64) (pass : Bool) (r : Option U64)
    (hinit : c.hystart = congestion.HyStart.INITIAL) :
    TcpEffect.hyAcked c ack next pass r = { c with hystart := (TcpEffect.hyAcked c ack next pass r).hystart } := by
  cases pass with
  | false => rfl
  | true =>
    have fr := (TcpEffect.hyAcked_frame c ack next true r).1
    have hr : (TcpEffect.Congestion.hyRound c ack next).ssthresh = c.ssthresh := by
      unfold TcpEffect.Congestion.hyRound
      split
      · rfl
      · have hno : (c.hystart.css_baseline_min_rtt != congestion.NO_RTT) = false := by
          rw [hinit, congestion.HyStart.INITIAL_eq]; simp
        simp only [hno, Bool.false_eq_true, ↓reduceIte]
    have hs : (TcpEffect.hyAcked c ack next true r).ssthresh = c.ssthresh := by
      cases r with
      | none => exact hr
      | some e =>
        show (TcpEffect.Congestion.hySampled (TcpEffect.Congestion.hyRound c ack next) e).ssthresh = c.ssthresh
        rw [TcpEffect.Congestion.hySampled_frame]; exact hr
    rw [hs] at fr
    exact fr

theorem agreeTs_stamps {B E : Type} (offer : Bool) (x : conn.Conn B E)
    (stamps : Option (U32 × U32)) :
    (agreeTs offer x stamps).2.1 =
      (if (offer && stamps.isSome) then .On else .Off) := by
  unfold agreeTs
  cases offer <;> cases stamps <;> rfl

theorem agreeTs_ts {B E : Type} (offer : Bool) (x : conn.Conn B E)
    (stamps : Option (U32 × U32)) :
    (agreeTs offer x stamps).1 =
      (if (offer && stamps.isSome)
       then (stamps.map Prod.fst).getD x.incarnation.ts_recent else x.incarnation.ts_recent) := by
  unfold agreeTs
  cases offer <;> cases stamps <;> rfl

theorem agreeTs_karn {B E : Type} (offer : Bool) (x : conn.Conn B E)
    (stamps : Option (U32 × U32)) (k : Bool) :
    { (agreeTs offer x stamps).2.2.1 with active := k } = { x.incarnation.karn with active := k } := by
  unfold agreeTs
  cases offer <;> cases stamps <;> rfl

theorem agreeTs_karn_active {B E : Type} (offer : Bool) (x : conn.Conn B E)
    (stamps : Option (U32 × U32)) :
    (agreeTs offer x stamps).2.2.1.active = x.incarnation.karn.active := by
  unfold agreeTs
  rcases stamps with _ | ⟨_, _⟩ <;> cases offer <;> rfl

/-- A row the SYN,ACK leaves with Timestamps agreed comes from a SYN-SENT row whose
SYN offered them (`agree`, RFC 7323 section 3.2). -/
theorem SynAckRowFacts.connSyn_of_stamps {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c : conn.Conn B E} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {shift : U8}
    {ack irs nxt ours smss : U64} {cg : congestion.Congestion}
    {rtt : fictionet_core.rtt.Tcp} {kact : Bool} {row : conn.Conn B E}
    (hf : SynAckRowFacts bR bM eR eM c mss ws sack seg shift ack irs nxt ours smss cg rtt kact row)
    (h : row.incarnation.agreed.stamps = .On) : TcpLayerUser.connSynTimestampOffer c = true := by
  rw [hf.agreed, synAckAgreed_stamps] at h
  cases hb : stampedBy c seg
  · simp only [hb] at h; cases h
  · unfold stampedBy at hb
    simp only [Bool.and_eq_true] at hb
    exact hb.1


theorem agreeTs_karn_seq {B E : Type} (offer : Bool) (x : conn.Conn B E)
    (stamps : Option (U32 × U32)) :
    (agreeTs offer x stamps).2.2.1.seq = x.incarnation.karn.seq := by
  unfold agreeTs
  rcases stamps with _ | ⟨_, _⟩ <;> cases offer <;> rfl

theorem agreeTs_karn_sent_at {B E : Type} (offer : Bool) (x : conn.Conn B E)
    (stamps : Option (U32 × U32)) :
    (agreeTs offer x stamps).2.2.1.sent_at = x.incarnation.karn.sent_at := by
  unfold agreeTs
  rcases stamps with _ | ⟨_, _⟩ <;> cases offer <;> rfl

theorem agreeTs_recent_at {B E : Type} (offer : Bool) (x : conn.Conn B E)
    (stamps : Option (U32 × U32)) :
    (agreeTs offer x stamps).2.2.2 =
      (if (offer && stamps.isSome)
       then { x.incarnation.recv_cold with ts_recent_at := x.now } else x.incarnation.recv_cold) := by
  unfold agreeTs
  cases offer <;> cases stamps <;> rfl

/-- The wake time after `start_wait`, the retransmission timer being off. -/
private theorem waited_wake {B E : Type} {before after : conn.Conn B E}
    (waited : TcpLayerTopInv.TimersWaited before after) (off : before.timers.retransmit = seq.FAR)
    (wake : before.timers.wake.val = min seq.FAR.val (min before.timers.persist.val
      (min before.timers.time_wait.val (min before.timers.ack.val before.timers.idle.val)))) :
    after.timers.wake.val = min seq.FAR.val (min after.timers.persist.val
      (min after.timers.time_wait.val (min after.timers.ack.val after.timers.idle.val))) := by
  have settled := waited.wake_eq (by rw [off, wake]; omega)
  rw [waited.retransmit, off] at settled
  omega

open TcpLayerTopHandshakeSynSentEstRow in
/-- `SynAckRowFacts` and `ColdMaskSound` of the row the steps of
`arrive_syn_sent_synAck_steps` leave before the segment's text, for a
SYN-SENT row whose SYN is the only octet sent (`SND.NXT <= ISS + 1`): the
acceptable ACK then acknowledges everything outstanding. -/
theorem synAck_offered_rowFacts {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (shift : U8) (ack : U64)
    {heardRow agreedRow masked acked offered : conn.Conn B E} {irs nxt ack1 next : U64}
    (hst : c.incarnation.state = .SynSent)
    (hmax1 : c.incarnation.send.max.val ≤ c.incarnation.send.iss.val + 1)
    (good : ((ack <= c.incarnation.send.iss) || (ack > c.incarnation.send.max)) = false)
    (shiftOk : shift.val ≤ 14)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.incarnation.rtt).Bounded)
    (lifted : seq.lift_seq c.send.una seg.ack = ok ack)
    (hheard : alive.Conn.heard bR bM eR eM { c with owes := true } c.now = ok heardRow)
    (hagree : arrive.Conn.agree bR bM eR eM
        { heardRow with
          incarnation :=
            { heardRow.incarnation with
              last_ack_sent := nxt,
              recv := { heardRow.incarnation.recv with
                next := nxt, edge := nxt, irs := irs, urgent := nxt },
              recv_cold := { heardRow.incarnation.recv_cold with consumed := nxt } } }
        mss ws seg.stamps sack_perm shift = ok agreedRow)
    (hmasked : conn.Conn.refresh_cold_mask bR bM eR eM
        { agreedRow with
          incarnation :=
            { agreedRow.incarnation with
              agreed := synAckAgreed agreedRow.incarnation.agreed
                agreedRow.incarnation.ecn.enabled seg.flags } } = ok masked)
    (hack1 : seq.lift_seq masked.incarnation.send.una seg.ack = ok ack1)
    (hnext : next = (if masked.incarnation.send.next < ack1 then ack1
      else masked.incarnation.send.next))
    (hacked : arrive.Conn.syn_acked bR bM eR eM
        { masked with
          incarnation :=
            { masked.incarnation with
              state := conn.State.Established,
              has_rx_ack_window := true,
              last_rx_ack_window := seg.window,
              send := { masked.incarnation.send with
                una := ack1,
                next := next,
                window := core.convert.num.FromU64U16.from seg.window,
                wl1 := masked.incarnation.recv.irs,
                wl2 := ack1,
                max_window := core.convert.num.FromU64U16.from seg.window,
                taken := core.convert.num.FromU64U16.from seg.window,
                edge := core.num.U64.saturating_add ack1 (core.convert.num.FromU64U16.from seg.window) } } } seg = ok acked)
    (hoffered : arrive.Conn.offer_window bR bM eR eM
        { acked with
            incarnation := { acked.incarnation with
              ack_owed := true, timers := TcpEffect.waitTimers acked },
            changed := true } =
        ok offered)
    (room : ∀ v, arrive.Conn.send_mss_for bR bM eR eM c mss seg.stamps.isSome = ok v → v ≠ 0#u64) :
    ∃ (ours smss : U64) (cg : congestion.Congestion) (rtt : fictionet_core.rtt.Tcp) (kact : Bool),
      SynAckRowFacts bR bM eR eM c mss ws sack_perm seg shift ack irs nxt ours smss cg rtt kact
        offered ∧
      ColdMaskSound offered := by
  have base := synAck_offered_facts bR bM eR eM c mss ws sack_perm seg shift ack shiftOk lifted
    hheard hagree hmasked hack1 hnext hacked hoffered
  obtain ⟨hackeq, -, b_st, b_send, -, b_ackow, b_ch, b_owes, b_hrx, b_lrx, b_agreed, -, -, -,
    b_ends, -, -, b_sbuf, b_gen, b_bound, b_reset, b_reports⟩ := base
  subst hackeq
  have b_listen : offered.listener_port = c.listener_port := by
    have h0 : TcpLayerOuter.Has c.bound c.listener_port none c.send_cold.iw_sent { c with owes := true } := ⟨rfl, rfl, fun _ h => (nomatch h), Or.inl rfl⟩
    have h1 : TcpLayerOuter.Has c.bound c.listener_port none c.send_cold.iw_sent heardRow :=
      (TcpLayerOuter.alive_Conn_heard_out bR bM eR eM _ _ h0).run _ hheard
    have h2 : TcpLayerOuter.Has c.bound c.listener_port none c.send_cold.iw_sent agreedRow := by
      refine (TcpLayerOuter.arrive_Conn_agree_out bR bM eR eM _ _ _ _ _ _ ?_).run _ hagree
      exact ⟨h1.1, h1.2⟩
    have h3 : TcpLayerOuter.Has c.bound c.listener_port none c.send_cold.iw_sent masked := by
      refine (TcpLayerOuter.conn_Conn_refresh_cold_mask_out bR bM eR eM _ ?_).run _ hmasked
      exact ⟨h2.1, h2.2⟩
    have h4 : TcpLayerOuter.Has c.bound c.listener_port none c.send_cold.iw_sent acked := by
      refine (TcpLayerOuter.arrive_Conn_syn_acked_out bR bM eR eM _ _ ?_).run _ hacked
      exact ⟨h3.1, h3.2⟩
    have h5 : TcpLayerOuter.Has c.bound c.listener_port none c.send_cold.iw_sent offered := by
      refine (TcpLayerOuter.arrive_Conn_offer_window_out bR bM eR eM _ ?_).run _ hoffered
      exact ⟨h4.1, h4.2⟩
    exact h5.2.1
  have hgt : c.incarnation.send.iss.val < ack1.val := by
    have := good
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
    exact Nat.lt_of_not_le this.1
  have hmaxack : c.incarnation.send.max.val ≤ ack1.val := by omega
  have hheardShape := heard_shape bR bM eR eM _ _ _ hheard
  have k0 := heard_kept bR bM eR eM _ _ _ hheard
  have hPst : ({ heardRow with
          incarnation :=
            { heardRow.incarnation with
              last_ack_sent := nxt,
              recv := { heardRow.incarnation.recv with
                next := nxt, edge := nxt, irs := irs, urgent := nxt },
              recv_cold := { heardRow.incarnation.recv_cold with consumed := nxt } } } :
        conn.Conn B E).incarnation.state = .SynSent := k0.state.trans hst
  have hoffH := heard_offer bR bM eR eM _ _ _ hheard
  obtain ⟨ours, smss, cg, m1, hours, hsmss, hcg, hAeq, hm1d, hm1l⟩ :=
    agree_synSent_shape bR bM eR eM _ mss ws seg.stamps sack_perm shift _
      (TcpLayerUser.connSynTimestampOffer c) hPst (by exact hoffH) hagree
  rw [hAeq] at hmasked b_agreed
  obtain ⟨m2, hm2, hm2d, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_stored_bits bR bM eR eM _
  have hm2l := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bR bM eR eM _ m2 hm2
  rw [hm2] at hmasked
  obtain rfl := ok_inj hmasked
  subst hnext
  have hXmax : heardRow.incarnation.send.max.val ≤ ack1.val := by
    rw [k0.send]; exact hmaxack
  obtain ⟨dataRtt, rtt', minRtt, kact, pass, rs, m, w, hbd, hkk, hsamp, hrefresh, hmd, hmiw, hw, hfinal⟩ :=
    syn_acked_shape bR bM eR eM _ seg _ hXmax hacked
  obtain ⟨edge, rfl⟩ := offer_window_shape bR bM eR eM _ _ hoffered
  have hsound := (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bR bM eR eM _ _ hrefresh).2
  have hml := (TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of bR bM eR eM _ m hrefresh).trans
    (or_iw_limited _)
  have hdata : (RttProofs.tcp dataRtt).Bounded := by
    obtain ⟨rtt1, hbd1, hbdv⟩ := ok_of_spec (RttProofs.tcp_begin_data_spec heardRow.incarnation.rtt)
    have hbd : fictionet_core.rtt.Tcp.begin_data heardRow.incarnation.rtt = ok dataRtt := hbd
    rw [hbd1] at hbd
    obtain rfl := ok_inj hbd
    rw [hbdv]
    have hrtt : heardRow.incarnation.rtt = c.incarnation.rtt :=
      (TcpLayerTopHandshakeSynSentEstRow.heard_rtt bR bM eR eM _ _ _ hheard).1
    rw [hrtt]
    exact RttSpec.FiniteTcp.beginData_bounded (RttProofs.tcp c.incarnation.rtt) hbnd
  have hvalidH : (RttProofs.config heardRow.incarnation.rtt_config).Valid := by
    rw [(TcpLayerTopHandshakeSynSentEstRow.heard_rtt bR bM eR eM _ _ _ hheard).2]; exact hvalid
  have hrtt2 : (RttProofs.tcp rtt').Bounded :=
    sample_from_ack_bounded bR bM eR eM _ _ _ _ (by exact hvalidH) (by exact hdata) hsamp
  have hdataC : ∀ dr, fictionet_core.rtt.Tcp.begin_data c.incarnation.rtt = ok dr → dataRtt = dr :=
    fun dr hdr => by
      have hb : fictionet_core.rtt.Tcp.begin_data heardRow.incarnation.rtt = ok dataRtt := hbd
      rw [(TcpLayerTopHandshakeSynSentEstRow.heard_rtt bR bM eR eM _ _ _ hheard).1, hdr] at hb
      exact (ok_inj hb).symm
  have waited := TcpLayerTopInv.TimersWaited.of_waited acked
  cases hi : c.incarnation.idle with
  | Off =>
    have hH : heardRow = { c with owes := true, incarnation.last_keep_alive := seq.FAR } := by
      unfold HeardShape at hheardShape
      simp only [hi] at hheardShape
      exact hheardShape.trans (by rw [← hi])
    subst hH
    simp only [hi] at hfinal
    subst hfinal
    refine ⟨ours, smss, cg, rtt', kact,
      { receive_mss := by rw [TcpEffect.receive_mss_eq] at hours ⊢; exact hours
        send_mss := by rw [TcpEffect.send_mss_for_eq] at hsmss ⊢; exact hsmss
        send_room := room smss (by rw [TcpEffect.send_mss_for_eq] at hsmss ⊢; exact hsmss)
        opened := hcg
        state := b_st
        send := b_send
        has_rx_ack_window := b_hrx
        last_rx_ack_window := b_lrx
        last_ack_sent := rfl
        agreed := by rw [b_agreed, agreeTs_stamps]; rfl
        ts_recent := by dsimp only; rw [agreeTs_ts]; rfl
        ts_recent_at := by
          dsimp only; rw [agreeTs_recent_at]; unfold stampedBy
          cases (TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome) <;> rfl
        recv_cold_rest := by
          dsimp only; rw [agreeTs_recent_at]
          cases (TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome) <;> rfl
        congestion := hyAcked_of_initial_hystart _ _ pass rs (by
          have hinit := opened_hystart hcg
          cases c.incarnation.congestion.recovery <;> exact hinit)
        karn := by dsimp only; exact agreeTs_karn _ _ _ _
        karn_kept := fun hk => by
          obtain ⟨h1, h2⟩ := hkk hk
          simp only [agreeTs_karn_active, agreeTs_karn_seq] at h1 h2
          exact ⟨h1, h2⟩
        rtt := rfl
        rtt_bounded := hrtt2
        retrans := rfl
        retransmit := waited.retransmit
        persist := waited.persist.frame rfl rfl rfl rfl rfl rfl rfl
        time_wait := waited.time_wait
        ack_timer := waited.ack
        cold_deferred := hmd.trans (hm2d.trans hm1d)
        cold_limited := hml.trans (hm2l.trans hm1l)
        cold_iw := hmiw
        ack_owed := b_ackow
        owes := b_owes
        changed := b_ch
        now := rfl
        settings := rfl
        bound := b_bound
        listener_port := b_listen
        generation := b_gen
        reset := b_reset
        reports := b_reports
        reopen := rfl
        sacked := rfl
        send_buffer := b_sbuf
        ends := b_ends
        tx_base_sum := rfl
        tx_max_len := rfl
        opened_by := rfl
        isn := rfl
        probe_answered := rfl
        outstanding_since := rfl
        soft_error := rfl
        challenge := rfl
        ecn := rfl
        send_cold := rfl
        cc := rfl
        tw_at_far := rfl
        rtt_config := rfl
        next_rtt_config := rfl
        orphaned := rfl
        ended := rfl
        resend := rfl
        last_send := rfl
        idle := hi.symm
        last_keep_alive := rfl
        wake := by
          have woken := waited_wake waited (by rfl) (by exact hw)
          exact woken
        idle_off := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, waited.idle⟩
        idle_on := fun h => by rw [hi] at h; cases h
        sample_run := ⟨_, kact, hsamp, hdataC, by rfl, by rfl,
          by unfold stampedBy; simp only [synAckAgreed_stamps, agreeTs_stamps],
          agreeTs_karn_seq _ _ _, agreeTs_karn_sent_at _ _ _, agreeTs_karn_active _ _ _, rfl⟩ },
          hsound⟩
  | On =>
    have hH := hheardShape
    unfold HeardShape at hH
    simp only [hi] at hH
    obtain ⟨ka0, ut0, idle0, w0, rfl, -, -, -, -⟩ := arm_idle_result bR bM eR eM _ _ hH
    simp only at hfinal
    obtain ⟨ka, ut, idle1, w1, rfl, hidle1, hw1, hka, hut⟩ := arm_idle_result bR bM eR eM _ _ hfinal
    refine ⟨ours, smss, cg, rtt', kact,
      { receive_mss := by rw [TcpEffect.receive_mss_eq] at hours ⊢; exact hours
        send_mss := by rw [TcpEffect.send_mss_for_eq] at hsmss ⊢; exact hsmss
        send_room := room smss (by rw [TcpEffect.send_mss_for_eq] at hsmss ⊢; exact hsmss)
        opened := hcg
        state := b_st
        send := b_send
        has_rx_ack_window := b_hrx
        last_rx_ack_window := b_lrx
        last_ack_sent := rfl
        agreed := by rw [b_agreed, agreeTs_stamps]; rfl
        ts_recent := by dsimp only; rw [agreeTs_ts]; rfl
        ts_recent_at := by
          dsimp only; rw [agreeTs_recent_at]; unfold stampedBy
          cases (TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome) <;> rfl
        recv_cold_rest := by
          dsimp only; rw [agreeTs_recent_at]
          cases (TcpLayerUser.connSynTimestampOffer c && seg.stamps.isSome) <;> rfl
        congestion := hyAcked_of_initial_hystart _ _ pass rs (by
          have hinit := opened_hystart hcg
          cases c.incarnation.congestion.recovery <;> exact hinit)
        karn := by dsimp only; exact agreeTs_karn _ _ _ _
        karn_kept := fun hk => by
          obtain ⟨h1, h2⟩ := hkk hk
          simp only [agreeTs_karn_active, agreeTs_karn_seq] at h1 h2
          exact ⟨h1, h2⟩
        rtt := rfl
        rtt_bounded := hrtt2
        retrans := rfl
        retransmit := waited.retransmit
        persist := waited.persist.frame rfl rfl rfl rfl rfl rfl rfl
        time_wait := waited.time_wait
        ack_timer := waited.ack
        cold_deferred := hmd.trans (hm2d.trans hm1d)
        cold_limited := hml.trans (hm2l.trans hm1l)
        cold_iw := hmiw
        ack_owed := b_ackow
        owes := b_owes
        changed := b_ch
        now := rfl
        settings := rfl
        bound := b_bound
        listener_port := b_listen
        generation := b_gen
        reset := b_reset
        reports := b_reports
        reopen := rfl
        sacked := rfl
        send_buffer := b_sbuf
        ends := b_ends
        tx_base_sum := rfl
        tx_max_len := rfl
        opened_by := rfl
        isn := rfl
        probe_answered := rfl
        outstanding_since := rfl
        soft_error := rfl
        challenge := rfl
        ecn := rfl
        send_cold := rfl
        cc := rfl
        tw_at_far := rfl
        rtt_config := rfl
        next_rtt_config := rfl
        orphaned := rfl
        ended := rfl
        resend := rfl
        last_send := rfl
        idle := hi.symm
        last_keep_alive := rfl
        wake := by
          have woken := waited_wake waited (by rfl) (by exact hw1)
          exact woken
        idle_off := fun h => by rw [hi] at h; cases h
        idle_on := fun _ => ⟨rfl, rfl, rfl, rfl, (congrArg UScalar.val waited.idle).trans hidle1, hka, hut⟩
        sample_run := ⟨_, kact, hsamp, hdataC, by rfl, by rfl,
          by unfold stampedBy; simp only [synAckAgreed_stamps, agreeTs_stamps],
          agreeTs_karn_seq _ _ _, agreeTs_karn_sent_at _ _ _, agreeTs_karn_active _ _ _, rfl⟩ },
          hsound⟩

#print axioms synAck_offered_rowFacts

end TcpLayerTopHandshakeSynSentEstFacts
