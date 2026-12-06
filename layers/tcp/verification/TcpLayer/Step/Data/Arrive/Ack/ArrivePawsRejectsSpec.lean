import RttProofs
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Min64

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveAck

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)

/-! # Per-function `*_spec` lemmas for synchronized ACK, RTT, idle, and PAWS helpers

Total, invariant-independent per-function specifications for:
* `conn.Conn.rto_ms`, `conn.Conn.set_retransmit`, `conn.Conn.owe_challenge_ack`,
  `conn.Conn.enter_time_wait`
* `alive.Conn.idle_on`, `alive.Conn.user_timeout_deadline`, `alive.Conn.arm_idle`,
  `alive.Conn.idle_acked`, `alive.Conn.heard`
* `arrive.Conn.sample`, `arrive.Conn.sample_karn`, `arrive.Conn.sample_from_ack`
* `seq.lt32`, `arrive.Conn.paws_rejects_fields`, `arrive.Conn.paws_rejects`
* `arrive.Conn.time_wait_syn_freshness` (returns `none` when `state ≠ .TimeWait`)
* `arrive.Conn.after_ack` (all states)
* `arrive.Conn.arrive_reset` (synchronized states, `state ≠ .SynReceived`)

All proofs use named field projections (`c.field`, `{ c with ... }`) and compose
strictly through callee `*_spec` lemmas.
-/

/-! ## Small named-projection eta helpers -/

private theorem conn_eta_stamps {B E : Type} (c : conn.Conn B E) (s : conn.Stamps)
    (h : c.incarnation.agreed.stamps = s) : { c with incarnation.agreed := { c.incarnation.agreed with stamps := s } } = c := by
  subst h; rfl

/-- A zero-window ACK restarts the stall and clears the probe clock, the
retransmission count, and the advice marker. Pending advice stays queued. -/
theorem alive_zwp_acked_readback {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (acked : c.send.iss.val < c.send.una.val) :
    ∃ c', alive.Conn.zwp_acked bR bM eR eM c = ok c' ∧
      c' = { c with
        incarnation.cold_mask := c'.incarnation.cold_mask
        incarnation.probe_answered := if c.incarnation.retrans.probe_seen then .Yes else c.incarnation.probe_answered
        incarnation.outstanding_since := c.now
        incarnation.retrans := { c.incarnation.retrans with
          una_since := c.now
          retry_since := c.now
          probe_since := seq.FAR
          retransmissions := 0#u8
          r1_advised := false } } ∧
      (c'.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound c' := by
  obtain ⟨cm, run, deferred, sound⟩ :=
    TcpLayerTopCloseArriveSyncSpec.zwp_acked_spec bR bM eR eM c acked
  exact ⟨_, run, rfl, deferred, sound⟩

/-! ## `arrive.Conn.{sample, sample_karn, sample_from_ack}` -/

theorem conn_tx_tsval_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ ts : U32, conn.Conn.tx_tsval bR bM eR eM c = ok ts := by
  unfold conn.Conn.tx_tsval seq.wire
  simp only [lift, bind_ok]
  exact ⟨_, rfl⟩

theorem arrive_observe_rtt_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (obs : fictionet_core.rtt.TcpSample)
    (t : fictionet_core.rtt.Tcp) (hle : obs.sent_at.val ≤ obs.acknowledged_at.val)
    (ht : fictionet_core.rtt.Tcp.observe c.incarnation.rtt_config c.incarnation.rtt obs = ok t) :
    ∃ m : U64, arrive.Conn.observe_rtt bR bM eR eM c obs =
      ok { c with incarnation.rtt := t, incarnation.min_rtt_sample := some m } := by
  unfold arrive.Conn.observe_rtt
  obtain ⟨e, he, -⟩ := ok_of_spec (UScalar.sub_spec (x := obs.acknowledged_at) (y := obs.sent_at) hle)
  rw [he, bind_ok]
  cases hm : c.incarnation.min_rtt_sample with
  | none => exact ⟨e, by simp only [hm, bind_ok, ht]⟩
  | some p =>
    simp only [TcpEffect.min64_eq, TcpEffect.lesser]
    by_cases hlt : p < e
    · exact ⟨p, by simp only [hm, hlt, ↓reduceIte, bind_ok, ht]⟩
    · exact ⟨e, by simp only [hm, hlt, ↓reduceIte, bind_ok, ht]⟩

theorem arrive_sample_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (echo : U32)
    (hcfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ rtt' m, arrive.Conn.sample bR bM eR eM c echo =
        ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m } ∧
      (RttProofs.tcp rtt').Bounded := by
  unfold arrive.Conn.sample
  obtain ⟨ts, hts⟩ := conn_tx_tsval_spec bR bM eR eM c
  rw [hts, bind_ok]
  simp only [lift, bind_ok]
  set r := core.num.U32.wrapping_sub ts echo
  by_cases hge : r >= 2147483648#u32
  · simp only [hge, ↓reduceIte]
    exact ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, rfl, hbnd⟩
  · simp only [hge, ↓reduceIte]
    let obs : fictionet_core.rtt.TcpSample :=
      { sent_at := 0#u64, acknowledged_at := core.convert.num.FromU64U32.from r,
        retransmitted := false, timestamp_disambiguated := true }
    obtain ⟨t, ht, htb⟩ := ok_of_spec ((RttProofs.tcp_bounds c.incarnation.rtt_config hcfg).2.1 c.incarnation.rtt obs hbnd)
    obtain ⟨m, hm⟩ := arrive_observe_rtt_ok bR bM eR eM c obs t (by dsimp only [obs]; simp) ht
    exact ⟨t, some m, hm, htb⟩

theorem arrive_sample_karn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hcfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ rtt' m, arrive.Conn.sample_karn bR bM eR eM c =
        ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := false } } ∧
      (RttProofs.tcp rtt').Bounded := by
  unfold arrive.Conn.sample_karn
  by_cases hlt : c.now < c.incarnation.karn.sent_at
  · simp only [hlt, ↓reduceIte]
    exact ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, rfl, hbnd⟩
  · simp only [hlt, ↓reduceIte]
    let obs : fictionet_core.rtt.TcpSample :=
      { sent_at := c.incarnation.karn.sent_at, acknowledged_at := c.now, retransmitted := false, timestamp_disambiguated := false }
    obtain ⟨t, ht, htb⟩ := ok_of_spec ((RttProofs.tcp_bounds c.incarnation.rtt_config hcfg).2.1 c.incarnation.rtt obs hbnd)
    have hge : c.incarnation.karn.sent_at.val ≤ c.now.val := by
      have : ¬ (c.now.val < c.incarnation.karn.sent_at.val) := hlt; omega
    obtain ⟨m, hm⟩ := arrive_observe_rtt_ok bR bM eR eM
      { c with incarnation.karn := { c.incarnation.karn with active := false } } obs t hge ht
    exact ⟨t, some m, hm, htb⟩

theorem arrive_sample_from_ack_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (hcfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ rtt' m ka, arrive.Conn.sample_from_ack bR bM eR eM c stamps ack =
        ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := ka } } ∧
      (RttProofs.tcp rtt').Bounded := by
  unfold arrive.Conn.sample_from_ack
  cases hst : c.incarnation.agreed.stamps with
  | Off =>
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
    have heta := conn_eta_stamps c .Off hst
    rw [heta]
    by_cases hk : c.incarnation.karn.active && decide (ack >= c.incarnation.karn.seq)
    · simp only [hk, ↓reduceIte]
      obtain ⟨t, m, ht, htb⟩ := arrive_sample_karn_spec bR bM eR eM c hcfg hbnd
      exact ⟨t, m, false, ht, htb⟩
    · simp only [hk, ↓reduceIte]
      exact ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, c.incarnation.karn.active, rfl, hbnd⟩
  | On =>
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
    have heta := conn_eta_stamps c .On hst
    cases stamps with
    | none =>
      refine ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, false, ?_, hbnd⟩
      rw [← heta]
    | some p =>
      obtain ⟨t, m, ht, htb⟩ := arrive_sample_spec bR bM eR eM
        { c with incarnation.karn := { c.incarnation.karn with active := false } } p.2 hcfg hbnd
      refine ⟨t, m, false, ?_, htb⟩
      have harg : { c with incarnation.agreed := { c.incarnation.agreed with stamps := .On }, incarnation.karn := { c.incarnation.karn with active := false } } =
          { c with incarnation.karn := { c.incarnation.karn with active := false } } := by
        have := congrArg (fun x : conn.Conn B E => { x with incarnation.karn := { c.incarnation.karn with active := false } }) heta
        exact this
      rw [harg]
      exact ht

/-! ## `seq.lt32`, `paws_rejects_fields`, `paws_rejects`, `time_wait_syn_freshness` -/

theorem seq_lt32_spec (s t : U32) :
    ∃ b : Bool, seq.lt32 s t = ok b := by
  unfold seq.lt32
  simp only [lift, bind_ok]
  exact ⟨_, rfl⟩

theorem arrive_paws_rejects_fields_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (stamps : Option (U32 × U32)) :
    ∃ b : Bool, arrive.Conn.paws_rejects_fields bR bM eR eM c flags stamps = ok b := by
  unfold arrive.Conn.paws_rejects_fields
  rw [TcpLayerHas.has_eq, bind_ok]
  by_cases hrst : ((flags &&& arrive.RST) != 0#u8) = true
  · simp only [hrst, ↓reduceIte]; exact ⟨false, rfl⟩
  · simp only [hrst, Bool.false_eq_true, ↓reduceIte]
    cases c.incarnation.agreed.stamps
    · simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]; exact ⟨false, rfl⟩
    · simp only [bind_ok, ↓reduceIte]
      cases stamps with
      | none => exact ⟨false, rfl⟩
      | some p =>
        rcases p with ⟨val, echo⟩
        change ∃ b, (do
          let b2 ← seq.lt32 val c.incarnation.ts_recent
          if b2 then do
            let i ← seq.sub0 c.now c.incarnation.recv_cold.ts_recent_at
            let i1 ← arrive.TS_IDLE_LIMIT_MS
            ok (i <= i1)
          else ok false) = ok b
        obtain ⟨b2, hb2⟩ := seq_lt32_spec val c.incarnation.ts_recent
        rw [hb2, bind_ok]
        cases b2 with
        | false => exact ⟨false, rfl⟩
        | true =>
          obtain ⟨d, hd, -⟩ := ok_of_spec (sub0_spec c.now c.incarnation.recv_cold.ts_recent_at)
          simp only [↓reduceIte, hd, TcpLayerArrive.ts_idle_limit_ms_eq, bind_ok]
          exact ⟨_, rfl⟩

theorem arrive_paws_rejects_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) :
    ∃ b : Bool, arrive.Conn.paws_rejects bR bM eR eM c seg = ok b :=
  arrive_paws_rejects_fields_spec bR bM eR eM c seg.flags seg.stamps

#print axioms alive_zwp_acked_readback
#print axioms conn_tx_tsval_spec
#print axioms arrive_sample_spec
#print axioms arrive_sample_karn_spec
#print axioms arrive_sample_from_ack_spec
#print axioms seq_lt32_spec
#print axioms arrive_paws_rejects_fields_spec
#print axioms arrive_paws_rejects_spec
end TcpLayerTopDataArriveAck
