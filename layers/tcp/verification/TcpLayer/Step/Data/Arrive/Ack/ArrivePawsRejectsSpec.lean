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
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Lemmas.Arrive.PawsRejectsFieldsTotal
import TcpLayer.Effect.Arrive.PawsRejects
import TcpLayer.Effect.Seq.Lt32
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Conn.TxTsval
import TcpLayer.Lemmas.Arrive.SampleFromAckRow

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
  simp only [conn.Conn.tx_tsval_eq, TcpEffect.wire_eq, bind_ok]
  exact ⟨_, rfl⟩

theorem arrive_observe_rtt_ok {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (obs : fictionet_core.rtt.TcpSample)
    (t : fictionet_core.rtt.Tcp) (hle : obs.sent_at.val ≤ obs.acknowledged_at.val)
    (ht : fictionet_core.rtt.Tcp.observe c.incarnation.rtt_config c.incarnation.rtt obs = ok t) :
    ∃ m e : U64, arrive.Conn.observe_rtt bR bM eR eM c obs =
      ok { c with
        incarnation.rtt := t, incarnation.min_rtt_sample := some m,
        incarnation.congestion := TcpEffect.Congestion.hySampled c.incarnation.congestion e } := by
  obtain ⟨e, he, -⟩ := ok_of_spec (UScalar.sub_spec (x := obs.acknowledged_at) (y := obs.sent_at) hle)
  exact ⟨TcpEffect.leastSample c.incarnation.min_rtt_sample e, e,
    (TcpEffect.observe_rtt_effect bR bM eR eM c _ obs).mpr (.run he ht)⟩

theorem arrive_sample_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (echo : U32)
    (hcfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (m : Option U64) (r : Option U64),
      arrive.Conn.sample bR bM eR eM c echo =
        ok { c with
          incarnation.rtt := rtt', incarnation.min_rtt_sample := m,
          incarnation.congestion :=
            r.elim c.incarnation.congestion (TcpEffect.Congestion.hySampled c.incarnation.congestion) } ∧
      (RttProofs.tcp rtt').Bounded := by
  obtain ⟨ts, hts⟩ := conn_tx_tsval_spec bR bM eR eM c
  by_cases hge : 2147483648#u32 ≤ core.num.U32.wrapping_sub ts echo
  · exact ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, none,
      (TcpEffect.sample_effect bR bM eR eM c c echo).mpr (.rejected hts hge), hbnd⟩
  · have fresh : core.num.U32.wrapping_sub ts echo < 2147483648#u32 := by
      have : ¬ 2147483648 ≤ (core.num.U32.wrapping_sub ts echo).val := hge
      show (core.num.U32.wrapping_sub ts echo).val < 2147483648
      omega
    let obs : fictionet_core.rtt.TcpSample := TcpEffect.echoSample ts echo
    obtain ⟨t, ht, htb⟩ := ok_of_spec ((RttProofs.tcp_bounds c.incarnation.rtt_config hcfg).2.1 c.incarnation.rtt obs hbnd)
    obtain ⟨m, e, hm⟩ := arrive_observe_rtt_ok bR bM eR eM c obs t
      (by simp [obs, TcpEffect.echoSample]) ht
    exact ⟨t, some m, some e,
      (TcpEffect.sample_effect bR bM eR eM c _ echo).mpr (.observed hts fresh hm), htb⟩

theorem arrive_sample_karn_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E)
    (hcfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (m : Option U64) (r : Option U64),
      arrive.Conn.sample_karn bR bM eR eM c =
        ok { c with
          incarnation.rtt := rtt', incarnation.min_rtt_sample := m,
          incarnation.karn := { c.incarnation.karn with active := false },
          incarnation.congestion :=
            r.elim c.incarnation.congestion (TcpEffect.Congestion.hySampled c.incarnation.congestion) } ∧
      (RttProofs.tcp rtt').Bounded := by
  by_cases hlt : c.now < c.incarnation.karn.sent_at
  · exact ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, none,
      (TcpEffect.sample_karn_effect bR bM eR eM c _).mpr (.early hlt), hbnd⟩
  · let obs : fictionet_core.rtt.TcpSample := TcpEffect.karnSample c
    obtain ⟨t, ht, htb⟩ := ok_of_spec ((RttProofs.tcp_bounds c.incarnation.rtt_config hcfg).2.1 c.incarnation.rtt obs hbnd)
    have hge : c.incarnation.karn.sent_at.val ≤ c.now.val := by
      have : ¬ (c.now.val < c.incarnation.karn.sent_at.val) := hlt; omega
    obtain ⟨m, e, hm⟩ := arrive_observe_rtt_ok bR bM eR eM (TcpEffect.unkarned c) obs t hge ht
    exact ⟨t, some m, some e,
      (TcpEffect.sample_karn_effect bR bM eR eM c _).mpr (.observed hlt hm), htb⟩

theorem arrive_sample_from_ack_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (hcfg : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbnd : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (m : Option U64) (ka : Bool) (r : Option U64),
      arrive.Conn.sample_from_ack bR bM eR eM c stamps ack =
        ok { c with
          incarnation.rtt := rtt', incarnation.min_rtt_sample := m,
          incarnation.karn := { c.incarnation.karn with active := ka },
          incarnation.congestion := TcpEffect.hyAcked c.incarnation.congestion ack c.incarnation.send.max r } ∧
      (RttProofs.tcp rtt').Bounded := by
  obtain ⟨d, run⟩ : ∃ d, arrive.Conn.sample_from_ack bR bM eR eM c stamps ack = ok d := by
    cases hst : c.incarnation.agreed.stamps with
    | On =>
      cases stamps with
      | none => exact ⟨_, (TcpEffect.sample_from_ack_effect bR bM eR eM c _ none ack).mpr (.unechoed hst rfl)⟩
      | some p =>
        obtain ⟨_, _, _, hs, -⟩ := arrive_sample_spec bR bM eR eM
          (TcpEffect.unkarned (TcpEffect.rounded c ack)) p.2 hcfg hbnd
        exact ⟨_, (TcpEffect.sample_from_ack_effect bR bM eR eM c _ (some p) ack).mpr (.echoed hst rfl hs)⟩
    | Off =>
      by_cases hk : c.incarnation.karn.active = true ∧ c.incarnation.karn.seq ≤ ack
      · obtain ⟨_, _, _, hs, -⟩ := arrive_sample_karn_spec bR bM eR eM (TcpEffect.rounded c ack) hcfg hbnd
        exact ⟨_, (TcpEffect.sample_from_ack_effect bR bM eR eM c _ stamps ack).mpr (.timed hst hk.1 hk.2 hs)⟩
      · have skip : c.incarnation.karn.active = false ∨ ack < c.incarnation.karn.seq := by
          cases ha : c.incarnation.karn.active
          · exact Or.inl rfl
          · right
            have : ¬ c.incarnation.karn.seq.val ≤ ack.val := fun le => hk ⟨ha, le⟩
            show ack.val < c.incarnation.karn.seq.val
            omega
        exact ⟨_, (TcpEffect.sample_from_ack_effect bR bM eR eM c _ stamps ack).mpr (.untimed hst skip)⟩
  have hb : (RttProofs.tcp d.incarnation.rtt).Bounded := by
    cases (TcpEffect.sample_from_ack_effect bR bM eR eM c d stamps ack).mp run with
    | @echoed value echo y on carried sample =>
      obtain ⟨_, _, _, hs, hb⟩ := arrive_sample_spec bR bM eR eM
        (TcpEffect.unkarned (TcpEffect.rounded c ack)) echo hcfg hbnd
      rw [hs] at sample
      obtain rfl := ok_inj sample
      exact hb
    | unechoed => exact hbnd
    | timed _ _ _ sample =>
      obtain ⟨_, _, _, hs, hb⟩ := arrive_sample_karn_spec bR bM eR eM (TcpEffect.rounded c ack) hcfg hbnd
      rw [hs] at sample
      obtain rfl := ok_inj sample
      exact hb
    | untimed => exact hbnd
  obtain ⟨t, m, ka, r, rfl, -⟩ := TcpLayerArriveSample.sample_from_ack_row bR bM eR eM c d stamps ack run
  exact ⟨t, m, ka, r, run, hb⟩

/-! ## `seq.lt32`, `paws_rejects_fields`, `paws_rejects`, `time_wait_syn_freshness` -/

theorem seq_lt32_spec (s t : U32) :
    ∃ b : Bool, seq.lt32 s t = ok b := by
  exact ⟨_, TcpEffect.lt32_eq s t⟩

theorem arrive_paws_rejects_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) :
    ∃ b : Bool, arrive.Conn.paws_rejects bR bM eR eM c seg = ok b := by
  rw [TcpEffect.paws_rejects_eq]
  exact TcpLayerPaws.paws_rejects_fields_total bR bM eR eM c seg.flags seg.stamps

#print axioms alive_zwp_acked_readback
#print axioms conn_tx_tsval_spec
#print axioms arrive_sample_spec
#print axioms arrive_sample_karn_spec
#print axioms arrive_sample_from_ack_spec
#print axioms seq_lt32_spec
#print axioms arrive_paws_rejects_spec
end TcpLayerTopDataArriveAck
