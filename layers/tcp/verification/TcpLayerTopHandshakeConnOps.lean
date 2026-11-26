import TcpLayerTopHandshakeHostSpecs
import TcpLayerTopCloseArriveSpec

/-! # Phase 1 connection-operation `*_spec` lemmas

Total, exact `*_spec` lemmas for the connection-level operations used by Phase 1
(`Set`, `OpenActive`, `OpenPassive`, `Listen` → `accept_syn`, `SynSent` → `agree`,
and fast-path bypass for `SYN` segments):

* `quads_spec`, `pseudo_const_spec`, `max_segment_len_spec`
* `initial_window_spec`, `congestion_new_spec`, `congestion_opened_spec`
* `idle_on_spec`, `clamp_idle_ms_spec`, `SettingPreserves`, `apply_setting_spec`
* `start_sending_spec`, `window_offered_spec`, `offer_window_spec`, `agree_spec`
* `open_active_ok_spec`, `accept_syn_spec`
* `take_falls_to_general_of_syn`
-/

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

/-! ## Conversion & checksum-cache specs -/

theorem fromU64U16_val (x : U16) : (core.convert.num.FromU64U16.from x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem fromU64U32_val (x : U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.val
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem quads_spec (address : U128) :
    ∃ q : U64, fictionet_proto_tcp.segment.quads address = ok q ∧
      q.val ≤ 4 * (2 ^ 32 - 1) := by
  unfold fictionet_proto_tcp.segment.quads
  obtain ⟨r96, hr96, -, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec address 96#i32 (by decide) (by decide))
  obtain ⟨r64, hr64, -, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec address 64#i32 (by decide) (by decide))
  obtain ⟨r32, hr32, -, -⟩ := ok_of_spec
    (UScalar.ShiftRight_IScalar_spec address 32#i32 (by decide) (by decide))
  rw [hr96, bind_ok]
  simp only [lift, bind_ok]
  rw [hr64, bind_ok]
  have hcast_le : ∀ w : U32, (UScalar.cast .U64 w).val ≤ 2 ^ 32 - 1 := fun w => by
    rw [UScalar.cast_val_eq]
    have hw : w.val < 2 ^ 32 := by scalar_tac
    have hmod : w.val % 2 ^ UScalarTy.U64.numBits = w.val :=
      Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    omega
  have hc1 := hcast_le (UScalar.cast .U32 r96)
  have hc2 := hcast_le (UScalar.cast .U32 r64)
  have hc3 := hcast_le (UScalar.cast .U32 r32)
  have hc4 := hcast_le (UScalar.cast .U32 address)
  obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 (UScalar.cast .U32 r96))
      (y := UScalar.cast .U64 (UScalar.cast .U32 r64)) (by scalar_tac))
  rw [hs1, bind_ok, hr32, bind_ok]
  obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec
    (UScalar.add_spec (x := s1) (y := UScalar.cast .U64 (UScalar.cast .U32 r32)) (by scalar_tac))
  rw [hs2, bind_ok]
  obtain ⟨s3, hs3, hs3v⟩ := ok_of_spec
    (UScalar.add_spec (x := s2) (y := UScalar.cast .U64 (UScalar.cast .U32 address)) (by scalar_tac))
  rw [hs3]
  exact ⟨s3, rfl, by omega⟩

theorem pseudo_const_spec (network : fictionet_proto_tcp.segment.Network) :
    ∃ pc : U64, fictionet_proto_tcp.segment.pseudo_const network = ok pc ∧
      pc.val ≤ 8 * (2 ^ 32 - 1) + 6 := by
  have hproto : (UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL).val = 6 := by
    simp [fictionet_proto_tcp.segment.PROTOCOL, UScalar.cast_val_eq, UScalarTy.numBits]
  cases network with
  | V4 src dst =>
    unfold fictionet_proto_tcp.segment.pseudo_const
    simp only [lift, bind_ok]
    have h1 : (UScalar.cast .U64 src).val ≤ 2 ^ 32 - 1 := by
      rw [UScalar.cast_val_eq]
      have : src.val < 2 ^ 32 := by scalar_tac
      have : src.val % 2 ^ UScalarTy.U64.numBits = src.val :=
        Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      omega
    have h2 : (UScalar.cast .U64 dst).val ≤ 2 ^ 32 - 1 := by
      rw [UScalar.cast_val_eq]
      have : dst.val < 2 ^ 32 := by scalar_tac
      have : dst.val % 2 ^ UScalarTy.U64.numBits = dst.val :=
        Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      omega
    obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec
      (UScalar.add_spec (x := UScalar.cast .U64 src) (y := UScalar.cast .U64 dst) (by scalar_tac))
    rw [hs1, bind_ok]
    obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec
      (UScalar.add_spec (x := s1) (y := UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL)
        (by scalar_tac))
    rw [hs2]
    exact ⟨s2, rfl, by omega⟩
  | V6 src dst =>
    unfold fictionet_proto_tcp.segment.pseudo_const
    dsimp only
    obtain ⟨q1, hq1, hq1b⟩ := quads_spec src
    obtain ⟨q2, hq2, hq2b⟩ := quads_spec dst
    rw [hq1, bind_ok, hq2, bind_ok]
    obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (UScalar.add_spec (x := q1) (y := q2) (by scalar_tac))
    rw [hs1, bind_ok]
    simp only [lift, bind_ok]
    obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec
      (UScalar.add_spec (x := s1) (y := UScalar.cast .U64 fictionet_proto_tcp.segment.PROTOCOL)
        (by scalar_tac))
    rw [hs2]
    exact ⟨s2, rfl, by omega⟩

theorem max_segment_len_spec (network : fictionet_proto_tcp.segment.Network) :
    ∃ ml : Usize, fictionet_proto_tcp.segment.max_segment_len network = ok ml ∧
      (ml.val = 65515 ∨ ml.val = 65535) := by
  cases network with
  | V4 _ _ => exact ⟨65515#usize, rfl, Or.inl rfl⟩
  | V6 _ _ => exact ⟨65535#usize, rfl, Or.inr rfl⟩

/-! ## Congestion initialization specs -/

theorem initial_window_spec (mss : U64) (hle : mss.val ≤ 65535) :
    ∃ iw : U64, congestion.initial_window mss = ok iw ∧
      (0 < mss.val → 0 < iw.val) ∧ iw.val ≤ 4 * mss.val := by
  unfold congestion.initial_window
  by_cases h1 : mss > 2190#u64
  · simp only [h1, ↓reduceIte]
    obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) (by scalar_tac))
    exact ⟨iw, hiw, fun hp => by scalar_tac, by scalar_tac⟩
  · simp only [h1, ↓reduceIte]
    by_cases h2 : mss > 1095#u64
    · simp only [h2, ↓reduceIte]
      obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 3#u64) (y := mss) (by scalar_tac))
      exact ⟨iw, hiw, fun hp => by scalar_tac, by scalar_tac⟩
    · simp only [h2, ↓reduceIte]
      obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 4#u64) (y := mss) (by scalar_tac))
      exact ⟨iw, hiw, fun hp => by scalar_tac, by scalar_tac⟩

theorem largest_window_spec :
    ∃ lw : U64, congestion.LARGEST_WINDOW = ok lw ∧ lw.val = 65535 * 2 ^ 14 := by
  unfold congestion.LARGEST_WINDOW
  obtain ⟨lw, hlw, hlwv, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec 65535#u64 14#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
  refine ⟨lw, hlw, ?_⟩
  rw [hlwv]
  have hmod : (65535#u64 : U64).val * 2 ^ (14#i32 : I32).toNat < UScalar.size .U64 := by
    have : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
    rw [this]; decide
  simpa [Nat.shiftLeft_eq] using Nat.mod_eq_of_lt hmod

theorem congestion_new_spec (mss : U64) (hle : mss.val ≤ 65535) :
    ∃ c : congestion.Congestion, congestion.Congestion.new mss = ok c ∧
      c.mss = mss ∧ (0 < mss.val → 0 < c.cwnd.val) ∧
      c.ssthresh.val = 65535 * 2 ^ 14 ∧ c.recover = 0#u64 ∧
      c.recovery = .None ∧ c.repair = .Partial ∧ c.duplicate_acks = 0#u64 := by
  unfold congestion.Congestion.new
  obtain ⟨iw, hiw, hpos, _⟩ := initial_window_spec mss hle
  obtain ⟨lw, hlw, hlwv⟩ := largest_window_spec
  rw [hiw, bind_ok, hlw, bind_ok]
  exact ⟨_, rfl, rfl, hpos, hlwv, rfl, rfl, rfl, rfl⟩

theorem congestion_opened_spec (mss iss : U64) (repair : congestion.Repair) (hle : mss.val ≤ 65535) :
    ∃ c : congestion.Congestion, congestion.Congestion.opened mss iss repair = ok c ∧
      c.mss = mss ∧ (0 < mss.val → 0 < c.cwnd.val) ∧
      c.ssthresh.val = 65535 * 2 ^ 14 ∧ c.recover = iss ∧
      c.recovery = .None ∧ c.repair = repair ∧ c.duplicate_acks = 0#u64 := by
  unfold congestion.Congestion.opened
  obtain ⟨c0, hc0, hm, hp, hs, _, hr, _, hd⟩ := congestion_new_spec mss hle
  rw [hc0, bind_ok]
  exact ⟨_, rfl, hm, hp, hs, rfl, hr, rfl, hd⟩

/-! ## Idle/keepalive and `apply_setting` specs -/

theorem idle_on_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ b : Bool, alive.Conn.idle_on bR bM eR eM c = ok b := by
  unfold alive.Conn.idle_on
  cases c.idle <;> exact ⟨_, rfl⟩

theorem clamp_idle_ms_spec (ms : U64) :
    ∃ v : U64, alive.clamp_idle_ms ms = ok v ∧
      (ms = seq.FAR → v = seq.FAR) ∧
      (ms ≠ seq.FAR → v.val = if ms.val = 0 then 1 else min ms.val (U64.max / 4)) := by
  unfold alive.clamp_idle_ms
  by_cases hf : ms = seq.FAR
  · simp only [hf, ↓reduceIte]
    exact ⟨seq.FAR, rfl, fun _ => rfl, fun h => False.elim (h rfl)⟩
  · simp only [hf, ↓reduceIte]
    by_cases hz : ms = 0#u64
    · simp only [hz, ↓reduceIte]
      refine ⟨1#u64, rfl, fun h => False.elim h, fun _ => ?_⟩
      simp
    · simp only [hz, ↓reduceIte]
      have hmax_ok : ∃ m : U64, alive.MAX_IDLE_MS = ok m ∧ m.val = U64.max / 4 := by
        unfold alive.MAX_IDLE_MS
        obtain ⟨m, hm, hmv⟩ := UScalar.div_spec (x := seq.FAR) (y := 4#u64) (by decide)
        refine ⟨m, hm, ?_⟩
        rw [hmv]
        have hfar : seq.FAR.val = U64.max := by
          simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
        have h4 : (4#u64 : U64).val = 4 := rfl
        rw [hfar, h4]
      obtain ⟨m, hm, hmv⟩ := hmax_ok
      rw [hm, bind_ok]
      have hnz : ms.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
      by_cases hgt : ms > m
      · simp only [hgt, ↓reduceIte]
        refine ⟨m, rfl, fun h => False.elim h, fun _ => ?_⟩
        simp only [hnz, ↓reduceIte, hmv]
        have : m.val < ms.val := by scalar_tac
        omega
      · simp only [hgt, ↓reduceIte]
        refine ⟨ms, rfl, fun h => False.elim h, fun _ => ?_⟩
        simp only [hnz, ↓reduceIte]
        have : ms.val ≤ m.val := by scalar_tac
        omega

/-- Structural predicate capturing all fields preserved by `conn.Conn.apply_setting`
(every field referenced by `RowsInv`, `NotBeforeInv`, `DueInv`, `HostQueueInv`,
and `ClockInv` except `owes` which can only change `false → true`, `timers.idle`/
`timers.wake` which remain settled, and `cold_mask` whose `COLD_DEFERRED` bit is
preserved). -/
structure SettingPreserves {B E : Type} (c c' : conn.Conn B E) : Prop where
  state           : c'.state = c.state
  generation      : c'.generation = c.generation
  ends            : c'.ends = c.ends
  bound           : c'.bound = c.bound
  opened          : c'.opened = c.opened
  reopen          : c'.reopen = c.reopen
  send            : c'.send = c.send
  recv            : c'.recv = c.recv
  agreed          : c'.agreed = c.agreed
  congestion      : c'.congestion = c.congestion
  rtt             : c'.rtt = c.rtt
  rtt_config      : c'.rtt_config = c.rtt_config
  sacked          : c'.sacked = c.sacked
  isn             : c'.isn = c.isn
  reset           : c'.reset = c.reset
  now             : c'.now = c.now
  tx_base_sum     : c'.tx_base_sum = c.tx_base_sum
  tx_max_len      : c'.tx_max_len = c.tx_max_len
  ack_owed        : c'.ack_owed = c.ack_owed
  last_ack_sent   : c'.last_ack_sent = c.last_ack_sent
  ts_recent       : c'.ts_recent = c.ts_recent
  resend          : c'.resend = c.resend
  send_cold       : c'.send_cold = c.send_cold
  recv_cold       : c'.recv_cold = c.recv_cold
  reports_pending : c'.reports.pending = c.reports.pending
  reports_close   : c'.reports.close = c.reports.close
  reports_urgent  : c'.reports.urgent = c.reports.urgent
  reports_icmp    : c'.reports.icmp = c.reports.icmp
  reports_r1      : c'.reports.r1 = c.reports.r1
  retrans_una     : c'.retrans.una_since = c.retrans.una_since
  retrans_r1_adv  : c'.retrans.r1_advised = true → c.retrans.r1_advised = true
  retrans_neg     : c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed
  timer_retx      : c'.timers.retransmit = c.timers.retransmit
  timer_persist   : c'.timers.persist = c.timers.persist
  timer_tw        : c'.timers.time_wait = c.timers.time_wait
  timer_ack       : c'.timers.ack = c.timers.ack
  timers_settled  : c.timers.wake.val =
      min c.timers.retransmit.val (min c.timers.persist.val
        (min c.timers.time_wait.val (min c.timers.ack.val c.timers.idle.val))) →
      c'.timers.wake.val =
      min c'.timers.retransmit.val (min c'.timers.persist.val
        (min c'.timers.time_wait.val (min c'.timers.ack.val c'.timers.idle.val)))
  owes_mono       : c.owes = true → c'.owes = true
  cold_deferred   : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val)

theorem settingPreserves_refl {B E : Type} (c : conn.Conn B E) : SettingPreserves c c where
  state := rfl; generation := rfl; ends := rfl; bound := rfl; opened := rfl; reopen := rfl
  send := rfl; recv := rfl; agreed := rfl; congestion := rfl; rtt := rfl; rtt_config := rfl
  sacked := rfl; isn := rfl; reset := rfl; now := rfl; tx_base_sum := rfl; tx_max_len := rfl
  ack_owed := rfl; last_ack_sent := rfl; ts_recent := rfl
  resend := rfl; send_cold := rfl; recv_cold := rfl
  reports_pending := rfl; reports_close := rfl; reports_urgent := rfl; reports_icmp := rfl; reports_r1 := rfl
  retrans_una := rfl; retrans_r1_adv := id; retrans_neg := rfl
  timer_retx := rfl; timer_persist := rfl; timer_tw := rfl; timer_ack := rfl
  timers_settled := id; owes_mono := id; cold_deferred := rfl

theorem settingPreserves_trans {B E : Type} {c1 c2 c3 : conn.Conn B E}
    (h12 : SettingPreserves c1 c2) (h23 : SettingPreserves c2 c3) :
    SettingPreserves c1 c3 where
  state := h23.state.trans h12.state
  generation := h23.generation.trans h12.generation
  ends := h23.ends.trans h12.ends
  bound := h23.bound.trans h12.bound
  opened := h23.opened.trans h12.opened
  reopen := h23.reopen.trans h12.reopen
  send := h23.send.trans h12.send
  recv := h23.recv.trans h12.recv
  agreed := h23.agreed.trans h12.agreed
  congestion := h23.congestion.trans h12.congestion
  rtt := h23.rtt.trans h12.rtt
  rtt_config := h23.rtt_config.trans h12.rtt_config
  sacked := h23.sacked.trans h12.sacked
  isn := h23.isn.trans h12.isn
  reset := h23.reset.trans h12.reset
  now := h23.now.trans h12.now
  tx_base_sum := h23.tx_base_sum.trans h12.tx_base_sum
  tx_max_len := h23.tx_max_len.trans h12.tx_max_len
  ack_owed := h23.ack_owed.trans h12.ack_owed
  last_ack_sent := h23.last_ack_sent.trans h12.last_ack_sent
  ts_recent := h23.ts_recent.trans h12.ts_recent
  resend := h23.resend.trans h12.resend
  send_cold := h23.send_cold.trans h12.send_cold
  recv_cold := h23.recv_cold.trans h12.recv_cold
  reports_pending := h23.reports_pending.trans h12.reports_pending
  reports_close := h23.reports_close.trans h12.reports_close
  reports_urgent := h23.reports_urgent.trans h12.reports_urgent
  reports_icmp := h23.reports_icmp.trans h12.reports_icmp
  reports_r1 := h23.reports_r1.trans h12.reports_r1
  retrans_una := h23.retrans_una.trans h12.retrans_una
  retrans_r1_adv := fun h => h12.retrans_r1_adv (h23.retrans_r1_adv h)
  retrans_neg := h23.retrans_neg.trans h12.retrans_neg
  timer_retx := h23.timer_retx.trans h12.timer_retx
  timer_persist := h23.timer_persist.trans h12.timer_persist
  timer_tw := h23.timer_tw.trans h12.timer_tw
  timer_ack := h23.timer_ack.trans h12.timer_ack
  timers_settled := fun h => h23.timers_settled (h12.timers_settled h)
  owes_mono := fun h => h23.owes_mono (h12.owes_mono h)
  cold_deferred := h23.cold_deferred.trans h12.cold_deferred

private theorem settingPreserves_arm_idle {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c1 : conn.Conn B E) (hsp : SettingPreserves c c1) :
    ∃ c', alive.Conn.arm_idle bR bM eR eM c1 = ok c' ∧ SettingPreserves c c' := by
  obtain ⟨ka, ut, idle1, w, harm, -, hw, -, -, -⟩ := arm_idle_spec bR bM eR eM c1
  refine ⟨_, harm, settingPreserves_trans hsp ?_⟩
  exact
    { state := rfl, generation := rfl, ends := rfl, bound := rfl, opened := rfl, reopen := rfl,
      send := rfl, recv := rfl, agreed := rfl, congestion := rfl, rtt := rfl, rtt_config := rfl,
      sacked := rfl, isn := rfl, reset := rfl, now := rfl, tx_base_sum := rfl, tx_max_len := rfl,
      ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl, resend := rfl,
      send_cold := rfl, recv_cold := rfl,
      reports_pending := rfl, reports_close := rfl, reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl,
      retrans_una := rfl, retrans_r1_adv := id, retrans_neg := rfl,
      timer_retx := rfl, timer_persist := rfl, timer_tw := rfl, timer_ack := rfl,
      timers_settled := fun _ => hw, owes_mono := id, cold_deferred := rfl }

private theorem start_keeping_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ c', alive.Conn.start_keeping bR bM eR eM c = ok c' ∧ SettingPreserves c c' := by
  unfold alive.Conn.start_keeping
  obtain ⟨b, hb⟩ := idle_on_spec bR bM eR eM c
  rw [hb, bind_ok]
  cases b with
  | true =>
    simp only [↓reduceIte]
    exact ⟨c, rfl, settingPreserves_refl c⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split <;>
      refine ⟨_, rfl,
        { state := rfl, generation := rfl, ends := rfl, bound := rfl, opened := rfl, reopen := rfl,
          send := rfl, recv := rfl, agreed := rfl, congestion := rfl, rtt := rfl, rtt_config := rfl,
          sacked := rfl, isn := rfl, reset := rfl, now := rfl, tx_base_sum := rfl, tx_max_len := rfl,
          ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl, resend := rfl, send_cold := rfl,
          recv_cold := rfl, reports_pending := rfl, reports_close := rfl, reports_urgent := rfl,
          reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl, retrans_r1_adv := id,
          retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl, timer_tw := rfl,
          timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩

private theorem settle_idle_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ c', alive.Conn.settle_idle bR bM eR eM c = ok c' ∧ SettingPreserves c c' := by
  unfold alive.Conn.settle_idle
  simp only [lift, bind_ok]
  split
  · refine ⟨_, rfl,
      { state := rfl, generation := rfl, ends := rfl, bound := rfl, opened := rfl, reopen := rfl,
        send := rfl, recv := rfl, agreed := rfl, congestion := rfl, rtt := rfl, rtt_config := rfl,
        sacked := rfl, isn := rfl, reset := rfl, now := rfl, tx_base_sum := rfl, tx_max_len := rfl,
        ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl, resend := rfl, send_cold := rfl,
        recv_cold := rfl, reports_pending := rfl, reports_close := rfl, reports_urgent := rfl,
        reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl, retrans_r1_adv := id,
        retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl, timer_tw := rfl,
        timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩
  · refine ⟨_, rfl,
      { state := rfl, generation := rfl, ends := rfl, bound := rfl, opened := rfl, reopen := rfl,
        send := rfl, recv := rfl, agreed := rfl, congestion := rfl, rtt := rfl, rtt_config := rfl,
        sacked := rfl, isn := rfl, reset := rfl, now := rfl, tx_base_sum := rfl, tx_max_len := rfl,
        ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl, resend := rfl, send_cold := rfl,
        recv_cold := rfl, reports_pending := rfl, reports_close := rfl, reports_urgent := rfl,
        reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl, retrans_r1_adv := id,
        retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl, timer_tw := rfl,
        timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩

private theorem cold_mask_val_and_eq {a b : U8}
    (h : (a &&& conn.COLD_DEFERRED) = (b &&& conn.COLD_DEFERRED)) :
    (a.val &&& conn.COLD_DEFERRED.val) = (b.val &&& conn.COLD_DEFERRED.val) := by
  have := congrArg UScalar.val h
  simpa only [UScalar.val_and] using this

private theorem settingPreserves_cold_mask {B E : Type} (c : conn.Conn B E) (m : U8)
    (hcd : (m &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED)) :
    SettingPreserves c { c with cold_mask := m } where
  state := rfl; generation := rfl; ends := rfl; bound := rfl; opened := rfl; reopen := rfl
  send := rfl; recv := rfl; agreed := rfl; congestion := rfl; rtt := rfl; rtt_config := rfl
  sacked := rfl; isn := rfl; reset := rfl; now := rfl; tx_base_sum := rfl; tx_max_len := rfl
  ack_owed := rfl; last_ack_sent := rfl; ts_recent := rfl
  resend := rfl; send_cold := rfl; recv_cold := rfl
  reports_pending := rfl; reports_close := rfl; reports_urgent := rfl; reports_icmp := rfl; reports_r1 := rfl
  retrans_una := rfl; retrans_r1_adv := id; retrans_neg := rfl
  timer_retx := rfl; timer_persist := rfl; timer_tw := rfl; timer_ack := rfl
  timers_settled := id; owes_mono := id; cold_deferred := cold_mask_val_and_eq hcd

theorem apply_setting_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (setting : fictionet_interface_streams.tcp.TcpSetting) :
    ∃ c' : conn.Conn B E,
      conn.Conn.apply_setting bR bM eR eM c setting = ok c' ∧
      SettingPreserves c c' := by
  unfold conn.Conn.apply_setting
  cases setting with
  | Nagle on =>
    dsimp only
    unfold user.Conn.set_nagle
    cases on with
    | true =>
      simp only [↓reduceIte, bind_ok]
      refine ⟨_, rfl,
        { state := rfl, generation := rfl, ends := rfl, bound := rfl,
          opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
          rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
          tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
          resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
          reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
          retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
          timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      unfold user.Conn.release_nagle
      cases hst : c.state <;> (
        simp only [bind_ok, uncurry_apply_pair]
        split <;>
          refine ⟨_, rfl,
            { state := hst.symm, generation := rfl, ends := rfl, bound := rfl,
              opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
              rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
              tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
              resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
              reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
              retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
              timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := (fun h => by simp [h]),
              cold_deferred := rfl }⟩)
  | R2Ms ms =>
    dsimp only
    unfold conn.Conn.set_r2
    simp only [lift, bind_ok]
    split <;>
      refine ⟨_, rfl,
        { state := rfl, generation := rfl, ends := rfl, bound := rfl,
          opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
          rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
          tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
          resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
          reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
          retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
          timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩
  | R1Ms _ =>
    exact ⟨c, rfl, settingPreserves_refl c⟩
  | UserTimeoutMs ms =>
    dsimp only
    unfold alive.Conn.set_user_timeout
    obtain ⟨c1, hc1, hsp1⟩ := start_keeping_spec bR bM eR eM c
    rw [hc1, bind_ok]
    have hif1 : ∃ (i i1 : U64),
        (if c1.user_timeout_ms = seq.FAR then do
           let (i2, rl1) ←
             if c1.send.max > c1.send.una then ok (c1.retrans.una_since, c1.retrans) else ok (c1.now, c1.retrans)
           ok (c1.send, c1.now, i2, rl1)
         else ok (c1.send, c1.last_heard, c1.outstanding_since, c1.retrans)) =
        ok (c1.send, i, i1, c1.retrans) := by
      split
      · split <;> simp only [bind_ok, uncurry_apply_pair] <;> exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    obtain ⟨i, i1, hif1⟩ := hif1
    rw [hif1, bind_ok, uncurry_apply_pair, uncurry_apply_pair, uncurry_apply_pair]
    obtain ⟨i2, hi2, -, -⟩ := clamp_idle_ms_spec ms
    rw [hi2, bind_ok]
    have hstep : ∀ (b1 : Bool) (_ : c1.owes = true → b1 = true),
        ∃ c', Aeneas.Std.bind (alive.Conn.settle_idle bR bM eR eM
            { c1 with owes := b1, user_timeout_ms := i2, last_heard := i, outstanding_since := i1 })
          (fun self2 => alive.Conn.arm_idle bR bM eR eM self2) = ok c' ∧ SettingPreserves c c' := by
      intro b1 hmono1
      let c2 : conn.Conn B E :=
        { c1 with owes := b1, user_timeout_ms := i2, last_heard := i, outstanding_since := i1 }
      have hsp12 : SettingPreserves c1 c2 :=
        { state := rfl, generation := rfl, ends := rfl, bound := rfl, opened := rfl, reopen := rfl,
          send := rfl, recv := rfl, agreed := rfl, congestion := rfl, rtt := rfl, rtt_config := rfl,
          sacked := rfl, isn := rfl, reset := rfl, now := rfl, tx_base_sum := rfl, tx_max_len := rfl,
          ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl, resend := rfl, send_cold := rfl,
          recv_cold := rfl, reports_pending := rfl, reports_close := rfl, reports_urgent := rfl,
          reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl, retrans_r1_adv := id,
          retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl, timer_tw := rfl,
          timer_ack := rfl, timers_settled := id, owes_mono := hmono1, cold_deferred := rfl }
      obtain ⟨c3, hc3, hsp23⟩ := settle_idle_spec bR bM eR eM c2
      show ∃ c', (Aeneas.Std.bind (alive.Conn.settle_idle bR bM eR eM c2)
        (fun self2 => alive.Conn.arm_idle bR bM eR eM self2)) = ok c' ∧ SettingPreserves c c'
      rw [hc3, bind_ok]
      exact settingPreserves_arm_idle bR bM eR eM c c3 (settingPreserves_trans (settingPreserves_trans hsp1 hsp12) hsp23)
    cases hst : c1.state with
    | Closed =>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      rw [← hst]
      exact hstep c1.owes id
    | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [← hst]
      exact hstep true (fun _ => rfl)
  | KeepAliveMs ms =>
    dsimp only
    unfold alive.Conn.set_keep_alive
    obtain ⟨c1, hc1, hsp1⟩ := start_keeping_spec bR bM eR eM c
    rw [hc1, bind_ok]
    have hif1 : ∃ p : U8 × U64,
        (if c1.keep_alive_ms = seq.FAR then ok (0#u8, c1.now) else ok (c1.probes_unanswered, c1.keep_alive_from)) = ok p := by
      split <;> exact ⟨_, rfl⟩
    obtain ⟨⟨i, i1⟩, hif1⟩ := hif1
    rw [hif1, bind_ok, uncurry_apply_pair]
    obtain ⟨i2, hi2, -, -⟩ := clamp_idle_ms_spec ms
    rw [hi2, bind_ok]
    have hstep : ∀ (b1 : Bool) (_ : c1.owes = true → b1 = true),
        ∃ c', Aeneas.Std.bind (alive.Conn.settle_idle bR bM eR eM
            { c1 with owes := b1, keep_alive_owed := .No, probes_unanswered := i, keep_alive_ms := i2, keep_alive_from := i1 })
          (fun self2 => alive.Conn.arm_idle bR bM eR eM self2) = ok c' ∧ SettingPreserves c c' := by
      intro b1 hmono1
      let c2 : conn.Conn B E :=
        { c1 with owes := b1, keep_alive_owed := .No, probes_unanswered := i, keep_alive_ms := i2, keep_alive_from := i1 }
      have hsp12 : SettingPreserves c1 c2 :=
        { state := rfl, generation := rfl, ends := rfl, bound := rfl, opened := rfl, reopen := rfl,
          send := rfl, recv := rfl, agreed := rfl, congestion := rfl, rtt := rfl, rtt_config := rfl,
          sacked := rfl, isn := rfl, reset := rfl, now := rfl, tx_base_sum := rfl, tx_max_len := rfl,
          ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl, resend := rfl, send_cold := rfl,
          recv_cold := rfl, reports_pending := rfl, reports_close := rfl, reports_urgent := rfl,
          reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl, retrans_r1_adv := id,
          retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl, timer_tw := rfl,
          timer_ack := rfl, timers_settled := id, owes_mono := hmono1, cold_deferred := rfl }
      obtain ⟨c3, hc3, hsp23⟩ := settle_idle_spec bR bM eR eM c2
      show ∃ c', (Aeneas.Std.bind (alive.Conn.settle_idle bR bM eR eM c2)
        (fun self2 => alive.Conn.arm_idle bR bM eR eM self2)) = ok c' ∧ SettingPreserves c c'
      rw [hc3, bind_ok]
      exact settingPreserves_arm_idle bR bM eR eM c c3 (settingPreserves_trans (settingPreserves_trans hsp1 hsp12) hsp23)
    cases hst : c1.state with
    | Closed =>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      rw [← hst]
      exact hstep c1.owes id
    | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      rw [← hst]
      exact hstep true (fun _ => rfl)
  | Reports on =>
    dsimp only
    unfold conn.Conn.set_reports
    cases hrep : c.reports.enabled with
    | Off =>
      cases on with
      | true =>
        simp only [Bool.and_true, ↓reduceIte, bind_ok]
        refine ⟨_, rfl,
          { state := rfl, generation := rfl, ends := rfl, bound := rfl,
            opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
            rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
            tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
            resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
            reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
            retrans_r1_adv := fun h => False.elim (Bool.false_ne_true h), retrans_neg := rfl,
            timer_retx := rfl, timer_persist := rfl, timer_tw := rfl, timer_ack := rfl,
            timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_ok]
        refine ⟨_, rfl,
          { state := rfl, generation := rfl, ends := rfl, bound := rfl,
            opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
            rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
            tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
            resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
            reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
            retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
            timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩
    | On =>
      cases on <;> (
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
        refine ⟨_, rfl,
          { state := rfl, generation := rfl, ends := rfl, bound := rfl,
            opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
            rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
            tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
            resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
            reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
            retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
            timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩)
  | Tos tos =>
    dsimp only
    unfold conn.Conn.set_tos
    simp only [lift, bind_ok]
    let c1 : conn.Conn B E := { c with tos := tos &&& 252#u8 }
    obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM c1
    refine ⟨_, hm, settingPreserves_trans (c2 := c1)
      { state := rfl, generation := rfl, ends := rfl, bound := rfl, opened := rfl, reopen := rfl,
        send := rfl, recv := rfl, agreed := rfl, congestion := rfl, rtt := rfl, rtt_config := rfl,
        sacked := rfl, isn := rfl, reset := rfl, now := rfl, tx_base_sum := rfl, tx_max_len := rfl,
        ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl, resend := rfl, send_cold := rfl,
        recv_cold := rfl, reports_pending := rfl, reports_close := rfl, reports_urgent := rfl,
        reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl, retrans_r1_adv := id,
        retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl, timer_tw := rfl,
        timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }
      (settingPreserves_cold_mask c1 m hcd)⟩
  | HopLimit hl =>
    dsimp only
    cases hl with
    | Default =>
      unfold conn.Conn.set_hop_limit
      let c1 : conn.Conn B E := { c with hop_limit := none }
      obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM c1
      dsimp only [c1] at hm
      simp only [hm, bind_ok, uncurry_apply_pair]
      refine ⟨_, rfl, settingPreserves_trans (c2 := c1)
        { state := rfl, generation := rfl, ends := rfl, bound := rfl, opened := rfl, reopen := rfl,
          send := rfl, recv := rfl, agreed := rfl, congestion := rfl, rtt := rfl, rtt_config := rfl,
          sacked := rfl, isn := rfl, reset := rfl, now := rfl, tx_base_sum := rfl, tx_max_len := rfl,
          ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl, resend := rfl, send_cold := rfl,
          recv_cold := rfl, reports_pending := rfl, reports_close := rfl, reports_urgent := rfl,
          reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl, retrans_r1_adv := id,
          retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl, timer_tw := rfl,
          timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }
        (settingPreserves_cold_mask c1 m hcd)⟩
    | Set v =>
      unfold conn.Conn.set_hop_limit
      by_cases hv : v = 0#u8
      · simp only [hv, ↓reduceIte, bind_ok, uncurry_apply_pair]
        exact ⟨c, rfl, settingPreserves_refl c⟩
      · simp only [hv, ↓reduceIte]
        let c1 : conn.Conn B E := { c with hop_limit := some v }
        obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM c1
        dsimp only [c1] at hm
        simp only [hm, bind_ok, uncurry_apply_pair]
        refine ⟨_, rfl, settingPreserves_trans (c2 := c1)
          { state := rfl, generation := rfl, ends := rfl, bound := rfl, opened := rfl, reopen := rfl,
            send := rfl, recv := rfl, agreed := rfl, congestion := rfl, rtt := rfl, rtt_config := rfl,
            sacked := rfl, isn := rfl, reset := rfl, now := rfl, tx_base_sum := rfl, tx_max_len := rfl,
            ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl, resend := rfl, send_cold := rfl,
            recv_cold := rfl, reports_pending := rfl, reports_close := rfl, reports_urgent := rfl,
            reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl, retrans_r1_adv := id,
            retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl, timer_tw := rfl,
            timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }
          (settingPreserves_cold_mask c1 m hcd)⟩
  | Timestamps on =>
    dsimp only
    unfold conn.Conn.set_timestamps
    cases hst : c.state with
    | Closed | Listen =>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      refine ⟨_, rfl,
        { state := hst.symm, generation := rfl, ends := rfl, bound := rfl,
          opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
          rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
          tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
          resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
          reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
          retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
          timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩
    | SynSent =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      split <;>
        refine ⟨_, rfl,
          { state := hst.symm, generation := rfl, ends := rfl, bound := rfl,
            opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
            rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
            tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
            resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
            reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
            retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
            timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩
    | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl,
        { state := hst.symm, generation := rfl, ends := rfl, bound := rfl,
          opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
          rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
          tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
          resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
          reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
          retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
          timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩
  | Ecn on =>
    dsimp only
    unfold conn.Conn.set_ecn
    have hstep_ecn : ∀ (st : conn.State) (hst : c.state = st) (e : conn.Ecn),
        ∃ c', conn.Conn.refresh_cold_mask bR bM eR eM
            { c with state := st, ecn := { c.ecn with enabled := e } } = ok c' ∧
          SettingPreserves c c' := by
      intro st hst e
      let c1 : conn.Conn B E := { c with state := st, ecn := { c.ecn with enabled := e } }
      obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM c1
      refine ⟨_, hm, settingPreserves_trans (c2 := c1)
        { state := hst.symm, generation := rfl, ends := rfl, bound := rfl, opened := rfl, reopen := rfl,
          send := rfl, recv := rfl, agreed := rfl, congestion := rfl, rtt := rfl, rtt_config := rfl,
          sacked := rfl, isn := rfl, reset := rfl, now := rfl, tx_base_sum := rfl, tx_max_len := rfl,
          ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl, resend := rfl, send_cold := rfl,
          recv_cold := rfl, reports_pending := rfl, reports_close := rfl, reports_urgent := rfl,
          reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl, retrans_r1_adv := id,
          retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl, timer_tw := rfl,
          timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }
        (settingPreserves_cold_mask c1 m hcd)⟩
    cases hst : c.state with
    | Closed =>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      cases on <;> (simp only [↓reduceIte, Bool.false_eq_true, bind_ok]; exact hstep_ecn .Closed hst _)
    | Listen =>
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
      cases on <;> (simp only [↓reduceIte, Bool.false_eq_true, bind_ok]; exact hstep_ecn .Listen hst _)
    | SynSent =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      by_cases hmx : c.send.max = c.send.iss
      · simp only [hmx, ↓reduceIte]
        cases on <;> (simp only [↓reduceIte, Bool.false_eq_true, bind_ok]; exact hstep_ecn .SynSent hst _)
      · simp only [hmx, ↓reduceIte]
        refine ⟨_, rfl,
          { state := hst.symm, generation := rfl, ends := rfl, bound := rfl,
            opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
            rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
            tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
            resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
            reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
            retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
            timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩
    | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
      simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, rfl,
        { state := hst.symm, generation := rfl, ends := rfl, bound := rfl,
          opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
          rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
          tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
          resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
          reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
          retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
          timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩
  | AckDelayMs ms =>
    dsimp only
    split
    · refine ⟨_, rfl,
        { state := rfl, generation := rfl, ends := rfl, bound := rfl,
          opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
          rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
          tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
          resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
          reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
          retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
          timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩
    · refine ⟨_, rfl,
        { state := rfl, generation := rfl, ends := rfl, bound := rfl,
          opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
          rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
          tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
          resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
          reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
          retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
          timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩
  | Cubic on =>
    dsimp only
    unfold conn.Conn.set_congestion_control
    cases on with
    | true =>
      simp only [↓reduceIte]
      let c1 : conn.Conn B E := { c with cc := { c.cc with algorithm := .Cubic } }
      obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM c1
      refine ⟨_, hm, settingPreserves_trans (c2 := c1)
        { state := rfl, generation := rfl, ends := rfl, bound := rfl, opened := rfl, reopen := rfl,
          send := rfl, recv := rfl, agreed := rfl, congestion := rfl, rtt := rfl, rtt_config := rfl,
          sacked := rfl, isn := rfl, reset := rfl, now := rfl, tx_base_sum := rfl, tx_max_len := rfl,
          ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl, resend := rfl, send_cold := rfl,
          recv_cold := rfl, reports_pending := rfl, reports_close := rfl, reports_urgent := rfl,
          reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl, retrans_r1_adv := id,
          retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl, timer_tw := rfl,
          timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }
        (settingPreserves_cold_mask c1 m hcd)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      let c1 : conn.Conn B E := { c with cc := { c.cc with algorithm := .Reno } }
      obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM c1
      refine ⟨_, hm, settingPreserves_trans (c2 := c1)
        { state := rfl, generation := rfl, ends := rfl, bound := rfl, opened := rfl, reopen := rfl,
          send := rfl, recv := rfl, agreed := rfl, congestion := rfl, rtt := rfl, rtt_config := rfl,
          sacked := rfl, isn := rfl, reset := rfl, now := rfl, tx_base_sum := rfl, tx_max_len := rfl,
          ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl, resend := rfl, send_cold := rfl,
          recv_cold := rfl, reports_pending := rfl, reports_close := rfl, reports_urgent := rfl,
          reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl, retrans_r1_adv := id,
          retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl, timer_tw := rfl,
          timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }
        (settingPreserves_cold_mask c1 m hcd)⟩
  | ChallengeAckLimit limit =>
    dsimp only
    unfold conn.Conn.set_challenge_ack_limit
    by_cases hgt : c.challenge.count > limit
    · simp only [hgt, ↓reduceIte]
      refine ⟨_, rfl,
        { state := rfl, generation := rfl, ends := rfl, bound := rfl,
          opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
          rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
          tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
          resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
          reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
          retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
          timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩
    · simp only [hgt, ↓reduceIte]
      refine ⟨_, rfl,
        { state := rfl, generation := rfl, ends := rfl, bound := rfl,
          opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
          rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
          tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
          resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
          reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
          retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
          timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩
  | ChallengeAckIntervalMs ms =>
    dsimp only
    unfold conn.Conn.set_challenge_ack_interval
    split <;>
      refine ⟨_, rfl,
        { state := rfl, generation := rfl, ends := rfl, bound := rfl,
          opened := rfl, reopen := rfl, send := rfl, recv := rfl, agreed := rfl, congestion := rfl,
          rtt := rfl, rtt_config := rfl, sacked := rfl, isn := rfl, reset := rfl, now := rfl,
          tx_base_sum := rfl, tx_max_len := rfl, ack_owed := rfl, last_ack_sent := rfl, ts_recent := rfl,
          resend := rfl, send_cold := rfl, recv_cold := rfl, reports_pending := rfl, reports_close := rfl,
          reports_urgent := rfl, reports_icmp := rfl, reports_r1 := rfl, retrans_una := rfl,
          retrans_r1_adv := id, retrans_neg := rfl, timer_retx := rfl, timer_persist := rfl,
          timer_tw := rfl, timer_ack := rfl, timers_settled := id, owes_mono := id, cold_deferred := rfl }⟩

/-! ## `start_sending`, `window_offered`, `offer_window`, `agree`, `open_active`, and `accept_syn` specs -/

private theorem start_sending_with_initial_count_spec {B E : Type}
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
      c'.reset = .None ∧
      c'.reports = c.reports ∧
      c'.send.iss = seq.CYCLE ∧
      c'.send.una = seq.CYCLE ∧
      c'.send.next = seq.CYCLE ∧
      c'.send.max = seq.CYCLE ∧
      c'.send.window = 0#u64 ∧
      c'.send.max_window = 0#u64 ∧
      c'.send.fin = .None ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.send.buffer.start = 0#usize ∧
      c'.send.buffer.len = 0#usize ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.buffer.start = 0#usize ∧
      c'.recv.buffer.len = 0#usize ∧
      c'.recv.early.rows = c.recv.early.rows ∧
      c'.recv.early.len = 0#usize ∧
      c'.recv.fin = false ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val = tcpShiftFor (lw.view c.recv.buffer.storage).length ∧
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
      c'.rtt.estimate = none ∧ c'.send_cold.iw_sent = 0#u64 ∧ c'.ecn.ece_owed = false := by
  unfold user.Conn.start_sending
  obtain ⟨start, urg, hs1, hstartv, -⟩ := seat_iss_spec bR bM eR eM c 0#u32
  have hstart_eq : start = seq.CYCLE :=
    UScalar.eq_of_val_eq (by have hz : (0#u32 : U32).val = 0 := rfl; rw [hstartv, hz, Nat.add_zero])
  rw [hs1, bind_ok]
  unfold assemble.Runs.clear ring.Ring.clear ring.Ring.capacity
  simp only [bind_ok, lw.as_ref]
  obtain ⟨sh, hsh, hsh_le, hsh_eq⟩ := shift_for_spec (Slice.len (lw.view c.recv.buffer.storage))
  rw [hsh, bind_ok]
  obtain ⟨tc, htc, config⟩ := ok_of_spec RttProofs.config_default_spec
  have valid : (RttProofs.config tc).Valid := by
    rw [config]
    simp [RttSpec.Tcp.Config.Valid]
  rw [htc, bind_ok]
  obtain ⟨t, ht, initial⟩ := ok_of_spec (RttProofs.tcp_new_spec tc valid)
  have empty : t.estimate = none := by
    have mapped : (RttProofs.tcp t).estimate = none := by rw [initial]; rfl
    cases h : t.estimate with
    | none => rfl
    | some value =>
      simp only [RttProofs.tcp, h, Option.map_some] at mapped
      cases mapped
  rw [ht, bind_ok]
  obtain ⟨cg, hcg, -, -, -, -, -, -, -⟩ := congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
    (by simp [conn.DEFAULT_MSS_V4])
  rw [hcg, bind_ok]
  simp only [lift, bind_ok]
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
    by simp [conn.Timers.NONE], by simp [conn.Timers.NONE],
    by simp [conn.Timers.NONE], by simp [conn.Timers.NONE],
    by simpa [conn.Timers.NONE] using hw, (cold_mask_val_and_eq hcd).trans hcd0⟩, empty, by simp only [conn.SendCold.EMPTY], by simp [conn.EcnState.OFF]⟩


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
      c'.reset = .None ∧
      c'.reports = c.reports ∧
      c'.send.iss = seq.CYCLE ∧
      c'.send.una = seq.CYCLE ∧
      c'.send.next = seq.CYCLE ∧
      c'.send.max = seq.CYCLE ∧
      c'.send.window = 0#u64 ∧
      c'.send.max_window = 0#u64 ∧
      c'.send.fin = .None ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.send.buffer.start = 0#usize ∧
      c'.send.buffer.len = 0#usize ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.buffer.start = 0#usize ∧
      c'.recv.buffer.len = 0#usize ∧
      c'.recv.early.rows = c.recv.early.rows ∧
      c'.recv.early.len = 0#usize ∧
      c'.recv.fin = false ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val = tcpShiftFor (lw.view c.recv.buffer.storage).length ∧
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
  obtain ⟨row, facts, empty, _⟩ := start_sending_with_initial_count_spec bR bM eR eM lw c
  exact ⟨row, facts, empty⟩

/-- The actual shared sender initializer resets its initial segment counter. -/
theorem start_sending_initial_count {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c row : conn.Conn B E)
    (run : user.Conn.start_sending bR bM eR eM c = ok row) :
    row.send_cold.iw_sent = 0#u64 := by
  obtain ⟨actual, ⟨selected, _⟩, _, count, _⟩ := start_sending_with_initial_count_spec bR bM eR eM lw c
  rw [run] at selected
  obtain rfl := Result.ok_injective selected
  exact count

/-- Starting the send side clears any echo left by an earlier incarnation. -/
theorem start_sending_echo_clear {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c row : conn.Conn B E)
    (run : user.Conn.start_sending bR bM eR eM c = ok row) :
    row.ecn.ece_owed = false := by
  obtain ⟨actual, ⟨selected, _⟩, _, _, clear⟩ := start_sending_with_initial_count_spec bR bM eR eM lw c
  obtain rfl : row = actual := Result.ok_injective (run.symm.trans selected)
  exact clear

theorem start_sending_echo_row {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) (c row : conn.Conn B E)
    (run : user.Conn.start_sending bR bM eR eM c = ok row)
    (saved : TcpLayerTopCloseArriveSpec.EchoNegotiated c.reopen.saved.agreed c.reopen.saved.ecn) :
    TcpLayerTopCloseArriveSpec.EchoRow row := by
  obtain ⟨actual, ⟨selected, _, _, _, _, _, reopen, _⟩, _, _, clear⟩ :=
    start_sending_with_initial_count_spec bR bM eR eM lw c
  obtain rfl : row = actual := Result.ok_injective (run.symm.trans selected)
  refine ⟨fun owed => ?_, ?_⟩
  · rw [clear] at owed
    cases owed
  · rw [reopen]
    exact saved

#print axioms start_sending_initial_count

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
      c'.reset = .None ∧
      c'.reports = c.reports ∧
      c'.send.iss = seq.CYCLE ∧
      c'.send.una = seq.CYCLE ∧
      c'.send.next = seq.CYCLE ∧
      c'.send.max = seq.CYCLE ∧
      c'.send.window = 0#u64 ∧
      c'.send.max_window = 0#u64 ∧
      c'.send.fin = .None ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.send.buffer.start = 0#usize ∧
      c'.send.buffer.len = 0#usize ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.buffer.start = 0#usize ∧
      c'.recv.buffer.len = 0#usize ∧
      c'.recv.early.rows = c.recv.early.rows ∧
      c'.recv.early.len = 0#usize ∧
      c'.recv.fin = false ∧
      c'.sacked.rows = c.sacked.rows ∧
      c'.sacked.len = 0#usize ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val = tcpShiftFor (lw.view c.recv.buffer.storage).length ∧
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

#print axioms start_sending_full_spec

theorem window_offered_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E)
    (hbuf_le : c.recv.buffer.len.val ≤ (lw.view c.recv.buffer.storage).length)
    (hsh : c.agreed.receive_shift.val ≤ 14)
    (hkept_add : (c.recv.edge.val - c.recv.next.val) + c.agreed.send_mss.val ≤ U64.max) :
    ∃ w : U64, conn.Conn.window_offered bR bM eR eM c = ok w := by
  unfold conn.Conn.window_offered conn.Conn.receive_window conn.Conn.room ring.Ring.room
    conn.Conn.update_step ring.Ring.capacity seq.sub0
  simp only [bind_ok, lw.as_ref]
  obtain ⟨rm, hrm, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := Slice.len (lw.view c.recv.buffer.storage)) (y := c.recv.buffer.len)
      (by simpa [Slice.len_val] using hbuf_le))
  rw [hrm, bind_ok]
  simp only [bind_ok]
  by_cases heq : UScalar.cast .U64 rm = core.num.U64.saturating_sub c.recv.edge c.recv.next
  · simp only [heq, ↓reduceIte]
    exact ⟨_, rfl⟩
  · simp only [heq, ↓reduceIte]
    obtain ⟨half, hhalf, _⟩ :=
      UScalar.div_spec (x := Slice.len (lw.view c.recv.buffer.storage)) (y := 2#usize) (by decide)
    rw [hhalf, bind_ok]
    simp only [lift, bind_ok]
    obtain ⟨step, hstep, hstepv⟩ := min64_spec (UScalar.cast .U64 half) c.agreed.send_mss
    rw [hstep, bind_ok]
    have hkept_val : (core.num.U64.saturating_sub c.recv.edge c.recv.next).val =
        c.recv.edge.val - c.recv.next.val := TcpLayerScoreboard.sat_val c.recv.edge c.recv.next
    obtain ⟨sum, hsum, _⟩ := ok_of_spec
      (UScalar.add_spec (x := core.num.U64.saturating_sub c.recv.edge c.recv.next) (y := step) (by
        have : step.val ≤ c.agreed.send_mss.val := by omega
        scalar_tac))
    rw [hsum, bind_ok]
    by_cases hge : UScalar.cast .U64 rm >= sum
    · simp only [hge, ↓reduceIte]
      obtain ⟨i2, hi2, hi2v, -⟩ := ok_of_spec
        (UScalar.ShiftLeft_IScalar_spec 1#u64 31#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
      have hi2_le : i2.val ≤ seq.LIMIT.val := by
        rw [hi2v, Nat.shiftLeft_eq]
        have h1 : (1#u64 : U64).val = 1 := rfl
        have h31 : (31#i32 : I32).toNat = 31 := by decide
        have hsz : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
        have hlim : seq.LIMIT.val = 4611686018427387904 := by simp [seq.LIMIT]
        rw [h1, h31, hsz]
        have hlt : 1 * (2 : Nat) ^ 31 < 2 ^ 64 := by norm_num
        rw [Nat.mod_eq_of_lt hlt]
        have hpow : 1 * (2 : Nat) ^ 31 = 2147483648 := by norm_num
        omega
      obtain ⟨i3, hi3, -⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := i2) hi2_le)
      rw [hi2, bind_ok, hi3, bind_ok]
      by_cases hnl : c.recv.next >= i3
      · simp only [hnl, ↓reduceIte]
        unfold conn.Conn.window_offered_near_limit
        have hsh_lt : c.agreed.receive_shift.val < UScalarTy.U64.numBits := by
          simp [UScalarTy.numBits]; omega
        obtain ⟨j0, hj0, -⟩ := ok_of_spec
          (UScalar.ShiftLeft_spec 65535#u64 c.agreed.receive_shift (UScalar.size .U64) hsh_lt rfl)
        obtain ⟨j1, hj1, -⟩ := min64_spec (UScalar.cast .U64 rm) j0
        have hlim1 : (1#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT]
        obtain ⟨j3, hj3, -⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := 1#u64) hlim1)
        rw [hj0, bind_ok, hj1, bind_ok, lift, bind_ok, hj3, bind_ok]
        split <;> exact ⟨_, rfl⟩
      · simp only [hnl, ↓reduceIte]
        exact ⟨_, rfl⟩
    · simp only [hge, ↓reduceIte]
      exact ⟨_, rfl⟩

theorem offer_window_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E)
    (hbuf_le : c.recv.buffer.len.val ≤ (lw.view c.recv.buffer.storage).length)
    (hsh : c.agreed.receive_shift.val ≤ 14)
    (hkept_add : (c.recv.edge.val - c.recv.next.val) + c.agreed.send_mss.val ≤ U64.max)
    (hnxt_add : c.recv.next.val + 65535 * 2 ^ 14 ≤ U64.max) :
    ∃ edge' : U64,
      arrive.Conn.offer_window bR bM eR eM c = ok { c with recv := { c.recv with edge := edge' } } ∧
      c.recv.edge.val ≤ edge'.val ∧
      c.recv.next.val ≤ edge'.val ∧
      edge'.val ≤ max c.recv.edge.val (c.recv.next.val + 65535 * 2 ^ c.agreed.receive_shift.val) := by
  unfold arrive.Conn.offer_window
  obtain ⟨w, hw⟩ := window_offered_spec bR bM eR eM lw c hbuf_le hsh hkept_add
  rw [hw, bind_ok]
  have hsh_lt : c.agreed.receive_shift.val < UScalarTy.U64.numBits := by
    simp [UScalarTy.numBits]; omega
  obtain ⟨wsh, hwsh, -, -⟩ := ok_of_spec
    (UScalar.ShiftRight_spec w c.agreed.receive_shift hsh_lt)
  rw [hwsh, bind_ok]
  obtain ⟨fld, hfld, hfldv⟩ := min64_spec wsh 65535#u64
  rw [hfld, bind_ok]
  obtain ⟨fsh, hfsh, hfshv, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_spec fld c.agreed.receive_shift (UScalar.size .U64) hsh_lt rfl)
  rw [hfsh, bind_ok]
  have hfsh_le : fsh.val ≤ 65535 * 2 ^ c.agreed.receive_shift.val := by
    rw [hfshv, Nat.shiftLeft_eq]
    have hf1 : fld.val ≤ 65535 := by have : (65535#u64 : U64).val = 65535 := rfl; omega
    have hpow : 2 ^ c.agreed.receive_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hsh
    have hlt64 : fld.val * 2 ^ c.agreed.receive_shift.val < UScalar.size .U64 := by
      have h1 : fld.val * 2 ^ c.agreed.receive_shift.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hf1 hpow
      have h2 : UScalar.size .U64 = 2 ^ 64 := by scalar_tac
      omega
    rw [Nat.mod_eq_of_lt hlt64]
    exact Nat.mul_le_mul_right _ hf1
  have hpow14 : 2 ^ c.agreed.receive_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hsh
  obtain ⟨ed, hed, hedv⟩ := ok_of_spec
    (UScalar.add_spec (x := c.recv.next) (y := fsh) (by
      have : fsh.val ≤ 65535 * 2 ^ 14 := le_trans hfsh_le (Nat.mul_le_mul_left _ hpow14)
      scalar_tac))
  rw [hed, bind_ok]
  unfold seq.max64
  by_cases hlt : c.recv.edge < ed
  · simp only [hlt, ↓reduceIte, bind_ok]
    refine ⟨ed, rfl, by scalar_tac, by omega, ?_⟩
    exact le_trans (by omega) (Nat.le_max_right _ _)
  · simp only [hlt, ↓reduceIte, bind_ok]
    refine ⟨c.recv.edge, rfl, le_rfl, by scalar_tac, Nat.le_max_left _ _⟩

private theorem bind_eq_ok {α β : Type} {x : Result α} {k : α → Result β} {v : α}
    (h : x = ok v) : (do let a ← x; k a) = k v := by
  rw [h, bind_ok]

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
      c'.agreed.send_mss.val ≤ 1460 ∧
      (c'.agreed.receive_mss = conn.MSS_V4 ∨ c'.agreed.receive_mss = conn.MSS_V6) ∧
      c'.agreed.send_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.congestion.mss = c'.agreed.send_mss ∧
      c'.congestion.recover = c.send.iss ∧
      c'.congestion.recovery = .None ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  unfold arrive.Conn.agree
  let v6 : Bool := match c.ends.network with | .V4 _ _ => false | .V6 _ _ => true
  rw [bind_eq_ok (v := (c.ends.network, v6)) (by dsimp only [v6]; cases c.ends.network <;> rfl)]
  simp only [uncurry_apply_pair]
  let d : U64 := if v6 then conn.DEFAULT_MSS_V6 else conn.DEFAULT_MSS_V4
  let o : U64 := if v6 then conn.MSS_V6 else conn.MSS_V4
  have ho_eq : o = conn.MSS_V4 ∨ o = conn.MSS_V6 := by
    dsimp only [o]; cases hv6 : v6 <;> simp
  have ho_le : o.val ≤ 1460 := by
    dsimp only [o]; cases hv6 : v6 <;> simp [conn.MSS_V4, conn.MSS_V6]
  rw [bind_eq_ok (v := (d, o)) (by dsimp only [d, o]; cases hv6 : v6 <;> rfl)]
  simp only [uncurry_apply_pair]
  let peer : U64 := match mss with | none => d | some m => UScalar.cast .U64 m
  rw [bind_eq_ok (v := peer) (by dsimp only [peer]; cases mss <;> rfl)]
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
  let tsTuple : U32 × conn.Stamps × conn.KarnRtt × conn.RecvCold × U64 :=
    if c.offer_timestamps then
      match stamps with
      | none => (c.ts_recent, conn.Stamps.Off, c.karn, c.recv_cold, 0#u64)
      | some p =>
        (p.1, conn.Stamps.On, { c.karn with active := false },
          { c.recv_cold with ts_recent_at := c.now }, arrive.TIMESTAMPS_LEN)
    else (c.ts_recent, conn.Stamps.Off, c.karn, c.recv_cold, 0#u64)
  rw [bind_eq_ok (v := (tsTuple.1, tsTuple.2.1, tsTuple.2.2.1, tsTuple.2.2.2.1, tsTuple.2.2.2.2)) (by
    dsimp only [tsTuple]
    cases c.offer_timestamps with
    | false => rfl
    | true => cases stamps <;> rfl)]
  simp only [uncurry_apply_pair]
  let bs1 : Bool := match sack_perm with | .No => false | .Yes => true
  rw [bind_eq_ok (v := bs1) (by dsimp only [bs1]; cases sack_perm <;> rfl)]
  let sk : conn.Sack := if bs1 then .On else .Off
  rw [bind_eq_ok (v := sk) (by dsimp only [sk]; cases hbs : bs1 <;> rfl)]
  obtain ⟨i3, hi3, hi3v⟩ := min64_spec peer o
  rw [hi3, bind_ok]
  obtain ⟨i4, hi4, hi4v⟩ := min64_spec i3 c.send_cold.path_mss
  rw [hi4, bind_ok]
  unfold seq.sub0
  simp only [bind_ok]
  rw [bind_eq_ok (v := bs1) (by dsimp only [bs1]; cases sack_perm <;> rfl)]
  let rep : congestion.Repair := if bs1 then .Sack else .Partial
  rw [bind_eq_ok (v := rep) (by dsimp only [rep]; cases hbs : bs1 <;> rfl)]
  have hi5_le : (core.num.U64.saturating_sub i4 tsTuple.2.2.2.2).val ≤ 1460 := by
    rw [TcpLayerScoreboard.sat_val]
    omega
  obtain ⟨cg, hcg, hcg_mss, -, -, hcg_rec, hcg_ry, -, -⟩ :=
    congestion_opened_spec (core.num.U64.saturating_sub i4 tsTuple.2.2.2.2) c.send.iss rep (by omega)
  rw [hcg, bind_ok]
  obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM _
  rw [hm]
  refine ⟨_, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, hi5_le, ho_eq, hss_le, hrs_le, hcg_mss, hcg_rec, hcg_ry,
    cold_mask_val_and_eq hcd⟩
  cases c.ends; rfl

/-- Active OPEN clears the live echo and discards any old saved echo. -/
theorem open_active_echo {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) {c row : conn.Conn B E}
    {ends : conn.Ends} {now : U64} {reply : core.result.Result Unit user.CallError}
    (run : user.Conn.open_active bR bM eR eM c ends now = ok (reply, row))
    (echo : TcpLayerTopCloseArriveSpec.EchoRow c) :
    TcpLayerTopCloseArriveSpec.EchoRow row := by
  unfold user.Conn.open_active at run
  obtain ⟨refusal, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  cases refusal with
  | some _ =>
    have same := (Prod.mk.inj (Result.ok_injective run)).2
    rw [← same]
    exact echo
  | none =>
    obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨_, started, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨⟨_, _⟩, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨_, cleared, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    obtain ⟨_, refreshed, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    have same := (Prod.mk.inj (Result.ok_injective run)).2
    rw [← same]
    have live := start_sending_echo_clear bR bM eR eM lw _ _ started
    have next := TcpLayerTopCloseArriveSpec.refresh_cold_mask_echo bR bM eR eM refreshed (by
      refine ⟨?_, TcpLayerTopCloseArriveSpec.reopen_none_echo cleared⟩
      intro owed
      change _ = true at owed
      rw [live] at owed
      cases owed)
    exact next

/-- The CONNECT clock step preserves the rows. The selected row is
initialized by OPEN and stored with its timestamp offset. -/
theorem tcp_connect_echo {M B E R O : Type} {mem : memory.Memory M B E R O}
    (laws : TcpStorageLaws mem)
    {s next : Tcp M B E R O} {i n : Usize} {ends : conn.Ends} {now : U64}
    {reply : core.result.Result Name user.CallError}
    (run : Tcp.connect mem s i ends now = ok (reply, next))
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (echo : TcpLayerTopCloseArriveSpec.RowsEcho mem s) :
    TcpLayerTopCloseArriveSpec.RowsEcho mem next := by
  unfold Tcp.connect at run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  dsimp only at run
  split at run
  · rw [← (Prod.mk.inj (Result.ok_injective run)).2]
    exact echo
  · obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
    split at run
    · rw [← (Prod.mk.inj (Result.ok_injective run)).2]
      exact echo
    · obtain ⟨⟨_, stepped⟩, stamp, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      obtain ⟨eff, actual, _⟩ := TcpLayerTopHandshakeSpecs.step_clock_spec mem s now
      have same : stepped = { s with clock := eff } :=
        (Prod.mk.inj (Result.ok_injective (stamp.symm.trans actual))).2
      have rows : stepped.rows = s.rows := by rw [same]
      have before := echo.frame rows
      have countBefore : mem.fictionet_corelayerRowsSelf_RowsConnInst.count stepped.rows = ok n := by
        rw [rows]
        exact count
      obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      obtain ⟨⟨selected, back⟩, pick, run⟩ := TcpLayerScoreboard.bind_ok_inv run
      simp only [uncurry_apply_pair] at run
      cases selected with
      | none =>
        rw [← (Prod.mk.inj (Result.ok_injective run)).2]
        exact before.frame (laws.rows.2.2.2 stepped.rows i back pick)
      | some _ =>
        obtain ⟨⟨status, _⟩, opened, run⟩ := TcpLayerScoreboard.bind_ok_inv run
        simp only [uncurry_apply_pair] at run
        have after := open_active_echo _ _ _ _ (bufLaw laws) opened
          (before.picked laws.rows countBefore pick)
        cases status <;>
          rw [← (Prod.mk.inj (Result.ok_injective run)).2] <;>
          exact before.store laws.rows pick rfl after

/-- The advertised edge update has no effect on either echo obligation. -/
theorem offer_window_echo {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {c row : conn.Conn B E}
    (run : arrive.Conn.offer_window bR bM eR eM c = ok row)
    (echo : TcpLayerTopCloseArriveSpec.EchoRow c) :
    TcpLayerTopCloseArriveSpec.EchoRow row := by
  unfold arrive.Conn.offer_window at run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  rw [← Result.ok_injective run]
  exact echo

/-- Receiving the opening SYN initializes the live echo. Negotiating ECN
after that initialization keeps the echo valid. -/
theorem accept_syn_echo {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) {c row : conn.Conn B E}
    {mss : Option U16} {scale : Option U8} {sack : fictionet_proto_tcp.segment.Permitted}
    {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (run : user.Conn.accept_syn bR bM eR eM c mss scale sack seg ends now = ok row)
    (saved : TcpLayerTopCloseArriveSpec.EchoNegotiated c.reopen.saved.agreed c.reopen.saved.ecn) :
    TcpLayerTopCloseArriveSpec.EchoRow row := by
  unfold user.Conn.accept_syn at run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, started, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  have afterStart := start_sending_echo_row bR bM eR eM lw _ _ started saved
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨agreedRow, agree, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  have afterAgree := TcpLayerTopCloseArriveSpec.agree_echo bR bM eR eM agree afterStart
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨agreed, negotiated, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  have live : TcpLayerTopCloseArriveSpec.EchoNegotiated agreed agreedRow.ecn := by
    split at negotiated
    · rw [← Result.ok_injective negotiated]
      exact fun _ => rfl
    · rw [← Result.ok_injective negotiated]
      exact afterAgree.1
  obtain ⟨_, _, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, refreshed, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  obtain ⟨_, offered, run⟩ := TcpLayerScoreboard.bind_ok_inv run
  have next := offer_window_echo bR bM eR eM offered
    (TcpLayerTopCloseArriveSpec.refresh_cold_mask_echo bR bM eR eM refreshed
      ⟨live, afterAgree.2⟩)
  rw [← Result.ok_injective run]
  exact next

theorem open_active_full_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (ends : conn.Ends) (now : U64)
    (href : user.Conn.open_active_refusal c ends = ok none) :
    ∃ c' : conn.Conn B E,
      (user.Conn.open_active bR bM eR eM c ends now = ok (.Ok (), c') ∧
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
      c'.reset = .None ∧
      c'.reports.pending = false ∧
      c'.send.iss = seq.CYCLE ∧
      c'.send.una = seq.CYCLE ∧
      c'.send.next = seq.CYCLE ∧
      c'.send.max = seq.CYCLE ∧
      c'.send.window = 0#u64 ∧
      c'.send.max_window = 0#u64 ∧
      c'.send.fin = .None ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.send.buffer.start = 0#usize ∧
      c'.send.buffer.len = 0#usize ∧
      c'.recv.irs = seq.CYCLE ∧
      c'.recv.next = seq.CYCLE ∧
      c'.recv.edge = seq.CYCLE ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.buffer.start = 0#usize ∧
      c'.recv.buffer.len = 0#usize ∧
      c'.recv.early.rows = c.recv.early.rows ∧
      c'.recv.early.len = 0#usize ∧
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
      c'.retrans.r1_ms = conn.RetransLimits.DEFAULT.r1_ms ∧
      c'.retrans.r2_ms = conn.RetransLimits.DEFAULT.r2_ms ∧
      c'.retrans.r2_syn_ms = conn.RetransLimits.DEFAULT.r2_syn_ms ∧
      c'.retrans.una_since = now ∧
      c'.retrans.r1_advised = false ∧
      c'.retrans.negative_advice_owed = false ∧
      c'.tos = 0#u8 ∧
      c'.hop_limit = none ∧
      c'.reports.enabled = conn.ReportSwitch.On ∧
      c'.challenge = conn.ChallengeLimit.DEFAULT ∧
      c'.ecn = conn.EcnState.OFF ∧
      c'.cc = conn.Cc.DEFAULT ∧
      c'.offer_timestamps = false ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val = tcpShiftFor (lw.view c.recv.buffer.storage).length ∧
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
  unfold user.Conn.open_active
  rw [href, bind_ok]
  obtain ⟨m0, hres, -⟩ := reset_settings_spec bR bM eR eM c
  rw [hres, bind_ok]
  let c0 : conn.Conn B E :=
    { c with
      nagle := conn.Nagle.On, idle := conn.Idle.Off, keep_alive_owed := conn.KeepAlive.No,
      ack_delay_ms := 0#u64,
      keep_alive_ms := seq.FAR, user_timeout_ms := seq.FAR,
      keep_alive_at := seq.FAR, user_timeout_at := seq.FAR,
      retrans := conn.RetransLimits.DEFAULT, tos := 0#u8, hop_limit := none,
      reports := { c.reports with enabled := conn.ReportSwitch.On },
      challenge := conn.ChallengeLimit.DEFAULT, ecn := conn.EcnState.OFF,
      cc := conn.Cc.DEFAULT, offer_timestamps := false, cold_mask := m0 }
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
  obtain ⟨s1, h1facts, h1empty⟩ := start_sending_full_spec bR bM eR eM lw
      { c0 with
        owes := true, now := now, ends := ends, tx_base_sum := i4, tx_max_len := ml,
        opened := .Active, generation := core.num.U64.wrapping_add c0.generation 1#u64 }
  obtain ⟨hs1, -, h1_gen, h1_ends, -, h1_op, -, h1_now, h1_owes, h1_txb, h1_txm,
      h1_ack, h1_isn, h1_rst, h1_rep, h1_iss, h1_una, h1_nxt, h1_max, h1_wnd, h1_mwnd,
      h1_fin, h1_sbs, h1_sbst, h1_sbl, h1_rbs, h1_rbst, h1_rbl, h1_er, h1_el, h1_rf,
      h1_sr, h1_sl, h1_shle, h1_sheq, -, -, -, -, -, h1_tr, h1_tp, h1_ttw, h1_ta, h1_tw, h1_cd⟩ := h1facts
  have hc_cl : c.state = .Closed ∨ c.state = .Listen := by
    unfold user.Conn.open_active_refusal at href
    cases hst : c.state <;> simp [hst] at href
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h1_set : s1.nagle = conn.Nagle.On ∧ s1.idle = conn.Idle.Off ∧
      s1.ack_delay_ms = 0#u64 ∧ s1.keep_alive_ms = seq.FAR ∧
      s1.user_timeout_ms = seq.FAR ∧ s1.keep_alive_at = seq.FAR ∧
      s1.user_timeout_at = seq.FAR ∧
      s1.retrans.r1_ms = conn.RetransLimits.DEFAULT.r1_ms ∧
      s1.retrans.r2_ms = conn.RetransLimits.DEFAULT.r2_ms ∧
      s1.retrans.r2_syn_ms = conn.RetransLimits.DEFAULT.r2_syn_ms ∧
      s1.retrans.una_since = now ∧
      s1.retrans.r1_advised = false ∧
      s1.retrans.negative_advice_owed = false ∧
      s1.tos = 0#u8 ∧ s1.hop_limit = none ∧ s1.challenge = conn.ChallengeLimit.DEFAULT ∧
      s1.ecn = conn.EcnState.OFF ∧ s1.cc = conn.Cc.DEFAULT ∧ s1.offer_timestamps = false := by
    unfold user.Conn.start_sending at hs1
    obtain ⟨start, urg, hst, -, -⟩ := seat_iss_spec bR bM eR eM _ 0#u32
    rw [hst, bind_ok] at hs1
    unfold assemble.Runs.clear ring.Ring.clear ring.Ring.capacity at hs1
    simp only [bind_ok, lw.as_ref] at hs1
    obtain ⟨sh, hsh, -, -⟩ := shift_for_spec (Slice.len (lw.view c0.recv.buffer.storage))
    rw [hsh, bind_ok] at hs1
    have hdef : ∃ tc, fictionet_core.rtt.TcpConfig.Insts.CoreDefaultDefault.default = ok tc := ⟨_, rfl⟩
    obtain ⟨tc, htc⟩ := hdef
    rw [htc, bind_ok] at hs1
    have hrtt : ∃ t, fictionet_core.rtt.Tcp.new tc = ok t := by
      unfold fictionet_core.rtt.Tcp.new; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
    obtain ⟨t, ht⟩ := hrtt
    rw [ht, bind_ok] at hs1
    obtain ⟨cg, hcg, -, -, -, -, -, -, -⟩ := congestion_opened_spec conn.DEFAULT_MSS_V4 start .Partial
      (by simp [conn.DEFAULT_MSS_V4])
    rw [hcg, bind_ok] at hs1
    simp only [lift, bind_ok] at hs1
    unfold alive.Conn.start_idle at hs1
    obtain ⟨ka, ut, idle1, w, harm, -, -, hcl_far, -, -⟩ := arm_idle_spec bR bM eR eM _
    rw [harm, bind_ok] at hs1
    obtain ⟨hka, hut, -⟩ := hcl_far hc_cl
    obtain ⟨m1, hm1, -⟩ := refresh_cold_mask_spec bR bM eR eM _
    rw [hm1] at hs1
    obtain rfl := TcpLayerScoreboard.ok_inj hs1
    exact ⟨rfl, rfl, rfl, rfl, rfl, hka, hut, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      by simp [c0, conn.EcnState.OFF], by simp [c0, conn.Cc.DEFAULT], rfl⟩
  rw [hs1, bind_ok]
  have hmss : ∃ r_mss s_mss : U64,
      user.Conn.mss_for bR bM eR eM ends.network = ok (r_mss, s_mss) ∧
      0 < s_mss.val ∧ s_mss.val ≤ 65535 := by
    unfold user.Conn.mss_for
    cases ends.network with
    | V4 _ _ => exact ⟨conn.MSS_V4, conn.DEFAULT_MSS_V4, rfl, by simp [conn.DEFAULT_MSS_V4], by simp [conn.DEFAULT_MSS_V4]⟩
    | V6 _ _ => exact ⟨conn.MSS_V6, conn.DEFAULT_MSS_V6, rfl, by simp [conn.DEFAULT_MSS_V6], by simp [conn.DEFAULT_MSS_V6]⟩
  obtain ⟨r_mss, s_mss, hmss, hsm_pos, hsm_le⟩ := hmss
  rw [hmss, bind_ok, uncurry_apply_pair]
  obtain ⟨cg, hcg, hcg_mss, hcg_cwnd, -, -, -, -, -⟩ := congestion_opened_spec s_mss s1.send.iss .Partial hsm_le
  rw [hcg, bind_ok]
  obtain ⟨rs, hrs, -⟩ := reopenState_none_spec
  rw [hrs, bind_ok]
  obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM _
  rw [hm, bind_ok]
  refine ⟨_, ⟨rfl, rfl, h1_gen, h1_ends, h1_op, h1_now, h1_owes, rfl,
    ⟨⟨pc, by rw [h1_ends]; exact hpc, by rw [h1_txb, h1_ends, hi4v, hi2v, hlp, hrp]⟩,
     by rw [h1_ends, h1_txm]; exact hml⟩,
    h1_ack, h1_isn, h1_rst, rfl, h1_iss, h1_una, h1_nxt, h1_max, h1_wnd, h1_mwnd,
    h1_fin, h1_sbs, h1_sbst, h1_sbl, rfl, rfl, rfl, h1_rbs, h1_rbst, h1_rbl, h1_er, h1_el, h1_rf,
    h1_sr, h1_sl,
    h1_set.1, h1_set.2.1, h1_set.2.2.1, h1_set.2.2.2.1, h1_set.2.2.2.2.1, h1_set.2.2.2.2.2.1,
    h1_set.2.2.2.2.2.2.1, h1_set.2.2.2.2.2.2.2.1, h1_set.2.2.2.2.2.2.2.2.1,
    h1_set.2.2.2.2.2.2.2.2.2.1, h1_set.2.2.2.2.2.2.2.2.2.2.1, h1_set.2.2.2.2.2.2.2.2.2.2.2.1,
    h1_set.2.2.2.2.2.2.2.2.2.2.2.2.1, h1_set.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1_set.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, by simp [h1_rep, c0],
    h1_set.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1_set.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h1_set.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h1_set.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    h1_shle, h1_sheq,
    by rw [hcg_mss]; exact hsm_pos, hcg_cwnd hsm_pos,
    h1_tr, h1_tp, h1_ttw, h1_ta, h1_tw, (cold_mask_val_and_eq hcd).trans h1_cd⟩, h1empty⟩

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
      c'.reset = .None ∧
      c'.reports.pending = false ∧
      c'.send.iss = seq.CYCLE ∧
      c'.send.una = seq.CYCLE ∧
      c'.send.next = seq.CYCLE ∧
      c'.send.max = seq.CYCLE ∧
      c'.send.window = 0#u64 ∧
      c'.send.max_window = 0#u64 ∧
      c'.send.fin = .None ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.send.buffer.start = 0#usize ∧
      c'.send.buffer.len = 0#usize ∧
      c'.recv.irs = seq.CYCLE ∧
      c'.recv.next = seq.CYCLE ∧
      c'.recv.edge = seq.CYCLE ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.buffer.start = 0#usize ∧
      c'.recv.buffer.len = 0#usize ∧
      c'.recv.early.rows = c.recv.early.rows ∧
      c'.recv.early.len = 0#usize ∧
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
      c'.retrans.r1_ms = conn.RetransLimits.DEFAULT.r1_ms ∧
      c'.retrans.r2_ms = conn.RetransLimits.DEFAULT.r2_ms ∧
      c'.retrans.r2_syn_ms = conn.RetransLimits.DEFAULT.r2_syn_ms ∧
      c'.retrans.una_since = now ∧
      c'.retrans.r1_advised = false ∧
      c'.retrans.negative_advice_owed = false ∧
      c'.tos = 0#u8 ∧
      c'.hop_limit = none ∧
      c'.reports.enabled = conn.ReportSwitch.On ∧
      c'.challenge = conn.ChallengeLimit.DEFAULT ∧
      c'.ecn = conn.EcnState.OFF ∧
      c'.cc = conn.Cc.DEFAULT ∧
      c'.offer_timestamps = false ∧
      c'.agreed.receive_shift.val ≤ 14 ∧
      c'.agreed.receive_shift.val = tcpShiftFor (lw.view c.recv.buffer.storage).length ∧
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

#print axioms open_active_full_spec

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
      c'.reset = .None ∧
      c'.reports = c.reports ∧
      c'.send.iss = seq.CYCLE ∧
      c'.send.una = seq.CYCLE ∧
      c'.send.next = seq.CYCLE ∧
      c'.send.max = seq.CYCLE ∧
      c'.send.window.val = seg.window.val ∧
      c'.send.fin = .None ∧
      c'.send.buffer.storage = c.send.buffer.storage ∧
      c'.send.buffer.start = 0#usize ∧
      c'.send.buffer.len = 0#usize ∧
      c'.recv.irs.val = seq.CYCLE.val + seg.seq.val ∧
      c'.recv.next.val = seq.CYCLE.val + seg.seq.val + 1 ∧
      c'.recv.next.val ≤ c'.recv.edge.val ∧
      c'.recv.buffer.storage = c.recv.buffer.storage ∧
      c'.recv.buffer.start = 0#usize ∧
      c'.recv.buffer.len = 0#usize ∧
      c'.recv.early.rows = c.recv.early.rows ∧
      c'.recv.early.len = 0#usize ∧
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
  unfold user.Conn.accept_syn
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
  obtain ⟨s1, hs1, -, h1_gen, h1_ends, h1_bnd, -, -, h1_now, h1_owes, h1_txb, h1_txm,
      h1_ack, h1_isn, h1_rst, h1_rep, h1_iss, h1_una, h1_nxt, h1_max, -, -,
      h1_fin, h1_sbs, h1_sbst, h1_sbl, h1_rbs, h1_rbst, h1_rbl, h1_er, h1_el, h1_rf,
      h1_sr, h1_sl, h1_shle, -, -, -, -, -, -, h1_tr, h1_tp, h1_ttw, h1_ta, h1_tw, h1_cd⟩ :=
    start_sending_spec bR bM eR eM lw
      { c with owes := true, now := now, ends := ends, tx_base_sum := i4, tx_max_len := ml }
  rw [hs1, bind_ok]
  have hcap_eq : ring.Ring.capacity bR bM s1.recv.buffer = ok (Slice.len (lw.view s1.recv.buffer.storage)) := by
    unfold ring.Ring.capacity; simp [lw.as_ref]
  rw [hcap_eq, bind_ok]
  obtain ⟨sh, hsh, hsh_le, -⟩ := shift_for_spec (Slice.len (lw.view s1.recv.buffer.storage))
  rw [hsh, bind_ok]
  have hsq := fromU64U32_val seg.seq
  have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
  obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from seg.seq) (by scalar_tac))
  rw [hi7, bind_ok]
  obtain ⟨i8, hi8, hi8v⟩ := ok_of_spec (UScalar.add_spec (x := i7) (y := 1#u64) (by scalar_tac))
  rw [hi8, bind_ok]
  obtain ⟨s2, hs2, -, h2_gen, h2_ends, h2_bnd, -, -, h2_now, h2_owes, h2_txb, h2_txm,
      h2_ack, h2_isn, h2_rst, h2_snd, h2_rcv, h2_sck, h2_tm, h2_rep, -, h2_smss, -,
      h2_ss, h2_rs, -, -, -, h2_cd⟩ :=
    agree_spec bR bM eR eM
      { s1 with
        last_ack_sent := i8,
        recv := { s1.recv with next := i8, edge := i8, irs := i7, urgent := i8 },
        recv_cold := { s1.recv_cold with consumed := i8 } }
      mss ws seg.stamps sack_perm sh hsh_le
  rw [hs2, bind_ok]
  let b : Bool := match s2.ecn.enabled with | .Off => false | .On => true
  rw [bind_eq_ok (v := b) (by dsimp only [b]; cases s2.ecn.enabled <;> rfl)]
  have hece : ∃ b1 : Bool, arrive.has seg.flags arrive.ECE = ok b1 :=
    ⟨_, by unfold arrive.has; simp only [lift, bind_ok]; rfl⟩
  have hcwr : ∃ b2 : Bool, arrive.has seg.flags arrive.CWR = ok b2 :=
    ⟨_, by unfold arrive.has; simp only [lift, bind_ok]; rfl⟩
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
      state := .SynReceived, agreed := a,
      send := { s2.send with window := i9, wl1 := s2.recv.irs, max_window := 0#u64 } }
  rw [hm, bind_ok]
  have hbuf0 : s2.recv.buffer.len.val ≤ (lw.view s2.recv.buffer.storage).length := by
    rw [h2_rcv]; dsimp only; rw [h1_rbl]; exact Nat.zero_le _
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
  obtain ⟨edge', hoff, -, hnxt_le_ed, -⟩ :=
    offer_window_spec bR bM eR eM lw
      { s2 with
        agreed := a, cold_mask := m, state := .SynReceived,
        send := { s2.send with window := i9, wl1 := s2.recv.irs, max_window := 0#u64 } }
      hbuf0 (by rw [ha_rs]; exact h2_rs) hkept0 hnxt0
  rw [hoff, bind_ok]
  refine ⟨_, rfl, rfl, h2_gen.trans h1_gen, h2_ends.trans h1_ends, h2_bnd.trans h1_bnd,
    h2_now.trans h1_now, h2_owes.trans h1_owes, rfl,
    ⟨⟨pc, by rw [h2_ends, h1_ends]; exact hpc,
      by rw [h2_txb, h1_txb, h2_ends, h1_ends, hi4v, hi2v, hlp, hrp]⟩,
     by rw [h2_ends, h1_ends, h2_txm, h1_txm]; exact hml⟩,
    h2_ack.trans h1_ack, h2_isn.trans h1_isn, h2_rst.trans h1_rst,
    by rw [h2_rep]; exact h1_rep,
    by rw [h2_snd]; exact h1_iss, by rw [h2_snd]; exact h1_una,
    by rw [h2_snd]; exact h1_nxt, by rw [h2_snd]; exact h1_max,
    hi9, by rw [h2_snd]; exact h1_fin,
    by rw [h2_snd]; exact h1_sbs, by rw [h2_snd]; exact h1_sbst, by rw [h2_snd]; exact h1_sbl,
    by rw [h2_rcv]; dsimp only; omega,
    by rw [h2_rcv]; dsimp only; omega,
    hnxt_le_ed,
    by rw [h2_rcv]; exact h1_rbs, by rw [h2_rcv]; exact h1_rbst, by rw [h2_rcv]; exact h1_rbl,
    by rw [h2_rcv]; exact h1_er, by rw [h2_rcv]; exact h1_el, by rw [h2_rcv]; exact h1_rf,
    by rw [h2_sck]; exact h1_sr, by rw [h2_sck]; exact h1_sl,
    by rw [ha_ss]; exact h2_ss, by rw [ha_rs]; exact h2_rs,
    by rw [h2_tm]; exact h1_tr, by rw [h2_tm]; exact h1_tp,
    by rw [h2_tm]; exact h1_ttw, by rw [h2_tm]; exact h1_ta,
    by rw [h2_tm]; exact h1_tw,
    (cold_mask_val_and_eq hcd3).trans (h2_cd.trans h1_cd)⟩

/-! ## `Tcp.take` always falls through to `take_general` when `SYN` is set -/

private theorem be32_layer_spec (bytes : Slice U8) (at' : Usize) (hlt : at'.val + 4 ≤ bytes.val.length) :
    ∃ w : U32, be32 bytes at' = ok w ∧
      w.val =
        (bytes.val[at'.val]'(by omega)).val * 16777216 +
        (bytes.val[at'.val + 1]'(by omega)).val * 65536 +
        (bytes.val[at'.val + 2]'(by omega)).val * 256 +
        (bytes.val[at'.val + 3]'(by omega)).val := by
  have heq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := by
    unfold be32 fictionet_proto_tcp.segment.be32
    rfl
  rw [heq]
  have hlt' : at'.val + 4 ≤ bytes.length := hlt
  obtain ⟨w, hw, hwv⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt')
  refine ⟨w, hw, ?_⟩
  have hget : ∀ (k : Nat) (hk : k < bytes.val.length), (bytes.val[k]!).val = (bytes.val[k]'hk).val := by
    intro k hk
    rw [getElem!_pos bytes.val k hk]
  rw [hwv, hget at'.val (by omega), hget (at'.val + 1) (by omega),
    hget (at'.val + 2) (by omega), hget (at'.val + 3) (by omega)]
  omega

/-- Whenever `bytes` has a valid header length `≥ 20` and its TCP flags byte
(at offset 13) has the `SYN` bit (`0x02`) set, `Tcp.take` cannot take the
pure-ACK fast path and reduces directly to `Tcp.take_general ... false now`. -/
theorem take_falls_to_general_of_syn {M Bf Rn Rw Ow : Type}
    (mem : memory.Memory M Bf Rn Rw Ow) (s : Tcp M Bf Rn Rw Ow)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (syns : Syns) (now : U64)
    (hsyn : ∀ (h20 : 20 ≤ bytes.val.length), (bytes.val[13]'(by omega)).val &&& 2 ≠ 0) :
    ∃ eff, Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      Tcp.take mem s net bytes syns now =
        Tcp.take_general mem { s with clock := eff } net bytes syns false eff := by
  obtain ⟨eff, hclk, -, -, -⟩ := step_clock_spec mem s now
  refine ⟨eff, hclk, ?_⟩
  unfold Tcp.take
  rw [hclk, bind_ok]
  simp only [uncurry_apply_pair]
  by_cases h20 : Slice.len bytes >= 20#usize
  · simp only [h20, ↓reduceIte]
    have hblen : 20 ≤ bytes.val.length := by
      have : (Slice.len bytes).val ≥ 20 := by scalar_tac
      simpa [Slice.len_val] using this
    obtain ⟨w0, hw0, _⟩ := be32_layer_spec bytes 0#usize (by change 0 + 4 ≤ bytes.val.length; omega)
    obtain ⟨seqw, hseqw, _⟩ := be32_layer_spec bytes 4#usize (by change 4 + 4 ≤ bytes.val.length; omega)
    obtain ⟨ackw, hackw, _⟩ := be32_layer_spec bytes 8#usize (by change 8 + 4 ≤ bytes.val.length; omega)
    obtain ⟨w3, hw3, hw3v⟩ := be32_layer_spec bytes 12#usize (by change 12 + 4 ≤ bytes.val.length; omega)
    obtain ⟨w4, hw4, _⟩ := be32_layer_spec bytes 16#usize (by change 16 + 4 ≤ bytes.val.length; omega)
    rw [hw0, bind_ok]
    obtain ⟨i1, hi1, -, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
    rw [hi1, bind_ok]
    simp only [lift, bind_ok]
    rw [hseqw, bind_ok, hackw, bind_ok, hw3, bind_ok]
    obtain ⟨i3, hi3, hi3v, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec w3 28#i32 (by decide) (by decide))
    rw [hi3, bind_ok]
    obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec
      (UScalar.ShiftRight_IScalar_spec w3 16#i32 (by decide) (by decide))
    rw [hi4, bind_ok]
    rw [hw4, bind_ok]
    have hdo_le : (UScalar.cast .Usize i3).val ≤ 15 := by
      rw [UScalar.cast_val_eq]
      have : i3.val ≤ 15 := by
        rw [hi3v, Nat.shiftRight_eq_div_pow]
        have : w3.val < 2 ^ 32 := by scalar_tac
        have : (28#i32 : I32).toNat = 28 := rfl
        rw [this]; omega
      exact le_trans (Nat.mod_le _ _) this
    obtain ⟨hlen, hhlen, _⟩ := ok_of_spec
      (UScalar.mul_spec (x := UScalar.cast .Usize i3) (y := 4#usize) (by
        have := usize_max_ge_40; scalar_tac))
    rw [hhlen, bind_ok]
    have hfl_syn : ((UScalar.cast .U8 (i4 &&& 255#u32)).val &&& 2) ≠ 0 := by
      have hb13 : (bytes.val[13]'(by omega)).val &&& 2 ≠ 0 := hsyn hblen
      have hb12 : (bytes.val[12]'(by omega)).val < 256 := by scalar_tac
      have hb13lt : (bytes.val[13]'(by omega)).val < 256 := by scalar_tac
      have hb14 : (bytes.val[14]'(by omega)).val < 256 := by scalar_tac
      have hb15 : (bytes.val[15]'(by omega)).val < 256 := by scalar_tac
      have hi4_eq : i4.val = (bytes.val[12]'(by omega)).val * 256 + (bytes.val[13]'(by omega)).val := by
        rw [hi4v, Nat.shiftRight_eq_div_pow]
        have h16 : (16#i32 : I32).toNat = 16 := rfl
        have hw3v' : w3.val =
            (bytes.val[12]'(by omega)).val * 16777216 +
            (bytes.val[13]'(by omega)).val * 65536 +
            (bytes.val[14]'(by omega)).val * 256 +
            (bytes.val[15]'(by omega)).val := hw3v
        rw [h16, hw3v']
        omega
      have hcast_eq : (UScalar.cast .U8 (i4 &&& 255#u32)).val = (bytes.val[13]'(by omega)).val := by
        rw [UScalar.cast_val_eq, UScalar.val_and]
        have h255 : (255#u32 : U32).val = 2 ^ 8 - 1 := rfl
        rw [h255, Nat.and_two_pow_sub_one_eq_mod, hi4_eq]
        have hmod : ((bytes.val[12]'(by omega)).val * 256 + (bytes.val[13]'(by omega)).val) % 256 =
            (bytes.val[13]'(by omega)).val := by omega
        have h256 : 2 ^ 8 = 256 := rfl
        rw [h256, hmod]
        exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
      rwa [hcast_eq]
    have hmask :
        ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) ||| arrive.ECE) |||
          arrive.CWR) ||| arrive.ACK) = 247#u8 := by
      apply UScalar.eq_of_val_eq
      simp [arrive.SYN, arrive.RST, arrive.FIN, arrive.URG, arrive.ECE, arrive.CWR, arrive.ACK]
    rw [hmask]
    have hne : ((UScalar.cast .U8 (i4 &&& 255#u32)) &&& 247#u8) ≠ arrive.ACK := by
      intro heq
      have hbit := congrArg (fun x : U8 => x.val.testBit 1) heq
      simp only [UScalar.val_and, Nat.testBit_and, arrive.ACK] at hbit
      have h247 : (247#u8 : U8).val.testBit 1 = true := by decide
      have h16 : (16#u8 : U8).val.testBit 1 = false := by decide
      rw [h247, Bool.and_true, h16] at hbit
      apply hfl_syn
      apply Nat.eq_of_testBit_eq
      intro k
      simp only [Nat.testBit_and, Nat.zero_testBit]
      by_cases hk : k = 1
      · subst hk; rw [hbit]; rfl
      · have : (2 : Nat).testBit k = false := by
          cases k with
          | zero => decide
          | succ k' =>
            cases k' with
            | zero => exact False.elim (hk rfl)
            | succ k'' =>
              exact Nat.testBit_lt_two_pow (by
                calc 2 < 2 ^ 2 := by decide
                _ ≤ 2 ^ (k'' + 2) := Nat.pow_le_pow_right (by omega) (by omega))
        simp [this]
    simp [hne]
  · simp only [h20, ↓reduceIte]

end TcpLayerTopHandshakeConnOps
