import TcpLayerTopHandshakeRowSpecs

/-! # Phase 1 (`Handshake`) connection-level `*_spec` lemmas and refusal `CallObl` helpers

Reusable thin per-function `*_spec` lemmas (named projections only) for:
* `min64_spec`, `timers_settle_spec` (exact 5-way `min`),
* `refresh_cold_mask_spec` (all non-`cold_mask` fields unchanged + `COLD_DEFERRED` bit preserved),
* `shift_for_spec` (matches `tcpShiftFor capacity.val` and `≤ 14`),
* `user_timeout_deadline_spec`, `arm_idle_spec`, `start_idle_spec`, `heard_spec`,
* `seat_iss_spec`, `quoted_ends_spec`, `listen_spec`, `flush_row_reset_spec`,
* `call_refused_of_rowsEquiv`, `call_status_refused`, `call_set_refused`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeSpecs TcpLayerTopHandshakeRowSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeConnSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

/-! ## `seq.min64` and `conn.Timers.settle` -/

theorem min64_spec (a b : U64) :
    ∃ m, seq.min64 a b = ok m ∧ m.val = min a.val b.val := by
  unfold seq.min64
  by_cases h : a < b
  · have hlt : a.val < b.val := h
    exact ⟨a, by simp [h], by omega⟩
  · have hge : b.val ≤ a.val := by have : ¬ a.val < b.val := h; omega
    exact ⟨b, by simp [h], by omega⟩

theorem timers_settle_spec (t : conn.Timers) :
    ∃ w : U64, conn.Timers.settle t = ok { t with wake := w } ∧
      w.val = min t.retransmit.val (min t.persist.val (min t.time_wait.val (min t.ack.val t.idle.val))) := by
  unfold conn.Timers.settle
  obtain ⟨m1, hm1, hm1v⟩ := min64_spec t.retransmit t.persist
  obtain ⟨m2, hm2, hm2v⟩ := min64_spec t.time_wait t.ack
  obtain ⟨m3, hm3, hm3v⟩ := min64_spec m1 m2
  obtain ⟨m4, hm4, hm4v⟩ := min64_spec m3 t.idle
  rw [hm1, bind_ok, hm2, bind_ok, hm3, bind_ok, hm4, bind_ok]
  exact ⟨m4, rfl, by omega⟩

/-! ## `conn.Conn.refresh_cold_mask` -/

private theorem bit_or_deferred_and_deferred (b_tx b_rx : Bool) (orig : U8) :
    let i := UScalar.cast_fromBool .U8 b_tx
    let i1 := UScalar.cast_fromBool .U8 b_rx
    ∀ i2 : U8, i2.val = (i1.val <<< 1) % UScalar.size .U8 →
      (((i ||| i2) ||| (orig &&& conn.COLD_DEFERRED)) &&& conn.COLD_DEFERRED) =
        (orig &&& conn.COLD_DEFERRED) := by
  intro i i1 i2 hi2
  have hdef : conn.COLD_DEFERRED = 4#u8 := by simp [conn.COLD_DEFERRED]
  rw [hdef]
  have hi_val : i.val = 0 ∨ i.val = 1 := by
    cases b_tx <;> simp [i, UScalar.cast_fromBool]
  have hi2_val : i2.val = 0 ∨ i2.val = 2 := by
    cases b_rx
    · left; simp [i1, UScalar.cast_fromBool] at hi2; exact hi2
    · right
      have hsz : UScalar.size .U8 = 256 := by scalar_tac
      simp [i1, UScalar.cast_fromBool, hsz] at hi2
      exact hi2
  have h3_zero : (i.val ||| i2.val) &&& 4 = 0 := by
    rcases hi_val with h1 | h1 <;> rcases hi2_val with h2 | h2 <;> (rw [h1, h2]; decide)
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val_and, UScalar.val_or]
  have h4 : (4#u8 : U8).val = 4 := rfl
  rw [h4]
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [Nat.testBit_and, Nat.testBit_or]
  have h3b : ((i.val ||| i2.val).testBit k && (4 : Nat).testBit k) = false := by
    rw [← Nat.testBit_and, h3_zero]; simp
  cases htk : (4 : Nat).testBit k
  · simp
  · simp [htk] at h3b ⊢; simp [h3b]

private theorem refresh_cold_mask_full {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ mask : U8, conn.Conn.refresh_cold_mask bR bM eR eM c = ok { c with cold_mask := mask } ∧
      (mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) ∧
      ColdMaskSound { c with cold_mask := mask } := by
  have hbits : ∀ (b_tx b_rx : Bool) (orig : U8) (i2 : U8),
      let i := UScalar.cast_fromBool .U8 b_tx
      let i1 := UScalar.cast_fromBool .U8 b_rx
      i2.val = (i1.val <<< 1) % UScalar.size .U8 →
      let m := (i ||| i2) ||| (orig &&& conn.COLD_DEFERRED)
      (b_tx = true → (m.val &&& conn.COLD_TX.val) ≠ 0) ∧
      (b_rx = true → (m.val &&& conn.COLD_RX.val) ≠ 0) := by
    intro b_tx b_rx orig i2 i i1 hi2 m
    have htx : conn.COLD_TX.val = 1 := by simp [conn.COLD_TX]
    have hrx : conn.COLD_RX.val = 2 := by simp [conn.COLD_RX]
    have hsz : UScalar.size .U8 = 256 := by scalar_tac
    refine ⟨fun ht => ?_, fun hr => ?_⟩
    · have hi1 : i.val = 1 := by simp [i, ht, UScalar.cast_fromBool]
      intro hz
      have htb := congrArg (fun x => Nat.testBit x 0) hz
      simp only [m, htx, UScalar.val_and, UScalar.val_or, Nat.testBit_and, Nat.testBit_or,
        hi1, Nat.zero_testBit] at htb
      simp at htb
    · have hi1 : i1.val = 1 := by simp [i1, hr, UScalar.cast_fromBool]
      have hi2v : i2.val = 2 := by rw [hi2, hi1, hsz]; decide
      have h21 : Nat.testBit 2 1 = true := by decide
      intro hz
      have htb := congrArg (fun x => Nat.testBit x 1) hz
      simp only [m, hrx, UScalar.val_and, UScalar.val_or, Nat.testBit_and, Nat.testBit_or,
        hi2v, h21, Nat.zero_testBit] at htb
      simp at htb
  have h1 : ∀ (r : congestion.Recovery) (in_fast : Bool) (o : Option U8) (b : Bool)
      (e : conn.Ecn) (b1 : Bool) (e1 : conn.Ecn) (b2 : Bool)
      (st : conn.State) (b3 : Bool) (s1 : conn.Stamps) (b4 : Bool)
      (a : congestion.Algorithm) (b5 b6 b7 : Bool),
      r = c.congestion.recovery → in_fast = (match r with | .Fast => true | _ => false) →
      o = c.hop_limit → b = o.isSome →
      e = c.ecn.enabled → b1 = (match e with | .On => true | .Off => false) →
      e1 = c.agreed.ecn → b2 = (match e1 with | .On => true | .Off => false) →
      st = c.state → b3 = (match st with | .Closed | .Listen | .SynSent => true | _ => false) →
      s1 = c.agreed.stamps → b4 = (match s1 with | .On => true | .Off => false) →
      a = c.cc.algorithm → b5 = (match a with | .Reno => true | .Cubic => false) →
      b6 = b2 → b7 = b5 →
      ∃ mask : U8,
        (do
          let i ← lift (UScalar.cast_fromBool .U8 ((((((((((((((c.tos != 0#u8) || b) ||
            b1) || b2) || c.ecn.timer_hold) || c.ecn.ece_owed) ||
            c.ecn.cwr_owed) || c.send_cold.urgent_active) ||
            (c.send_cold.prev_loss_end != 0#u64)) || in_fast) || ((¬ b3) &&
            (c.send.window = 0#u64))) || (c.recv.early.len > 0#usize)) || b4)
            || (¬ b5)))
          let i1 ← lift (UScalar.cast_fromBool .U8 (((((((((c.send_cold.urgent_active ||
            (c.send_cold.prev_loss_end != 0#u64)) || in_fast) || (c.sacked.len
            > 0#usize)) || c.reopen.from_tw) || c.retrans.r1_advised) ||
            c.ecn.timer_hold) || b6) || (¬ b7)) ||
            c.recv_cold.urgent_signaled))
          let i2 ← i1 <<< 1#i32
          let i3 ← lift (i ||| i2)
          let i4 ← lift (c.cold_mask &&& conn.COLD_DEFERRED)
          let i5 ← lift (i3 ||| i4)
          ok { c with state := st, cold_mask := i5,
                      agreed := { c.agreed with stamps := s1, ecn := e1 },
                      congestion := { c.congestion with recovery := r },
                      hop_limit := o, ecn := { c.ecn with enabled := e },
                      cc := { c.cc with algorithm := a } }) =
          ok { c with cold_mask := mask, hop_limit := o } ∧
        (mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) ∧
        ColdMaskSound { c with cold_mask := mask, hop_limit := o } := by
    rintro r in_fast o b e b1 e1 b2 st b3 s1 b4 a b5 b6 b7
      rfl hif rfl hb rfl hb1 rfl hb2 rfl hb3 rfl hb4 rfl hb5 hb6 hb7
    simp only [lift, bind_ok]
    obtain ⟨y, hy, hyv, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_IScalar_spec _ 1#i32 (UScalar.size .U8) (by decide) (by decide) rfl)
    rw [hy, bind_ok]
    refine ⟨_, rfl, bit_or_deferred_and_deferred _ _ c.cold_mask y (by simpa using hyv), ?_⟩
    obtain ⟨htx, hrx⟩ := hbits
      ((((((((((((((c.tos != 0#u8) || b) || b1) || b2) || c.ecn.timer_hold) || c.ecn.ece_owed) ||
        c.ecn.cwr_owed) || c.send_cold.urgent_active) || (c.send_cold.prev_loss_end != 0#u64)) ||
        in_fast) || ((¬ b3) && (c.send.window = 0#u64))) || (c.recv.early.len > 0#usize)) || b4) ||
        (¬ b5))
      _ c.cold_mask y (by simpa using hyv)
    have hnot_b3 : decide (¬ b3 = true) = (match c.state with | .Closed | .Listen | .SynSent => false | _ => true) := by
      rw [hb3]; cases c.state <;> rfl
    have hnot_b5 : decide (¬ b5 = true) = (match c.cc.algorithm with | .Reno => false | .Cubic => true) := by
      rw [hb5]; cases c.cc.algorithm <;> rfl
    have hnot_b7 : (!b7) = (match c.cc.algorithm with | .Reno => false | .Cubic => true) := by
      rw [hb7, hb5]; cases c.cc.algorithm <;> rfl
    have hlt_early : decide (c.recv.early.len > 0#usize) = decide (0 < c.recv.early.len.val) :=
      decide_eq_decide.mpr (by scalar_tac)
    have hlt_sack : decide (c.sacked.len > 0#usize) = decide (0 < c.sacked.len.val) :=
      decide_eq_decide.mpr (by scalar_tac)
    have hzw_eq : decide (c.send.window = 0#u64) = (c.send.window == 0#u64) := by
      cases h : (c.send.window == 0#u64) <;> simp_all [beq_iff_eq]
    refine ⟨fun h => htx ?_, fun h => hrx ?_⟩
    · cases hst : c.agreed.stamps with
      | On =>
        have hb4t : b4 = true := by rw [hb4, hst]
        simp [hb4t]
      | Off =>
        have hb4f : b4 = false := by rw [hb4, hst]
        simp only [coldTx, hif, hb, hb1, hb2, hb4f, hst, hlt_early, hnot_b3, hnot_b5, hzw_eq,
          Bool.or_false, Bool.or_assoc] at h ⊢
        cases hrec : c.congestion.recovery <;> cases hst_c : c.state <;>
          simp only [hrec, hst_c] at h ⊢ <;> exact h
    · simp only [coldRx, hif, hb6, hb2, hlt_sack, hnot_b7, Bool.or_assoc] at h ⊢
      cases hrec : c.congestion.recovery <;> simp only [hrec] at h ⊢ <;> exact h
  have bind_ok_val : ∀ {α β : Type} {x : Result α} {v : α} {k : α → Result β},
      x = ok v → Std.bind x k = k v := fun h => by rw [h, bind_ok]
  unfold conn.Conn.refresh_cold_mask
  rw [bind_ok_val (v := (c.congestion.recovery, match c.congestion.recovery with | .Fast => true | _ => false))
    (by cases h : c.congestion.recovery <;> simp [h])]
  simp only [uncurry_apply_pair]
  rw [bind_ok_val (v := (c.hop_limit, c.hop_limit.isSome)) (by cases h : c.hop_limit <;> simp [h])]
  simp only [uncurry_apply_pair]
  rw [bind_ok_val (v := (c.ecn.enabled, match c.ecn.enabled with | .On => true | .Off => false))
    (by cases h : c.ecn.enabled <;> simp [h])]
  simp only [uncurry_apply_pair]
  rw [bind_ok_val (v := (c.agreed.ecn, match c.agreed.ecn with | .On => true | .Off => false))
    (by cases h : c.agreed.ecn <;> simp [h])]
  simp only [uncurry_apply_pair]
  rw [bind_ok_val (v := (c.state, match c.state with | .Closed | .Listen | .SynSent => true | _ => false))
    (by cases h : c.state <;> simp [h])]
  simp only [uncurry_apply_pair]
  rw [bind_ok_val (v := (c.agreed.stamps, match c.agreed.stamps with | .On => true | .Off => false))
    (by cases h : c.agreed.stamps <;> simp [h])]
  simp only [uncurry_apply_pair]
  rw [bind_ok_val (v := (c.cc.algorithm, match c.cc.algorithm with | .Reno => true | .Cubic => false))
    (by cases h : c.cc.algorithm <;> simp [h])]
  simp only [uncurry_apply_pair]
  rw [bind_ok_val (v := (match c.agreed.ecn with | .On => true | .Off => false))
    (by cases h : c.agreed.ecn <;> simp [h])]
  rw [bind_ok_val (v := (match c.cc.algorithm with | .Reno => true | .Cubic => false))
    (by cases h : c.cc.algorithm <;> simp [h])]
  exact h1
    c.congestion.recovery (match c.congestion.recovery with | .Fast => true | _ => false)
    c.hop_limit c.hop_limit.isSome
    c.ecn.enabled (match c.ecn.enabled with | .On => true | .Off => false)
    c.agreed.ecn (match c.agreed.ecn with | .On => true | .Off => false)
    c.state (match c.state with | .Closed | .Listen | .SynSent => true | _ => false)
    c.agreed.stamps (match c.agreed.stamps with | .On => true | .Off => false)
    c.cc.algorithm (match c.cc.algorithm with | .Reno => true | .Cubic => false)
    (match c.agreed.ecn with | .On => true | .Off => false)
    (match c.cc.algorithm with | .Reno => true | .Cubic => false)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem refresh_cold_mask_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ mask : U8, conn.Conn.refresh_cold_mask bR bM eR eM c = ok { c with cold_mask := mask } ∧
      (mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) :=
  let ⟨m, hm, hcd, _⟩ := refresh_cold_mask_full bR bM eR eM c
  ⟨m, hm, hcd⟩

/-- `conn.Conn.refresh_cold_mask` establishes `ColdMaskSound` on the updated row. -/
theorem refresh_cold_mask_sound {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (mask : U8)
    (hm : conn.Conn.refresh_cold_mask bR bM eR eM c = ok { c with cold_mask := mask }) :
    ColdMaskSound { c with cold_mask := mask } := by
  obtain ⟨m', hm', -, hsound⟩ := refresh_cold_mask_full bR bM eR eM c
  rw [hm] at hm'
  obtain rfl : mask = m' := congrArg conn.Conn.cold_mask (ok_inj hm')
  exact hsound

/-- Total specification of `user.Conn.reset_settings`: resets all per-connection
settings to their `Conn::closed` defaults and refreshes `cold_mask` preserving
`COLD_DEFERRED`. -/
theorem reset_settings_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ mask : U8,
      user.Conn.reset_settings bR bM eR eM c =
        ok { c with
             nagle := conn.Nagle.On,
             idle := conn.Idle.Off,
             keep_alive_owed := conn.KeepAlive.No,
             ack_delay_ms := 0#u64,
             keep_alive_ms := seq.FAR,
             user_timeout_ms := seq.FAR,
             keep_alive_at := seq.FAR,
             user_timeout_at := seq.FAR,
             retrans := conn.RetransLimits.DEFAULT,
             tos := 0#u8,
             hop_limit := none,
             reports := { c.reports with enabled := conn.ReportSwitch.On },
             challenge := conn.ChallengeLimit.DEFAULT,
             ecn := conn.EcnState.OFF,
             cc := conn.Cc.DEFAULT,
             offer_timestamps := false,
             cold_mask := mask } ∧
      (mask &&& conn.COLD_DEFERRED) = (c.cold_mask &&& conn.COLD_DEFERRED) := by
  unfold user.Conn.reset_settings
  exact refresh_cold_mask_spec bR bM eR eM _

theorem timeWaitSaved_none_spec :
    ∃ tws, conn.TimeWaitSaved.NONE = ok tws ∧ tws.active = false := by
  unfold conn.TimeWaitSaved.NONE
  have hc : ∃ c, congestion.Congestion.new conn.DEFAULT_MSS_V4 = ok c := by
    unfold congestion.Congestion.new congestion.initial_window congestion.LARGEST_WINDOW
    have h1 : ¬ (conn.DEFAULT_MSS_V4 > 2190#u64) := by simp [conn.DEFAULT_MSS_V4]
    have h2 : ¬ (conn.DEFAULT_MSS_V4 > 1095#u64) := by simp [conn.DEFAULT_MSS_V4]
    simp only [h1, h2, ↓reduceIte]
    obtain ⟨iw, hiw, -⟩ := ok_of_spec
      (UScalar.mul_spec (x := 4#u64) (y := conn.DEFAULT_MSS_V4) (by simp [conn.DEFAULT_MSS_V4]; scalar_tac))
    obtain ⟨lw, hlw, -, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_IScalar_spec 65535#u64 14#i32 (UScalar.size .U64) (by decide) (by decide) rfl)
    rw [hiw, bind_ok, hlw, bind_ok]
    exact ⟨_, rfl⟩
  have ht : ∃ t, fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT = ok t := by
    unfold fictionet_core.rtt.Tcp.new fictionet_core.rtt.TcpConfig.DEFAULT
    simp only [lift, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ := hc
  obtain ⟨t0, ht0⟩ := ht
  rw [hc0, bind_ok, ht0, bind_ok]
  exact ⟨_, rfl, rfl⟩

theorem reopenState_none_full_spec :
    ∃ rs, conn.ReopenState.NONE = ok rs ∧
      rs.from_tw = false ∧ rs.tw_at_far = false ∧ rs.saved.active = false := by
  unfold conn.ReopenState.NONE
  obtain ⟨tws, htws, hact⟩ := timeWaitSaved_none_spec
  rw [htws, bind_ok]
  exact ⟨_, rfl, rfl, rfl, hact⟩

theorem reopenState_none_spec :
    ∃ rs, conn.ReopenState.NONE = ok rs ∧ rs.from_tw = false := by
  obtain ⟨rs, hrs, hf, -, -⟩ := reopenState_none_full_spec
  exact ⟨rs, hrs, hf⟩

theorem open_passive_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (port : U16) (bound : conn.Bound) :
    ∃ r row', user.Conn.open_passive bR bM eR eM row port bound = ok (r, row') ∧
      (row.state = .Closed →
        r = .Ok () ∧
        row'.state = .Listen ∧
        row'.ends.local_port = port ∧
        row'.ends.remote_port = 0#u16 ∧
        row'.bound = bound ∧
        row'.opened = .Passive ∧
        row'.generation = core.num.U64.wrapping_add row.generation 1#u64 ∧
        row'.owes = row.owes ∧
        row'.now = row.now ∧
        row'.nagle = conn.Nagle.On ∧
        row'.idle = conn.Idle.Off ∧
        row'.ack_delay_ms = 0#u64 ∧
        row'.keep_alive_ms = seq.FAR ∧
        row'.user_timeout_ms = seq.FAR ∧
        row'.keep_alive_at = seq.FAR ∧
        row'.user_timeout_at = seq.FAR ∧
        row'.retrans = conn.RetransLimits.DEFAULT ∧
        row'.tos = 0#u8 ∧
        row'.hop_limit = none ∧
        row'.challenge = conn.ChallengeLimit.DEFAULT ∧
        row'.ecn = conn.EcnState.OFF ∧
        row'.cc = conn.Cc.DEFAULT ∧
        row'.offer_timestamps = false ∧
        row'.reset = row.reset ∧
        row'.reports = { row.reports with enabled := conn.ReportSwitch.On } ∧
        row'.timers = conn.Timers.NONE ∧
        row'.ack_owed = false ∧
        row'.send.fin = conn.Fin.None ∧
        row'.recv.fin = false ∧
        row'.send.buffer.storage = row.send.buffer.storage ∧
        row'.send.buffer.start = 0#usize ∧
        row'.send.buffer.len = 0#usize ∧
        row'.recv.buffer.storage = row.recv.buffer.storage ∧
        row'.recv.buffer.start = 0#usize ∧
        row'.recv.buffer.len = 0#usize ∧
        row'.recv.early.rows = row.recv.early.rows ∧
        row'.recv.early.len = 0#usize ∧
        row'.sacked = row.sacked ∧
        (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 ∧
        row'.keep_alive_owed = conn.KeepAlive.No ∧
        row'.reopen.from_tw = false ∧
        row'.rtt_config = row.rtt_config) ∧
      (row.state = .Listen → r = .Err .RemoteSocketUnspecified ∧ row' = row) ∧
      (HasFourTuple row.state → r = .Err .ConnectionAlreadyExists ∧ row' = row) := by
  have hreop_none := reopenState_none_spec
  unfold user.Conn.open_passive user.Conn.open_passive_refusal
  cases hst : row.state with
  | Closed =>
    simp only [lift, bind_ok]
    obtain ⟨m, hm, -⟩ := reset_settings_spec bR bM eR eM row
    rw [hm, bind_ok]
    obtain ⟨rs, hrs, hrs_f⟩ := hreop_none
    unfold arrive.Conn.listen_again ring.Ring.clear assemble.Runs.clear
    simp only [hrs, lift, bind_ok]
    refine ⟨.Ok (), _, rfl, (fun _ => ?_), (fun h => by cases h), (fun h => by simp [HasFourTuple] at h)⟩
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, ?_, rfl, hrs_f, rfl⟩
    have h1 : (m &&& ~~~conn.COLD_DEFERRED).val = (m.bv &&& ~~~conn.COLD_DEFERRED.bv).toNat := rfl
    have h2 : conn.COLD_DEFERRED.val = conn.COLD_DEFERRED.bv.toNat := rfl
    rw [h1, h2, ← BitVec.toNat_and, BitVec.and_assoc]
    have hzero : (~~~conn.COLD_DEFERRED.bv &&& conn.COLD_DEFERRED.bv) = 0#8 := by ext i; simp
    rw [hzero, BitVec.and_zero]; rfl
  | Listen =>
    exact ⟨.Err .RemoteSocketUnspecified, row, by simp, (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩),
      (fun h => by simp [HasFourTuple] at h)⟩
  | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    exact ⟨.Err .ConnectionAlreadyExists, row, by simp, (fun h => by cases h),
      (fun h => by cases h), (fun _ => ⟨rfl, rfl⟩)⟩

/-! ## `output.shift_for` -/

private theorem shift_for_loop_spec (capacity : Usize) :
    ∀ (k : Nat) (shift : U8), shift.val ≤ 14 → 14 - shift.val ≤ k →
      ∃ sh : U8, output.shift_for_loop capacity shift = ok sh ∧
        sh.val ≤ 14 ∧ sh.val = tcpShiftFor.go capacity.val shift.val
  | 0, shift, hle, hk => by
    unfold output.shift_for_loop
    have h14 : shift.val = 14 := by omega
    have hlt_bits : shift.val < UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h]; omega)
    obtain ⟨i, hi, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_spec 65535#usize shift (UScalar.size .Usize) hlt_bits rfl)
    rw [hi, bind_ok]
    have hnot : ¬ (shift < 14#u8) := by intro h; have : shift.val < 14 := h; omega
    simp only [hnot, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine ⟨shift, rfl, hle, ?_⟩
    unfold tcpShiftFor.go
    simp [h14]
  | k + 1, shift, hle, hk => by
    unfold output.shift_for_loop
    have hlt_bits : shift.val < UScalarTy.Usize.numBits := by
      rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h]; omega)
    obtain ⟨i, hi, hiv, -⟩ := ok_of_spec
      (UScalar.ShiftLeft_spec 65535#usize shift (UScalar.size .Usize) hlt_bits rfl)
    rw [hi, bind_ok]
    have hi_val : i.val = 65535 <<< shift.val := by
      have hpow : 2 ^ shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hle
      have hsh : 65535 <<< shift.val = 65535 * 2 ^ shift.val := Nat.shiftLeft_eq 65535 shift.val
      have hsize : 65535 * 2 ^ 14 < UScalar.size .Usize := by
        rw [UScalar.size]
        rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
      have hlt_sz : 65535 <<< shift.val < UScalar.size .Usize := by
        rw [hsh]; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 65535 hpow) hsize
      have h65535 : (65535#usize : Usize).val = 65535 := by decide
      rw [hiv, h65535, Nat.mod_eq_of_lt hlt_sz]
    by_cases hc : ((shift < 14#u8) && (i < capacity)) = true
    · simp only [hc, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      have hs_lt : shift.val < 14 := hc.1
      have hi_lt : 65535 <<< shift.val < capacity.val := by
        have : i.val < capacity.val := hc.2; omega
      have hmax8 : UScalar.max .U8 = 255 := by scalar_tac
      obtain ⟨shift1, hs1, hs1v⟩ := ok_of_spec (UScalar.add_spec (x := shift) (y := 1#u8)
        (by rw [hmax8]; simp; omega))
      rw [hs1, bind_ok]
      have hs1_eq : shift1.val = shift.val + 1 := by simpa using hs1v
      obtain ⟨sh, hsh, hsh14, hshgo⟩ := shift_for_loop_spec capacity k shift1
        (by omega) (by omega)
      refine ⟨sh, hsh, hsh14, ?_⟩
      rw [hshgo, hs1_eq]
      conv_rhs => unfold tcpShiftFor.go
      have hnge14 : ¬ shift.val ≥ 14 := by omega
      have hnge_cap : ¬ (65535 <<< shift.val) ≥ capacity.val := by omega
      simp [hnge14, hnge_cap]
    · simp only [hc, ↓reduceIte]
      refine ⟨shift, rfl, hle, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hc
      conv_rhs => unfold tcpShiftFor.go
      by_cases h14 : shift.val ≥ 14
      · simp [h14]; omega
      · have hs_lt : shift < 14#u8 := by change shift.val < 14; omega
        have hi_ge : (65535 <<< shift.val) ≥ capacity.val := by
          have := hc hs_lt; change ¬ i.val < capacity.val at this; omega
        simp [h14, hi_ge]

theorem shift_for_spec (capacity : Usize) :
    ∃ sh : U8, output.shift_for capacity = ok sh ∧
      sh.val ≤ 14 ∧ sh.val = tcpShiftFor capacity.val := by
  unfold output.shift_for tcpShiftFor
  exact shift_for_loop_spec capacity 14 0#u8 (by simp) (by simp)

/-! ## `alive.Conn` helpers (`user_timeout_deadline`, `arm_idle`, `start_idle`, `heard`) -/

theorem max64_spec (a b : U64) :
    ∃ m : U64, seq.max64 a b = ok m ∧ m.val = max a.val b.val := by
  unfold seq.max64
  by_cases h : a < b
  · simp only [h, ↓reduceIte]; exact ⟨b, rfl, by scalar_tac⟩
  · simp only [h, ↓reduceIte]; exact ⟨a, rfl, by scalar_tac⟩

theorem rto_ms_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ r : U64, conn.Conn.rto_ms bR bM eR eM c = ok r ∧ r.val = min c.rtt.rto.val seq.FAR.val := by
  unfold conn.Conn.rto_ms fictionet_core.rtt.Tcp.impl.rto
  simp only [lift, bind_ok]
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hcast128 : (UScalar.cast .U128 seq.FAR).val = seq.FAR.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    have hlt : 18446744073709551615 < (2 : Nat) ^ 128 := by norm_num
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hgt : c.rtt.rto > UScalar.cast .U128 seq.FAR
  · simp only [hgt, ↓reduceIte]
    have : seq.FAR.val < c.rtt.rto.val := by rw [← hcast128]; exact hgt
    exact ⟨seq.FAR, rfl, by omega⟩
  · simp only [hgt, ↓reduceIte]
    have hle : c.rtt.rto.val ≤ seq.FAR.val := by
      have : ¬ ((UScalar.cast .U128 seq.FAR).val < c.rtt.rto.val) := hgt
      omega
    refine ⟨UScalar.cast .U64 c.rtt.rto, rfl, ?_⟩
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by norm_num
    rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem sat_add_u64_val_far (a b : U64) :
    (core.num.U64.saturating_add a b).val = min (a.val + b.val) seq.FAR.val := by
  unfold core.num.U64.saturating_add UScalar.saturating_add
  simp only [UScalar.val, BitVec.toNat_ofNat]
  have hmax : UScalar.max UScalarTy.U64 = seq.FAR.val := by
    have h1 : UScalar.max UScalarTy.U64 = U64.max := by scalar_tac
    have h2 : seq.FAR.val = U64.max := by simp [seq.FAR, core.num.U64.MAX, U64.max_eq, U64.rMax]
    omega
  rw [hmax]
  change min seq.FAR.val (a.val + b.val) % 2 ^ UScalarTy.U64.numBits = min (a.val + b.val) seq.FAR.val
  have hlt : min seq.FAR.val (a.val + b.val) < 2 ^ UScalarTy.U64.numBits := by scalar_tac
  rw [Nat.mod_eq_of_lt hlt, Nat.min_comm]

private theorem ut_body_eq {B E : Type} (c : conn.Conn B E) (hfar : c.user_timeout_ms ≠ seq.FAR)
    (hcl : c.state ≠ .Closed) (hlis : c.state ≠ .Listen) (htw : c.state ≠ .TimeWait)
    (b2 : Bool)
    (hb2 : b2 = true ↔ c.probe_answered = .Yes)
    (hiss : c.probe_answered = .Yes → c.send.iss.val ≤ c.send.una.val) :
    userTimeoutDeadline c =
      if c.send.window = 0#u64 ∧ b2 = true ∧ c.send.iss.val < c.send.una.val then seq.FAR.val
      else if c.send.una.val < c.send.max.val then
        min (c.outstanding_since.val + c.user_timeout_ms.val) seq.FAR.val
      else if c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val then
        max (min (c.last_heard.val + c.user_timeout_ms.val) seq.FAR.val)
            (min (c.keep_alive_from.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val)
      else seq.FAR.val := by
  have hb2_eq : b2 = (match c.probe_answered with | .Yes => true | .No => false) := by
    cases hpa : c.probe_answered <;> cases b2 <;> simp_all
  subst hb2_eq
  cases hst : c.state <;> cases hpa : c.probe_answered
  all_goals first
    | exact absurd hst hcl
    | exact absurd hst hlis
    | exact absurd hst htw
    | (simp [userTimeoutDeadline, hfar, hst, hpa]
       try (have hle := hiss hpa
            have hiff : c.send.una.val ≠ c.send.iss.val ↔ c.send.iss.val < c.send.una.val := by omega
            simp [hiff]))

theorem user_timeout_deadline_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ d : U64, alive.Conn.user_timeout_deadline bR bM eR eM c = ok d ∧
      (c.user_timeout_ms = seq.FAR → d = seq.FAR) ∧
      (c.state = .Closed ∨ c.state = .Listen → d = seq.FAR) ∧
      ((c.probe_answered = .Yes → c.send.iss.val ≤ c.send.una.val) → d.val = userTimeoutDeadline c) := by
  have hbody : ∀ (hfar : c.user_timeout_ms ≠ seq.FAR) (hcl : c.state ≠ .Closed) (hlis : c.state ≠ .Listen)
      (htw : c.state ≠ .TimeWait) (b2 : Bool) (hb2 : b2 = true ↔ c.probe_answered = .Yes),
      ∃ d : U64,
        (if ((c.send.window = 0#u64) && b2) && (c.send.una > c.send.iss)
         then ok seq.FAR
         else
           if c.send.max > c.send.una
           then ok (core.num.U64.saturating_add c.outstanding_since c.user_timeout_ms)
           else
             if (c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8)
             then do
               let by_idle ← lift (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
               let i ← conn.Conn.rto_ms bR bM eR eM c
               let by_rto ← lift (core.num.U64.saturating_add c.keep_alive_from i)
               seq.max64 by_idle by_rto
             else ok seq.FAR) = ok d ∧
        ((c.probe_answered = .Yes → c.send.iss.val ≤ c.send.una.val) → d.val = userTimeoutDeadline c) := by
    intro hfar hcl hlis htw b2 hb2
    by_cases hzw : (((c.send.window = 0#u64) && b2) && (c.send.una > c.send.iss)) = true
    · simp only [hzw, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hzw
      have hgt : c.send.iss.val < c.send.una.val := hzw.2
      refine ⟨seq.FAR, rfl, fun hiss => ?_⟩
      rw [ut_body_eq c hfar hcl hlis htw b2 hb2 hiss]
      simp [hzw.1.1, hzw.1.2, hgt]
    · simp only [hzw, ↓reduceIte]
      have hzw_f : ¬ (c.send.window = 0#u64 ∧ b2 = true ∧ c.send.iss.val < c.send.una.val) := by
        rintro ⟨h1, h2, h3⟩; apply hzw
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨⟨h1, h2⟩, by scalar_tac⟩
      by_cases hgt : c.send.max > c.send.una
      · simp only [hgt, ↓reduceIte]
        have hlt : c.send.una.val < c.send.max.val := hgt
        refine ⟨_, rfl, fun hiss => ?_⟩
        rw [ut_body_eq c hfar hcl hlis htw b2 hb2 hiss]
        simp [hzw_f, hlt, sat_add_u64_val_far]
      · simp only [hgt, ↓reduceIte]
        have hle : ¬ (c.send.una.val < c.send.max.val) := hgt
        by_cases hka2 : ((c.keep_alive_ms != seq.FAR) && (c.probes_unanswered >= 2#u8)) = true
        · simp only [hka2, ↓reduceIte, lift, bind_ok]
          obtain ⟨rto, hrto, hrtov⟩ := rto_ms_spec bR bM eR eM c
          rw [hrto, bind_ok]
          obtain ⟨m, hm, hmv⟩ := max64_spec
            (core.num.U64.saturating_add c.last_heard c.user_timeout_ms)
            (core.num.U64.saturating_add c.keep_alive_from rto)
          rw [hm]
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hka2
          have hp2 : 2 ≤ c.probes_unanswered.val := hka2.2
          refine ⟨m, rfl, fun hiss => ?_⟩
          rw [ut_body_eq c hfar hcl hlis htw b2 hb2 hiss, hmv, sat_add_u64_val_far, sat_add_u64_val_far, hrtov]
          simp [hzw_f, hle, hka2.1, hp2]
        · simp only [hka2, ↓reduceIte]
          have hka2_f : ¬ (c.keep_alive_ms ≠ seq.FAR ∧ 2 ≤ c.probes_unanswered.val) := by
            rintro ⟨h1, h2⟩; apply hka2
            simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
            exact ⟨h1, by scalar_tac⟩
          refine ⟨seq.FAR, rfl, fun hiss => ?_⟩
          rw [ut_body_eq c hfar hcl hlis htw b2 hb2 hiss]
          simp only [hzw_f, hle, hka2_f, ↓reduceIte]
  unfold alive.Conn.user_timeout_deadline
  by_cases hfar : c.user_timeout_ms = seq.FAR
  · exact ⟨seq.FAR, by simp [hfar], fun _ => rfl, fun _ => rfl, fun _ => by simp [userTimeoutDeadline, hfar]⟩
  · simp only [hfar, ↓reduceIte]
    cases hst : c.state with
    | Closed | Listen | TimeWait =>
      exact ⟨seq.FAR, by simp, (fun h => False.elim h), (fun _ => rfl),
        fun _ => by simp [userTimeoutDeadline, hst]⟩
    | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte]
      cases hpa : c.probe_answered with
      | No =>
        simp only [bind_ok]
        obtain ⟨d, hd, hdl⟩ := hbody hfar (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h)
          (by rw [hst]; intro h; cases h) false (by simp [hpa])
        exact ⟨d, by simpa using hd, (fun h => False.elim h), (by simp),
          fun _ => hdl (fun h => by rw [hpa] at h; cases h)⟩
      | Yes =>
        simp only [bind_ok]
        obtain ⟨d, hd, hdl⟩ := hbody hfar (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h)
          (by rw [hst]; intro h; cases h) true (by simp [hpa])
        exact ⟨d, by simpa using hd, (fun h => False.elim h), (by simp),
          fun h => hdl (fun _ => h trivial)⟩

private theorem ka_body_eq {B E : Type} (c : conn.Conn B E) (eligible owed : Bool)
    (hel : eligible = true ↔ c.state = .Established ∨ c.state = .CloseWait ∨ c.state = .FinWait2)
    (how : owed = true ↔ c.keep_alive_owed = .Owed) :
    keepAliveDeadline c =
      if c.keep_alive_ms = seq.FAR ∨ eligible = false ∨ c.send.max ≠ c.send.una ∨ owed = true
      then seq.FAR.val
      else
        let byIdle := min (c.keep_alive_from.val + c.keep_alive_ms.val) seq.FAR.val
        if 0 < c.probes_unanswered.val then
          max byIdle (min (c.keep_alive_from.val + min c.rtt.rto.val seq.FAR.val) seq.FAR.val)
        else byIdle := by
  have hel_eq : eligible = (match c.state with | .Established | .CloseWait | .FinWait2 => true | _ => false) := by
    cases hst : c.state <;> cases eligible <;> simp_all
  have how_eq : owed = (match c.keep_alive_owed with | .Owed => true | .No => false) := by
    cases hkow : c.keep_alive_owed <;> cases owed <;> simp_all
  subst hel_eq; subst how_eq
  cases hst : c.state <;> cases hkow : c.keep_alive_owed <;> simp [keepAliveDeadline, hst, hkow]

theorem arm_idle_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ ka ut idle1 w : U64,
      alive.Conn.arm_idle bR bM eR eM c =
        ok { c with timers := { c.timers with idle := idle1, wake := w },
                    keep_alive_at := ka, user_timeout_at := ut } ∧
      idle1.val = min ka.val ut.val ∧
      w.val = min c.timers.retransmit.val (min c.timers.persist.val
                (min c.timers.time_wait.val (min c.timers.ack.val idle1.val))) ∧
      (c.state = .Closed ∨ c.state = .Listen → ka = seq.FAR ∧ ut = seq.FAR ∧ idle1 = seq.FAR) ∧
      ka.val = keepAliveDeadline c ∧
      ((c.probe_answered = .Yes → c.send.iss.val ≤ c.send.una.val) → ut.val = userTimeoutDeadline c) := by
  have hstep : ∀ (s : conn.State) (eligible : Bool),
      s = c.state →
      (eligible = true ↔ c.state = .Established ∨ c.state = .CloseWait ∨ c.state = .FinWait2) →
      (s = .Closed ∨ s = .Listen → eligible = false) →
      ∃ ka ut idle1 w : U64,
        (do
          let keep_alive ←
            if ((c.keep_alive_ms = seq.FAR) || (¬ eligible)) || (c.send.max != c.send.una)
            then ok seq.FAR
            else
              do
              let by_idle ← lift (core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms)
              if c.probes_unanswered > 0#u8
              then
                let i ← conn.Conn.rto_ms bR bM eR eM { c with state := s }
                let i1 ← lift (core.num.U64.saturating_add c.keep_alive_from i)
                seq.max64 by_idle i1
              else ok by_idle
          let b ← match c.keep_alive_owed with
            | conn.KeepAlive.No => ok false
            | conn.KeepAlive.Owed => ok true
          let keep_alive1 ← if b then ok seq.FAR else ok keep_alive
          let i ← alive.Conn.user_timeout_deadline bR bM eR eM
            { c with state := s, keep_alive_at := keep_alive1 }
          let i1 ← seq.min64 keep_alive1 i
          let t ← conn.Timers.settle { c.timers with idle := i1 }
          ok { c with state := s, timers := t, keep_alive_at := keep_alive1, user_timeout_at := i }) =
          ok { c with state := s, timers := { c.timers with idle := idle1, wake := w },
                      keep_alive_at := ka, user_timeout_at := ut } ∧
        idle1.val = min ka.val ut.val ∧
        w.val = min c.timers.retransmit.val (min c.timers.persist.val
                  (min c.timers.time_wait.val (min c.timers.ack.val idle1.val))) ∧
        (s = .Closed ∨ s = .Listen → ka = seq.FAR ∧ ut = seq.FAR ∧ idle1 = seq.FAR) ∧
        ka.val = keepAliveDeadline c ∧
        ((c.probe_answered = .Yes → c.send.iss.val ≤ c.send.una.val) → ut.val = userTimeoutDeadline c) := by
    intro s eligible hse hel_iff hcl_el
    have hka0_ex : ∃ ka0 : U64,
        (if ((c.keep_alive_ms = seq.FAR) || (¬ eligible)) || (c.send.max != c.send.una)
         then ok seq.FAR
         else
           do
           let by_idle ← lift (core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms)
           if c.probes_unanswered > 0#u8
           then
             let i ← conn.Conn.rto_ms bR bM eR eM { c with state := s }
             let i1 ← lift (core.num.U64.saturating_add c.keep_alive_from i)
             seq.max64 by_idle i1
           else ok by_idle) = ok ka0 ∧
        (eligible = false → ka0 = seq.FAR) ∧
        (c.keep_alive_owed = .No → ka0.val = keepAliveDeadline c) := by
      by_cases hc : (((c.keep_alive_ms = seq.FAR) || (¬ eligible)) || (c.send.max != c.send.una)) = true
      · simp only [hc, ↓reduceIte]
        refine ⟨seq.FAR, rfl, fun _ => rfl, fun hno => ?_⟩
        rw [ka_body_eq c eligible false hel_iff (by simp [hno])]
        simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hc
        rcases hc with (h1 | h2) | h3
        · simp [h1]
        · have hf : eligible = false := by cases eligible <;> simp_all
          simp [hf]
        · simp [h3]
      · simp only [hc, ↓reduceIte, lift, bind_ok]
        have hnc : c.keep_alive_ms ≠ seq.FAR ∧ eligible = true ∧ c.send.max = c.send.una := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or, not_not] at hc
          exact ⟨hc.1.1, by cases eligible <;> simp_all, hc.2⟩
        by_cases hp : c.probes_unanswered > 0#u8
        · simp only [hp, ↓reduceIte]
          obtain ⟨rto, hrto, hrtov⟩ := rto_ms_spec bR bM eR eM { c with state := s }
          rw [hrto, bind_ok]
          obtain ⟨m, hm64, hmv⟩ := max64_spec
            (core.num.U64.saturating_add c.keep_alive_from c.keep_alive_ms)
            (core.num.U64.saturating_add c.keep_alive_from rto)
          rw [hm64]
          refine ⟨m, rfl, (fun hf => by rw [hnc.2.1] at hf; cases hf), fun hno => ?_⟩
          have hp0 : 0 < c.probes_unanswered.val := hp
          rw [ka_body_eq c eligible false hel_iff (by simp [hno]), hmv, sat_add_u64_val_far, sat_add_u64_val_far, hrtov]
          simp [hnc.1, hnc.2.1, hnc.2.2, hp0]
        · simp only [hp, ↓reduceIte]
          refine ⟨_, rfl, (fun hf => by rw [hnc.2.1] at hf; cases hf), fun hno => ?_⟩
          have hp0 : ¬ (0 < c.probes_unanswered.val) := hp
          rw [ka_body_eq c eligible false hel_iff (by simp [hno]), sat_add_u64_val_far]
          simp [hnc.1, hnc.2.1, hnc.2.2, hp0]
    obtain ⟨ka0, hka0, hka0_el, hka0_dl⟩ := hka0_ex
    have hka_owed : ∃ b, (match c.keep_alive_owed with
        | conn.KeepAlive.No => ok false
        | conn.KeepAlive.Owed => ok true) = ok b ∧
        (b = true ↔ c.keep_alive_owed = .Owed) := by
      cases c.keep_alive_owed <;> exact ⟨_, rfl, by simp⟩
    obtain ⟨bo, hbo, hbo_iff⟩ := hka_owed
    let ka : U64 := if bo then seq.FAR else ka0
    have hka : (if bo then ok seq.FAR else ok ka0) = ok ka := by cases bo <;> rfl
    have hka_dl : ka.val = keepAliveDeadline c := by
      cases hkow : c.keep_alive_owed with
      | No =>
        have hbf : bo = false := by cases bo <;> simp_all
        simp only [ka, hbf, Bool.false_eq_true, ↓reduceIte]
        exact hka0_dl hkow
      | Owed =>
        have hbt : bo = true := hbo_iff.mpr hkow
        simp only [ka, hbt, ↓reduceIte]
        rw [ka_body_eq c eligible true hel_iff (by simp [hkow])]; simp
    obtain ⟨ut, hut, -, hut_cl, hut_dl⟩ := user_timeout_deadline_spec bR bM eR eM
      { c with state := s, keep_alive_at := ka }
    have hut_dl_c : (c.probe_answered = .Yes → c.send.iss.val ≤ c.send.una.val) → ut.val = userTimeoutDeadline c := by
      intro hiss; rw [hut_dl hiss]; unfold userTimeoutDeadline; rw [hse]
    obtain ⟨idle1, hidle1, hidle1v⟩ := min64_spec ka ut
    obtain ⟨w, hw, hwv⟩ := timers_settle_spec { c.timers with idle := idle1 }
    refine ⟨ka, ut, idle1, w, ?_, hidle1v, hwv, (fun hcl => ?_), hka_dl, hut_dl_c⟩
    · simp only [hka0, hbo, hka, hut, hidle1, hw, bind_ok]
    · have hel : eligible = false := hcl_el hcl
      have hka0_far : ka0 = seq.FAR := hka0_el hel
      have hka_far : ka = seq.FAR := by cases bo <;> simp [ka, hka0_far]
      have hut_far : ut = seq.FAR := hut_cl hcl
      have hidle_far : idle1 = seq.FAR := UScalar.eq_of_val_eq (by rw [hidle1v, hka_far, hut_far]; omega)
      exact ⟨hka_far, hut_far, hidle_far⟩
  unfold alive.Conn.arm_idle
  cases hst : c.state with
  | Established | FinWait2 | CloseWait =>
    simp only [bind_ok, uncurry_apply_pair]
    obtain ⟨ka, ut, idle1, w, h1, h2, h3, h4, h5, h6⟩ := hstep _ true hst.symm (by simp [hst]) (by simp)
    exact ⟨ka, ut, idle1, w, h1, h2, h3, (fun h => h4 (by simp at h)), h5, h6⟩
  | Closed | Listen =>
    simp only [bind_ok, uncurry_apply_pair]
    obtain ⟨ka, ut, idle1, w, h1, h2, h3, h4, h5, h6⟩ := hstep _ false hst.symm (by simp [hst]) (by simp)
    exact ⟨ka, ut, idle1, w, h1, h2, h3, (fun _ => h4 (by simp)), h5, h6⟩
  | SynSent | SynReceived | FinWait1 | Closing | LastAck | TimeWait =>
    simp only [bind_ok, uncurry_apply_pair]
    obtain ⟨ka, ut, idle1, w, h1, h2, h3, h4, h5, h6⟩ := hstep _ false hst.symm (by simp [hst]) (by simp)
    exact ⟨ka, ut, idle1, w, h1, h2, h3, (fun h => h4 (by simp at h)), h5, h6⟩

theorem start_idle_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ ka ut idle1 w : U64,
      alive.Conn.start_idle bR bM eR eM c =
        ok { c with
              keep_alive_owed := conn.KeepAlive.No,
              probes_unanswered := 0#u8,
              probe_answered := conn.Answered.No,
              last_heard := c.now,
              keep_alive_from := c.now,
              outstanding_since := c.now,
              timers := { c.timers with idle := idle1, wake := w },
              keep_alive_at := ka,
              user_timeout_at := ut } ∧
      idle1.val = min ka.val ut.val ∧
      w.val = min c.timers.retransmit.val (min c.timers.persist.val
                (min c.timers.time_wait.val (min c.timers.ack.val idle1.val))) ∧
      ka.val = keepAliveDeadline { c with
              keep_alive_owed := conn.KeepAlive.No,
              probes_unanswered := 0#u8,
              probe_answered := conn.Answered.No,
              last_heard := c.now,
              keep_alive_from := c.now,
              outstanding_since := c.now } ∧
      ut.val = userTimeoutDeadline { c with
              keep_alive_owed := conn.KeepAlive.No,
              probes_unanswered := 0#u8,
              probe_answered := conn.Answered.No,
              last_heard := c.now,
              keep_alive_from := c.now,
              outstanding_since := c.now } := by
  unfold alive.Conn.start_idle
  obtain ⟨ka, ut, idle1, w, h, hmin, hw, -, hka_dl, hut_dl⟩ := arm_idle_spec bR bM eR eM
    { c with
        keep_alive_owed := conn.KeepAlive.No,
        probes_unanswered := 0#u8,
        probe_answered := conn.Answered.No,
        last_heard := c.now,
        keep_alive_from := c.now,
        outstanding_since := c.now }
  exact ⟨ka, ut, idle1, w, h, hmin, hw, hka_dl, hut_dl (fun hc => by cases hc)⟩

theorem heard_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (now : U64) :
    ∃ c', alive.Conn.heard bR bM eR eM c now = ok c' ∧
      c'.state = c.state ∧
      c'.ends = c.ends ∧
      c'.bound = c.bound ∧
      c'.generation = c.generation ∧
      c'.now = c.now ∧
      c'.owes = c.owes ∧
      c'.send = c.send ∧
      c'.recv = c.recv ∧
      c'.agreed = c.agreed ∧
      c'.congestion = c.congestion ∧
      c'.reset = c.reset ∧
      c'.reports = c.reports ∧
      c'.timers.retransmit = c.timers.retransmit ∧
      c'.timers.persist = c.timers.persist ∧
      c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.ack = c.timers.ack ∧
      (c.idle = .Off → c' = c) ∧
      (c.state = .Closed ∨ c.state = .Listen →
        c'.timers.idle = (match c.idle with | .Off => c.timers.idle | .On => seq.FAR)) := by
  unfold alive.Conn.heard alive.Conn.idle_on
  cases hidle : c.idle with
  | Off =>
    exact ⟨c, by simp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl)⟩
  | On =>
    simp only [bind_ok, ↓reduceIte]
    obtain ⟨ka, ut, idle1, w, harm, -, -, hcl, -, -⟩ := arm_idle_spec bR bM eR eM
      { c with
          idle := .On,
          keep_alive_owed := conn.KeepAlive.No,
          probes_unanswered := 0#u8,
          last_heard := now,
          keep_alive_from := now }
    refine ⟨_, harm, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, (fun h => by cases h), (fun hst => ?_)⟩
    exact (hcl hst).2.2

/-! ## `user.Conn.seat_iss` -/

theorem seat_iss_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (iss : U32) :
    ∃ (start urg : U64),
      user.Conn.seat_iss bR bM eR eM c iss =
        ok { c with
              send := { c.send with iss := start, una := start, next := start, max := start, wl2 := start },
              isn := conn.Isn.Seated,
              send_cold := { c.send_cold with urgent := urg } } ∧
      start.val = seq.CYCLE.val + iss.val ∧
      (c.send_cold.urgent_active = false → urg = c.send_cold.urgent) := by
  unfold user.Conn.seat_iss
  simp only [lift, bind_ok]
  have hiss : (core.convert.num.FromU64U32.from iss).val = iss.val := by
    have hb : iss.val < 2 ^ 64 := by scalar_tac
    change (BitVec.setWidth 64 iss.bv).toNat = iss.val
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt hb
  have hsum : seq.CYCLE.val + (core.convert.num.FromU64U32.from iss).val ≤ UScalar.max .U64 := by
    have hcyc : seq.CYCLE.val = 2 ^ 32 := by simp [seq.CYCLE]
    rw [hiss, hcyc]; scalar_tac
  obtain ⟨start, hstart, hstartv⟩ := ok_of_spec
    (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from iss) hsum)
  rw [hstart, bind_ok]
  have hsc : { c.send_cold with urgent := c.send_cold.urgent } = c.send_cold := by
    cases c.send_cold; rfl
  split
  · rename_i hu
    simp only [seq.sub0, lift, bind_ok]
    exact ⟨start, _, rfl, by rw [hstartv, hiss], fun h => Bool.noConfusion (h.symm.trans hu)⟩
  · refine ⟨start, c.send_cold.urgent, ?_, by rw [hstartv, hiss], fun _ => rfl⟩
    exact congrArg ok (congrArg (fun sc =>
      { c with
        send := { c.send with iss := start, una := start, next := start, max := start, wl2 := start },
        isn := conn.Isn.Seated, send_cold := sc }) hsc.symm)

/-! ## `quoted_ends`, `listen`, and `Tcp.flush_row_reset` -/

private theorem quoted_ends_loop_spec (orig : Slice U8) (h40 : 40 ≤ orig.length) :
    ∀ (k : Nat) (s d : Std.Array U8 16#usize) (at' : Usize), 16 - at'.val ≤ k →
      ∃ res, quoted_ends_loop orig s d at' = ok res
  | 0, s, d, at', hk => by
    unfold quoted_ends_loop
    have hge : ¬ at' < 16#usize := fun h => by have : at'.val < 16 := h; omega
    simp only [hge, ↓reduceIte]
    exact ⟨(s, d), rfl⟩
  | k + 1, s, d, at', hk => by
    unfold quoted_ends_loop
    have hm := usize_max_ge_40
    by_cases hlt : at' < 16#usize
    · simp only [hlt, ↓reduceIte]
      have hat : at'.val < 16 := hlt
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := 8#usize) (y := at') (by rw [usize_max_eq]; simp; omega))
      obtain ⟨i1, hi1, -⟩ := ok_of_spec (Slice.index_usize_spec orig i (by simp at hiv; omega))
      obtain ⟨a, ha, -⟩ := ok_of_spec (Std.Array.update_spec s at' i1 (by simpa using hat))
      obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := 24#usize) (y := at') (by rw [usize_max_eq]; simp; omega))
      obtain ⟨i3, hi3, -⟩ := ok_of_spec (Slice.index_usize_spec orig i2 (by simp at hi2v; omega))
      obtain ⟨a1, ha1, -⟩ := ok_of_spec (Std.Array.update_spec d at' i3 (by simpa using hat))
      obtain ⟨at1, hat1, hat1v⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize) (by rw [usize_max_eq]; simp; omega))
      simp only [hi, hi1, ha, hi2, hi3, ha1, hat1, bind_ok]
      exact quoted_ends_loop_spec orig h40 k a a1 at1 (by simp at hat1v; omega)
    · simp only [hlt, ↓reduceIte]
      exact ⟨(s, d), rfl⟩

theorem quoted_ends_spec (orig : Slice U8) :
    ∃ o, quoted_ends orig = ok o ∧
      ∀ src dst, o = some (src, dst) → ∃ net, network_of src dst = ok (some net) := by
  unfold quoted_ends
  by_cases hemp : orig.length = 0
  · have hb : core.slice.Slice.is_empty orig = ok true := by
      unfold core.slice.Slice.is_empty
      simp [List.isEmpty_iff_length_eq_zero, Slice.length] at hemp ⊢
      exact hemp
    rw [hb, bind_ok]
    exact ⟨none, by simp, fun _ _ h => by cases h⟩
  · have hb : core.slice.Slice.is_empty orig = ok false := by
      unfold core.slice.Slice.is_empty
      simp only [ok.injEq, decide_eq_false_iff_not]
      intro hnil; apply hemp; simp [Slice.length, hnil]
    rw [hb, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨i, hi, -⟩ := ok_of_spec (Slice.index_usize_spec orig 0#usize
      (by have : 0 < orig.length := Nat.pos_of_ne_zero hemp; simpa using this))
    obtain ⟨i1, hi1, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec i 4#i32 (by decide) (by decide))
    rw [hi, bind_ok, hi1, bind_ok]
    by_cases h6 : i1 = 6#u8
    · simp only [h6, ↓reduceIte]
      by_cases h40 : Slice.len orig < 40#usize
      · simp only [h40, ↓reduceIte]; exact ⟨none, rfl, fun _ _ h => by cases h⟩
      · simp only [h40, ↓reduceIte]
        have hge : 40 ≤ orig.length := by
          have : ¬ (Slice.len orig).val < 40 := h40
          rw [Slice.len_val] at this; omega
        obtain ⟨⟨s1, d1⟩, hloop⟩ := quoted_ends_loop_spec orig hge 16 _ _ 0#usize (by simp)
        rw [hloop, bind_ok]
        exact ⟨some (.V6 s1, .V6 d1), rfl, fun _ _ h => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.V6 (core.num.U128.from_be_bytes s1) (core.num.U128.from_be_bytes d1),
            by simp [network_of, lift]⟩⟩
    · simp only [h6, ↓reduceIte]
      by_cases h20 : Slice.len orig < 20#usize
      · simp only [h20, ↓reduceIte]; exact ⟨none, rfl, fun _ _ h => by cases h⟩
      · simp only [h20, ↓reduceIte]
        have hge : 20 ≤ orig.length := by
          have : ¬ (Slice.len orig).val < 20 := h20
          rw [Slice.len_val] at this; omega
        obtain ⟨i3, hi3, -⟩ := ok_of_spec (Slice.index_usize_spec orig 12#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i4, hi4, -⟩ := ok_of_spec (Slice.index_usize_spec orig 13#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i5, hi5, -⟩ := ok_of_spec (Slice.index_usize_spec orig 14#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i6, hi6, -⟩ := ok_of_spec (Slice.index_usize_spec orig 15#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i7, hi7, -⟩ := ok_of_spec (Slice.index_usize_spec orig 16#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i8, hi8, -⟩ := ok_of_spec (Slice.index_usize_spec orig 17#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i9, hi9, -⟩ := ok_of_spec (Slice.index_usize_spec orig 18#usize (by simp [Slice.length] at hge ⊢; omega))
        obtain ⟨i10, hi10, -⟩ := ok_of_spec (Slice.index_usize_spec orig 19#usize (by simp [Slice.length] at hge ⊢; omega))
        simp only [hi3, hi4, hi5, hi6, hi7, hi8, hi9, hi10, bind_ok]
        let a4 : Std.Array U8 4#usize := Std.Array.make 4#usize [i3, i4, i5, i6]
        let b4 : Std.Array U8 4#usize := Std.Array.make 4#usize [i7, i8, i9, i10]
        exact ⟨some (.V4 a4, .V4 b4), rfl, fun _ _ h => by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact ⟨.V4 (core.num.U32.from_be_bytes a4) (core.num.U32.from_be_bytes b4),
            by simp [network_of, lift]⟩⟩

theorem listen_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (key : Std.Array U8 32#usize)
    (mss : Option U16) (window_scale : Option U8)
    (sack_permitted : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64) :
    ((seg.flags &&& arrive.RST) != 0#u8 →
      listen bR bM eR eM row key mss window_scale sack_permitted seg ends now = ok (.None, row)) ∧
    ((seg.flags &&& arrive.RST) = 0#u8 → (seg.flags &&& arrive.ACK) != 0#u8 →
      listen bR bM eR eM row key mss window_scale sack_permitted seg ends now = ok (.Reset seg.ack, row)) ∧
    ((seg.flags &&& arrive.RST) = 0#u8 → (seg.flags &&& arrive.ACK) = 0#u8 → (seg.flags &&& arrive.SYN) != 0#u8 →
      listen bR bM eR eM row key mss window_scale sack_permitted seg ends now =
        (do let ts_off ← ts_offset key ends
            let row1 ← user.Conn.accept_syn bR bM eR eM row mss window_scale sack_permitted seg ends now
            ok (.None, { row1 with send_cold := { row1.send_cold with ts_offset := ts_off } }))) ∧
    ((seg.flags &&& arrive.RST) = 0#u8 → (seg.flags &&& arrive.ACK) = 0#u8 → (seg.flags &&& arrive.SYN) = 0#u8 →
      listen bR bM eR eM row key mss window_scale sack_permitted seg ends now = ok (.None, row)) := by
  have hhas : ∀ f : U8, arrive.has seg.flags f = ok ((seg.flags &&& f) != 0#u8) := fun f => by
    unfold arrive.has; simp [lift]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hrst; unfold fictionet_layer_tcp.listen; rw [hhas, bind_ok]; simp [hrst]
  · intro hrst hack; unfold fictionet_layer_tcp.listen; rw [hhas, bind_ok]; simp [hrst, hhas, hack]
  · intro hrst hack hsyn; unfold fictionet_layer_tcp.listen; rw [hhas, bind_ok]; simp [hrst, hhas, hack, hsyn]
  · intro hrst hack hsyn; unfold fictionet_layer_tcp.listen; rw [hhas, bind_ok]; simp [hrst, hhas, hack, hsyn]

theorem flush_row_reset_none_spec {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsConnInst)
    (s : Tcp M Bf Rn Rw Ow) (at_ : Usize)
    (hnone : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok none ∨
      ∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows at_ = ok (some row) ∧
        row.reset = conn.Reset.None) :
    ∃ s', Tcp.flush_row_reset mem s at_ = ok s' ∧ TcpRowsEquiv mem s' s := by
  unfold Tcp.flush_row_reset
  obtain ⟨o, back, ho, hmut⟩ := hRows.1 s.rows at_
  rw [hmut, bind_ok]
  simp only [uncurry_apply_pair]
  cases o with
  | none =>
    have hb := hRows.2.2.2 s.rows at_ back hmut
    rw [hb]
    exact ⟨s, rfl, tcpRowsEquiv_refl mem s⟩
  | some row =>
    rcases hnone with h | ⟨r', hr', hrst⟩
    · rw [ho] at h; cases ok_inj h
    · rw [ho] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
      simp only [hrst]
      obtain ⟨hcnt', hrow'⟩ := hRows.2.1 s.rows at_ row back hmut row
      refine ⟨{ s with rows := back (some row) }, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt', fun j => ?_⟩
      rw [hrow' j]
      by_cases hja : j = at_
      · subst hja; simp [ho]
      · simp [hja]

/-! ## Generic refusal `CallObl` helpers (`Status`, `Set`, `OpenActive`, `OpenPassive`) -/

/-- Any `host_call` returning `(Refused te, s', out)` with `TcpRowsEquiv mem s' { s with clock := eff }`
and `tcpErrorMatches te err` discharges `CallObl` via `CallsEv.hostRefused`. -/
theorem call_refused_of_rowsEquiv {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now eff : U64) (c : fictionet_interface_streams.tcp.TcpHostCall) (data out : Slice U8)
    (te : fictionet_interface_streams.tcp.TcpError) (err : CallError)
    (hRel : TcpTopRel mem laws config key s l h)
    (heff : eff.val = max s.clock.val now.val)
    (hcall : (tcpHostApi mem).call s now (c, data, out) = ok ((.Refused te, out), s'))
    (heq : TcpRowsEquiv mem s' { s with clock := eff })
    (hmatch : tcpErrorMatches te err) :
    CallObl mem laws config key s l h now (c, data, out) := by
  let t := (tcpHostForm config.receive_bytes key).clock l now
  let ask : HostForm.Above := tcpReading.above (ups h) (.call (c, data, out))
  let ev : CallsEv Msg := .hostRefused t ask err
  have hup_ev : List.Forall₂ tcpReading.up
      (ups ([.above (.call (c, data, out)), .up (.answer (.Refused te, out))] : List LayerEv)) ev.up := by
    cases c <;>
      (simp only [ups, ev, ask, tcpReading, CallsEv.up];
       exact .cons (Or.inr ⟨_, err, hmatch, rfl⟩) .nil)
  obtain ⟨hRel1, hAt, hOT⟩ := step_noop_event
    (xs := [.above (.call (c, data, out)), .up (.answer (.Refused te, out))])
    now eff ev hRel heff rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ _ h => by simp [ev] at h)
    (by simp [ev, CallsEv.below, tookBelow])
    (by simp [ev, CallsEv.above, tookAbove, ask])
    hup_ev
    (by simp [ev, CallsEv.down, downs])
  exact ⟨(.Refused te, out), s', [ev], hcall, tcpTopRel_of_rowsEquiv heq hRel1, hAt, hOT⟩

theorem tcpHostApi_call_eq {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {now : U64} {c : fictionet_interface_streams.tcp.TcpHostCall}
    {data out out' : Slice U8} {ans : fictionet_interface_streams.tcp.TcpHostAnswer}
    (h : Tcp.host_call mem s now c data out = ok (ans, s', out')) :
    (tcpHostApi mem).call s now (c, data, out) = ok ((ans, out'), s') := by
  simp [tcpHostApi, h]

/-- `CallObl` for `TcpHostCall.Status` when the slot is absent, has mismatched
generation, or is `Closed`. -/
theorem call_status_refused {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (href : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok none ∨
      ∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some row) ∧
        (row.generation ≠ nm.generation ∨ row.state = .Closed)) :
    CallObl mem laws config key s l h now (.Status nm, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨ans, hans, hcases⟩ := host_status_spec laws.rows s1 nm
  have hans_eq : ans = .Refused .ConnectionDoesNotExist := by
    rcases hcases with ⟨row, ho, hgen, hne, -⟩ | ⟨-, heq⟩
    · exfalso
      rcases href with hn | ⟨r', hr', hbad⟩
      · rw [ho] at hn; cases ok_inj hn
      · rw [ho] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
        rcases hbad with hg | hst
        · exact hg hgen
        · exact hne hst
    · exact heq
  subst hans_eq
  have hcall : (tcpHostApi mem).call s now (.Status nm, data, out) =
      ok ((.Refused .ConnectionDoesNotExist, out), s1) :=
    tcpHostApi_call_eq (by
      unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
      have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
      rw [hs1, hans, bind_ok])
  exact call_refused_of_rowsEquiv now eff (.Status nm) data out .ConnectionDoesNotExist
    .connectionDoesNotExist hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial

/-- `CallObl` for `TcpHostCall.Set` when the slot is absent, has mismatched
generation, or is `Closed`. -/
theorem call_set_refused {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (setting : fictionet_interface_streams.tcp.TcpSetting) (data out : Slice U8)
    (hRel : TcpTopRel mem laws config key s l h)
    (href : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok none ∨
      ∃ row, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows nm.row = ok (some row) ∧
        (row.generation ≠ nm.generation ∨ row.state = .Closed)) :
    CallObl mem laws config key s l h now (.Set nm setting, data, out) := by
  obtain ⟨eff, hclk, heff, -, -⟩ := step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  obtain ⟨o, back, ho, hmut⟩ := laws.rows.1 s1.rows nm.row
  cases o with
  | none =>
    have hb := laws.rows.2.2.2 s1.rows nm.row back hmut
    have hcall : (tcpHostApi mem).call s now (.Set nm setting, data, out) =
        ok ((.Refused .ConnectionDoesNotExist, out), s1) :=
      tcpHostApi_call_eq (by
        unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1]
        simp only [Tcp.host_set, hmut, bind_ok, uncurry_apply_pair, hb])
    exact call_refused_of_rowsEquiv now eff (.Set nm setting) data out .ConnectionDoesNotExist
      .connectionDoesNotExist hRel heff hcall (tcpRowsEquiv_refl mem s1) trivial
  | some row =>
    have hbad : row.generation ≠ nm.generation ∨ row.state = .Closed := by
      rcases href with hn | ⟨r', hr', hb⟩
      · rw [ho] at hn; cases ok_inj hn
      · rw [ho] at hr'; obtain rfl := Option.some.inj (ok_inj hr'); exact hb
    have hset : Tcp.host_set mem s1 eff nm setting =
        ok (.Refused .ConnectionDoesNotExist, { s1 with rows := back (some row) }) := by
      unfold Tcp.host_set
      rw [hmut, bind_ok]
      simp only [uncurry_apply_pair]
      cases hst : row.state with
      | Closed =>
        simp only [bind_ok, Bool.true_or, ↓reduceIte]
      | Listen | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
        have hg : row.generation ≠ nm.generation := by
          rcases hbad with h | h
          · exact h
          · rw [hst] at h; cases h
        simp only [bind_ok, Bool.false_or, bne_iff_ne, hg, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
    have hcall : (tcpHostApi mem).call s now (.Set nm setting, data, out) =
        ok ((.Refused .ConnectionDoesNotExist, out), { s1 with rows := back (some row) }) :=
      tcpHostApi_call_eq (by
        unfold Tcp.host_call; rw [hclk, bind_ok]; simp only [uncurry_apply_pair]
        have hs1 : ({ s with clock := eff } : Tcp M Bf Rn Rw Ow) = s1 := rfl
        rw [hs1, hset, bind_ok]; simp only [uncurry_apply_pair])
    obtain ⟨hcnt', hrow'⟩ := laws.rows.2.1 s1.rows nm.row row back hmut row
    have heq : TcpRowsEquiv mem { s1 with rows := back (some row) } s1 := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt', fun j => ?_⟩
      rw [hrow' j]
      by_cases hjn : j = nm.row
      · subst hjn; simp [ho]
      · simp [hjn]
    exact call_refused_of_rowsEquiv now eff (.Set nm setting) data out .ConnectionDoesNotExist
      .connectionDoesNotExist hRel heff hcall heq trivial

end TcpLayerTopHandshakeConnSpecs
