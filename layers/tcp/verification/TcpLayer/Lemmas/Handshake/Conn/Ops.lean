import TcpLayer.Lemmas.Handshake.Host.Specs
/-! # Phase 1 connection-operation `*_spec` lemmas

Total, exact `*_spec` lemmas for the connection-level operations used by Phase 1
(`Set`, `OpenActive`, `OpenPassive`, `Listen` → `accept_syn`, `SynSent` → `agree`,
and fast-path bypass for `SYN` segments):

* `quads_spec`, `pseudo_const_spec`, `max_segment_len_spec`
* `initial_window_spec`, `congestion_new_spec`, `congestion_opened_spec`
* `start_sending_spec`, `window_offered_spec`, `offer_window_spec`, `agree_spec`
* `open_active_ok_spec`, `accept_syn_spec`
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

private theorem cold_mask_val_and_eq {m1 m2 : U8}
    (h : (m1 &&& conn.COLD_DEFERRED) = (m2 &&& conn.COLD_DEFERRED)) :
    (m1.val &&& conn.COLD_DEFERRED.val) = (m2.val &&& conn.COLD_DEFERRED.val) := by
  simpa only [UScalar.val_and] using congrArg UScalar.val h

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
      (0 < mss.val → 0 < iw.val) ∧ iw.val ≤ 4 * mss.val ∧
      iw.val = TcpProtoSpec.initialWindow mss.val := by
  unfold congestion.initial_window
  by_cases h1 : mss > 2190#u64
  · have h1v : mss.val > 2190 := h1
    simp only [h1, ↓reduceIte]
    obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) (by scalar_tac))
    refine ⟨iw, hiw, fun hp => by scalar_tac, by scalar_tac, ?_⟩
    unfold TcpProtoSpec.initialWindow TcpProtoSpec.initialWindowSegments
    rw [ite_eq_left h1v]
    scalar_tac
  · have h1v : ¬ (mss.val > 2190) := h1
    simp only [h1, ↓reduceIte]
    by_cases h2 : mss > 1095#u64
    · have h2v : mss.val > 1095 := h2
      simp only [h2, ↓reduceIte]
      obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 3#u64) (y := mss) (by scalar_tac))
      refine ⟨iw, hiw, fun hp => by scalar_tac, by scalar_tac, ?_⟩
      unfold TcpProtoSpec.initialWindow TcpProtoSpec.initialWindowSegments
      rw [ite_eq_right h1v, ite_eq_left h2v]
      scalar_tac
    · have h2v : ¬ (mss.val > 1095) := h2
      simp only [h2, ↓reduceIte]
      obtain ⟨iw, hiw, hiwv⟩ := ok_of_spec (UScalar.mul_spec (x := 4#u64) (y := mss) (by scalar_tac))
      refine ⟨iw, hiw, fun hp => by scalar_tac, by scalar_tac, ?_⟩
      unfold TcpProtoSpec.initialWindow TcpProtoSpec.initialWindowSegments
      rw [ite_eq_right h1v, ite_eq_right h2v]
      scalar_tac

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
      c.recovery = .None ∧ c.repair = .Partial ∧ c.duplicate_acks = 0#u64 ∧
      c.cwnd.val = TcpProtoSpec.initialWindow mss.val := by
  unfold congestion.Congestion.new
  obtain ⟨iw, hiw, hpos, -, hiwr⟩ := initial_window_spec mss hle
  obtain ⟨lw, hlw, hlwv⟩ := largest_window_spec
  rw [hiw, bind_ok, hlw, bind_ok]
  exact ⟨_, rfl, rfl, hpos, hlwv, rfl, rfl, rfl, rfl, hiwr⟩

theorem congestion_opened_spec (mss iss : U64) (repair : congestion.Repair) (hle : mss.val ≤ 65535) :
    ∃ c : congestion.Congestion, congestion.Congestion.opened mss iss repair = ok c ∧
      c.mss = mss ∧ (0 < mss.val → 0 < c.cwnd.val) ∧
      c.ssthresh.val = 65535 * 2 ^ 14 ∧ c.recover = iss ∧
      c.recovery = .None ∧ c.repair = repair ∧ c.duplicate_acks = 0#u64 ∧
      c.cwnd.val = TcpProtoSpec.initialWindow mss.val := by
  unfold congestion.Congestion.opened
  obtain ⟨c0, hc0, hm, hp, hs, _, hr, _, hd, hcw⟩ := congestion_new_spec mss hle
  rw [hc0, bind_ok]
  exact ⟨_, rfl, hm, hp, hs, rfl, hr, rfl, hd, hcw⟩

/-! ## `start_sending`, `window_offered`, `offer_window`, `agree`, `open_active`, and `accept_syn` specs -/

theorem settle_idle_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    alive.Conn.settle_idle bR bM eR eM c = ok { c with
      incarnation.idle := if (c.settings.keep_alive_ms &&& c.settings.user_timeout_ms) = seq.FAR
        then .Off else .On } := by
  unfold alive.Conn.settle_idle
  simp only [lift, bind_ok]
  split <;> rename_i h <;> simp only [h, ↓reduceIte]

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
      c'.send_cold = conn.SendCold.EMPTY ∧ c'.send.wl2 = seq.CYCLE := by
  unfold user.Conn.start_sending
  obtain ⟨start, urg, hs1, hstartv, -⟩ := seat_iss_spec bR bM eR eM c 0#u32
  have hstart_eq : start = seq.CYCLE :=
    UScalar.eq_of_val_eq (by have hz : (0#u32 : U32).val = 0 := rfl; rw [hstartv, hz, Nat.add_zero])
  rw [hs1, bind_ok]
  unfold assemble.Runs.clear ring.Ring.clear ring.Ring.capacity
  simp only [bind_ok, lw.as_ref]
  obtain ⟨sh, hsh, hsh_le, hsh_eq⟩ := shift_for_spec (Slice.len (lw.view c.recv_buffer.storage))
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
    by simp [conn.Timers.NONE], by simp [conn.Timers.NONE],
    by simp [conn.Timers.NONE], by simp [conn.Timers.NONE],
    by simpa [conn.Timers.NONE] using hw, (cold_mask_val_and_eq hcd).trans hcd0⟩, empty, by simp only [conn.SendCold.EMPTY],
    rfl, hstart_eq⟩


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
  obtain ⟨actual, ⟨selected, _⟩, _, _, _, wl2⟩ := start_sending_with_initial_count_spec bR bM eR eM lw c
  rw [run] at selected
  obtain rfl := Result.ok_injective selected
  exact wl2

#print axioms start_sending_send_wl2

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
    (hbuf_le : c.recv_buffer.len.val ≤ (lw.view c.recv_buffer.storage).length)
    (hsh : c.agreed.receive_shift.val ≤ 14)
    (hkept_add : (c.recv.edge.val - c.recv.next.val) + c.agreed.send_mss.val ≤ U64.max)
    (hnxt_lim : c.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ w : U64, conn.Conn.window_offered bR bM eR eM c = ok w := by
  unfold conn.Conn.window_offered conn.Conn.receive_window conn.Conn.room ring.Ring.room
    conn.Conn.update_step ring.Ring.capacity seq.sub0
  simp only [bind_ok, lw.as_ref]
  obtain ⟨rm, hrm, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := Slice.len (lw.view c.recv_buffer.storage)) (y := c.recv_buffer.len)
      (by simpa [Slice.len_val] using hbuf_le))
  rw [hrm, bind_ok]
  simp only [bind_ok]
  by_cases heq : UScalar.cast .U64 rm = core.num.U64.saturating_sub c.recv.edge c.recv.next
  · simp only [heq, ↓reduceIte]
    exact ⟨_, rfl⟩
  · simp only [heq, ↓reduceIte]
    obtain ⟨half, hhalf, _⟩ := ok_of_spec
      (core.num.Usize.div_ceil.spec (Slice.len (lw.view c.recv_buffer.storage)) 2#usize (by decide))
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
        split
        · exact ⟨_, rfl⟩
        · have hlim2 : (2#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT]
          obtain ⟨j4, hj4, hj4v⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := 2#u64) hlim2)
          rw [hj4, bind_ok]
          obtain ⟨j5, hj5, -⟩ := ok_of_spec (UScalar.sub_spec (x := j4) (y := c.recv.next) (by
            have h2 : (2#u64 : U64).val = 2 := rfl
            omega))
          exact ⟨j5, hj5⟩
      · simp only [hnl, ↓reduceIte]
        exact ⟨_, rfl⟩
    · simp only [hge, ↓reduceIte]
      exact ⟨_, rfl⟩

/-- The SYN,ACK's window, unscaled: RCV.NXT + min(room, 65535). -/
theorem offer_syn_window_bounds {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E)
    (hbuf_le : c.recv_buffer.len.val ≤ (lw.view c.recv_buffer.storage).length)
    (hnxt_add : c.recv.next.val + 65535 ≤ U64.max) :
    ∃ edge' : U64,
      arrive.Conn.offer_syn_window bR bM eR eM c = ok { c with incarnation.recv := { c.recv with edge := edge' } } ∧
      c.recv.next.val ≤ edge'.val ∧
      edge'.val ≤ c.recv.next.val + 65535 ∧
      edge'.val - c.recv.next.val ≤ (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
  unfold arrive.Conn.offer_syn_window conn.Conn.room ring.Ring.room
  simp only [bind_ok, lw.as_ref]
  obtain ⟨rm, hrm, hrmv⟩ := ok_of_spec
    (UScalar.sub_spec (x := Slice.len (lw.view c.recv_buffer.storage)) (y := c.recv_buffer.len)
      (by simpa [Slice.len_val] using hbuf_le))
  rw [hrm, bind_ok]
  simp only [bind_ok]
  obtain ⟨fld, hfld, hfldv⟩ := min64_spec (UScalar.cast .U64 rm) 65535#u64
  rw [hfld, bind_ok]
  have hf : fld.val ≤ 65535 := by have : (65535#u64 : U64).val = 65535 := rfl; omega
  obtain ⟨ed, hed, hedv⟩ := ok_of_spec
    (UScalar.add_spec (x := c.recv.next) (y := fld) (by scalar_tac))
  rw [hed, bind_ok]
  have room : (UScalar.cast .U64 rm).val ≤
      (lw.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
    rw [← Slice.len_val, ← hrmv.1, UScalar.cast_val_eq]
    exact Nat.mod_le _ _
  have offeredRoom := (Nat.min_le_left (UScalar.cast .U64 rm).val (65535#u64).val).trans room
  exact ⟨ed, rfl, by omega, by omega, by rw [hfldv] at *; omega⟩

theorem offer_syn_window_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E)
    (hbuf_le : c.recv_buffer.len.val ≤ (lw.view c.recv_buffer.storage).length)
    (hnxt_add : c.recv.next.val + 65535 ≤ U64.max) :
    ∃ edge' : U64,
      arrive.Conn.offer_syn_window bR bM eR eM c = ok { c with incarnation.recv := { c.recv with edge := edge' } } ∧
      c.recv.next.val ≤ edge'.val ∧
      edge'.val ≤ c.recv.next.val + 65535 := by
  obtain ⟨edge, run, lower, upper, _⟩ := offer_syn_window_bounds bR bM eR eM lw c hbuf_le hnxt_add
  exact ⟨edge, run, lower, upper⟩

theorem offer_window_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E)
    (hbuf_le : c.recv_buffer.len.val ≤ (lw.view c.recv_buffer.storage).length)
    (hsh : c.agreed.receive_shift.val ≤ 14)
    (hkept_add : (c.recv.edge.val - c.recv.next.val) + c.agreed.send_mss.val ≤ U64.max)
    (hnxt_add : c.recv.next.val + 65535 * 2 ^ 14 ≤ U64.max)
    (hnxt_lim : c.recv.next.val ≤ seq.LIMIT.val - 2) :
    ∃ edge' : U64,
      arrive.Conn.offer_window bR bM eR eM c = ok { c with incarnation.recv := { c.recv with edge := edge' } } ∧
      c.recv.edge.val ≤ edge'.val ∧
      c.recv.next.val ≤ edge'.val ∧
      edge'.val ≤ max c.recv.edge.val (c.recv.next.val + 65535 * 2 ^ c.agreed.receive_shift.val) := by
  unfold arrive.Conn.offer_window
  obtain ⟨w, hw⟩ := window_offered_spec bR bM eR eM lw c hbuf_le hsh hkept_add hnxt_lim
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
      c'.agreed.send_mss.val ≤ 1460 ∧
      (c'.agreed.receive_mss = conn.MSS_V4 ∨ c'.agreed.receive_mss = conn.MSS_V6) ∧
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
  let v6 : Bool := match c.ends.network with | .V4 _ _ => false | .V6 _ _ => true
  let d : U64 := if v6 then conn.DEFAULT_MSS_V6 else conn.DEFAULT_MSS_V4
  let o : U64 := if v6 then conn.MSS_V6 else conn.MSS_V4
  have ho_eq : o = conn.MSS_V4 ∨ o = conn.MSS_V6 := by
    dsimp only [o]; cases hv6 : v6 <;> simp
  have ho_le : o.val ≤ 1460 := by
    dsimp only [o]; cases hv6 : v6 <;> simp [conn.MSS_V4, conn.MSS_V6]
  have hours : arrive.Conn.receive_mss bR bM eR eM c = ok o := by
    cases hn : c.ends.network <;> simp [arrive.Conn.receive_mss, o, v6, hn, bind_ok]
  rw [hours, bind_ok]
  let peer : U64 := match mss with | none => d | some m => UScalar.cast .U64 m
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
  simp only [conn.Conn.syn_timestamp_offer]
  rw [bind_eq_ok (v := tsOffer) (by unfold tsOffer; cases c.incarnation.send_cold.active_ts_offer <;> rfl)]
  let tsTuple : U32 × conn.Stamps × conn.KarnRtt × conn.RecvCold :=
    if tsOffer then
      match stamps with
      | none => (c.ts_recent, conn.Stamps.Off, c.karn, c.recv_cold)
      | some p =>
        (p.1, conn.Stamps.On, { c.karn with active := false },
          { c.recv_cold with ts_recent_at := c.now })
    else (c.ts_recent, conn.Stamps.Off, c.karn, c.recv_cold)
  rw [bind_eq_ok (v := (tsTuple.1, tsTuple.2.1, tsTuple.2.2.1, tsTuple.2.2.2, stamps)) (by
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
  obtain ⟨i3, hi3, hi3v⟩ := min64_spec peer o
  obtain ⟨i4, hi4, hi4v⟩ := min64_spec i3 c.send_cold.path_mss
  let outgoingMss := core.num.U64.saturating_sub i4 options
  have hsub : seq.sub0 i4 options = ok outgoingMss := rfl
  have hsend : arrive.Conn.send_mss_for bR bM eR eM
      { c with
        incarnation.ts_recent := tsTuple.1,
        incarnation.agreed := { c.agreed with
          receive_mss := o, send_shift := ss, receive_shift := rs, stamps := tsTuple.2.1,
          scaling := sc, sack := sk },
        incarnation.karn := tsTuple.2.2.1,
        incarnation.recv_cold := tsTuple.2.2.2 }
      mss (core.option.Option.is_some stamps) = ok outgoingMss := by
    unfold arrive.Conn.send_mss_for arrive.Conn.receive_mss
    dsimp only
    cases hn : c.ends.network <;> cases hm : mss <;>
      simp only [peer, d, o, v6, hn, hm, Bool.false_eq_true, ↓reduceIte] at hi3 <;>
      simp only [hn, hm, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hi3, hi4]
    all_goals
      simp only [conn.Conn.syn_timestamp_offer]
      rw [bind_eq_ok (v := tsOffer) (by unfold tsOffer; cases c.incarnation.send_cold.active_ts_offer <;> rfl)]
      rw [show core.option.Option.is_some stamps = stamps.isSome from rfl]
      rw [bind_eq_ok (v := options) (by unfold options; split <;> rfl)]
      exact hsub

  rw [hsend, bind_ok]
  rw [bind_eq_ok (v := bs1) (by dsimp only [bs1]; cases sack_perm <;> rfl)]
  let rep : congestion.Repair := if bs1 then .Sack else .Partial
  rw [bind_eq_ok (v := rep) (by dsimp only [rep]; cases hbs : bs1 <;> rfl)]
  have hi5_le : outgoingMss.val ≤ 1460 := by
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
      c'.agreed.send_mss.val ≤ 1460 ∧
      (c'.agreed.receive_mss = conn.MSS_V4 ∨ c'.agreed.receive_mss = conn.MSS_V6) ∧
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

/-- `open_active_full_spec`, and the agreed options keep ECN off (`start_sending` clears
them; `open_active` sets only the MSS fields). -/
theorem open_active_ecn_spec {B E : Type}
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
  unfold user.Conn.open_active
  rw [href, bind_ok]
  obtain ⟨m0, hres, -⟩ := reset_settings_spec bR bM eR eM c
  rw [hres, bind_ok]
  let c0 : conn.Conn B E :=
    { c with
      incarnation.idle := .Off,
      incarnation.keep_alive_owed := .No,
      incarnation.keep_alive_at := seq.FAR,
      incarnation.user_timeout_at := seq.FAR,
      incarnation.soft_error := none,
      incarnation.retrans := conn.RetransLimits.DEFAULT,
      incarnation.challenge := conn.ChallengeLimit.DEFAULT,
      incarnation.ecn := conn.EcnState.OFF,
      incarnation.cc := conn.Cc.DEFAULT,
      incarnation.cold_mask := m0,
      settings := conn.Settings.DEFAULT }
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
        owes := true, now := now, incarnation.ends := ends, incarnation.tx_base_sum := i4, incarnation.tx_max_len := ml,
        incarnation.opened := .Active, recovery_exit := none,
        generation := core.num.U64.wrapping_add c0.generation 1#u64 }
  obtain ⟨hs1, -, h1_gen, h1_ends, -, h1_op, -, h1_now, h1_owes, h1_txb, h1_txm,
      h1_ack, h1_isn, h1_rst, -, h1_iss, h1_una, h1_nxt, h1_max, h1_wnd, h1_mwnd,
      h1_fin, h1_sbs, h1_sbst, h1_sbl, h1_rbs, h1_rbst, h1_rbl, h1_er, h1_el, h1_rf,
      h1_sr, h1_sl, h1_shle, h1_sheq, -, -, -, -, h1_aecn, h1_tr, h1_tp, h1_ttw, h1_ta, h1_tw, h1_cd⟩ := h1facts
  have hc_cl : c.state = .Closed ∨ c.state = .Listen := by
    unfold user.Conn.open_active_refusal at href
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
    unfold user.Conn.start_sending at hs1
    obtain ⟨start, urg, hst, -, -⟩ := seat_iss_spec bR bM eR eM _ 0#u32
    rw [hst, bind_ok] at hs1
    unfold assemble.Runs.clear ring.Ring.clear ring.Ring.capacity at hs1
    simp only [bind_ok, lw.as_ref] at hs1
    obtain ⟨sh, hsh, -, -⟩ := shift_for_spec (Slice.len (lw.view c0.recv_buffer.storage))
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
    rw [settle_idle_spec, bind_ok] at hs1
    unfold alive.Conn.start_idle at hs1
    obtain ⟨ka, ut, idle1, w, harm, -, -, hcl_far, -, -⟩ := arm_idle_spec bR bM eR eM _
    rw [harm, bind_ok] at hs1
    obtain ⟨hka, hut, -⟩ := hcl_far hc_cl
    obtain ⟨m1, hm1, -⟩ := refresh_cold_mask_spec bR bM eR eM _
    rw [hm1] at hs1
    obtain rfl := TcpLayerScoreboard.ok_inj hs1
    refine ⟨?_, ?_, ?_, ?_, ?_, hka, hut, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, rfl,
      ?_, ?_, ?_, ?_⟩
    · change conn.Settings.DEFAULT.nagle = .On
      simp [conn.Settings.DEFAULT]
    · have farAnd : (seq.FAR &&& seq.FAR) = seq.FAR := by
        apply UScalar.eq_of_val_eq
        simp only [UScalar.val_and, Nat.and_self]
      simp [c0, conn.Settings.DEFAULT, farAnd]
    · change conn.Settings.DEFAULT.ack_delay_ms = 0#u64
      simp [conn.Settings.DEFAULT]
    · change conn.Settings.DEFAULT.keep_alive_ms = seq.FAR
      simp [conn.Settings.DEFAULT]
    · change conn.Settings.DEFAULT.user_timeout_ms = seq.FAR
      simp [conn.Settings.DEFAULT]
    · change conn.Settings.DEFAULT.tos = 0#u8
      simp [conn.Settings.DEFAULT]
    · change conn.Settings.DEFAULT.hop_limit = none
      simp [conn.Settings.DEFAULT]
    · simp [c0, conn.Settings.DEFAULT, conn.EcnState.OFF]
    · simp [c0, conn.Cc.DEFAULT]
    · change conn.Settings.DEFAULT.offer_timestamps = false
      simp [conn.Settings.DEFAULT]
    · change conn.Settings.DEFAULT.reports = .On
      simp [conn.Settings.DEFAULT]
  obtain ⟨nagle, idle, ackDelay, keepAlive, userTimeout, keepAliveAt, userTimeoutAt,
    retries, r2, r2Syn, unaSince, r1, negativeAdvice, tos, hop, challenge, ecn, cc,
    timestamps, reports⟩ := h1_set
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
  obtain ⟨cg, hcg, hcg_mss, hcg_cwnd, -, -, -, repair, -⟩ := congestion_opened_spec s_mss s1.send.iss .Partial hsm_le
  rw [hcg, bind_ok]
  obtain ⟨m, hm, hcd⟩ := refresh_cold_mask_spec bR bM eR eM _
  rw [hm, bind_ok]
  refine ⟨_, ⟨rfl, rfl, h1_gen, h1_ends, h1_op, h1_now, h1_owes, rfl,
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

/-- An active open starts in partial ACK repair before negotiation. -/
theorem open_active_repair_partial {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM) {c c' : conn.Conn B E} {ends : conn.Ends} {now : U64}
    (href : user.Conn.open_active_refusal c ends = ok none)
    (run : user.Conn.open_active bR bM eR eM c ends now = ok (.Ok (), c')) :
    c'.congestion.repair = .Partial := by
  obtain ⟨row, facts, _, _, repair⟩ := open_active_ecn_spec bR bM eR eM lw c ends now href
  obtain same := (Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans facts.1))).2
  rw [same]
  exact repair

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
  obtain ⟨row, facts, empty, _⟩ := open_active_ecn_spec bR bM eR eM lw c ends now href
  exact ⟨row, facts, empty⟩

#print axioms open_active_ecn_spec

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

#print axioms open_active_full_spec

private theorem agree_handoff_kept {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row row' : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {stamps : Option (U32 × U32)} {sack : fictionet_proto_tcp.segment.Permitted} {shift : U8}
    (run : arrive.Conn.agree bR bM eR eM row mss ws stamps sack shift = ok row') :
    row'.retrans.first_handoff = row.retrans.first_handoff := by
  unfold arrive.Conn.agree at run
  obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
  obtain ⟨⟨_, _, _⟩, -, run⟩ := TcpLayerArrive.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
  obtain ⟨⟨_, _, _, _, _⟩, -, run⟩ := TcpLayerArrive.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  iterate 5 (obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run)
  obtain ⟨⟨_, _⟩, -, run⟩ := TcpLayerArrive.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  iterate 3 (obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run)
  obtain ⟨_, mask, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
  rw [mask] at run
  cases TcpLayerArrive.ok_inj run
  rfl

/-- An accepted SYN starts a new connection without a first handoff. -/
theorem accept_syn_first_handoff_none {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {row row' : conn.Conn Bf Rn} {mss : Option U16} {ws : Option U8}
    {sack : fictionet_proto_tcp.segment.Permitted} {seg : arrive.Seg} {ends : conn.Ends} {now : U64}
    (run : user.Conn.accept_syn bR bM eR eM row mss ws sack seg ends now = ok row') :
    row'.retrans.first_handoff = .None := by
  unfold user.Conn.accept_syn at run
  simp only [lift, bind_ok] at run
  iterate 4 (obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run)
  obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run
  iterate 4 (obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run)
  obtain ⟨_, negotiated, run⟩ := TcpLayerArrive.bind_ok_inv run
  have agreedKept := agree_handoff_kept negotiated
  iterate 4 (obtain ⟨_, -, run⟩ := TcpLayerArrive.bind_ok_inv run)
  obtain ⟨_, mask, _⟩ := TcpLayerTopHandshakeConnSpecs.refresh_cold_mask_spec bR bM eR eM _
  rw [mask, bind_ok] at run
  obtain ⟨_, window, run⟩ := TcpLayerArrive.bind_ok_inv run
  unfold arrive.Conn.offer_syn_window at window
  iterate 3 (obtain ⟨_, -, window⟩ := TcpLayerArrive.bind_ok_inv window)
  cases TcpLayerArrive.ok_inj window
  cases TcpLayerArrive.ok_inj run
  exact agreedKept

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
      c'.congestion.recovery = .None := by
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
  obtain ⟨s1, hs1, -, h1_gen, h1_ends, h1_bnd, h1_op, -, h1_now, h1_owes, h1_txb, h1_txm,
      h1_ack, h1_isn, h1_rst, h1_rep, h1_iss, h1_una, h1_nxt, h1_max, -, -,
      h1_fin, h1_sbs, h1_sbst, h1_sbl, h1_rbs, h1_rbst, h1_rbl, h1_er, h1_el, h1_rf,
      h1_sr, h1_sl, h1_shle, -, -, -, -, -, -, h1_tr, h1_tp, h1_ttw, h1_ta, h1_tw, h1_cd⟩ :=
    start_sending_spec bR bM eR eM lw
      { c with owes := true, now := now, incarnation.ends := ends, incarnation.tx_base_sum := i4, incarnation.tx_max_len := ml }
  have h1_cold := start_sending_send_cold bR bM eR eM lw _ s1 hs1
  rw [hs1, bind_ok]
  have hcap_eq : ring.Ring.capacity bR bM s1.recv_buffer = ok (Slice.len (lw.view s1.recv_buffer.storage)) := by
    unfold ring.Ring.capacity; simp [lw.as_ref]
  rw [hcap_eq, bind_ok]
  obtain ⟨sh, hsh, hsh_le, -⟩ := shift_for_spec (Slice.len (lw.view s1.recv_buffer.storage))
  rw [hsh, bind_ok]
  have hsq := fromU64U32_val seg.seq
  have hcyc : seq.CYCLE.val = 4294967296 := by simp [seq.CYCLE]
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
        incarnation.retrans := { s1.retrans with first_handoff := .None },
        incarnation.challenge := conn.ChallengeLimit.DEFAULT,
        incarnation.recv := { s1.recv with next := i8, edge := i8, irs := i7, urgent := i8 },
        incarnation.recv_cold := { s1.recv_cold with consumed := i8 } }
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
    h2_ry⟩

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
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0 := by
  obtain ⟨c', facts, _⟩ := accept_syn_full_spec bR bM eR eM lw c mss ws sack_perm seg ends now
  exact ⟨c', facts⟩

/-- `accept_syn` takes SND.WND and the largest window from the SYN, and seats SND.WL1 at IRS
and SND.WL2 at ISS (user.rs `accept_syn`, `start_sending`). -/
theorem accept_syn_send_sync {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c') :
    c'.send.max_window.val = seg.window.val ∧ c'.send.wl1 = c'.recv.irs ∧
      c'.send.wl2 = c'.send.iss := by
  obtain ⟨actual, ⟨selected, -⟩, -, -, f1, f2, f3, -⟩ :=
    accept_syn_full_spec bR bM eR eM lw c mss ws sack_perm seg ends now
  rw [run] at selected
  obtain rfl := Result.ok_injective selected
  exact ⟨f1, f2, f3⟩

/-- `accept_syn` keeps how the row was opened (the LISTEN row's passive OPEN). -/
theorem accept_syn_opened {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    (c c' : conn.Conn B E) (mss : Option U16) (ws : Option U8)
    (sack_perm : fictionet_proto_tcp.segment.Permitted)
    (seg : arrive.Seg) (ends : conn.Ends) (now : U64)
    (run : user.Conn.accept_syn bR bM eR eM c mss ws sack_perm seg ends now = ok c') :
    c'.opened = c.opened := by
  obtain ⟨actual, ⟨selected, -⟩, -, -, -, -, -, hop, -⟩ :=
    accept_syn_full_spec bR bM eR eM lw c mss ws sack_perm seg ends now
  rw [run] at selected
  obtain rfl := Result.ok_injective selected
  exact hop

#print axioms accept_syn_full_spec
#print axioms accept_syn_opened
#print axioms agree_full_spec

end TcpLayerTopHandshakeConnOps
