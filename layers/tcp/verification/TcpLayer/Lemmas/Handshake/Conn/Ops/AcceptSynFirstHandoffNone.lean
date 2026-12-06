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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Handshake.Conn.Specs.UserTimeoutDeadlineSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Alive.SettleIdle
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64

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
  rw [TcpLayerSettleIdle.settle_idle_eq]; rfl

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
    obtain ⟨step, hstep, hstepv⟩ := TcpEffect.min64_exists (UScalar.cast .U64 half) c.agreed.send_mss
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
        have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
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
        obtain ⟨j1, hj1, -⟩ := TcpEffect.min64_exists (UScalar.cast .U64 rm) j0
        have hlim1 : (1#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT_eq]
        obtain ⟨j3, hj3, -⟩ := ok_of_spec (UScalar.sub_spec (x := seq.LIMIT) (y := 1#u64) hlim1)
        rw [hj0, bind_ok, hj1, bind_ok, lift, bind_ok, hj3, bind_ok]
        split
        · exact ⟨_, rfl⟩
        · have hlim2 : (2#u64 : U64).val ≤ seq.LIMIT.val := by simp [seq.LIMIT_eq]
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
  obtain ⟨fld, hfld, hfldv⟩ := TcpEffect.min64_exists (UScalar.cast .U64 rm) 65535#u64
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
  obtain ⟨fld, hfld, hfldv⟩ := TcpEffect.min64_exists wsh 65535#u64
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
  simp only [TcpEffect.max64_eq, TcpEffect.greater]
  by_cases hlt : c.recv.edge < ed
  · simp only [hlt, ↓reduceIte, bind_ok]
    refine ⟨ed, rfl, by scalar_tac, by omega, ?_⟩
    exact le_trans (by omega) (Nat.le_max_right _ _)
  · simp only [hlt, ↓reduceIte, bind_ok]
    refine ⟨c.recv.edge, rfl, le_rfl, by scalar_tac, Nat.le_max_left _ _⟩

theorem bind_eq_ok {α β : Type} {x : Result α} {k : α → Result β} {v : α}
    (h : x = ok v) : (do let a ← x; k a) = k v := by
  rw [h, bind_ok]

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

end TcpLayerTopHandshakeConnOps
