import FictionetLayerTcp
import Pool
import RttProofs
import TcpProtoSpec
import TcpSegmentRfc
import TcpProtoSpec.Endpoint
import TcpProtoSpec.Lookup
import TcpSerialEquivalence
import TcpProtoSpec.SackRecovery
import Sockets.Spec.Core
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.ArriveOpenWith
import TcpLayer.Effect.Tcp.ListenSynWouldOweReset

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTier1

open TcpLayerUser (connSynTimestampOffer syn_timestamp_offer_readback)

theorem hold_fin_frame {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (at_ : U64)
    (run : arrive.Conn.hold_fin iR iM eR eM c at_ = ok c') :
    ∃ mask rc tbl len, c' = { c with incarnation.cold_mask := mask, incarnation.recv_cold := rc, early.rows := tbl, early.len := len } := by
  rcases hold_fin_cases iR iM eR eM c c' at_ run with rfl | ⟨tbl, n, rfl, _, _⟩ |
    ⟨n, mask, -, rfl, _⟩
  · exact ⟨_, _, _, _, rfl⟩
  · exact ⟨_, _, tbl, n, rfl⟩
  · exact ⟨mask, _, _, n, rfl⟩

#print axioms hold_fin_frame
/-- A stale bare SYN in the reuse scope produces no reply and leaves the row
unchanged. An ineligible arrival follows the normal arrival checks instead. -/
theorem time_wait_syn_stale_silent {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (hScope : timeWaitSynScope c seg = true) (hStale : timeWaitSynFresh c seg = false) :
    arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
      ok (arrive.Reply.None, c) := by
  exact TcpEffect.arrive_open_with_stale_eq iR iM eR eM c decoded seg bytes ends ce now
    (by simp only [time_wait_syn_freshness_rfc, hScope, hStale, ↓reduceIte])

variable {M Bf Rn Rw Ow : Type}

/-- The full-ring guard checks the negotiated MSS and the selected row's SYN
admission, for a row outside SYN-SENT. -/
theorem opening_syn_would_owe_reset_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (tcp : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) (row : conn.Conn Bf Rn) (seg : arrive.Seg) (mss : Option U16)
    (selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tcp.rows at_ = ok (some row))
    (notSynSent : row.incarnation.state ≠ .SynSent) :
    Tcp.listen_syn_would_owe_reset mem tcp at_ seg mss =
      ok ((TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
        !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
        mss.any (fun m => decide (m.val + 20 ≤
          TcpProtoSpec.synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome))) &&
        (match row.incarnation.state with
          | .Listen => !(TcpProtoSpec.Flags.ofNat seg.flags.val).fin
          | .TimeWait => timeWaitSynScope row seg && timeWaitSynFresh row seg
          | _ => false)) := by
  simp only [TcpEffect.Tcp.listen_syn_would_owe_reset_eq]
  simp only [has_syn, bind_ok]
  cases syn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    rw [has_rst, bind_ok]
    cases rst : (TcpProtoSpec.Flags.ofNat seg.flags.val).rst with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and, selected, bind_ok]
      cases state : row.incarnation.state
      case SynSent => exact absurd state notSynSent
      case TimeWait =>
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        cases mss with
        | none => simp [Option.any]
        | some m =>
          have widened : (core.convert.num.FromU64U16.from m).val = m.val := by
            change (BitVec.setWidth 64 m.bv).toNat = m.val
            rw [BitVec.toNat_setWidth]
            exact Nat.mod_eq_of_lt (by scalar_tac)
          have small : core.convert.num.FromU64U16.from m ≤ arrive.TIMESTAMPS_LEN ↔ m.val ≤ 12 := by
            simp [UScalar.le_equiv, widened, arrive.TIMESTAMPS_LEN_eq]
          have allowance : m.val + 20 ≤
              TcpProtoSpec.synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome) ↔
              m = 0#u16 ∨ (m.val ≤ 12 ∧ row.settings.offer_timestamps = true ∧ seg.stamps.isSome = true) := by
            have zero : m.val = 0 ↔ m = 0#u16 :=
              ⟨fun eq => UScalar.eq_of_val_eq eq, fun eq => congrArg UScalar.val eq⟩
            cases row.settings.offer_timestamps <;> cases seg.stamps <;>
              simp [TcpProtoSpec.synHdrSize, ← zero]
            all_goals omega
          simp only [lift, bind_ok, small, Option.any, allowance]
          by_cases zero : m = 0#u16
          · simp only [zero, ↓reduceIte, bind_ok, uncurry_apply_pair, true_or, decide_true, Bool.true_and]
            rw [← state]; exact can_reopen_time_wait_rfc _ _ _ _ row seg
          · simp only [zero, ↓reduceIte, false_or]
            by_cases fits : m.val ≤ 12
            · simp only [fits, ↓reduceIte, true_and]
              cases row.settings.offer_timestamps <;> cases seg.stamps <;>
                simp [bind_ok, uncurry_apply_pair]
              all_goals rw [← state]; exact can_reopen_time_wait_rfc _ _ _ _ row seg
            · simp [fits, bind_ok, uncurry_apply_pair]
      all_goals
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
        cases mss with
        | none => simp [Option.any]
        | some m =>
          have widened : (core.convert.num.FromU64U16.from m).val = m.val := by
            change (BitVec.setWidth 64 m.bv).toNat = m.val
            rw [BitVec.toNat_setWidth]
            exact Nat.mod_eq_of_lt (by scalar_tac)
          have small : core.convert.num.FromU64U16.from m ≤ arrive.TIMESTAMPS_LEN ↔ m.val ≤ 12 := by
            simp [UScalar.le_equiv, widened, arrive.TIMESTAMPS_LEN_eq]
          have allowance : m.val + 20 ≤
              TcpProtoSpec.synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome) ↔
              m = 0#u16 ∨ (m.val ≤ 12 ∧ row.settings.offer_timestamps = true ∧ seg.stamps.isSome = true) := by
            have zero : m.val = 0 ↔ m = 0#u16 :=
              ⟨fun eq => UScalar.eq_of_val_eq eq, fun eq => congrArg UScalar.val eq⟩
            cases row.settings.offer_timestamps <;> cases seg.stamps <;>
              simp [TcpProtoSpec.synHdrSize, ← zero]
            all_goals omega
          simp only [lift, bind_ok, small, Option.any, allowance]
          by_cases zero : m = 0#u16
          · simp only [zero, ↓reduceIte, bind_ok, uncurry_apply_pair, true_or, decide_true,
              Bool.true_and, has_fin]
            all_goals cases (TcpProtoSpec.Flags.ofNat ↑seg.flags).fin <;> rfl
          · simp only [zero, ↓reduceIte, false_or]
            by_cases fits : m.val ≤ 12
            · simp only [fits, ↓reduceIte, true_and]
              cases row.settings.offer_timestamps <;> cases seg.stamps <;>
                simp [bind_ok, uncurry_apply_pair, has_fin]
            · simp [fits, bind_ok, uncurry_apply_pair]

/-- The listener's full-ring guard reads the explicit MSS and the
timestamp overhead the incoming SYN would negotiate. -/
theorem listen_syn_would_owe_reset_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (tcp : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) (row : conn.Conn Bf Rn) (seg : arrive.Seg) (mss : Option U16)
    (selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tcp.rows at_ = ok (some row))
    (listening : row.incarnation.state = .Listen) :
    Tcp.listen_syn_would_owe_reset mem tcp at_ seg mss =
      ok ((TcpProtoSpec.Flags.ofNat seg.flags.val).syn &&
        !(TcpProtoSpec.Flags.ofNat seg.flags.val).rst &&
        mss.any (fun m => decide (m.val + 20 ≤
          TcpProtoSpec.synHdrSize (row.settings.offer_timestamps && seg.stamps.isSome))) &&
        !(TcpProtoSpec.Flags.ofNat seg.flags.val).fin) := by
  simpa only [listening] using
    opening_syn_would_owe_reset_spec mem tcp at_ row seg mss selected (by rw [listening]; intro h; cases h)

/-- Compare the exact first MSS and timestamp options from the decoded SYN
with the timestamp offer read for its listener. -/
theorem listen_syn_would_owe_reset_decoded
    (mem : memory.Memory M Bf Rn Rw Ow) (tcp : Tcp M Bf Rn Rw Ow)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (d : fictionet_proto_tcp.segment.Decoded) (wire : TcpProtoSpec.Segment)
    (sg : arrive.Seg) (offer : Bool)
    (selected : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row tcp.rows at_ = ok (some row))
    (listening : row.incarnation.state = .Listen) (offerRead : row.settings.offer_timestamps = offer)
    (stamps : sg.stamps = d.options.timestamps.map (fun t => (t.value, t.echo)))
    (hrep : TcpSegmentRfc.Rep d.options wire.options)
    (hflags : wire.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val) :
    Tcp.listen_syn_would_owe_reset mem tcp at_ sg d.options.mss =
      ok (wire.header.flags.syn && !wire.header.flags.rst &&
        wire.mssValues.head?.any (fun m => decide
          (m + 20 ≤ TcpProtoSpec.synHdrSize (TcpProtoSpec.tsUsedWith offer wire))) &&
        !wire.header.flags.fin) := by
  have stampPresent := congrArg Option.isSome hrep.ts
  simp only [Option.isSome_map] at stampPresent
  have carries : sg.stamps.isSome = !wire.tsValues.isEmpty := by
    rw [stamps, Option.isSome_map]
    change d.options.timestamps.isSome = wire.tsValues.head?.isSome at stampPresent
    rw [stampPresent]
    cases wire.tsValues <;> rfl
  have firstMss : d.options.mss.map (fun m => m.val) = wire.mssValues.head? := hrep.mss
  rw [listen_syn_would_owe_reset_spec mem tcp at_ row sg d.options.mss selected listening,
    ← hflags, offerRead, carries, ← firstMss]
  unfold TcpProtoSpec.tsUsedWith
  cases d.options.mss <;> rfl

#print axioms opening_syn_would_owe_reset_spec
#print axioms listen_syn_would_owe_reset_spec
#print axioms listen_syn_would_owe_reset_decoded
end TcpLayerTier1
