import FictionetLayerTcp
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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveSyncSpec

section AeneasSpecs

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Total spec for `arrive.Conn.paws_rejects_fields`. -/
theorem paws_rejects_fields_spec (c : conn.Conn B E) (flags : U8)
    (stamps : Option (U32 × U32)) :
    arrive.Conn.paws_rejects_fields iR iM eR eM c flags stamps =
      ok (if ((flags &&& arrive.RST) != 0#u8) then false
          else match c.incarnation.agreed.stamps, stamps with
            | .On, some (v, _) =>
              TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.incarnation.ts_recent.val) &&
              decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
            | _, _ => false) := by
  unfold arrive.Conn.paws_rejects_fields
  rw [TcpLayerHas.has_eq, bind_ok]
  cases hrst : ((flags &&& arrive.RST) != 0#u8)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hst : c.incarnation.agreed.stamps with
    | Off => simp
    | On =>
      simp only [bind_ok, ↓reduceIte]
      cases hss : stamps with
      | none => rfl
      | some p =>
        rcases p with ⟨v, echo⟩
        simp only [uncurry_apply_pair, seq_lt32_spec, bind_ok]
        cases hlt : TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.incarnation.ts_recent.val)
        · simp
        · simp only [↓reduceIte, Bool.true_and]
          obtain ⟨d, hd, hdv⟩ := seq_sub0_spec c.now c.incarnation.recv_cold.ts_recent_at
          rw [hd, bind_ok, ts_idle_limit_ms_spec, bind_ok]
          congr 1
          have hlim : (2073600000#u64).val = TcpProtoSpec.tsIdleLimitMs := by decide
          by_cases hle : d <= 2073600000#u64
          · have hlev : d.val ≤ (2073600000#u64).val := hle
            rw [decide_eq_true hle, decide_eq_true (by omega)]
          · have hlev : ¬ (d.val ≤ (2073600000#u64).val) := hle
            rw [decide_eq_false hle, decide_eq_false (by omega)]
  · simp

theorem paws_rejects_spec (c : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.paws_rejects iR iM eR eM c seg =
      ok (if ((seg.flags &&& arrive.RST) != 0#u8) then false
          else match c.incarnation.agreed.stamps, seg.stamps with
            | .On, some (v, _) =>
              TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.incarnation.ts_recent.val) &&
              decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
            | _, _ => false) :=
  paws_rejects_fields_spec iR iM eR eM c seg.flags seg.stamps

/-- Total spec for `arrive.Conn.note_timestamp` (with antipode/24-day idle guard). -/
theorem note_timestamp_spec (c : conn.Conn B E) (seg : arrive.Seg)
    (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val) :
    ∃ c', arrive.Conn.note_timestamp iR iM eR eM c seg = ok c' ∧
      match seg.stamps with
      | none => c' = c
      | some (val, _) =>
        ∃ pos : U64, seq.lift_seq c.incarnation.recv.next seg.seq = ok pos ∧
          let upd : Bool := decide (pos.val ≤ c.last_ack_sent.val) &&
            (TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.ts_recent.val) (UInt32.ofNat val.val) ||
              decide (TcpProtoSpec.tsIdleLimitMs < c.now.val - c.incarnation.recv_cold.ts_recent_at.val))
          c' = if upd then
                 { c with incarnation.ts_recent := val, incarnation.recv_cold := { c.incarnation.recv_cold with ts_recent_at := c.now } }
               else c := by
  unfold arrive.Conn.note_timestamp
  cases hst : seg.stamps with
  | none => exact ⟨c, rfl, rfl⟩
  | some p =>
    rcases p with ⟨val, echo⟩
    have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
    obtain ⟨pos, hpos, _⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next seg.seq (by omega))
    obtain ⟨d, hd, hdv⟩ := seq_sub0_spec c.now c.incarnation.recv_cold.ts_recent_at
    have hidle : (2073600000#u64).val = TcpProtoSpec.tsIdleLimitMs := by decide
    refine ⟨_, ?_, pos, hpos, rfl⟩
    simp only [uncurry_apply_pair, hpos, bind_ok]
    by_cases hle : pos <= c.last_ack_sent
    · have hlev : pos.val ≤ c.last_ack_sent.val := hle
      simp only [hle, hlev, decide_true, Bool.true_and, ↓reduceIte, seq_le32_spec, bind_ok]
      cases hle32 : TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.ts_recent.val) (UInt32.ofNat val.val)
      · simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, hd, bind_ok, ts_idle_limit_ms_spec]
        by_cases hgt : d > 2073600000#u64
        · have hgtv : (2073600000#u64).val < d.val := hgt
          simp [hgt, show TcpProtoSpec.tsIdleLimitMs < c.now.val - c.incarnation.recv_cold.ts_recent_at.val by omega]
        · have hgtv : ¬ ((2073600000#u64).val < d.val) := hgt
          simp [hgt, show ¬ (TcpProtoSpec.tsIdleLimitMs < c.now.val - c.incarnation.recv_cold.ts_recent_at.val) by omega]
      · simp
    · have hlev : ¬ (pos.val ≤ c.last_ack_sent.val) := hle
      simp [hle, hlev]

/-- For any Phase 3 arrival (`state ≠ Established` or `FIN = true`), header
prediction is always `false`, so `arrive_open` equals `arrive_open_general`. -/
theorem arrive_open_eq_general_of_phase3 (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hp3 : c.incarnation.state ≠ conn.State.Established ∨ ((seg.flags &&& arrive.FIN) != 0#u8) = true) :
    arrive.Conn.arrive_open iR iM eR eM c seg bytes =
      arrive.Conn.arrive_open_general iR iM eR eM c seg bytes := by
  unfold arrive.Conn.arrive_open
  obtain ⟨w, hw, _⟩ := TcpLayerArrive.wire_val c.incarnation.recv.next
  have hmask_ne : ((seg.flags &&& arrive.FIN) != 0#u8) = true →
      (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) ≠ arrive.ACK := by
    intro hfin heq
    have hfv : (seg.flags.val &&& 1) ≠ 0 := by
      have hne : (seg.flags &&& arrive.FIN) ≠ 0#u8 := bne_iff_ne.mp hfin
      intro hz; apply hne; apply UScalar.eq_of_val_eq
      have hand : (seg.flags &&& arrive.FIN).val = seg.flags.val &&& arrive.FIN.val :=
        BitVec.toNat_and seg.flags.bv arrive.FIN.bv
      have hfinv : arrive.FIN.val = 1 := arrive.FIN_val
      rw [hand, hfinv]; exact hz
    have hm : ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK) = 247#u8 := by
      rewrite [arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq, arrive.ACK_eq]; decide
    have hbit0 : ((seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)).val &&& 1) ≠ 0 := by
      rw [hm]
      have hand : (seg.flags &&& 247#u8).val = seg.flags.val &&& (247#u8).val :=
        BitVec.toNat_and seg.flags.bv (247#u8).bv
      have h247 : (247#u8).val = 247 := rfl
      rw [hand, h247, Nat.and_assoc]
      have h1 : (247 &&& 1) = 1 := by decide
      rw [h1]; exact hfv
    have hack0 : (arrive.ACK.val &&& 1) = 0 := by rewrite [arrive.ACK_eq]; decide
    rw [heq] at hbit0
    exact hbit0 hack0
  have heta : ∀ (fi : conn.Fin) (id_ : conn.Idle) (st : conn.Stamps),
      c.incarnation.send.fin = fi → c.incarnation.idle = id_ → c.incarnation.agreed.stamps = st →
      ({ c with
        incarnation.state := c.incarnation.state,
        incarnation.idle := id_,
        incarnation.agreed := { c.incarnation.agreed with stamps := st },
        incarnation.send := { c.incarnation.send with fin := fi } } : conn.Conn B E) = c := by
    intro fi id_ st hfi hid_ hst; rw [← hfi, ← hid_, ← hst]
  cases hst : c.incarnation.state with
  | Established =>
    rcases hp3 with hne | hfin
    · exact absurd hst hne
    · have hne_ack : decide ((seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
          arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK) = false :=
        decide_eq_false (hmask_ne hfin)
      simp only [bind_ok, uncurry_apply_pair, lift, hw]
      cases hf : c.incarnation.send.fin <;> cases hi : c.incarnation.idle <;> cases hs : c.incarnation.agreed.stamps <;> (
        have he := heta _ _ _ hf hi hs; rw [hst] at he
        simp only [bind_ok, uncurry_apply_pair, he, paws_rejects_fields_spec,
          Bool.true_and, hne_ack, Bool.false_and, Bool.false_eq_true, ↓reduceIte])
  | Closed | Listen | SynSent | SynReceived | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
    simp only [bind_ok, uncurry_apply_pair, lift, hw]
    cases hf : c.incarnation.send.fin <;> cases hi : c.incarnation.idle <;> cases hs : c.incarnation.agreed.stamps <;> (
      have he := heta _ _ _ hf hi hs; rw [hst] at he
      simp only [bind_ok, uncurry_apply_pair, he, paws_rejects_fields_spec,
        Bool.false_and, Bool.false_eq_true, ↓reduceIte])

/-- Reduces `arrive.Conn.arrive_open_with` (when `canReopenTw = false` and Phase 3)
to a single `arrive.Conn.arrive_open_general_with` call with exact effective
`(sack', sack_len', ce')`. -/
theorem arrive_open_with_reduce_spec (c : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg)
    (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now : U64)
    (ordinary : reopenTwScope c seg = false)
    (hp3 : c.incarnation.state ≠ conn.State.Established ∨ ((seg.flags &&& arrive.FIN) != 0#u8) = true)
    (hns : c.incarnation.state ≠ conn.State.SynReceived) :
    let useWith : Bool :=
      ((match c.incarnation.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8) &&
        ((seg.flags &&& arrive.ACK) != 0#u8)) ||
      (ce && (match c.incarnation.agreed.ecn with | .On => true | .Off => false))
    let sack' : Array fictionet_proto_tcp.segment.SackBlock 4#usize :=
      if useWith then decoded.options.sack else Array.repeat 4#usize { left := 0#u32, right := 0#u32 }
    let sack_len' : U8 := if useWith then decoded.options.sack_len else 0#u8
    let ce' : Bool := if useWith then ce else false
    arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now =
      arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack' sack_len' ce' := by
  unfold arrive.Conn.arrive_open_with
  rw [time_wait_syn_freshness_spec, ordinary]
  have notAwaited : arrive.Conn.crossing_awaited iR iM eR eM c = ok false := by
    unfold arrive.Conn.crossing_awaited
    cases state : c.incarnation.state
    case SynReceived => exact (hns state).elim
    all_goals
      cases c.incarnation.send_cold.crossing <;> simp only [bind_ok, Bool.false_and]
  simp only [notAwaited, Bool.false_eq_true, ↓reduceIte, TcpLayerHas.has_eq, bind_ok]
  have restoreOrder (run : Result (arrive.Reply × conn.Conn B E)) :
      (do
        let (row, reply) ← (do let (reply, row) ← run; ok (row, reply))
        ok (reply, row)) = run := by
    rw [Std.bind_assoc]
    calc
      _ = Std.bind run Result.ok := by
        congr 1
        funext value
        cases value
        simp only [bind_ok, uncurry_apply_pair]
      _ = run := Std.bind_pure run
  have heta : ∀ (e : conn.Ecn) (s : conn.Sack),
      c.incarnation.agreed.ecn = e → c.incarnation.agreed.sack = s →
      ({ c with incarnation.agreed := { c.incarnation.agreed with sack := s, ecn := e } } : conn.Conn B E) = c := by
    intro e s he hs; rw [← he, ← hs]
  cases he : c.incarnation.agreed.ecn <;> cases hs : c.incarnation.agreed.sack <;> (
    have h_eq := heta _ _ he hs
    simp only [bind_ok, uncurry_apply_pair, h_eq]
    by_cases hcond : ((((match c.incarnation.agreed.sack with | .On => true | .Off => false) &&
        decide (decoded.options.sack_len > 0#u8)) &&
        ((seg.flags &&& arrive.ACK) != 0#u8)) ||
      (ce && (match c.incarnation.agreed.ecn with | .On => true | .Off => false))) = true
    · simp only [he, hs] at hcond ⊢
      simp only [hcond, ↓reduceIte]
      exact restoreOrder _
    · simp only [he, hs] at hcond ⊢
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rw [arrive_open_eq_general_of_phase3 iR iM eR eM c seg bytes hp3]
      exact restoreOrder _)

private theorem arrive_open_general_ack_go_eval (c c2 c3 c4 c5 c6 : conn.Conn B E)
    (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (len wnd lifted_seq u : U64) (paws acc zwAllow : Bool)
    (hns : c.incarnation.state ≠ conn.State.SynReceived)
    (hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hmiss_bool : ((match c.incarnation.agreed.stamps with | .On => true | .Off => false) &&
        core.option.Option.is_none seg.stamps) = false)
    (hlen : arrive.segment_length seg = ok len)
    (hpaws_eq : arrive.Conn.paws_rejects iR iM eR eM c seg = ok paws)
    (hwnd : conn.Conn.receive_window iR iM eR eM c = ok wnd)
    (hacc_eq : arrive.acceptable c.incarnation.recv.next wnd seg.seq len = ok acc)
    (hlifted : seq.lift_seq c.incarnation.recv.next seg.seq = ok lifted_seq)
    (hzw_eq :
      (((decide (wnd = 0#u64) && decide (¬ ((seg.flags &&& arrive.SYN) != 0#u8) = true)) &&
        ((decide (lifted_seq = c.incarnation.recv.next) &&
          (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
         (decide (lifted_seq = core.num.U64.saturating_add c.incarnation.recv.next 1#u64) &&
          ((seg.flags &&& arrive.ACK) != 0#u8))))) = zwAllow)
    (hrej_f : (paws || ((!acc) && (!zwAllow))) = false)
    (hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (hack_b : ((seg.flags &&& arrive.ACK) != 0#u8) = true)
    (haa : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (arrive.Step.Go, c2))
    (hheard : alive.Conn.heard iR iM eR eM c2 c2.now = ok c3)
    (hc4_spec :
      if acc && (match c3.incarnation.agreed.stamps with | .On => true | .Off => false)
      then arrive.Conn.note_timestamp iR iM eR eM c3 seg = ok c4
      else c4 = c3)
    (hc5_spec :
      let es : conn.EcnState :=
        if (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) &&
           ((seg.flags &&& arrive.CWR) != 0#u8)
        then { c4.incarnation.ecn with ece_owed := false } else c4.incarnation.ecn
      if ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) then
        conn.Conn.refresh_cold_mask iR iM eR eM { c4 with incarnation.ecn := { es with ece_owed := true } } = ok c5
      else c5 = { c4 with incarnation.ecn := es })
    (htxt : arrive.Conn.arrive_text iR iM eR eM c5 seg bytes = ok c6)
    (hu : conn.Conn.unsent iR iM eR eM
      (if !acc && (match c6.incarnation.state with | .Closed => false | _ => true)
       then { c6 with incarnation.ack_owed := true } else c6) = ok u)
    (hu_gt0 :
      let c7 := if !acc && (match c6.incarnation.state with | .Closed => false | _ => true)
                then { c6 with incarnation.ack_owed := true } else c6
      decide (u > 0#u64) = decide (0 < c7.send_buffer.len.val - (c7.incarnation.send.next.val - c7.incarnation.send.una.val))) :
    let c7 := if !acc && (match c6.incarnation.state with | .Closed => false | _ => true)
              then { c6 with incarnation.ack_owed := true } else c6
    let unsentPos : Bool :=
      decide (0 < c7.send_buffer.len.val - (c7.incarnation.send.next.val - c7.incarnation.send.una.val))
    let shouldOwe : Bool :=
      c7.incarnation.ack_owed || unsentPos ||
      (match c7.incarnation.send.fin with | .None => false | _ => true) ||
      (match c7.incarnation.resend with | .No => false | _ => true) ||
      (match c7.incarnation.keep_alive_owed with | .Owed => true | .No => false) ||
      decide (c7.incarnation.send.next = c7.incarnation.send.iss)
    let cFinal := if (match c7.incarnation.state with | .Closed => false | _ => true) && shouldOwe
                  then { c7 with owes := true } else c7
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack sack_len ce =
      ok (arrive.Reply.None, cFinal) := by
  intro c7 unsentPos shouldOwe cFinal
  have he_c : ({ c with incarnation.agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps } } : conn.Conn B E) = c := rfl
  have hnot_acc : decide (¬ acc = true) = (!acc) := by cases acc <;> rfl
  have hnot_zw : decide (¬ zwAllow = true) = (!zwAllow) := by cases zwAllow <;> rfl
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  unfold arrive.Conn.arrive_open_general_with
  rw [TcpLayerHas.has_eq, bind_ok]
  simp only [hrst, hunsent, bind_ok, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  refine (congrArg (fun x => Std.bind x _)
    (show _ = ok (c.incarnation.agreed.stamps, match c.incarnation.agreed.stamps with | .On => true | .Off => false) from by
      cases c.incarnation.agreed.stamps <;> rfl)).trans ?_
  simp only [bind_ok, uncurry_apply_pair, hmiss_bool, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
    hlen, he_c, hpaws_eq, hwnd, hacc_eq, hlifted, TcpLayerHas.has_eq, lift, hzw_eq,
    hnot_acc, hnot_zw]
  rw [hrej_f]
  simp only [Bool.false_eq_true, ↓reduceIte, hsyn, hack_b, haa, bind_ok,
    uncurry_apply_pair, hheard]
  -- Step c3 -> c4
  refine (congrArg (fun x => Std.bind x _) (show _ = ok c4 from by
    have he3 : ({ c3 with incarnation.agreed := { c3.incarnation.agreed with stamps := c3.incarnation.agreed.stamps } } : conn.Conn B E) = c3 := rfl
    cases ha_b : acc <;> cases hs3 : c3.incarnation.agreed.stamps <;> (
      simp only [ha_b, hs3, Bool.false_and, Bool.true_and, Bool.false_eq_true,
        ↓reduceIte, bind_ok, uncurry_apply_pair] at hc4_spec ⊢
      try (rw [← hs3, he3])
      first | exact hc4_spec | rw [hc4_spec]))).trans ?_
  rw [bind_ok]
  -- Step c4 -> c5
  let es : conn.EcnState :=
    if (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) &&
       ((seg.flags &&& arrive.CWR) != 0#u8)
    then { c4.incarnation.ecn with ece_owed := false } else c4.incarnation.ecn
  refine (congrArg (fun x => Std.bind x _)
    (show _ = ok (c4.incarnation.agreed.ecn, match c4.incarnation.agreed.ecn with | .On => true | .Off => false) from by
      cases c4.incarnation.agreed.ecn <;> rfl)).trans ?_
  simp only [bind_ok, uncurry_apply_pair, TcpLayerHas.has_eq]
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok es)).trans ?_
  · by_cases h : ((match c4.incarnation.agreed.ecn with | .On => true | .Off => false) &&
        ((seg.flags &&& arrive.CWR) != 0#u8)) = true <;>
      simp only [es, h, Bool.false_eq_true, ↓reduceIte]
  rw [bind_ok]
  refine (congrArg (fun x => Std.bind x _)
    (?_ : _ = ok (match c4.incarnation.agreed.ecn with | .On => true | .Off => false))).trans ?_
  · cases c4.incarnation.agreed.ecn <;> rfl
  rw [bind_ok]
  refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok c5)).trans ?_
  · have he4 : ∀ ec, ({ c4 with incarnation.agreed := { c4.incarnation.agreed with ecn := c4.incarnation.agreed.ecn }, incarnation.ecn := ec } : conn.Conn B E) =
        { c4 with incarnation.ecn := ec } := fun _ => rfl
    by_cases hce_on : (ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false)) = true
    · simp only [hce_on, ↓reduceIte, he4] at hc5_spec ⊢; exact hc5_spec
    · simp only [hce_on, Bool.false_eq_true, ↓reduceIte, he4, es] at hc5_spec ⊢; rw [hc5_spec]
  rw [bind_ok, htxt, bind_ok]
  -- Step c6 -> c7
  refine (congrArg (fun x => Std.bind x _) (show _ = ok c7 from by
    cases ha_b : acc
    · simp only [ha_b, c7, Bool.not_false, Bool.true_and, ↓reduceIte, Bool.false_eq_true]
      refine (congrArg (fun x => Std.bind x _)
        (show _ = ok (c6.incarnation.state, match c6.incarnation.state with | .Closed => true | _ => false) from by
          cases c6.incarnation.state <;> rfl)).trans ?_
      simp only [bind_ok, uncurry_apply_pair]
      have he6 : ({ c6 with incarnation.state := c6.incarnation.state, incarnation.ack_owed := c6.incarnation.ack_owed } : conn.Conn B E) = c6 := rfl
      have he6a : ({ c6 with incarnation.state := c6.incarnation.state, incarnation.ack_owed := true } : conn.Conn B E) =
          { c6 with incarnation.ack_owed := true } := rfl
      by_cases hcl6 : (match c6.incarnation.state with | .Closed => true | _ => false) = true
      · have hnot6 : (match c6.incarnation.state with | .Closed => false | _ => true) = false := by
          cases hc : c6.incarnation.state <;> simp [hc] at hcl6 ⊢
        simp only [hcl6, hnot6, Bool.false_eq_true, ↓reduceIte, bind_ok, he6]
      · have hnot6 : (match c6.incarnation.state with | .Closed => false | _ => true) = true := by
          cases hc : c6.incarnation.state <;> simp [hc] at hcl6 ⊢
        simp only [hcl6, hnot6, Bool.false_eq_true, ↓reduceIte, bind_ok, he6a]
    · simp [ha_b, c7])).trans ?_
  rw [bind_ok]
  -- Step c7 -> cFinal
  refine (congrArg (fun x => Std.bind x _)
    (show _ = ok (c7.incarnation.state, match c7.incarnation.state with | .Closed => true | _ => false) from by
      cases c7.incarnation.state <;> rfl)).trans ?_
  simp only [bind_ok, uncurry_apply_pair]
  have he7 : ({ c7 with incarnation.state := c7.incarnation.state } : conn.Conn B E) = c7 := rfl
  by_cases hcl : (match c7.incarnation.state with | .Closed => true | _ => false) = true
  · have hnotcl : (match c7.incarnation.state with | .Closed => false | _ => true) = false := by
      cases hc : c7.incarnation.state <;> simp [hc] at hcl ⊢
    simp only [hcl, hnotcl, cFinal, Bool.false_and, Bool.false_eq_true, ↓reduceIte, he7]
  · have hnotcl : (match c7.incarnation.state with | .Closed => false | _ => true) = true := by
      cases hc : c7.incarnation.state <;> simp [hc] at hcl ⊢
    simp only [hcl, Bool.false_eq_true, ↓reduceIte]
    refine (congrArg (fun x => Std.bind x _) (hu : _ = ok u)).trans ?_
    rw [bind_ok]
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (c7.incarnation.send.fin, match c7.incarnation.send.fin with | .None => true | _ => false))).trans ?_
    · cases c7.incarnation.send.fin <;> rfl
    simp only [bind_ok, uncurry_apply_pair]
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (c7.incarnation.resend, match c7.incarnation.resend with | .No => true | _ => false))).trans ?_
    · cases c7.incarnation.resend <;> rfl
    simp only [bind_ok, uncurry_apply_pair]
    refine (congrArg (fun x => Std.bind x _)
      (?_ : _ = ok (c7.incarnation.keep_alive_owed, match c7.incarnation.keep_alive_owed with | .Owed => true | .No => false))).trans ?_
    · cases c7.incarnation.keep_alive_owed <;> rfl
    simp only [bind_ok, uncurry_apply_pair]
    have hcond_eq :
        (((((c7.incarnation.ack_owed || decide (u > 0#u64)) ||
          decide (¬ (match c7.incarnation.send.fin with | .None => true | _ => false) = true)) ||
          decide (¬ (match c7.incarnation.resend with | .No => true | _ => false) = true)) ||
          (match c7.incarnation.keep_alive_owed with | .Owed => true | .No => false)) ||
          decide (c7.incarnation.send.next = c7.incarnation.send.iss)) = shouldOwe := by
      dsimp only [shouldOwe, unsentPos]
      rw [hu_gt0]
      have hf_b : decide (¬ (match c7.incarnation.send.fin with | .None => true | _ => false) = true) =
          (match c7.incarnation.send.fin with | .None => false | _ => true) := by cases c7.incarnation.send.fin <;> rfl
      have hr_b : decide (¬ (match c7.incarnation.resend with | .No => true | _ => false) = true) =
          (match c7.incarnation.resend with | .No => false | _ => true) := by cases c7.incarnation.resend <;> rfl
      rw [hf_b, hr_b]
    have he7b :
        ({ c7 with
           incarnation.state := c7.incarnation.state, owes := true, incarnation.resend := c7.incarnation.resend,
           incarnation.keep_alive_owed := c7.incarnation.keep_alive_owed, incarnation.send := { c7.incarnation.send with fin := c7.incarnation.send.fin } } : conn.Conn B E) =
        { c7 with owes := true } := rfl
    have he7c :
        ({ c7 with
           incarnation.state := c7.incarnation.state, incarnation.resend := c7.incarnation.resend,
           incarnation.keep_alive_owed := c7.incarnation.keep_alive_owed, incarnation.send := { c7.incarnation.send with fin := c7.incarnation.send.fin } } : conn.Conn B E) =
        c7 := rfl
    simp only [cFinal, hnotcl, Bool.true_and, hcond_eq, he7b, he7c]
    by_cases hso : shouldOwe = true <;> simp only [hso, Bool.false_eq_true, ↓reduceIte]

private theorem arrive_open_general_no_ack_eval (c : conn.Conn B E)
    (seg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (len wnd lifted_seq : U64) (paws acc zwAllow : Bool)
    (hns : c.incarnation.state ≠ conn.State.SynReceived)
    (hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false)
    (hmiss_bool : ((match c.incarnation.agreed.stamps with | .On => true | .Off => false) &&
        core.option.Option.is_none seg.stamps) = false)
    (hlen : arrive.segment_length seg = ok len)
    (hpaws_eq : arrive.Conn.paws_rejects iR iM eR eM c seg = ok paws)
    (hwnd : conn.Conn.receive_window iR iM eR eM c = ok wnd)
    (hacc_eq : arrive.acceptable c.incarnation.recv.next wnd seg.seq len = ok acc)
    (hlifted : seq.lift_seq c.incarnation.recv.next seg.seq = ok lifted_seq)
    (hzw_eq :
      (((decide (wnd = 0#u64) && decide (¬ ((seg.flags &&& arrive.SYN) != 0#u8) = true)) &&
        ((decide (lifted_seq = c.incarnation.recv.next) &&
          (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
         (decide (lifted_seq = core.num.U64.saturating_add c.incarnation.recv.next 1#u64) &&
          ((seg.flags &&& arrive.ACK) != 0#u8))))) = zwAllow)
    (hrej_f : (paws || ((!acc) && (!zwAllow))) = false)
    (hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false)
    (hack : ((seg.flags &&& arrive.ACK) != 0#u8) = false) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack sack_len ce =
      ok (arrive.Reply.None, c) := by
  have he_c : ({ c with incarnation.agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps } } : conn.Conn B E) = c := rfl
  have hnot_acc : decide (¬ acc = true) = (!acc) := by cases acc <;> rfl
  have hnot_zw : decide (¬ zwAllow = true) = (!zwAllow) := by cases zwAllow <;> rfl
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  unfold arrive.Conn.arrive_open_general_with
  rw [TcpLayerHas.has_eq, bind_ok]
  simp only [hrst, hunsent, bind_ok, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
  refine (congrArg (fun x => Std.bind x _)
    (show _ = ok (c.incarnation.agreed.stamps, match c.incarnation.agreed.stamps with | .On => true | .Off => false) from by
      cases c.incarnation.agreed.stamps <;> rfl)).trans ?_
  simp only [bind_ok, uncurry_apply_pair, hmiss_bool, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
    hlen, he_c, hpaws_eq, hwnd, hacc_eq, hlifted, TcpLayerHas.has_eq, lift, hzw_eq,
    hnot_acc, hnot_zw]
  rw [hrej_f]
  simp only [Bool.false_eq_true, ↓reduceIte, hsyn, hack, bind_ok, uncurry_apply_pair]

/-- Master branch-by-branch spec for `arrive.Conn.arrive_open_general_with`
on ANY non-`SynReceived` row (`state ≠ SynReceived`), handling RST, missing
TSopt, PAWS/unacceptable (with `zw_allow`), SYN challenge ACK, non-ACK, and delegating the ACK-present path cleanly to `arrive_ack_with` and
`arrive_text`. -/
theorem arrive_open_general_with_sync_spec (c : conn.Conn B E) (seg : arrive.Seg)
    (bytes : Slice U8) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sack_len : U8) (ce : Bool)
    (hns : c.incarnation.state ≠ conn.State.SynReceived)
    (hB : 4294967296 ≤ c.incarnation.recv.next.val) (hrx_lim : c.incarnation.recv.next.val < seq.LIMIT.val)
    (hW : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (htext : seg.text.val ≤ 65535)
    (hack_total :
      ((seg.flags &&& arrive.RST) != 0#u8) = false →
      ¬ (c.incarnation.agreed.stamps = conn.Stamps.On ∧ seg.stamps.isNone = true) →
      ((seg.flags &&& arrive.SYN) != 0#u8) = false →
      ((seg.flags &&& arrive.ACK) != 0#u8) = true →
      ∃ step c2, arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2) ∧
        step ≠ arrive.Step.Reset (arrive.Reply.Reset seg.ack) ∧
        (∀ r, step ≠ arrive.Step.Reset r) ∧
        (step = arrive.Step.Go →
          c2.incarnation.recv.next.val < seq.LIMIT.val ∧
          ∀ c5 : conn.Conn B E,
            c5.incarnation.state = c2.incarnation.state → c5.incarnation.recv = c2.incarnation.recv → c5.incarnation.send = c2.incarnation.send →
            c5.incarnation.agreed = c2.incarnation.agreed → c5.now = c2.now → c5.incarnation.idle = c2.incarnation.idle →
            c5.recv_buffer = c2.recv_buffer → c5.early = c2.early →
            (ColdMaskSound c2 → ColdMaskSound c5) →
            ∃ c6, arrive.Conn.arrive_text iR iM eR eM c5 seg bytes = ok c6)) :
    let lenNat : Nat := seg.text.val +
      (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
      (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)
    let paws : Bool :=
      if ((seg.flags &&& arrive.RST) != 0#u8) then false
      else match c.incarnation.agreed.stamps, seg.stamps with
        | .On, some (v, _) =>
          TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.incarnation.ts_recent.val) &&
          decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
        | _, _ => false
    let acc : Bool := TcpLayerAcceptable.layerOk c.incarnation.recv.next.val (c.incarnation.recv.edge.val - c.incarnation.recv.next.val)
      seg.seq.val lenNat
    ∃ lifted_seq : U64, seq.lift_seq c.incarnation.recv.next seg.seq = ok lifted_seq ∧
      let zwAllow : Bool :=
        decide (c.incarnation.recv.edge.val - c.incarnation.recv.next.val = 0) &&
        (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
        ((decide (lifted_seq.val = c.incarnation.recv.next.val) &&
          (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
         (decide (lifted_seq.val = c.incarnation.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8)))
      ∃ c', arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes sack sack_len ce =
          ok (arrive.Reply.None, c') ∧
        -- Branch 1: RST
        (((seg.flags &&& arrive.RST) != 0#u8) = true →
          arrive.Conn.arrive_reset iR iM eR eM c seg.seq = ok c') ∧
        -- Branch 2: non-RST, missing TSopt when stamps On
        (((seg.flags &&& arrive.RST) != 0#u8) = false →
          c.incarnation.agreed.stamps = conn.Stamps.On → seg.stamps = none → c' = c) ∧
        -- Branch 3: non-RST, not missing TSopt, PAWS or (!acc && !zwAllow)
        (((seg.flags &&& arrive.RST) != 0#u8) = false →
          ¬ (c.incarnation.agreed.stamps = conn.Stamps.On ∧ seg.stamps = none) →
          (paws = true ∨ (acc = false ∧ zwAllow = false)) →
          (paws = true → c' = { c with owes := true, incarnation.ack_owed := true }) ∧
          (paws = false →
            arrive.Conn.time_wait_again iR iM eR eM { c with owes := true, incarnation.ack_owed := true }
              seg.flags seg.seq seg.text = ok c')) ∧
        -- Branch 4: non-RST, not missing TSopt, !paws, (acc || zwAllow)
        (((seg.flags &&& arrive.RST) != 0#u8) = false →
          ¬ (c.incarnation.agreed.stamps = conn.Stamps.On ∧ seg.stamps = none) →
          paws = false → (acc = true ∨ zwAllow = true) →
          -- 4a: SYN
          (((seg.flags &&& arrive.SYN) != 0#u8) = true →
            arrive.Conn.arrive_open_syn iR iM eR eM c seg = ok c') ∧
          -- 4b: non-SYN, no ACK
          (((seg.flags &&& arrive.SYN) != 0#u8) = false →
            ((seg.flags &&& arrive.ACK) != 0#u8) = false →
            c' = c) ∧
          -- 4c: non-SYN, ACK
          (((seg.flags &&& arrive.SYN) != 0#u8) = false →
            ((seg.flags &&& arrive.ACK) != 0#u8) = true →
            ∃ step c2, arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (step, c2) ∧
              ((step = arrive.Step.Drop ∧
                c' = { c2 with owes := if c2.incarnation.ack_owed then true else c2.owes }) ∨
               (step = arrive.Step.Go ∧
                ∃ c3 c4 c5 c6,
                  alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
                  (if acc && (match c3.incarnation.agreed.stamps with | .On => true | .Off => false)
                   then arrive.Conn.note_timestamp iR iM eR eM c3 seg = ok c4
                   else c4 = c3) ∧
                  (let es := if (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) &&
                                ((seg.flags &&& arrive.CWR) != 0#u8)
                             then { c4.incarnation.ecn with ece_owed := false } else c4.incarnation.ecn
                   if ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) then
                     ∃ cm5 : U8, c5 = { c4 with incarnation.cold_mask := cm5, incarnation.ecn := { es with ece_owed := true } } ∧
                       (cm5.val &&& conn.COLD_DEFERRED.val) = (c4.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                       ColdMaskSound c5 ∧
                       (cm5.val &&& conn.COLD_LIMITED.val) = (c4.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val)
                   else c5 = { c4 with incarnation.ecn := es }) ∧
                  arrive.Conn.arrive_text iR iM eR eM c5 seg bytes = ok c6 ∧
                  c5.incarnation.state = c2.incarnation.state ∧ c5.incarnation.recv = c2.incarnation.recv ∧ c5.incarnation.send = c2.incarnation.send ∧
                  c5.incarnation.agreed = c2.incarnation.agreed ∧ c5.incarnation.timers.persist = c2.incarnation.timers.persist ∧
                  c'.incarnation.send = c6.incarnation.send ∧ c'.incarnation.timers.persist = c6.incarnation.timers.persist ∧
                  let c7 := if !acc && (match c6.incarnation.state with | .Closed => false | _ => true)
                            then { c6 with incarnation.ack_owed := true } else c6
                  let unsentPos : Bool :=
                    decide (0 < c7.send_buffer.len.val - (c7.incarnation.send.next.val - c7.incarnation.send.una.val))
                  let shouldOwe : Bool :=
                    c7.incarnation.ack_owed || unsentPos ||
                    (match c7.incarnation.send.fin with | .None => false | _ => true) ||
                    (match c7.incarnation.resend with | .No => false | _ => true) ||
                    (match c7.incarnation.keep_alive_owed with | .Owed => true | .No => false) ||
                    decide (c7.incarnation.send.next = c7.incarnation.send.iss)
                  c' = if (match c7.incarnation.state with | .Closed => false | _ => true) && shouldOwe
                       then { c7 with owes := true } else c7)))) := by
  have hunsent := TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inl hns)
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨lifted_seq, hlifted, _⟩ := ok_of_spec (lift_seq_spec c.incarnation.recv.next seg.seq (by omega))
  refine ⟨lifted_seq, hlifted, ?_⟩
  by_cases hrst_b : ((seg.flags &&& arrive.RST) != 0#u8) = true
  · obtain ⟨_, _, c', har, _, _, _⟩ := arrive_reset_sync_spec iR iM eR eM c seg.seq hns hrx_lim hW
    refine ⟨c', ?_, (fun _ => har),
      (fun h => absurd (hrst_b.symm.trans h) (by decide)),
      (fun h => absurd (hrst_b.symm.trans h) (by decide)),
      (fun h => absurd (hrst_b.symm.trans h) (by decide))⟩
    unfold arrive.Conn.arrive_open_general_with
    rw [TcpLayerHas.has_eq, bind_ok]
    simp only [hrst_b, ↓reduceIte, har, bind_ok]
  · have hrst : ((seg.flags &&& arrive.RST) != 0#u8) = false := Bool.eq_false_iff.mpr hrst_b
    have hst_eta : ∀ st : conn.Stamps, c.incarnation.agreed.stamps = st →
        ({ c with incarnation.agreed := { c.incarnation.agreed with stamps := st } } : conn.Conn B E) = c := fun st h => by
      rw [← h]
    by_cases hmiss : c.incarnation.agreed.stamps = conn.Stamps.On ∧ seg.stamps = none
    · refine ⟨c, ?_, (fun h => absurd (hrst.symm.trans h) (by decide)),
        (fun _ _ _ => rfl),
        (fun _ h => absurd hmiss h),
        (fun _ h => absurd hmiss h)⟩
      unfold arrive.Conn.arrive_open_general_with
      rw [TcpLayerHas.has_eq, bind_ok]
      have hnone : core.option.Option.is_none (none : Option (U32 × U32)) = true := rfl
      simp only [hrst, hunsent, bind_ok, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte, hmiss.1, hmiss.2, uncurry_apply_pair,
        hnone, Bool.and_self]
      rw [hst_eta _ hmiss.1]
    · have hno_miss_isNone : ¬ (c.incarnation.agreed.stamps = conn.Stamps.On ∧ seg.stamps.isNone = true) := by
        rintro ⟨h1, h2⟩; exact hmiss ⟨h1, Option.isNone_iff_eq_none.mp h2⟩
      have hmiss_bool : ((match c.incarnation.agreed.stamps with | .On => true | .Off => false) &&
          core.option.Option.is_none seg.stamps) = false := by
        cases hst : c.incarnation.agreed.stamps <;> cases hss : seg.stamps
        · rfl
        · rfl
        · exact absurd ⟨hst, hss⟩ hmiss
        · rfl
      obtain ⟨len, hlen, hlenv⟩ := segment_length_spec_sync seg htext
      have hlen_le : len.val ≤ 65537 := by
        rw [hlenv]
        have h1 : (if ((seg.flags &&& arrive.SYN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
        have h2 : (if ((seg.flags &&& arrive.FIN) != 0#u8) = true then 1 else 0) ≤ 1 := by split <;> omega
        omega
      obtain ⟨wnd, hwnd, hwndv⟩ : ∃ wnd : U64, conn.Conn.receive_window iR iM eR eM c = ok wnd ∧
          wnd.val = c.incarnation.recv.edge.val - c.incarnation.recv.next.val := by
        unfold conn.Conn.receive_window; exact seq_sub0_spec c.incarnation.recv.edge c.incarnation.recv.next
      set lenNat : Nat := seg.text.val +
        (if ((seg.flags &&& arrive.SYN) != 0#u8) then 1 else 0) +
        (if ((seg.flags &&& arrive.FIN) != 0#u8) then 1 else 0)
      set paws : Bool :=
        if ((seg.flags &&& arrive.RST) != 0#u8) then false
        else match c.incarnation.agreed.stamps, seg.stamps with
          | .On, some (v, _) =>
            TcpProtoSpec.lt32 (UInt32.ofNat v.val) (UInt32.ofNat c.incarnation.ts_recent.val) &&
            decide (c.now.val - c.incarnation.recv_cold.ts_recent_at.val ≤ TcpProtoSpec.tsIdleLimitMs)
          | _, _ => false
      set acc : Bool := TcpLayerAcceptable.layerOk c.incarnation.recv.next.val (c.incarnation.recv.edge.val - c.incarnation.recv.next.val)
        seg.seq.val lenNat
      have hpaws_eq : arrive.Conn.paws_rejects iR iM eR eM c seg = ok paws :=
        paws_rejects_spec iR iM eR eM c seg
      have hacc_eq : arrive.acceptable c.incarnation.recv.next wnd seg.seq len = ok acc := by
        obtain ⟨b, hb, hbv⟩ := ok_of_spec
          (TcpLayerAcceptable.acceptable_spec c.incarnation.recv.next wnd seg.seq len
            (by omega) (by omega) (by omega) (by omega))
        rw [hb, hbv, hwndv, hlenv]
      have hsat_next : (core.num.U64.saturating_add c.incarnation.recv.next 1#u64).val = c.incarnation.recv.next.val + 1 := by
        change (min (UScalar.max UScalarTy.U64) (c.incarnation.recv.next.val + (1#u64).val)) %
          2 ^ UScalarTy.U64.numBits = c.incarnation.recv.next.val + 1
        have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
          rw [UScalar.max_def]; simp [UScalarTy.numBits]
        have hpow : (2 ^ UScalarTy.U64.numBits : Nat) = 18446744073709551616 := by
          simp [UScalarTy.numBits]
        have h1 : (1#u64).val = 1 := rfl
        rw [hmax, hpow, h1]
        omega
      set zwAllow : Bool :=
        decide (c.incarnation.recv.edge.val - c.incarnation.recv.next.val = 0) &&
        (!((seg.flags &&& arrive.SYN) != 0#u8)) &&
        ((decide (lifted_seq.val = c.incarnation.recv.next.val) &&
          (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
         (decide (lifted_seq.val = c.incarnation.recv.next.val + 1) && ((seg.flags &&& arrive.ACK) != 0#u8)))
      have hzw_eq :
          (((decide (wnd = 0#u64) && decide (¬ ((seg.flags &&& arrive.SYN) != 0#u8) = true)) &&
            ((decide (lifted_seq = c.incarnation.recv.next) &&
              (((seg.flags &&& arrive.ACK) != 0#u8) || ((seg.flags &&& arrive.URG) != 0#u8))) ||
             (decide (lifted_seq = core.num.U64.saturating_add c.incarnation.recv.next 1#u64) &&
              ((seg.flags &&& arrive.ACK) != 0#u8))))) = zwAllow := by
        have hw0 : decide (wnd = 0#u64) = decide (c.incarnation.recv.edge.val - c.incarnation.recv.next.val = 0) := by
          by_cases h : wnd = 0#u64
          · subst h; simp [hwndv.symm]
          · have hne : wnd.val ≠ 0 := fun hv => h (UScalar.eq_of_val_eq hv)
            simp [h, show c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≠ 0 by omega]
        have hl0 : decide (lifted_seq = c.incarnation.recv.next) = decide (lifted_seq.val = c.incarnation.recv.next.val) := by
          by_cases h : lifted_seq = c.incarnation.recv.next
          · subst h; simp
          · have hne : lifted_seq.val ≠ c.incarnation.recv.next.val := fun hv => h (UScalar.eq_of_val_eq hv)
            simp [h, hne]
        have hl1 : decide (lifted_seq = core.num.U64.saturating_add c.incarnation.recv.next 1#u64) =
            decide (lifted_seq.val = c.incarnation.recv.next.val + 1) := by
          by_cases h : lifted_seq = core.num.U64.saturating_add c.incarnation.recv.next 1#u64
          · rw [h, hsat_next]; simp
          · have hne : lifted_seq.val ≠ c.incarnation.recv.next.val + 1 := fun hv =>
              h (UScalar.eq_of_val_eq (by rw [hsat_next]; exact hv))
            simp [h, hne]
        have hsyn_neg : decide (¬ ((seg.flags &&& arrive.SYN) != 0#u8) = true) =
            (!((seg.flags &&& arrive.SYN) != 0#u8)) := by
          cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> rfl
        dsimp only [zwAllow]
        rw [hw0, hsyn_neg, hl0, hl1]
      have hnot_acc : decide (¬ acc = true) = (!acc) := by cases acc <;> rfl
      have hnot_zw : decide (¬ zwAllow = true) = (!zwAllow) := by cases zwAllow <;> rfl
      have hco :
          ({ c with
            owes := true,
            incarnation.ack_owed := true,
            incarnation.agreed := { c.incarnation.agreed with stamps := c.incarnation.agreed.stamps } } : conn.Conn B E) =
          { c with owes := true, incarnation.ack_owed := true } := rfl
      by_cases hrej : paws = true ∨ (acc = false ∧ zwAllow = false)
      · have hrej_b : (paws || ((!acc) && (!zwAllow))) = true := by
          rcases hrej with h | ⟨h1, h2⟩
          · simp [h]
          · simp [h1, h2]
        cases hp : paws
        · obtain ⟨c', htw, _⟩ := time_wait_again_spec iR iM eR eM
            { c with owes := true, incarnation.ack_owed := true } seg.flags seg.seq seg.text hrx_lim htext
          refine ⟨c', ?_, (fun h => absurd (hrst.symm.trans h) (by decide)),
            (fun _ h1 h2 => absurd ⟨h1, h2⟩ hmiss),
            (fun _ _ _ => ⟨(fun h => by cases h), fun _ => htw⟩),
            (fun _ _ _ hor => False.elim (by
              rcases hrej with h | ⟨h1, h2⟩
              · rw [hp] at h; cases h
              · rcases hor with h | h <;> simp_all))⟩
          unfold arrive.Conn.arrive_open_general_with
          rw [TcpLayerHas.has_eq, bind_ok]
          simp only [hrst, hunsent, bind_ok, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          cases hst : c.incarnation.agreed.stamps <;> (
            have hmb := hmiss_bool; rw [hst] at hmb
            have he := hst_eta _ hst
            simp only [bind_ok, uncurry_apply_pair, hmb, Bool.false_eq_true, ↓reduceIte,
              hlen, he, hpaws_eq, hwnd, hacc_eq, hlifted, TcpLayerHas.has_eq, lift, hzw_eq,
              hnot_acc, hnot_zw]
            rw [hrej_b]
            simp only [↓reduceIte, hp, Bool.false_eq_true]
            rw [← hst, hco]
            simp only [TcpLayerArrive.crossing_arrived_inactive iR iM eR eM
              { c with owes := true, incarnation.ack_owed := true } seg (Or.inl hns), ite_self, bind_ok, htw])
        · refine ⟨{ c with owes := true, incarnation.ack_owed := true }, ?_,
            (fun h => absurd (hrst.symm.trans h) (by decide)),
            (fun _ h1 h2 => absurd ⟨h1, h2⟩ hmiss),
            (fun _ _ _ => ⟨fun _ => rfl, (fun h => by cases h)⟩),
            (fun _ _ hpf _ => by cases hpf)⟩
          unfold arrive.Conn.arrive_open_general_with
          rw [TcpLayerHas.has_eq, bind_ok]
          simp only [hrst, hunsent, bind_ok, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          cases hst : c.incarnation.agreed.stamps <;> (
            have hmb := hmiss_bool; rw [hst] at hmb
            have he := hst_eta _ hst
            simp only [bind_ok, uncurry_apply_pair, hmb, Bool.false_eq_true, ↓reduceIte,
              hlen, he, hpaws_eq, hwnd, hacc_eq, hlifted, TcpLayerHas.has_eq, lift, hzw_eq,
              hnot_acc, hnot_zw]
            rw [hrej_b]
            simp only [↓reduceIte, hp]
            rw [← hst, hco])
      · have hpf : paws = false := by
          cases hp : paws
          · rfl
          · exact False.elim (hrej (Or.inl hp))
        have hor : acc = true ∨ zwAllow = true := by
          cases ha : acc <;> cases hz : zwAllow
          · exact False.elim (hrej (Or.inr ⟨ha, hz⟩))
          · exact Or.inr rfl
          · exact Or.inl rfl
          · exact Or.inl rfl
        have hrej_f : (paws || ((!acc) && (!zwAllow))) = false := by
          rcases hor with h | h <;> simp [hpf, h]
        by_cases hsyn_b : ((seg.flags &&& arrive.SYN) != 0#u8) = true
        · obtain ⟨c', hsyn_ok, _⟩ := arrive_open_syn_sync_spec iR iM eR eM c seg hns hrx_lim
          refine ⟨c', ?_, (fun h => absurd (hrst.symm.trans h) (by decide)),
            (fun _ h1 h2 => absurd ⟨h1, h2⟩ hmiss),
            (fun _ _ h => absurd h hrej),
            (fun _ _ _ _ => ⟨fun _ => hsyn_ok,
              fun h => absurd (hsyn_b.symm.trans h) (by decide),
              fun h => absurd (hsyn_b.symm.trans h) (by decide)⟩)⟩
          unfold arrive.Conn.arrive_open_general_with
          rw [TcpLayerHas.has_eq, bind_ok]
          simp only [hrst, hunsent, bind_ok, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
          cases hst : c.incarnation.agreed.stamps <;> (
            have hmb := hmiss_bool; rw [hst] at hmb
            have he := hst_eta _ hst
            simp only [bind_ok, uncurry_apply_pair, hmb, Bool.false_eq_true, ↓reduceIte,
              hlen, he, hpaws_eq, hwnd, hacc_eq, hlifted, TcpLayerHas.has_eq, lift, hzw_eq,
              hnot_acc, hnot_zw]
            rw [hrej_f]
            simp only [Bool.false_eq_true, ↓reduceIte, hsyn_b, hsyn_ok, bind_ok, uncurry_apply_pair])
        · have hsyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false := Bool.eq_false_iff.mpr hsyn_b
          by_cases hack_b : ((seg.flags &&& arrive.ACK) != 0#u8) = true
          · obtain ⟨step, c2, haa, _, hno_rst, hgo⟩ :=
              hack_total hrst hno_miss_isNone hsyn hack_b
            cases step with
            | Reset r => exact absurd rfl (hno_rst r)
            | Drop =>
              set b7 := if c2.incarnation.ack_owed then true else c2.owes
              have hb7 : (if c2.incarnation.ack_owed then ok true else ok c2.owes) = ok b7 := by
                dsimp only [b7]; split <;> rfl
              refine ⟨{ c2 with owes := b7 }, ?_,
                (fun h => absurd (hrst.symm.trans h) (by decide)),
                (fun _ h1 h2 => absurd ⟨h1, h2⟩ hmiss),
                (fun _ _ h => absurd h hrej),
                (fun _ _ _ _ => ⟨fun h => absurd (hsyn.symm.trans h) (by decide),
                  fun _ h => absurd (hack_b.symm.trans h) (by decide),
                  fun _ _ => ⟨.Drop, c2, haa, Or.inl ⟨rfl, rfl⟩⟩⟩)⟩
              unfold arrive.Conn.arrive_open_general_with
              rw [TcpLayerHas.has_eq, bind_ok]
              simp only [hrst, hunsent, bind_ok, not_false_eq_true, decide_true, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
              cases hst : c.incarnation.agreed.stamps <;> (
                have hmb := hmiss_bool; rw [hst] at hmb
                have he := hst_eta _ hst
                simp only [bind_ok, uncurry_apply_pair, hmb, Bool.false_eq_true, ↓reduceIte,
                  hlen, he, hpaws_eq, hwnd, hacc_eq, hlifted, TcpLayerHas.has_eq, lift, hzw_eq,
                  hnot_acc, hnot_zw]
                rw [hrej_f]
                simp only [Bool.false_eq_true, ↓reduceIte, hsyn, hack_b, haa, bind_ok,
                  uncurry_apply_pair, hb7])
            | Go =>
              obtain ⟨hc2_lim, htxt_total⟩ := hgo rfl
              obtain ⟨c3, hheard, hheard_off, hheard_on⟩ := heard_spec iR iM eR eM c2 c2.now
              have hc3_pres : c3.incarnation.state = c2.incarnation.state ∧ c3.incarnation.recv = c2.incarnation.recv ∧ c3.incarnation.send = c2.incarnation.send ∧
                  c3.incarnation.agreed = c2.incarnation.agreed ∧ c3.now = c2.now ∧ c3.incarnation.idle = c2.incarnation.idle ∧
                  c3.incarnation.timers.persist = c2.incarnation.timers.persist ∧
                  (ColdMaskSound c2 → ColdMaskSound c3) := by
                cases hi : c2.incarnation.idle
                · rw [hheard_off hi]; exact ⟨rfl, rfl, rfl, rfl, rfl, hi, rfl, id⟩
                · obtain ⟨tm, hc3, _, _, _, timer, _, _⟩ := hheard_on hi
                  rw [hc3]; exact ⟨rfl, rfl, rfl, rfl, rfl, hi, timer, id⟩
              have hc4_ex : ∃ c4,
                  (if acc && (match c3.incarnation.agreed.stamps with | .On => true | .Off => false)
                   then arrive.Conn.note_timestamp iR iM eR eM c3 seg = ok c4
                   else c4 = c3) ∧
                  c4.incarnation.state = c2.incarnation.state ∧ c4.incarnation.recv = c2.incarnation.recv ∧ c4.incarnation.send = c2.incarnation.send ∧
                  c4.incarnation.agreed = c2.incarnation.agreed ∧ c4.now = c2.now ∧ c4.incarnation.idle = c2.incarnation.idle ∧
                  c4.incarnation.timers.persist = c2.incarnation.timers.persist ∧
                  (ColdMaskSound c2 → ColdMaskSound c4) := by
                by_cases hcond : (acc && (match c3.incarnation.agreed.stamps with | .On => true | .Off => false)) = true
                · obtain ⟨c4, hnt, hnt_spec⟩ := note_timestamp_spec iR iM eR eM c3 seg
                    (by rw [hc3_pres.2.1]; exact hc2_lim)
                  have h4p : c4.incarnation.state = c3.incarnation.state ∧ c4.incarnation.recv = c3.incarnation.recv ∧ c4.incarnation.send = c3.incarnation.send ∧
                      c4.incarnation.agreed = c3.incarnation.agreed ∧ c4.now = c3.now ∧ c4.incarnation.idle = c3.incarnation.idle ∧
                      c4.incarnation.timers.persist = c3.incarnation.timers.persist ∧
                      (ColdMaskSound c3 → ColdMaskSound c4) := by
                    cases hss : seg.stamps with
                    | none => rw [hss] at hnt_spec; rw [hnt_spec]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
                    | some p =>
                      rcases p with ⟨v, e⟩; rw [hss] at hnt_spec
                      obtain ⟨pos, _, hc4⟩ := hnt_spec; rw [hc4]
                      split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id⟩
                  refine ⟨c4, by simp only [hcond, ↓reduceIte]; exact hnt,
                    h4p.1.trans hc3_pres.1, h4p.2.1.trans hc3_pres.2.1,
                    h4p.2.2.1.trans hc3_pres.2.2.1, h4p.2.2.2.1.trans hc3_pres.2.2.2.1,
                    h4p.2.2.2.2.1.trans hc3_pres.2.2.2.2.1, h4p.2.2.2.2.2.1.trans hc3_pres.2.2.2.2.2.1,
                    h4p.2.2.2.2.2.2.1.trans hc3_pres.2.2.2.2.2.2.1,
                    h4p.2.2.2.2.2.2.2 ∘ hc3_pres.2.2.2.2.2.2.2⟩
                · exact ⟨c3, by simp [hcond], hc3_pres⟩
              obtain ⟨c4, hc4_spec, h4s, h4r, h4sd, h4a, h4n, h4i, h4p, h4cold⟩ := hc4_ex
              let es : conn.EcnState :=
                if (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) &&
                   ((seg.flags &&& arrive.CWR) != 0#u8)
                then { c4.incarnation.ecn with ece_owed := false } else c4.incarnation.ecn
              have hc5_ex : ∃ c5,
                  (if ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) then
                    conn.Conn.refresh_cold_mask iR iM eR eM
                      { c4 with incarnation.ecn := { es with ece_owed := true } } = ok c5 ∧
                    ∃ cm5 : U8, c5 = { c4 with incarnation.cold_mask := cm5, incarnation.ecn := { es with ece_owed := true } } ∧
                      (cm5.val &&& conn.COLD_DEFERRED.val) = (c4.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                      ColdMaskSound c5 ∧
                      (cm5.val &&& conn.COLD_LIMITED.val) = (c4.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val)
                   else c5 = { c4 with incarnation.ecn := es }) ∧
                  c5.incarnation.state = c2.incarnation.state ∧ c5.incarnation.recv = c2.incarnation.recv ∧ c5.incarnation.send = c2.incarnation.send ∧
                  c5.incarnation.agreed = c2.incarnation.agreed ∧ c5.now = c2.now ∧ c5.incarnation.idle = c2.incarnation.idle ∧
                  c5.incarnation.timers.persist = c2.incarnation.timers.persist ∧
                  (ColdMaskSound c2 → ColdMaskSound c5) := by
                by_cases hce_on : (ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false)) = true
                · obtain ⟨cm5, hcm5, hdef5, hsound5⟩ :=
                    refresh_cold_mask_spec iR iM eR eM { c4 with incarnation.ecn := { es with ece_owed := true } }
                  have hlim5 := TcpLayerTopTimersTickRow.refresh_cold_mask_lim_of iR iM eR eM
                    { c4 with incarnation.ecn := { es with ece_owed := true } } cm5 hcm5
                  refine ⟨{ c4 with incarnation.cold_mask := cm5, incarnation.ecn := { es with ece_owed := true } },
                    by simp only [hce_on, ↓reduceIte]; exact ⟨hcm5, cm5, rfl, hdef5, hsound5, hlim5⟩,
                    h4s, h4r, h4sd, h4a, h4n, h4i, h4p, fun _ => hsound5⟩
                · refine ⟨{ c4 with incarnation.ecn := es }, by simp [hce_on],
                    h4s, h4r, h4sd, h4a, h4n, h4i, h4p, ?_⟩
                  intro sound
                  dsimp only [es]
                  by_cases clear : ((match c4.incarnation.agreed.ecn with | .On => true | .Off => false) &&
                      ((seg.flags &&& arrive.CWR) != 0#u8)) = true
                  · rw [ite_eq_left clear]
                    exact cold_mask_clear_ece (h4cold sound)
                  · rw [ite_eq_right clear]
                    exact h4cold sound
              obtain ⟨c5, hc5_spec, h5s, h5r, h5sd, h5a, h5n, h5i, h5p, h5cold⟩ := hc5_ex
              obtain ⟨_, _, _, _, c3Buffer, c3Early⟩ :=
                TcpLayerArrive.heard_frame iR iM eR eM c2 c3 c2.now hheard
              have c4Storage : c4.recv_buffer = c3.recv_buffer ∧ c4.early = c3.early := by
                by_cases notes : (acc && (match c3.incarnation.agreed.stamps with
                    | .On => true | .Off => false)) = true
                · rw [ite_eq_left notes] at hc4_spec
                  obtain ⟨_, _, _, _, _, _, _, _, hb, he⟩ :=
                    TcpLayerArrive.note_timestamp_full_frame iR iM eR eM c3 c4 seg hc4_spec
                  exact ⟨hb, he⟩
                · rw [ite_eq_right notes] at hc4_spec
                  rw [hc4_spec]; exact ⟨rfl, rfl⟩
              have c5Storage : c5.recv_buffer = c4.recv_buffer ∧ c5.early = c4.early := by
                by_cases marks : (ce && acc && (match c4.incarnation.agreed.ecn with
                    | .On => true | .Off => false)) = true
                · rw [ite_eq_left marks] at hc5_spec
                  obtain ⟨_, _, row, _, _⟩ := hc5_spec
                  rw [row]; exact ⟨rfl, rfl⟩
                · rw [ite_eq_right marks] at hc5_spec
                  rw [hc5_spec]; exact ⟨rfl, rfl⟩
              obtain ⟨c6, htxt⟩ := htxt_total c5 h5s h5r h5sd h5a h5n h5i
                (c5Storage.1.trans (c4Storage.1.trans c3Buffer))
                (c5Storage.2.trans (c4Storage.2.trans c3Early)) h5cold
              let c7 : conn.Conn B E :=
                if !acc && (match c6.incarnation.state with | .Closed => false | _ => true)
                then { c6 with incarnation.ack_owed := true } else c6
              let unsentPos : Bool :=
                decide (0 < c7.send_buffer.len.val - (c7.incarnation.send.next.val - c7.incarnation.send.una.val))
              let shouldOwe : Bool :=
                c7.incarnation.ack_owed || unsentPos ||
                (match c7.incarnation.send.fin with | .None => false | _ => true) ||
                (match c7.incarnation.resend with | .No => false | _ => true) ||
                (match c7.incarnation.keep_alive_owed with | .Owed => true | .No => false) ||
                decide (c7.incarnation.send.next = c7.incarnation.send.iss)
              let cFinal : conn.Conn B E :=
                if (match c7.incarnation.state with | .Closed => false | _ => true) && shouldOwe
                then { c7 with owes := true } else c7
              have hc7 : c7.incarnation.send = c6.incarnation.send ∧ c7.incarnation.timers.persist = c6.incarnation.timers.persist := by
                by_cases amend : (!acc &&
                    (match c6.incarnation.state with | .Closed => false | _ => true)) = true
                · dsimp only [c7]; rw [ite_eq_left amend]; exact ⟨rfl, rfl⟩
                · dsimp only [c7]; rw [ite_eq_right amend]; exact ⟨rfl, rfl⟩
              have hf : cFinal.send = c6.incarnation.send ∧ cFinal.timers.persist = c6.incarnation.timers.persist := by
                by_cases owes : ((match c7.incarnation.state with | .Closed => false | _ => true) && shouldOwe) = true
                · dsimp only [cFinal]; rw [ite_eq_left owes]; exact hc7
                · dsimp only [cFinal]; rw [ite_eq_right owes]; exact hc7
              have hc5_prop :
                  (if ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) then
                    ∃ cm5 : U8, c5 = { c4 with incarnation.cold_mask := cm5, incarnation.ecn := { es with ece_owed := true } } ∧
                      (cm5.val &&& conn.COLD_DEFERRED.val) = (c4.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
                      ColdMaskSound c5 ∧
                      (cm5.val &&& conn.COLD_LIMITED.val) = (c4.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val)
                   else c5 = { c4 with incarnation.ecn := es }) := by
                by_cases h : (ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false)) = true
                · simp only [h, ↓reduceIte] at hc5_spec ⊢; exact hc5_spec.2
                · simp only [h, ↓reduceIte] at hc5_spec ⊢; exact hc5_spec
              refine ⟨cFinal, ?_,
                (fun h => absurd (hrst.symm.trans h) (by decide)),
                (fun _ h1 h2 => absurd ⟨h1, h2⟩ hmiss),
                (fun _ _ h => absurd h hrej),
                (fun _ _ _ _ => ⟨fun h => absurd (hsyn.symm.trans h) (by decide),
                  fun _ h => absurd (hack_b.symm.trans h) (by decide),
                  fun _ _ => ⟨.Go, c2, haa, Or.inr ⟨rfl, c3, c4, c5, c6, hheard, hc4_spec, hc5_prop,
                    htxt, h5s, h5r, h5sd, h5a, h5p, hf.1, hf.2, rfl⟩⟩⟩)⟩
              obtain ⟨u, hu, huv⟩ := conn_unsent_spec iR iM eR eM c7
              have hu_gt0 : decide (u > 0#u64) = unsentPos := by
                dsimp only [unsentPos]
                by_cases h : u > 0#u64
                · have hv : 0 < u.val := h
                  simp [h, show 0 < c7.send_buffer.len.val - (c7.incarnation.send.next.val - c7.incarnation.send.una.val) by omega]
                · have hv : ¬ (0 < u.val) := h
                  simp [h, show ¬ (0 < c7.send_buffer.len.val - (c7.incarnation.send.next.val - c7.incarnation.send.una.val)) by omega]
              have hc5_exec :
                  if ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false) then
                    conn.Conn.refresh_cold_mask iR iM eR eM { c4 with incarnation.ecn := { es with ece_owed := true } } = ok c5
                  else c5 = { c4 with incarnation.ecn := es } := by
                by_cases h : (ce && acc && (match c4.incarnation.agreed.ecn with | .On => true | .Off => false)) = true
                · simp only [h, ↓reduceIte] at hc5_spec ⊢; exact hc5_spec.1
                · simp only [h, ↓reduceIte] at hc5_spec ⊢; exact hc5_spec
              exact arrive_open_general_ack_go_eval iR iM eR eM c c2 c3 c4 c5 c6 seg
                bytes sack sack_len ce len wnd lifted_seq u paws acc zwAllow hns hrst
                hmiss_bool hlen hpaws_eq hwnd hacc_eq hlifted hzw_eq hrej_f hsyn
                hack_b haa hheard hc4_spec hc5_exec htxt hu hu_gt0
          · have hack : ((seg.flags &&& arrive.ACK) != 0#u8) = false := Bool.eq_false_iff.mpr hack_b
            have hto_noack := arrive_open_general_no_ack_eval iR iM eR eM c seg bytes sack sack_len
              ce len wnd lifted_seq paws acc zwAllow hns hrst hmiss_bool hlen hpaws_eq hwnd hacc_eq
              hlifted hzw_eq hrej_f hsyn hack
            exact ⟨c, hto_noack, (fun h => absurd (hrst.symm.trans h) (by decide)),
              (fun _ h1 h2 => absurd ⟨h1, h2⟩ hmiss),
              (fun _ _ h => absurd h hrej),
              (fun _ _ _ _ => ⟨fun h => absurd (hsyn.symm.trans h) (by decide),
                fun _ _ => rfl,
                fun _ h => absurd (hack.symm.trans h) (by decide)⟩)⟩

end AeneasSpecs

#print axioms TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.arrive_open_eq_general_of_phase3
#print axioms TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
#print axioms TcpLayerTopCloseArriveSyncSpec.arrive_open_general_with_sync_spec

end TcpLayerTopCloseArriveSyncSpec
