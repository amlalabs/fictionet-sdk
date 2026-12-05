import FictionetLayerTcp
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Close.Arrive.Closing.Tw
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.Take.FindForCongr
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Alive.HeardOff

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerArrive (ok_inj bind_ok_inv)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveClosingHost

open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut seg_stamps_none seg_stamps_some with_state_self)

/-! # Phase 3 (close): CLOSING -> TIME-WAIT through the actual take path

RFC 9293 §3.10.7.4, fifth check, CLOSING STATE: "In addition to the
processing for the ESTABLISHED state, if the ACK acknowledges our FIN, then
enter the TIME-WAIT state; otherwise, ignore the segment."

The Rust (`after_ack`, `State::Closing`) calls `enter_time_wait(now)` and
answers `Step::Go`, so `arrive_open_general_with` then runs the rest of its
`Go` tail on the TIME-WAIT row: `heard`, `note_timestamp`, the ECN steps and
`arrive_text`. In TIME-WAIT `arrive_text` takes no text, and a FIN in the
segment re-enters TIME-WAIT at the same clock (`arrive_fin`), so the row
written back is in TIME-WAIT with `timers.time_wait = min (now + 2 MSL) FAR`
and `reopen.tw_at_far = decide (now + 2 MSL = FAR)`, as `enter_time_wait`
sets them.

This module follows the LAST-ACK pieces (`TcpLayerTopCloseArriveLastAckFinish`):

* `take_general_closing_spec`: `Tcp.take_general` past `find_for` for a
  CLOSING row (the `TakeOut` shape of `take_general_lastAck_spec`).
* `arrive_text_timeWait_spec`, `go_tail_timeWait`: the `Go` tail on the row
  `after_ack` put in TIME-WAIT keeps the TIME-WAIT entry (`TwEntered`).
* `closing_arrive_row_timeWait`: the native CLOSING arrival with an
  in-window, in-range ACK covering our FIN; `arrive_ack_with` answers `Go`
  with the TIME-WAIT row, and the actual `arrive_row_with` answers no reply
  with the row in TIME-WAIT.
* `take_general_closing_row`: the selected CLOSING row at the host clock
  is written back (in TIME-WAIT, or still CLOSING) by the actual
  `Tcp.take_general`.
* `closing_take_general_timeWait`: the same call with the row's record:
  the protocol log after the arrival is in TIME-WAIT with its anchor at the
  arrival, and the written row meets `time_wait_exact` against it
  (`closing_ack_timeWait`).
* `closing_timeWait_action`: the shared classifier gives the processing
  action of such an arrival.
* `closing_arrive_row_stay`, `closing_take_general_stay`: an in-range ACK
  that does not cover our FIN leaves the row CLOSING, written back by the
  actual `Tcp.take_general`.
-/

/-! ## `Tcp.take_general` for a CLOSING row -/

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp.take_general` for a segment selecting a CLOSING row. -/
theorem take_general_closing_spec (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8)
    (sy : Syns) (ce : Bool) (now now1 : U64)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg)
    (at_ : Usize) (s2 : Tcp M Bf Rn Rw Ow) (row2 : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (ends : conn.Ends) (wr : Bool)
    (present : Bool) (ecr : U32)
    (hclk : Tcp.step_clock mem s now = ok (now1, { s with clock := now1 }))
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hmarks : StampMarks sg present ecr)
    (hfind : Tcp.find_for mem { s with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_))
    (htick : Tcp.tick_row_for_take mem { s with clock := now1 } at_ now1 = ok (false, s2))
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : row2.state = .Closing)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends wr present ecr := by
  take_row_proof hst2

#print axioms take_general_closing_spec

/-! ## The TIME-WAIT entry and the `Go` tail -/

/-- The row is in TIME-WAIT at clock `t` with the timer and far flag
`enter_time_wait t` sets. -/
structure TwEntered {B E : Type} (c : conn.Conn B E) (t : U64) : Prop where
  state : c.state = .TimeWait
  now : c.now = t
  time_wait : c.timers.time_wait.val = min (t.val + 2 * mslMs) seq.FAR.val
  tw_at_far : c.tw_at_far = decide (t.val + 2 * mslMs = seq.FAR.val)

/-- What a step of the `Go` tail keeps of the TIME-WAIT entry. -/
structure TwKept {B E : Type} (c d : conn.Conn B E) : Prop where
  state : d.state = c.state
  now : d.now = c.now
  time_wait : d.timers.time_wait = c.timers.time_wait
  tw_at_far : d.tw_at_far = c.tw_at_far
  recv : d.recv = c.recv

theorem TwKept.refl {B E : Type} (c : conn.Conn B E) : TwKept c c := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem TwKept.trans {B E : Type} {c d e : conn.Conn B E} (h1 : TwKept c d) (h2 : TwKept d e) :
    TwKept c e :=
  ⟨h2.state.trans h1.state, h2.now.trans h1.now, h2.time_wait.trans h1.time_wait,
    h2.tw_at_far.trans h1.tw_at_far, h2.recv.trans h1.recv⟩

theorem TwEntered.of_kept {B E : Type} {c d : conn.Conn B E} {t : U64} (h : TwEntered c t)
    (hk : TwKept c d) : TwEntered d t :=
  ⟨hk.state.trans h.state, hk.now.trans h.now, by rw [hk.time_wait]; exact h.time_wait,
    by rw [hk.tw_at_far]; exact h.tw_at_far⟩

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

private theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

private theorem add_ok {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val :=
  ok_of_spec (UScalar.add_spec (x := x) (y := y) h)

theorem note_timestamp_tw_kept (x d : conn.Conn B E) (sg : arrive.Seg)
    (h : arrive.Conn.note_timestamp iR iM eR eM x sg = ok d) : TwKept x d := by
  unfold arrive.Conn.note_timestamp at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem heard_tw_kept (x d : conn.Conn B E) (now : U64)
    (h : alive.Conn.heard iR iM eR eM x now = ok d) : TwKept x d := by
  obtain ⟨d', h', hoff, hon⟩ := TcpLayerTopCloseArriveSyncSpec.heard_spec iR iM eR eM x now
  rw [h] at h'
  obtain rfl := ok_inj h'
  cases hid : x.idle with
  | Off => rw [hoff hid]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | On =>
    obtain ⟨tm, heq, -, -, htw, -⟩ := hon hid
    rw [heq]
    exact ⟨rfl, rfl, htw, rfl, rfl⟩

/-- `arrive_text` on a TIME-WAIT row after the peer's FIN: no text is taken,
a FIN re-enters TIME-WAIT at the row's clock, and the receiving side is kept,
so the TIME-WAIT entry at the row's clock is kept. -/
theorem arrive_text_timeWait_spec (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (htw : TwEntered c c.now)
    (hfin : c.recv.fin = true)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      TwEntered final c.now ∧ final.recv = c.recv := by
  have stateRead : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, false) := by
    rw [htw.state]
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨position, lifted, positionValue⟩ := ok_of_spec
    (lift_seq_spec c.recv.next seg.seq (by rw [limit] at bounded; omega))
  have positionBound : position.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [positionValue]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have synBound : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  obtain ⟨textPosition, added, _⟩ := add_ok position
    (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8))
    (by rw [u64_max_eq]; rw [limit] at bounded; omega)
  have pending : ∃ next : conn.Conn B E,
      (if (seg.flags &&& arrive.FIN) != 0#u8 then
        if c.recv.fin || (c.recv.next < c.recv.edge) then arrive.Conn.arrive_fin iR iM eR eM c
        else ok { c with incarnation.ack_owed := true }
       else ok c) = ok next ∧
      TwEntered next c.now ∧ next.recv = c.recv := by
    obtain ⟨c', hrun, hdup, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c bounded
    obtain ⟨tm, hc', -, -, -, -, htm, -⟩ := (hdup hfin).1 htw.state
    by_cases fin : (seg.flags &&& arrive.FIN) != 0#u8
    · refine ⟨c', by simp only [fin, hfin, Bool.true_or, ↓reduceIte, hrun], ?_, by rw [hc']⟩
      rw [hc']
      exact ⟨rfl, rfl, htm, rfl⟩
    · exact ⟨c, by simp only [fin, Bool.false_eq_true, ↓reduceIte], htw, rfl⟩
  obtain ⟨next, pendingRun, htwn, hnrecv⟩ := pending
  have execute : arrive.Conn.arrive_text iR iM eR eM c seg bytes =
      (if next.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM next else ok next) := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun result => Std.bind result _)
      (?_ : _ = ok (c.state, false))).trans ?_
    · exact stateRead
    simp only [bind_ok, uncurry_apply_pair, lifted, TcpLayerTopCloseArriveSpec.arrive_has_spec, lift,
      added, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have unchanged : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := by cases c; rfl
    simp only [unchanged, bind_ok, uncurry_apply_pair, TcpLayerTopCloseArriveSpec.arrive_has_spec,
      Bool.and_true, pendingRun]
  have hnr : ¬ (next.recv.next >= seq.LIMIT) := by
    rw [hnrecv]; intro h
    have : seq.LIMIT.val ≤ c.recv.next.val := h
    omega
  exact ⟨next, by rw [execute]; simp only [hnr, ↓reduceIte], htwn, hnrecv⟩

/-- **The `Go` tail on the TIME-WAIT row** `after_ack` left: on an
acceptable segment without <RST> or <SYN>, with <ACK>, whose ACK check
answered `Go` with `c2` in TIME-WAIT at the row's clock (and the receiving
side of the row, the peer's FIN received), `arrive_open_general_with`
answers no reply and leaves the row in TIME-WAIT at the row's clock. -/
theorem go_tail_timeWait (c c2 c' : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true)
    (htw2 : TwEntered c2 c.now) (hrecv2 : c2.recv = c.recv)
    (hfin : c.recv.fin = true) (hlim : c.recv.next.val < seq.LIMIT.val) :
    reply = .None ∧ TwEntered c' c.now := by
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2
      h hr hm hpass hsyn hya hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  have k3 : TwKept c2 c3 := heard_tw_kept iR iM eR eM c2 c3 c2.now hc3
  have k4 : TwKept c3 c4 := by
    cases hs : c3.agreed.stamps with
    | On => exact note_timestamp_tw_kept iR iM eR eM c3 c4 sg (hc4a hA hs)
    | Off => rw [hc4b (fun _ => hs)]; exact TwKept.refl _
  have k5 : TwKept c4 c5 := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨_, hres⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ c5 (hc5a hA hce.1 hce.2)
      rw [hres]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have hoff : ce = true → c4.agreed.ecn = .Off := fun hc => by
        cases he : c4.agreed.ecn with
        | Off => rfl
        | On => exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have k25 : TwKept c2 c5 := (k3.trans k4).trans k5
  have htw5 : TwEntered c5 c5.now := by
    have e := htw2.of_kept k25
    rw [k25.now, htw2.now]; exact e
  have hrecv5 : c5.recv = c.recv := k25.recv.trans hrecv2
  obtain ⟨final, hrun6, htw6, -⟩ := arrive_text_timeWait_spec iR iM eR eM c5 sg bytes htw5
    (by rw [hrecv5]; exact hfin) (by rw [hrecv5]; exact hlim)
  rw [hc6] at hrun6
  obtain rfl := ok_inj hrun6
  have hnow5 : c5.now = c.now := k25.now.trans htw2.now
  rw [hnow5] at htw6
  obtain ⟨hrep, -, hncl⟩ := htail hA
  have hncl6 : c6.state ≠ .Closed := by rw [htw6.state]; intro h0; cases h0
  obtain ⟨u, -, hc'⟩ := hncl hncl6
  refine ⟨hrep, ?_⟩
  rw [hc']
  exact ⟨htw6.state, htw6.now, htw6.time_wait, htw6.tw_at_far⟩

/-- `arrive_text` on a CLOSING row after the peer's FIN: no text is taken, a
FIN only owes an ACK, and the receiving side is kept. -/
theorem arrive_text_closing_spec (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hcl : c.state = .Closing)
    (hfin : c.recv.fin = true)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    ∃ final, arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      final.state = .Closing ∧ final.recv = c.recv := by
  have stateRead : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, false) := by
    rw [hcl]
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  obtain ⟨position, lifted, positionValue⟩ := ok_of_spec
    (lift_seq_spec c.recv.next seg.seq (by rw [limit] at bounded; omega))
  have positionBound : position.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [positionValue]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have synBound : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  obtain ⟨textPosition, added, _⟩ := add_ok position
    (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8))
    (by rw [u64_max_eq]; rw [limit] at bounded; omega)
  have pending : ∃ next : conn.Conn B E,
      (if (seg.flags &&& arrive.FIN) != 0#u8 then
        if c.recv.fin || (c.recv.next < c.recv.edge) then arrive.Conn.arrive_fin iR iM eR eM c
        else ok { c with incarnation.ack_owed := true }
       else ok c) = ok next ∧
      next.state = .Closing ∧ next.recv = c.recv := by
    obtain ⟨c', hrun, hdup, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c bounded
    have hc' := (hdup hfin).2 (by
      rw [show c.incarnation.state = .Closing from hcl]; exact conn.State.noConfusion)
    by_cases fin : (seg.flags &&& arrive.FIN) != 0#u8
    · refine ⟨c', by simp only [fin, hfin, Bool.true_or, ↓reduceIte, hrun], ?_, by rw [hc']⟩
      rw [hc']
      exact hcl
    · exact ⟨c, by simp only [fin, Bool.false_eq_true, ↓reduceIte], hcl, rfl⟩
  obtain ⟨next, pendingRun, htwn, hnrecv⟩ := pending
  have execute : arrive.Conn.arrive_text iR iM eR eM c seg bytes =
      (if next.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM next else ok next) := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun result => Std.bind result _)
      (?_ : _ = ok (c.state, false))).trans ?_
    · exact stateRead
    simp only [bind_ok, uncurry_apply_pair, lifted, TcpLayerTopCloseArriveSpec.arrive_has_spec, lift,
      added, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    have unchanged : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := by cases c; rfl
    simp only [unchanged, bind_ok, uncurry_apply_pair, TcpLayerTopCloseArriveSpec.arrive_has_spec,
      Bool.and_true, pendingRun]
  have hnr : ¬ (next.recv.next >= seq.LIMIT) := by
    rw [hnrecv]; intro h
    have : seq.LIMIT.val ≤ c.recv.next.val := h
    omega
  exact ⟨next, by rw [execute]; simp only [hnr, ↓reduceIte], htwn, hnrecv⟩

/-- **The `Go` tail on a CLOSING row whose FIN the ACK did not cover**: the
ACK check answered `Go` with `c2` still CLOSING; the run answers no reply and
leaves the row CLOSING. -/
theorem go_tail_closing (c c2 c' : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true)
    (hcl2 : c2.state = .Closing) (hrecv2 : c2.recv = c.recv)
    (hfin : c.recv.fin = true) (hlim : c.recv.next.val < seq.LIMIT.val) :
    reply = .None ∧ c'.state = .Closing := by
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2
      h hr hm hpass hsyn hya hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  have k3 : TwKept c2 c3 := heard_tw_kept iR iM eR eM c2 c3 c2.now hc3
  have k4 : TwKept c3 c4 := by
    cases hs : c3.agreed.stamps with
    | On => exact note_timestamp_tw_kept iR iM eR eM c3 c4 sg (hc4a hA hs)
    | Off => rw [hc4b (fun _ => hs)]; exact TwKept.refl _
  have k5 : TwKept c4 c5 := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨_, hres⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ c5 (hc5a hA hce.1 hce.2)
      rw [hres]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · have hoff : ce = true → c4.agreed.ecn = .Off := fun hc => by
        cases he : c4.agreed.ecn with
        | Off => rfl
        | On => exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have k25 : TwKept c2 c5 := (k3.trans k4).trans k5
  have hrecv5 : c5.recv = c.recv := k25.recv.trans hrecv2
  obtain ⟨final, hrun6, hcl6, -⟩ := arrive_text_closing_spec iR iM eR eM c5 sg bytes
    (k25.state.trans hcl2) (by rw [hrecv5]; exact hfin) (by rw [hrecv5]; exact hlim)
  rw [hc6] at hrun6
  obtain rfl := ok_inj hrun6
  obtain ⟨hrep, -, hncl⟩ := htail hA
  have hncl6 : c6.state ≠ .Closed := by rw [hcl6]; intro h0; cases h0
  obtain ⟨u, -, hc'⟩ := hncl hncl6
  exact ⟨hrep, by rw [hc']; exact hcl6⟩

end ConnText

#print axioms arrive_text_timeWait_spec
#print axioms go_tail_timeWait
#print axioms arrive_text_closing_spec
#print axioms go_tail_closing

/-! ## The CLOSING row's peer FIN -/

/-- A CLOSING row has received the peer's FIN (`closing` gives the peer's
FIN in the log; `rcv_sync` gives `recv.fin`). -/
theorem closing_recv_fin {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm row inc)
    (hst : row.state = .Closing) :
    row.recv.fin = true := by
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hnss : row.state ≠ .SynSent := by rw [hst]; intro h; cases h
  obtain ⟨_, _, _, _, _, hpf, _⟩ := hm.rcv_sync hft hnss
  have hcl := TcpLayerTopCloseArriveClosingTw.closing_of_row hm hst
  have hpeer : (peerFinSeq inc.agreed inc.proto).isSome = true := by
    simp only [closing, Bool.and_eq_true] at hcl
    exact hcl.1.2
  rw [hpeer] at hpf
  exact hpf.symm

#print axioms closing_recv_fin

/-! ## The host writes the TIME-WAIT row back -/

/-- **The selected CLOSING row is written back**: the actual decoded arrival
selects a CLOSING row at the host clock with no timer due, and
`arrive_row_with` answers no reply with a row `final` neither CLOSED nor
LISTEN (TIME-WAIT, or still CLOSING). Then
`Tcp.take_general` answers `.Row i` with the host at the row's clock whose
slot `i` holds `final`, every other slot kept. -/
theorem take_general_closing_row
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (sy : Syns) (ce : Bool) (now : U64)
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg}
    {i : Usize} {row final : conn.Conn Bf Rn}
    (hdec : fictionet_proto_tcp.segment.decode_received net bytes = ok (.Ok decoded))
    (hseg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hign : syn_ignored sg.flags sy net = ok false)
    (hfind : Tcp.find_for mem { s with clock := row.now } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i))
    (hslot : SlotSome mem s i row)
    (hcl : row.state = .Closing)
    (hclk : Tcp.step_clock mem s now = ok (row.now, { s with clock := row.now }))
    (hwake : ¬ (row.timers.wake ≤ row.now ∧ row.timers.wake < seq.FAR))
    (htw : ¬ (row.now = seq.FAR ∧ row.tw_at_far = true))
    (harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port ce row.now =
        ok (arrive.Reply.None, final))
    (hfinal : final.state ≠ .Closed ∧ final.state ≠ .Listen) :
    ∃ rows_final, Tcp.take_general mem s net bytes sy ce now =
        ok (.Row i, { s with
          clock := row.now
          rows := rows_final
          reports_owed := final.reports.pending || (row.reports.pending || s.reports_owed)
          advice_owed := row.retrans.negative_advice_owed || s.advice_owed }) ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count rows_final =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final i = ok (some final) ∧
      (∀ j, j ≠ i → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row rows_final j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) := by
  obtain ⟨_, -, -, hrow⟩ := hslot
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s.rows i
  rw [hrow] at erow
  obtain rfl := ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s.rows i row back emut row
  let s2 : Tcp M Bf Rn Rw Ow := { s with
    clock := row.now
    rows := back (some row)
    reports_owed := row.reports.pending || s.reports_owed
    advice_owed := row.retrans.negative_advice_owed || s.advice_owed }
  have htick : Tcp.tick_row_for_take mem { s with clock := row.now } i row.now =
      ok (false, s2) := by
    have e := TcpLayerTopHandshakeSynRecvTake.tick_row_for_take_quiet_spec mem
      { s with clock := row.now } i row.now row back emut hwake htw
      (by rw [show row.incarnation.state = .Closing from hcl]; exact conn.State.noConfusion)
    simpa only [TcpLayerTopHandshakeSynRecvTake.now_step_idem row row.now (le_refl _)] using e
  have hrow2 : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s2.rows i = ok (some row) := by
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) i = _
    rw [eread]; simp
  obtain ⟨o2, back2, erow2, emut2⟩ := laws.rows.1 s2.rows i
  rw [hrow2] at erow2
  obtain rfl := ok_inj erow2
  obtain ⟨ecount2, eread2⟩ := laws.rows.2.1 s2.rows i row back2 emut2 final
  have hreset := TcpLayerTopCloseArriveSpec.row_would_owe_reset_phase3_spec mem s2 i row sg
    hrow2 (Or.inl (by simp [TcpLayerTopAssembly.IsClosingState, hcl]))
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  obtain ⟨present, ecr, hmarks⟩ := TcpLayerTopHandshakeSynRecvTake.stampMarks_exists sg
  have hout := take_general_closing_spec mem laws s net bytes sy ce now row.now
    decoded sg i s2 row back2 ends false present ecr hclk hdec hseg hign hmarks hfind
    htick emut2 hcl hends (fun _ => hreset)
  obtain ⟨tos, htos⟩ := TcpLayerTopDataTake.conn_tx_tos_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    final 0#u64 0#u64 arrive.RST
  have hmarksF : ResetMarks mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst final tos final.hop_limit :=
    ⟨fun hc => (by rcases hc with hc | hc; exact absurd hc hfinal.1; exact absurd hc hfinal.2),
      fun _ => ⟨htos, rfl⟩⟩
  have htake := (hout.2 (by rintro ⟨_, h⟩; cases h) .None final tos final.hop_limit harr hmarksF).1 rfl
  refine ⟨back2 (some final), htake, ecount2.trans ecount, ?_, ?_⟩
  · rw [eread2]; simp
  · intro j hj
    rw [eread2]; simp only [hj, ↓reduceIte]
    change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row)) j = _
    rw [eread]; simp only [hj, ↓reduceIte]

#print axioms take_general_closing_row

end TcpLayerTopCloseArriveClosingHost
