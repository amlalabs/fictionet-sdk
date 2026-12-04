import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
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
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Ops
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Handshake.SynRecv.Take
import TcpLayer.Lemmas.Handshake.TakeRow
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveFinTake

open TcpLayerTopHandshakeSynRecvTake (StampMarks ResetMarks)
open TcpLayerTopHandshakeTakeRow (TakeOut)
open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (ok_of_spec)
/-- The FIN bit read the way `arrive.has` reads it. -/
theorem fin_testBit (f : U8) : (TcpProtoSpec.Flags.ofNat f.val).fin = f.val.testBit 0 := by
  have h1 := TcpLayerArrive.has_fin f
  have h2 := TcpLayerArrive.has_bit f arrive.FIN 0 (by simp [arrive.FIN])
  rw [h1] at h2
  exact ok_inj h2

/-! ## `Tcp.take_general` for a segment selecting an open row -/

-- The names `take_row_proof` (TcpLayerTopHandshakeTakeRow) uses.
theorem seg_stamps_none (sg : arrive.Seg) (h : sg.stamps = none) :
    ({ sg with stamps := none } : arrive.Seg) = sg := by
  cases sg; cases h; rfl

theorem seg_stamps_some (sg : arrive.Seg) (p : U32 × U32) (h : sg.stamps = some p) :
    ({ sg with stamps := some p } : arrive.Seg) = sg := by
  cases sg; cases h; rfl

theorem with_state_self {B E : Type} (r : conn.Conn B E) (st : conn.State)
    (h : r.state = st) : ({ r with incarnation.state := st } : conn.Conn B E) = r := by
  subst h; rfl

/-- `Tcp.take_general` for a segment selecting a Established row: the host after it holds the row `arrive_row_with`
leaves (or the queue-full `Untaken`). -/
theorem take_general_established_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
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
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : row2.state = .Established)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends wr present ecr := by
  take_row_proof hst2

/-- `Tcp.take_general` for a segment selecting a FinWait1 row: the host after it holds the row `arrive_row_with`
leaves (or the queue-full `Untaken`). -/
theorem take_general_finWait1_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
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
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : row2.state = .FinWait1)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends wr present ecr := by
  take_row_proof hst2

/-- `Tcp.take_general` for a segment selecting a FinWait2 row: the host after it holds the row `arrive_row_with`
leaves (or the queue-full `Untaken`). -/
theorem take_general_finWait2_spec {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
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
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s2.rows at_ = ok (some row2, back))
    (hst2 : row2.state = .FinWait2)
    (hends : ends_of net decoded.fields.source_port decoded.fields.destination_port = ok ends)
    (hrw : s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) :
    TakeOut mem laws s net bytes sy ce now now1 decoded sg at_ s2 row2 back ends wr present ecr := by
  take_row_proof hst2

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## `arrive_text` reaching `arrive_fin` -/

private theorem state_read (c : conn.Conn B E)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) :
    (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false) : Result (conn.State × Bool)) =
      ok (c.state, true) := by
  rcases hstate with h | h | h <;> rw [h]

/-- The FIN step and the RCV.NXT limit check after the text, as `arrive_text`
runs them on the row `c2` the text left. -/
def finTail (c2 : conn.Conn B E) : Result (conn.Conn B E) := do
  let c3 ← if c2.recv.fin || (c2.recv.next < c2.recv.edge)
    then arrive.Conn.arrive_fin iR iM eR eM c2 else ok { c2 with incarnation.ack_owed := true }
  if c3.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM c3 else ok c3

/-! ## `arrive_text` in stages -/

/-- The URG step of `arrive_text` on a row that takes text (arrive.rs:
`if has(seg.flags, URG) & takes_text & !recv.fin { note_urgent }`). -/
def urgStep (c : conn.Conn B E) (seg : arrive.Seg) : Result (conn.Conn B E) := do
  let b1 ← arrive.has seg.flags arrive.URG
  if (b1 && true) && (¬ c.incarnation.recv.fin) then
    arrive.Conn.note_urgent iR iM eR eM
      { c with incarnation := { c.incarnation with state := c.state } } seg c.incarnation.recv.next
  else ok { c with incarnation := { c.incarnation with state := c.state } }

/-- The text step of `arrive_text` on a row that takes text: the text taken
(`take_text`, when the window is open) and `whole`, or, with no text,
whether the segment sits at RCV.NXT (a FIN beyond it owes an ACK). -/
def textStage (c1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (text_pos : U64) :
    Result (conn.Conn B E × Bool) :=
  if true && (seg.text > 0#usize) then do
    let i1 ← conn.Conn.receive_window iR iM eR eM c1
    if i1 > 0#u64 then do
      let (whole1, self3) ← arrive.Conn.take_text iR iM eR eM c1 seg bytes text_pos
      ok (self3, whole1)
    else ok (c1, false)
  else if true then do
    let (b2, b3) ←
      if text_pos = c1.incarnation.recv.next then ok (c1.incarnation.ack_owed, true)
      else do
        let b4 ← arrive.has seg.flags arrive.FIN
        let b5 ← if b4 && (text_pos > c1.incarnation.recv.next) then ok true
          else ok c1.incarnation.ack_owed
        ok (b5, false)
    ok ({ c1 with incarnation := { c1.incarnation with ack_owed := b2 } }, b3)
  else ok (c1, true)

/-- The FIN step of `arrive_text` on a row that takes text: a FIN after
whole text is taken (`arrive_fin`) when RCV.NXT is below the edge, else owes
an ACK; a FIN after text not taken whole is offered to `hold_fin`. -/
def finStep (c2 : conn.Conn B E) (whole : Bool) (seg : arrive.Seg) (text_pos : U64) :
    Result (conn.Conn B E) := do
  let b2 ← arrive.has seg.flags arrive.FIN
  if b2 && whole then
    if c2.incarnation.recv.fin || (c2.incarnation.recv.next < c2.incarnation.recv.edge) then
      arrive.Conn.arrive_fin iR iM eR eM c2
    else ok { c2 with incarnation := { c2.incarnation with ack_owed := true } }
  else if b2 && true then do
    let i1 ← lift (UScalar.cast .U64 seg.text)
    let i2 ← text_pos + i1
    arrive.Conn.hold_fin iR iM eR eM c2 i2
  else ok c2

/-- The RCV.NXT limit check that ends `arrive_text`. -/
def limitStep (c3 : conn.Conn B E) : Result (conn.Conn B E) :=
  if c3.incarnation.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM c3 else ok c3

/-- **`arrive_text` in stages** on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2
row, for a segment without SYN at `pos` (any FIN, URG and text): the URG
step, the text step, the FIN step and the limit check. -/
theorem arrive_text_stages (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : U64)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hsyn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = false)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok pos) :
    arrive.Conn.arrive_text iR iM eR eM c seg bytes = (do
      let c1 ← urgStep iR iM eR eM c seg
      let (c2, whole) ← textStage iR iM eR eM c1 seg bytes pos
      let c3 ← finStep iR iM eR eM c2 whole seg pos
      limitStep iR iM eR eM c3) := by
  unfold arrive.Conn.arrive_text urgStep textStage finStep limitStep
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (c.state, true))).trans ?_
  · exact state_read c hstate
  rw [bind_ok]
  simp only [uncurry_apply_pair, hpos, bind_ok, TcpLayerArrive.has_syn, hsyn, lift]
  have h0 : (core.convert.num.FromU64Bool.from false).val = 0 := rfl
  have hpb : pos.val + 0 ≤ UScalar.max UScalarTy.U64 := by have := pos.hBounds; scalar_tac
  obtain ⟨tp, htp, htpv⟩ := ok_of_spec (UScalar.add_spec (x := pos)
    (y := core.convert.num.FromU64Bool.from false) (by rw [h0]; exact hpb))
  have htpe : tp = pos := UScalar.eq_of_val_eq (by rw [htpv, h0]; rfl)
  rw [htp, bind_ok, htpe]
  simp only [TcpLayerArrive.has_urg, TcpLayerArrive.has_fin, bind_ok]

/-- The URG step changes only the urgent fields: RCV.NXT, the window's edge,
the receive ring, the held runs, the FIN taken, the state and the kept FIN
stay, the cold mask stays sound, and the close report stays
(`TcpLayerTopCloseArriveTextSpec.note_urgent_total_spec`). -/
theorem urgStep_frame (c : conn.Conn B E) (seg : arrive.Seg) (hcms : ColdMaskSound c)
    (hlim : c.recv.next.val < seq.LIMIT.val) (hbuf : c.recv_buffer.len.val < 2 ^ 64 - 1) :
    ∃ c1, urgStep iR iM eR eM c seg = ok c1 ∧
      c1.recv.next = c.recv.next ∧ c1.recv.edge = c.recv.edge ∧ c1.recv_buffer = c.recv_buffer ∧
      c1.early = c.early ∧ c1.recv.fin = c.recv.fin ∧ c1.state = c.state ∧
      c1.recv_cold.early_fin = c.recv_cold.early_fin ∧ ColdMaskSound c1 ∧
      ∃ (cm : U8) (up : U64) (reps : conn.Reports) (rcold : conn.RecvCold),
        c1 = { c with
          incarnation.cold_mask := cm, incarnation.recv := { c.recv with urgent := up },
          reports := reps, incarnation.recv_cold := rcold } ∧
        reps.close = c.reports.close := by
  unfold urgStep
  simp only [TcpLayerArrive.has_urg, bind_ok]
  by_cases hu : (((TcpProtoSpec.Flags.ofNat seg.flags.val).urg && true) &&
      decide (¬ c.incarnation.recv.fin = true)) = true
  · simp only [hu, ↓reduceIte]
    obtain ⟨cm, up, reps, rcold, run, _, sound, hclose, -⟩ := TcpLayerTopCloseArriveTextSpec.note_urgent_total_spec
      iR iM eR eM { c with incarnation := { c.incarnation with state := c.state } } seg
      c.incarnation.recv.next hlim hbuf hcms
    rw [run]
    refine ⟨_, rfl, ?_⟩
    have frame := TcpLayerArrive.note_urgent_frame iR iM eR eM _ _ seg _ run
    have kept := TcpLayerArrive.note_urgent_early_fin iR iM eR eM _ _ seg _ run
    exact ⟨frame.1, frame.2.1, frame.2.2.1, frame.2.2.2.1, frame.2.2.2.2.1, frame.2.2.2.2.2,
      kept, sound, cm, up, reps, rcold, rfl, hclose⟩
  · simp only [hu, ↓reduceIte]
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcms, c.cold_mask, c.recv.urgent, c.reports,
      c.recv_cold, rfl, rfl⟩

/-- `note_urgent` reads no flag of the segment. -/
theorem note_urgent_flags (c : conn.Conn B E) (seg : arrive.Seg) (f : U8) (base : U64) :
    arrive.Conn.note_urgent iR iM eR eM c { seg with flags := f } base =
      arrive.Conn.note_urgent iR iM eR eM c seg base := by
  unfold arrive.Conn.note_urgent
  rfl

/-- The limit check passes a row with RCV.NXT below the limit. -/
theorem limitStep_ok (c3 : conn.Conn B E) (h : c3.recv.next.val < seq.LIMIT.val) :
    limitStep iR iM eR eM c3 = ok c3 := by
  unfold limitStep
  have hn : ¬ (c3.incarnation.recv.next >= seq.LIMIT) := by
    intro hge
    have : seq.LIMIT.val ≤ c3.incarnation.recv.next.val := hge
    change c3.incarnation.recv.next.val < seq.LIMIT.val at h
    omega
  simp only [hn, ↓reduceIte]

/-- The FIN step of a segment without FIN passes the row on. -/
theorem finStep_nofin (c2 : conn.Conn B E) (whole : Bool) (seg : arrive.Seg) (pos : U64)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = false) :
    finStep iR iM eR eM c2 whole seg pos = ok c2 := by
  unfold finStep
  simp only [TcpLayerArrive.has_fin, hfin, bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The FIN step and limit check after whole text are `finTail`. -/
theorem finStep_whole (c2 : conn.Conn B E) (seg : arrive.Seg) (pos : U64)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true) :
    (do let c3 ← finStep iR iM eR eM c2 true seg pos; limitStep iR iM eR eM c3) =
      finTail iR iM eR eM c2 := by
  unfold finStep limitStep finTail
  simp only [TcpLayerArrive.has_fin, hfin, bind_ok, Bool.and_self, ↓reduceIte]

/-- The FIN step after text not taken whole offers the FIN at the end of the
segment to `hold_fin`. -/
theorem finStep_held (c2 : conn.Conn B E) (seg : arrive.Seg) (pos : U64)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (hfit : pos.val + seg.text.val < 2 ^ 64) :
    ∃ fin : U64, fin.val = pos.val + seg.text.val ∧
      finStep iR iM eR eM c2 false seg pos = arrive.Conn.hold_fin iR iM eR eM c2 fin := by
  have hcast : (UScalar.cast .U64 seg.text).val = seg.text.val := TcpLayerArrive.cast_usize_u64 seg.text
  obtain ⟨fin, hadd, hval⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := UScalar.cast .U64 seg.text)
    (by rw [hcast]; rw [UScalar.max_def]; simp only [UScalarTy.numBits]; omega))
  refine ⟨fin, by rw [hval, hcast], ?_⟩
  unfold finStep
  simp only [TcpLayerArrive.has_fin, hfin, bind_ok, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
    Bool.and_self, lift, hadd]

/-! ## The same segment without its FIN -/

/-- A segment with its FIN bit cleared (`flags & !FIN`). -/
def finFree (sg : arrive.Seg) : arrive.Seg := { sg with flags := sg.flags &&& 254#u8 }

/-- The SYN bit read the way `arrive.has` reads it. -/
theorem syn_testBit (f : U8) : (TcpProtoSpec.Flags.ofNat f.val).syn = f.val.testBit 1 := by
  have h1 := TcpLayerArrive.has_syn f
  have h2 := TcpLayerArrive.has_bit f arrive.SYN 1 (by simp [arrive.SYN])
  rw [h1] at h2
  exact ok_inj h2

/-- The URG bit read the way `arrive.has` reads it. -/
theorem urg_testBit (f : U8) : (TcpProtoSpec.Flags.ofNat f.val).urg = f.val.testBit 5 := by
  have h1 := TcpLayerArrive.has_urg f
  have h2 := TcpLayerArrive.has_bit f arrive.URG 5 (by simp [arrive.URG])
  rw [h1] at h2
  exact ok_inj h2

theorem finFree_testBit (sg : arrive.Seg) (k : Nat) :
    (finFree sg).flags.val.testBit k = (sg.flags.val.testBit k && (254 : Nat).testBit k) := by
  show (sg.flags &&& 254#u8).val.testBit k = _
  rw [UScalar.val_and, Nat.testBit_and]
  rfl

theorem finFree_fin (sg : arrive.Seg) : (TcpProtoSpec.Flags.ofNat (finFree sg).flags.val).fin = false := by
  rw [fin_testBit, finFree_testBit]
  have : (254 : Nat).testBit 0 = false := by decide
  rw [this, Bool.and_false]

theorem finFree_syn (sg : arrive.Seg) :
    (TcpProtoSpec.Flags.ofNat (finFree sg).flags.val).syn = (TcpProtoSpec.Flags.ofNat sg.flags.val).syn := by
  rw [syn_testBit, syn_testBit, finFree_testBit]
  have : (254 : Nat).testBit 1 = true := by decide
  rw [this, Bool.and_true]

theorem finFree_urg (sg : arrive.Seg) :
    (TcpProtoSpec.Flags.ofNat (finFree sg).flags.val).urg = (TcpProtoSpec.Flags.ofNat sg.flags.val).urg := by
  rw [urg_testBit, urg_testBit, finFree_testBit]
  have : (254 : Nat).testBit 5 = true := by decide
  rw [this, Bool.and_true]

/-- The URG step reads the same on the segment without its FIN. -/
theorem urgStep_finFree (c : conn.Conn B E) (sg : arrive.Seg) :
    urgStep iR iM eR eM c (finFree sg) = urgStep iR iM eR eM c sg := by
  unfold urgStep
  simp only [TcpLayerArrive.has_urg, finFree_urg, bind_ok]
  unfold finFree
  rw [note_urgent_flags]

/-- With no text, the text step answers at once: whole when the segment is
at RCV.NXT, else not whole, an ACK owed for a FIN beyond RCV.NXT. -/
theorem textStage_bare (c1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : U64)
    (htext : seg.text = 0#usize) :
    textStage iR iM eR eM c1 seg bytes pos =
      if pos = c1.incarnation.recv.next then
        ok ({ c1 with incarnation := { c1.incarnation with ack_owed := c1.incarnation.ack_owed } }, true)
      else
        ok ({ c1 with incarnation := { c1.incarnation with ack_owed := ((TcpProtoSpec.Flags.ofNat seg.flags.val).fin && decide (pos > c1.incarnation.recv.next)) || c1.incarnation.ack_owed } }, false) := by
  have hnt : ¬ (seg.text > 0#usize) := by rw [htext]; intro h; exact absurd h (by decide)
  unfold textStage
  simp only [hnt, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  by_cases hp : pos = c1.incarnation.recv.next
  · simp only [hp, ↓reduceIte, bind_ok, uncurry_apply_pair]
  · simp only [hp, ↓reduceIte, bind_ok, TcpLayerArrive.has_fin, uncurry_apply_pair]
    cases (TcpProtoSpec.Flags.ofNat seg.flags.val).fin <;>
      cases decide (pos > c1.incarnation.recv.next) <;> simp

/-- With text and a closed window, the text step takes nothing. -/
theorem textStage_shut (c1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : U64)
    (htext : seg.text > 0#usize) (hshut : c1.recv.edge.val ≤ c1.recv.next.val) :
    textStage iR iM eR eM c1 seg bytes pos = ok (c1, false) := by
  obtain ⟨w, hw, hwv⟩ := TcpLayerTopDataUser.receive_window_spec iR iM eR eM c1
  have hw0 : ¬ (w > 0#u64) := by
    intro h
    have : 0 < w.val := h
    change c1.recv.edge.val ≤ c1.recv.next.val at hshut
    have hwv' : w.val = c1.recv.edge.val - c1.recv.next.val := hwv
    omega
  unfold textStage
  simp only [htext, decide_true, Bool.and_self, ↓reduceIte, hw, bind_ok, hw0]

/-- With text and an open window, the text step is `take_text`. -/
theorem textStage_open (c1 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (pos : U64)
    (htext : seg.text > 0#usize) (hopen : c1.recv.next.val < c1.recv.edge.val) :
    textStage iR iM eR eM c1 seg bytes pos = (do
      let (whole1, self3) ← arrive.Conn.take_text iR iM eR eM c1 seg bytes pos
      ok (self3, whole1)) := by
  obtain ⟨w, hw, hwv⟩ := TcpLayerTopDataUser.receive_window_spec iR iM eR eM c1
  have hw0 : w > 0#u64 := by
    change 0 < w.val
    change c1.recv.next.val < c1.recv.edge.val at hopen
    have hwv' : w.val = c1.recv.edge.val - c1.recv.next.val := hwv
    omega
  unfold textStage
  simp only [htext, decide_true, Bool.and_self, ↓reduceIte, hw, bind_ok, hw0]

/-- **The FIN step `arrive_text` runs is `arrive_fin`**: on a row whose peer
FIN is not yet taken, with RCV.NXT below the window's edge and RCV.NXT plus
one below the sequence limit, the FIN tail answers exactly the row
`arrive_fin` leaves (the limit check does not reset it). -/
theorem finTail_fin (c2 : conn.Conn B E)
    (hroom : c2.recv.next < c2.recv.edge) (hfresh : c2.recv.fin = false)
    (hlim : c2.recv.next.val + 1 < seq.LIMIT.val) :
    ∃ c', arrive.Conn.arrive_fin iR iM eR eM c2 = ok c' ∧
      finTail iR iM eR eM c2 = ok c' := by
  obtain ⟨c', run, -, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c2 (by change c2.recv.next.val < seq.LIMIT.val; omega)
  have hn := (TcpLayerArrive.arrive_fin_next iR iM eR eM c2 c' run).1
  change c'.recv.next.val = c2.recv.next.val + (if c2.recv.fin then 0 else 1) at hn
  rw [hfresh] at hn
  refine ⟨c', run, ?_⟩
  unfold finTail
  have hc : (c2.recv.fin || decide (c2.recv.next < c2.recv.edge)) = true := by
    simp [hroom]
  have hnl : ¬ (c'.recv.next >= seq.LIMIT) := by
    intro h
    have : seq.LIMIT.val ≤ c'.recv.next.val := h
    simp only [Bool.false_eq_true, ↓reduceIte] at hn
    omega
  simp only [hc, ↓reduceIte, run, bind_ok, hnl]

/-- The FIN step after whole text at the window's edge owes the ACK only. -/
theorem finStep_edge (c2 : conn.Conn B E) (seg : arrive.Seg) (pos : U64)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (hfresh : c2.recv.fin = false) (hedge : ¬ c2.recv.next.val < c2.recv.edge.val) :
    finStep iR iM eR eM c2 true seg pos =
      ok { c2 with incarnation := { c2.incarnation with ack_owed := true } } := by
  have hf' : c2.incarnation.recv.fin = false := hfresh
  have hc : (c2.incarnation.recv.fin ||
      decide (c2.incarnation.recv.next < c2.incarnation.recv.edge)) = false := by
    rw [hf']
    simp only [Bool.false_or, decide_eq_false_iff_not]
    exact hedge
  unfold finStep
  simp only [TcpLayerArrive.has_fin, hfin, bind_ok, Bool.and_self, ↓reduceIte, hc,
    Bool.false_eq_true]

/-- The row `x` is `c` with only what `arrive_text` writes on an open row
changed (the first part of `TcpLayerTopDataProcText.ArriveTextOpenPost`): the
ACK bit, the changed bit, the cold mask, the timers, the reports, the cold
receive fields, RCV.NXT, the urgent pointer, the unacknowledged count, the
receive ring and the held runs. -/
def TextFrame (c x : conn.Conn B E) : Prop :=
  x = { c with
    incarnation.ack_owed := x.ack_owed
    changed := x.changed
    incarnation.cold_mask := x.cold_mask
    incarnation.timers := x.timers
    reports := x.reports
    incarnation.recv_cold := x.recv_cold
    incarnation.recv := { c.recv with
      next := x.recv.next
      urgent := x.recv.urgent
      unacknowledged := x.recv.unacknowledged }
    recv_buffer := x.recv_buffer
    early := x.early }

/-- A row that is `c0` up to its ACK bit keeps `c0`'s `TextFrame`. -/
theorem textFrame_ack {c c0 x : conn.Conn B E} (h : TextFrame c c0)
    (hx : x = { c0 with incarnation.ack_owed := x.ack_owed }) : TextFrame c x := by
  obtain ⟨a, rfl⟩ : ∃ a : Bool, x = { c0 with incarnation.ack_owed := a } := ⟨_, hx⟩
  exact (congrArg (fun y : conn.Conn B E => { y with incarnation.ack_owed := a }) h).trans rfl

/-- `TextFrame` keeps the state and the send side. -/
theorem textFrame_state {c x : conn.Conn B E} (h : TextFrame c x) :
    x.state = c.state ∧ x.send = c.send :=
  ⟨by rw [h], by rw [h]⟩

/-- (C) of the FIN tail: what `hold_fin` leaves for a FIN at the place `at`
offered to the FIN-free row `c0` (any ACK bit `ao`), `edge` the window's
edge. Either the row `c0` up to its ACK bit, since `at` is at or below
RCV.NXT, at or past the edge, or past every active held run; or, above
RCV.NXT and below the edge, at the first active held run `run` that reaches
`at` (every earlier one ends below it): when `run` starts below `at`, the FIN
is kept at `at`, `run` cut at it and the later runs dropped; when it starts
at or past `at`, it and the later runs are dropped, no FIN is kept (`FAR`)
and the cold summary is refreshed. The ACK bit `ao` keeps an ACK `c0` owes
(`arrive_text` never clears `ack_owed`). -/
def FinHeldBoard (lwE : PoolProofs.Lawful eR eM) (c0 c' : conn.Conn B E) (at_ edge : Nat) :
    Prop :=
  ∃ ao : Bool, (c0.ack_owed = true → ao = true) ∧
    ((c' = { c0 with incarnation.ack_owed := ao } ∧
      (at_ ≤ c0.recv.next.val ∨ edge ≤ at_ ∨
        ∀ k (h : k < (lwE.view c0.early.rows).length), k < c0.early.len.val →
          ((lwE.view c0.early.rows).val[k]'h).end.val < at_)) ∨
    (c0.recv.next.val < at_ ∧ at_ < edge ∧
      ∃ (index : Usize) (run : assemble.Run),
        index.val < c0.early.len.val ∧ (lwE.view c0.early.rows).val[index.val]? = some run ∧
        at_ ≤ run.end.val ∧
        (∀ k (h : k < (lwE.view c0.early.rows).length), k < index.val →
          ((lwE.view c0.early.rows).val[k]'h).end.val < at_) ∧
        ((run.start.val < at_ ∧ ∃ (fin : U64) (tbl : E) (n : Usize), fin.val = at_ ∧
            n.val = index.val + 1 ∧
            (lwE.view tbl).val =
              (lwE.view c0.early.rows).val.set index.val { run with «end» := fin } ∧
            c' = { c0 with incarnation.ack_owed := ao, incarnation.recv_cold.early_fin := fin, early.rows := tbl, early.len := n }) ∨
          (at_ ≤ run.start.val ∧ ∃ mask : U8,
            conn.Conn.refresh_cold_mask iR iM eR eM
              { c0 with incarnation.ack_owed := ao, incarnation.recv_cold.early_fin := seq.FAR, early.len := index } = ok c' ∧
            c' = { c0 with incarnation.ack_owed := ao, incarnation.cold_mask := mask, incarnation.recv_cold.early_fin := seq.FAR, early.len := index }))))

theorem idle_cases (i : conn.Idle) : i = .Off ∨ i = .On := by
  cases i
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- `arrive_fin` from ESTABLISHED, or FIN-WAIT-1 with our FIN not sent, keeps
the count of segments not yet acknowledged (it moves RCV.NXT over the FIN and
sets the FIN bit only). -/
theorem arrive_fin_open_unack {x c6 : conn.Conn B E}
    (hst : x.state = .Established ∨
      (x.state = .FinWait1 ∧ (x.send.fin = .None ∨ x.send.fin = .Queued)))
    (hfresh : x.recv.fin = false) (hlim : x.recv.next.val < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM x = ok c6) :
    c6.recv.unacknowledged = x.recv.unacknowledged := by
  obtain ⟨c', run', -, first⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM x hlim
  rw [run] at run'
  obtain rfl := ok_inj run'
  obtain ⟨_, _, _, _, _, est, wait1, -, -⟩ := first hfresh
  rcases hst with hE | ⟨hW, hunsent⟩
  · obtain ⟨off, on⟩ := est hE
    rcases idle_cases x.idle with idle | idle
    · rw [off idle]
    · obtain ⟨idl, w, e, -, -⟩ := on idle
      rw [e]
  · obtain ⟨off, on⟩ := (wait1 hW).1 hunsent
    rcases idle_cases x.idle with idle | idle
    · rw [off idle]
    · obtain ⟨idl, w, e, -, -⟩ := on idle
      rw [e]

/-- Holding a FIN preserves the lower bound on receive runs. A newly kept
FIN is backed by the run ending at the marker. -/
theorem finHeldBoard_early_fields (lwE : PoolProofs.Lawful eR eM)
    {c0 c' : conn.Conn B E} {at_ edge : Nat}
    (held : FinHeldBoard iR iM eR eM lwE c0 c' at_ edge)
    (fits : c0.early.len.val ≤ (lwE.view c0.early.rows).val.length)
    (above : ∀ r ∈ TcpLayerSackInv.boardOf (lwE.view c0.early.rows) c0.early.len,
      c0.recv.next.val < r.1)
    (unheld : ¬ TcpLayerArrive.KeptFin c0) :
    (∀ r ∈ TcpLayerSackInv.boardOf (lwE.view c'.early.rows) c'.early.len,
      c'.recv.next.val < r.1) ∧
    ((keptPeerFin c').isSome = true →
      ∃ r ∈ TcpLayerSackInv.boardOf (lwE.view c'.early.rows) c'.early.len,
        r.2 = c'.recv_cold.early_fin.val) := by
  let rows := (lwE.view c0.early.rows).val
  have startAbove (j : Nat) (active : j < c0.early.len.val) :
      c0.recv.next.val < (rows[j]'(active.trans_le fits)).start.val := by
    let board := TcpLayerSackInv.boardOf (lwE.view c0.early.rows) c0.early.len
    have inBoard : j < board.length := by
      simpa [board, TcpLayerSackInv.boardOf, Nat.min_eq_left fits] using active
    have lower := above _ (List.getElem_mem (l := board) inBoard)
    simpa [board, TcpLayerSackInv.boardOf, List.getElem_take, rows] using lower
  rcases held with ⟨ack, -, ⟨shape, -⟩ | ⟨_, _, index, run, active, entry, _, _,
    ⟨_, fin, table, count, _, size, view, shape⟩ | ⟨_, mask, _, shape⟩⟩⟩
  · subst c'
    have none : keptPeerFin c0 = none :=
      (keptPeerFin_none_iff _).2 (fun ⟨_, lo, hi⟩ => unheld ⟨lo, hi⟩)
    refine ⟨above, ?_⟩
    change (keptPeerFin c0).isSome = true → _
    rw [none]
    intro h
    cases h
  · subst c'
    let board := TcpLayerSackInv.boardOf (lwE.view table) count
    have short : count.val ≤ (lwE.view table).val.length := by
      rw [view, List.length_set, size]
      exact (Nat.succ_le_of_lt active).trans fits
    have length : board.length = count.val := by
      simp [board, TcpLayerSackInv.boardOf, Nat.min_eq_left short]
    have entryAt : rows[index.val]'(active.trans_le fits) = run := by
      have found := entry
      change rows[index.val]? = some run at found
      rw [List.getElem?_eq_getElem (active.trans_le fits)] at found
      exact Option.some.inj found
    have cut : (lwE.view table).val[index.val]? = some { run with «end» := fin } := by
      rw [view]
      exact List.getElem?_set_self (active.trans_le fits)
    refine ⟨?_, fun _ => ?_⟩
    · change ∀ r ∈ board, c0.recv.next.val < r.1
      intro r hr
      obtain ⟨j, bound, rfl⟩ := List.mem_iff_getElem.mp hr
      have activeJ : j < c0.early.len.val := by
        rw [length, size] at bound
        omega
      have tableIndex : j < (lwE.view table).val.length := by
        rw [length] at bound
        exact bound.trans_le short
      have start : (board[j]'bound).1 = (rows[j]'(activeJ.trans_le fits)).start.val := by
        simp only [board, TcpLayerSackInv.boardOf, List.getElem_map, List.getElem_take]
        by_cases same : index.val = j
        · subst j
          have found := cut
          rw [List.getElem?_eq_getElem tableIndex] at found
          rw [Option.some.inj found, entryAt]
        · have found : (lwE.view table).val[j]? = some (rows[j]'(activeJ.trans_le fits)) := by
            rw [view, List.getElem?_set_ne (by omega)]
            exact List.getElem?_eq_getElem (activeJ.trans_le fits)
          rw [List.getElem?_eq_getElem tableIndex] at found
          rw [Option.some.inj found]
      rw [start]
      exact startAbove j activeJ
    · change ∃ r ∈ board, r.2 = fin.val
      have bound : index.val < board.length := by rw [length, size]; omega
      refine ⟨board[index.val], List.getElem_mem bound, ?_⟩
      have tableIndex : index.val < (lwE.view table).val.length := by
        rw [length] at bound
        exact bound.trans_le short
      rw [List.getElem?_eq_getElem tableIndex] at cut
      simp only [board, TcpLayerSackInv.boardOf, List.getElem_map, List.getElem_take]
      rw [Option.some.inj cut]
  · subst c'
    have none := keptPeerFin_fresh
      { c0 with
        incarnation.ack_owed := ack
        incarnation.cold_mask := mask
        incarnation.recv_cold.early_fin := seq.FAR
        early.len := index } rfl
    refine ⟨?_, ?_⟩
    · intro r hr
      obtain ⟨j, bound, rfl⟩ := List.mem_iff_getElem.mp hr
      have activeJ : j < c0.early.len.val := by
        simp only [TcpLayerSackInv.boardOf, List.length_map, List.length_take] at bound
        exact (Nat.lt_of_lt_of_le bound (Nat.min_le_left _ _)).trans active
      simpa only [TcpLayerSackInv.boardOf, List.getElem_map, List.getElem_take, rows] using
        startAbove j activeJ
    · intro h
      rw [none] at h
      cases h

#print axioms finHeldBoard_early_fields

/-- What the text stage of a FIN segment keeps of the row it starts from, up to
the FIN step: the retransmission, TIME-WAIT, persist and idle timers, the
wake settled over them or the timers unchanged (`text_taken` arms only the
delayed-ACK timer), and the close report (`note_urgent` writes only the
urgent report). -/
structure FinTakeKeep (c x : conn.Conn B E) : Prop where
  retransmit : x.timers.retransmit = c.timers.retransmit
  time_wait : x.timers.time_wait = c.timers.time_wait
  persist : x.timers.persist = c.timers.persist
  idle : x.timers.idle = c.timers.idle
  wake : (x.timers.wake.val = min x.timers.retransmit.val
      (min x.timers.ack.val (min x.timers.time_wait.val
        (min x.timers.persist.val x.timers.idle.val)))) ∨ x.timers = c.timers
  close : x.reports.close = c.reports.close

/-- One more segment not yet acknowledged, saturating at 255, is at least
one and at most one more. -/
theorem sat_add_one_bounds (a : U8) :
    0 < (core.num.U8.saturating_add a 1#u8).val ∧
      (core.num.U8.saturating_add a 1#u8).val ≤ a.val + 1 := by
  rw [core.num.U8.saturating_add_val_eq]
  have hm : UScalar.max .U8 = 255 := by
    simp [UScalar.max, U8.max, U8.numBits, UScalarTy.numBits]
  rw [hm]
  have h1 : (1#u8 : U8).val = 1 := rfl
  omega

/-- A row that is `c0` up to its ACK bit keeps `c0`'s `FinTakeKeep`. -/
theorem finTakeKeep_ack {c c0 x : conn.Conn B E} (h : FinTakeKeep c c0)
    (hx : x = { c0 with incarnation.ack_owed := x.ack_owed }) : FinTakeKeep c x := by
  obtain ⟨a, rfl⟩ : ∃ a : Bool, x = { c0 with incarnation.ack_owed := a } := ⟨_, hx⟩
  exact ⟨h.retransmit, h.time_wait, h.persist, h.idle, h.wake, h.close⟩

/-- The urgent report changes no close report. -/
private theorem reports_close_of_notify {b : Bool} {r0 r : conn.Reports} {P : Prop}
    (h1 : b = true →
      r0 = { r with urgent := true, urgent_remaining := r0.urgent_remaining, pending := true } ∧ P)
    (h2 : b = false → r0 = r) : r0.close = r.close := by
  cases b
  · rw [h2 rfl]
  · have e := (h1 rfl).1
    rw [e]

/-- The row the same segment without its FIN leaves (`ArriveTextOpenPost`)
keeps `FinTakeKeep`: the text step's timers (`TakeTextBytesPost`), and the
close report under either urgent case. -/
theorem finTakeKeep_of_post (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c0 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (h : TcpLayerTopDataProcText.ArriveTextOpenPost lwB lwE c c0 sg bytes) :
    FinTakeKeep c c0 := by
  dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at h
  obtain ⟨-, -, -, -, -, hn1, hn2, take⟩ := h
  dsimp only [TcpLayerTopDataProcText.TakeTextBytesPost] at take
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, t_rt, t_tw, t_per, t_idle, t_wake, -⟩ := take
  exact ⟨t_rt, t_tw, t_per, t_idle, t_wake,
    reports_close_of_notify (r0 := c0.reports) (r := c.reports) hn1 hn2⟩

/-- The text stage keeps an owed ACK owed: `arrive_text` never clears
`ack_owed` (`TakeTextBytesPost`). -/
theorem post_ack_owed (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c0 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    (h : TcpLayerTopDataProcText.ArriveTextOpenPost lwB lwE c c0 sg bytes) :
    c.ack_owed = true → c0.ack_owed = true := by
  dsimp only [TcpLayerTopDataProcText.ArriveTextOpenPost] at h
  obtain ⟨-, -, -, -, -, -, -, take⟩ := h
  dsimp only [TcpLayerTopDataProcText.TakeTextBytesPost] at take
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hack, -⟩ := take
  exact hack

end conn

end TcpLayerTopCloseArriveFinTake

#print axioms TcpLayerTopCloseArriveFinTake.take_general_established_spec
#print axioms TcpLayerTopCloseArriveFinTake.take_general_finWait1_spec
#print axioms TcpLayerTopCloseArriveFinTake.take_general_finWait2_spec
#print axioms TcpLayerTopCloseArriveFinTake.finTail_fin
#print axioms TcpLayerTopCloseArriveFinTake.arrive_text_stages
#print axioms TcpLayerTopCloseArriveFinTake.urgStep_frame
#print axioms TcpLayerTopCloseArriveFinTake.finTakeKeep_of_post
#print axioms TcpLayerTopCloseArriveFinTake.arrive_fin_open_unack
#print axioms TcpLayerTopCloseArriveFinTake.sat_add_one_bounds
