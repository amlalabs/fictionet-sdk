import TcpLayerTopCloseArriveFinStep
import TcpLayerTopCloseArriveFinAckRfc
import TcpLayerTopCloseArriveTextSpec
import TcpLayerTopHandshakeTakeRow
import TcpLayerTopDataGeneralPredictedFall
import TcpLayerTopDataGeneralRowWith
import TcpLayerTopDataGeneralGoTextSpec
import TcpLayerTopDataGeneralRxBridge
import TcpLayerTopRecoverable

/-! # Phase 3 (close): the take path of a FIN segment to `arrive_fin`

How a segment with <FIN> that `find_for` sends to an ESTABLISHED, FIN-WAIT-1
or FIN-WAIT-2 row reaches `Conn::arrive_fin`, read from the translated code:

* `take_general_established_spec`, `take_general_finWait1_spec`,
  `take_general_finWait2_spec`: `Tcp.take_general` past the decode
  (`segment.decode_received`), `seg_of`, `find_for` and the row's quiet tick
  writes back the row `arrive_row_with` leaves (`TakeOut`, as for the
  LAST-ACK row in `TcpLayerTopHandshakeTakeRow`).
* `arrive_row_with_fin_spec`: `arrive_row_with` on such a row runs
  `arrive_open_with` (`TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec`).
* `fin_not_predicted`, `arrive_open_fin`: a segment with <FIN> is never
  header-predicted, so `arrive_open` is `arrive_open_general_with` with no
  SACK blocks and no CE mark; `arrive_open_with` runs `arrive_open_general_with`
  either way (`arrive_open_with_fin`).
* `TcpLayerTopDataGeneralGo.aogw_go_tail` (existing) reads
  `arrive_open_general_with` after the ACK check answered `Go` down to
  `arrive_text`.
* `arrive_text_bare_fin`: `arrive_text` on a FIN with no text, no SYN and no
  URG at RCV.NXT on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row runs
  `arrive_fin` on that row when RCV.NXT is below the window's edge (else it
  only owes the ACK), then the RCV.NXT limit check.
* `arrive_text_fin_after_text`: with text, once `take_text` reports all of
  it taken (`whole`), `arrive_text` runs `arrive_fin` on the row `take_text`
  left, under the same room test.
* `finTail_fin`: with room and RCV.NXT plus one below the limit, that FIN
  tail is exactly `arrive_fin`'s row, which `TcpLayerTopCloseArriveFinStep`
  reads per state.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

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
    (h : r.state = st) : ({ r with state := st } : conn.Conn B E) = r := by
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

/-! ## `arrive_row_with` and `arrive_open_with` on a FIN segment -/

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `arrive_row_with` on a row the tick leaves ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2 runs `arrive_open_with` on it. -/
theorem arrive_row_with_fin_spec (row row1 : conn.Conn B E) (key : Std.Array U8 32#usize)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) (ce : Bool) (now : U64)
    (ends : conn.Ends)
    (htick : TcpLayerTopDataGeneralRowWith.rowTick iR iM eR eM row now = ok row1)
    (hst : row1.state = .Established ∨ row1.state = .FinWait1 ∨ row1.state = .FinWait2)
    (hends : ends_of net sp dp = ok ends) :
    arrive_row_with iR iM eR eM row key decoded seg bytes net sp dp ce now =
      arrive.Conn.arrive_open_with iR iM eR eM row1 decoded seg bytes ends ce now :=
  TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec iR iM eR eM row row1 key decoded seg
    bytes net sp dp ce now ends htick
    (by rcases hst with h | h | h <;> simp [TcpLayerTopDataGeneralRowWith.OpenWithState, h]) hends

/-- A segment with <FIN> fails the header prediction: its control bits among
SYN, RST, FIN, URG, ECE, CWR and ACK are not exactly ACK. -/
theorem fin_not_head (c : conn.Conn B E) (seg : arrive.Seg)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true) :
    ¬ TcpLayerTopDataGeneralPredictedFall.PredHead iR iM eR eM c seg := by
  intro hh
  have hv := congrArg UScalar.val hh.flags
  rw [UScalar.val_and] at hv
  have hm : (((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK) : U8).val = 255 - 8 := by
    simp [arrive.SYN, arrive.RST, arrive.FIN, arrive.URG, arrive.ECE, arrive.CWR, arrive.ACK]
  have ha : (arrive.ACK : U8).val = 16 := by simp [arrive.ACK]
  rw [hm, ha] at hv
  have hb := congrArg (fun n => Nat.testBit n 0) hv
  simp only [Nat.testBit_and] at hb
  rw [fin_testBit] at hfin
  rw [hfin] at hb
  revert hb
  decide

/-- With <FIN>, neither header-predicted branch of `arrive_open` is taken. -/
theorem fin_not_predicted (c : conn.Conn B E) (seg : arrive.Seg)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true) :
    (∀ w rm, ¬ TcpLayerTopDataGeneralPredictedFall.PredData iR iM eR eM c seg w rm) ∧
    (∀ ack, ¬ TcpLayerTopDataGeneralPredictedFall.PredAck iR iM eR eM c seg ack) :=
  ⟨fun _ _ h => fin_not_head iR iM eR eM c seg hfin h.head,
   fun _ h => fin_not_head iR iM eR eM c seg hfin h.head⟩

/-- `arrive_open` on a segment with <FIN> answers what
`arrive_open_general_with` answers with no SACK blocks and no CE mark. -/
theorem arrive_open_fin (c x : conn.Conn B E) (r : arrive.Reply) (seg : arrive.Seg)
    (bytes : Slice U8) (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (h : arrive.Conn.arrive_open iR iM eR eM c seg bytes = ok (r, x)) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false = ok (r, x) := by
  obtain ⟨hd, ha⟩ := fin_not_predicted iR iM eR eM c seg hfin
  have hg := TcpLayerTopDataGeneralPredictedFall.arrive_open_fall iR iM eR eM c x r seg bytes hd ha h
  unfold arrive.Conn.arrive_open_general at hg
  exact hg

/-- `arrive_open_with` on a segment with <FIN>, on a row not in TIME-WAIT,
answers what `arrive_open_general_with` answers: with the decoded SACK blocks
and the CE mark when SACK blocks with <ACK> or a CE mark under ECN select it,
else with none. -/
theorem arrive_open_with_fin (c x : conn.Conn B E) (r : arrive.Reply)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (bytes : Slice U8)
    (ends : conn.Ends) (ce : Bool) (now : U64) (hne : c.state ≠ .TimeWait)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (h : arrive.Conn.arrive_open_with iR iM eR eM c decoded seg bytes ends ce now = ok (r, x)) :
    arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes
        decoded.options.sack decoded.options.sack_len ce = ok (r, x) ∨
      arrive.Conn.arrive_open_general_with iR iM eR eM c seg bytes
        (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 false = ok (r, x) := by
  rw [TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec iR iM eR eM c decoded seg bytes
    ends ce now hne] at h
  split_ifs at h
  · exact Or.inl h
  · exact Or.inr (arrive_open_fin iR iM eR eM c x r seg bytes hfin h)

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
    then arrive.Conn.arrive_fin iR iM eR eM c2 else ok { c2 with ack_owed := true }
  if c3.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM c3 else ok c3

/-- **A bare FIN at RCV.NXT** on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2
row (no text, no SYN, no URG; SEG.SEQ lifted to RCV.NXT): the text step
leaves the row as it was and finds the FIN in order, so `arrive_text` runs
`arrive_fin` on the row when RCV.NXT is below the window's edge, then the
RCV.NXT limit check. -/
theorem arrive_text_bare_fin (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (hsyn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = false)
    (hurg : (TcpProtoSpec.Flags.ofNat seg.flags.val).urg = false)
    (htext : seg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok c.recv.next) :
    arrive.Conn.arrive_text iR iM eR eM c seg bytes = finTail iR iM eR eM c := by
  unfold arrive.Conn.arrive_text finTail
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (c.state, true))).trans ?_
  · exact state_read c hstate
  rw [bind_ok]
  simp only [uncurry_apply_pair, hpos, bind_ok, TcpLayerArrive.has_syn, TcpLayerArrive.has_urg,
    TcpLayerArrive.has_fin, hsyn, hurg, hfin, lift]
  have h0 : (core.convert.num.FromU64Bool.from false).val = 0 := rfl
  obtain ⟨tp, htp, htpv⟩ := ok_of_spec (UScalar.add_spec (x := c.recv.next)
    (y := core.convert.num.FromU64Bool.from false) (by rw [h0]; have := c.recv.next.hBounds; scalar_tac))
  have htpe : tp = c.recv.next := UScalar.eq_of_val_eq (by rw [htpv, h0]; rfl)
  rw [htp, bind_ok, htpe]
  have hceta : ({ c with state := c.state } : conn.Conn B E) = c := rfl
  have hnt : ¬ (seg.text > 0#usize) := by rw [htext]; intro h; exact absurd h (by decide)
  simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hceta, bind_ok,
    hnt, decide_false, Bool.and_true, Bool.true_and, uncurry_apply_pair]

/-- **A FIN after text** on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row (no
SYN, no URG): once `take_text` reports all the text taken (`whole`) on a row
with an open receive window, `arrive_text` runs `arrive_fin` on the row
`take_text` left under the same room test, then the RCV.NXT limit check. -/
theorem arrive_text_fin_after_text (c c2 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (pos w : U64)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfin : (TcpProtoSpec.Flags.ofNat seg.flags.val).fin = true)
    (hsyn : (TcpProtoSpec.Flags.ofNat seg.flags.val).syn = false)
    (hurg : (TcpProtoSpec.Flags.ofNat seg.flags.val).urg = false)
    (htext : seg.text > 0#usize)
    (hpos : seq.lift_seq c.recv.next seg.seq = ok pos)
    (hw : conn.Conn.receive_window iR iM eR eM c = ok w) (hw0 : w > 0#u64)
    (htake : arrive.Conn.take_text iR iM eR eM c seg bytes pos = ok (true, c2)) :
    arrive.Conn.arrive_text iR iM eR eM c seg bytes = finTail iR iM eR eM c2 := by
  unfold arrive.Conn.arrive_text finTail
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (c.state, true))).trans ?_
  · exact state_read c hstate
  rw [bind_ok]
  simp only [uncurry_apply_pair, hpos, bind_ok, TcpLayerArrive.has_syn, TcpLayerArrive.has_urg,
    TcpLayerArrive.has_fin, hsyn, hurg, hfin, lift]
  have h0 : (core.convert.num.FromU64Bool.from false).val = 0 := rfl
  have hpb : pos.val + 0 ≤ UScalar.max UScalarTy.U64 := by have := pos.hBounds; scalar_tac
  obtain ⟨tp, htp, htpv⟩ := ok_of_spec (UScalar.add_spec (x := pos)
    (y := core.convert.num.FromU64Bool.from false) (by rw [h0]; exact hpb))
  have htpe : tp = pos := UScalar.eq_of_val_eq (by rw [htpv, h0]; rfl)
  rw [htp, bind_ok, htpe]
  have hceta : ({ c with state := c.state } : conn.Conn B E) = c := rfl
  simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hceta, bind_ok,
    htext, decide_true, Bool.and_true, Bool.true_and, hw, hw0, htake, uncurry_apply_pair,
    Bool.and_self]

/-- **The FIN step `arrive_text` runs is `arrive_fin`**: on a row whose peer
FIN is not yet taken, with RCV.NXT below the window's edge and RCV.NXT plus
one below the sequence limit, the FIN tail answers exactly the row
`arrive_fin` leaves (the limit check does not reset it). -/
theorem finTail_fin (c2 : conn.Conn B E)
    (hroom : c2.recv.next < c2.recv.edge) (hfresh : c2.recv.fin = false)
    (hlim : c2.recv.next.val + 1 < seq.LIMIT.val) :
    ∃ c', arrive.Conn.arrive_fin iR iM eR eM c2 = ok c' ∧
      finTail iR iM eR eM c2 = ok c' := by
  obtain ⟨c', run, -, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c2 (by omega)
  have hn := (TcpLayerArrive.arrive_fin_next iR iM eR eM c2 c' run).1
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

/-- When a FIN and its text fit at RCV.NXT, the native text step passes the
FIN to the state-specific close step at the same position as the receive log. -/
theorem arrive_text_ordered_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (a : TcpProtoSpec.Agreed) (p : List TcpProtoSpec.Event) (x : TcpProtoSpec.Rx)
    (hseg : TcpLayerTopDataGeneralRxBridge.SegRel seg x.seg)
    (hstate : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hcms : ColdMaskSound c) (hwf : RingWf lwB c.recv.buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : seg.text.val ≤ (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hbase : 4294967296 ≤ c.recv.next.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hfit : seg.at.val + seg.text.val ≤ bytes.length)
    (hrcv : TcpLayerTopDataGeneralGoTextSpec.RcvSyncAt lwE c a p)
    (htake : x.taken = true) (hfin : x.seg.header.flags.fin = true)
    (hsyn : x.seg.header.flags.syn = false) (hurg : x.seg.header.flags.urg = false)
    (hest : TcpProtoSpec.established a (p ++ [.received x]) = true)
    (hpeer : (TcpProtoSpec.peerSyn p).isSome = true)
    (hseq : x.seg.header.seq = UInt32.ofNat c.recv.next.val)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hwnd : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (hinside : x.seg.data.length + 1 ≤ x.d.rcvWnd) :
    ∃ (old : TcpProtoSpec.ReceiveState) (finRow final : conn.Conn B E),
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      arrive.Conn.arrive_fin iR iM eR eM finRow = ok final ∧
      finRow.state = c.state ∧ finRow.recv.fin = false ∧ finRow.recv.next.val < seq.LIMIT.val ∧
      finRow.now = c.now ∧ finRow.send = c.send ∧
      TcpLayerTopCloseArriveFinLog.FinInOrder a p x old x.seg.data.length ∧
      UInt32.ofNat finRow.recv.next.val = old.next + UInt32.ofNat x.seg.data.length := by
  have hwinFit : c.recv.next.val + seg.text.val < c.recv.edge.val := by
    rw [hwnd] at hinside
    rw [hseg.text]
    omega
  have hnext_le : c.recv.next.val ≤ c.recv.edge.val := by omega
  have hlimit : c.recv.next.val < 2 ^ 62 := by
    have he : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
    omega
  have hfin' := hseg.flags ▸ hfin
  have hsyn' := hseg.flags ▸ hsyn
  have hurg' := hseg.flags ▸ hurg
  have hfinMask : (seg.flags &&& arrive.FIN) != 0#u8 := by
    have hc := TcpLayerTopCloseArriveSpec.arrive_has_spec seg.flags arrive.FIN
    rw [TcpLayerArrive.has_fin, hfin', Result.ok.injEq] at hc
    exact hc.symm
  have hpos : seq.lift_seq c.recv.next seg.seq = ok c.recv.next := by
    obtain ⟨position, hrun, hval⟩ :=
      ok_of_spec (TcpLayerAcceptable.lift_seq_spec c.recv.next seg.seq hlimit)
    have heq : seg.seq.val = c.recv.next.val % 4294967296 := by
      rw [← hseg.seq_toNat, hseq, UInt32.toNat_ofNat']
    have hself := (TcpLayerAcceptable.at_next c.recv.next.val seg.seq.val hbase seg.seq.hBounds).mpr heq
    have hposition : position = c.recv.next := UScalar.eq_of_val_eq (hval.trans hself)
    exact hposition ▸ hrun
  obtain ⟨old, oldRun, oldNext, oldDone, oldFin, -⟩ := hrcv
  have hdist : x.seg.data.length + 1 < 2147483648 := by
    rw [← hseg.text]
    have := hseg.text_le
    omega
  have hordered := TcpLayerTopCloseArriveFinLog.fin_in_order_at_next oldRun (oldFin hfresh)
    (oldDone.trans hfresh) htake hfin hsyn hest hpeer (hseq.trans oldNext.symm)
    (hnxt.trans oldNext.symm) hinside hdist
  by_cases htext : seg.text > 0#usize
  · have htextv : 0 < seg.text.val := htext
    obtain ⟨whole, owed, changed, mask, timers, next, buffer, unack, early, cold,
      textRun, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ordered⟩ :=
      TcpLayerTopCloseArriveTextSpec.take_text_total_spec iR iM eR eM lwB lwE c seg bytes c.recv.next
        hcms hwf hruns hnext_le (Nat.le_of_lt hedge) hfit (by simp)
    obtain ⟨rfl, hnext⟩ := ordered rfl htextv hfinMask hwinFit hroom
    obtain ⟨win, winRun, winValue⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    have hwinPos : win > 0#u64 := by change 0 < win.val; omega
    let finRow := { c with
      ack_owed := owed, changed := changed, cold_mask := mask, timers := timers,
      recv := { c.recv with next := next, buffer := buffer, unacknowledged := unack, early := early },
      recv_cold := cold }
    have nextRoom : finRow.recv.next < finRow.recv.edge := by
      change next.val < c.recv.edge.val
      omega
    have nextLimit : finRow.recv.next.val + 1 < seq.LIMIT.val := by
      change next.val + 1 < seq.LIMIT.val
      omega
    obtain ⟨final, finRun, finishRun⟩ := finTail_fin iR iM eR eM finRow nextRoom hfresh nextLimit
    have arriveRun := arrive_text_fin_after_text iR iM eR eM c finRow seg bytes c.recv.next win
      hstate hfin' hsyn' hurg' htext hpos winRun hwinPos textRun
    refine ⟨old, finRow, final, arriveRun.trans finishRun, finRun, rfl, hfresh, by have := nextLimit; omega,
      rfl, rfl, hordered, ?_⟩
    change UInt32.ofNat next.val = old.next + UInt32.ofNat x.seg.data.length
    rw [hnext, oldNext, TcpLayerTopDataProcPos.ofNat32_add_eq, hseg.text]
  · have hzero : seg.text = 0#usize := UScalar.eq_of_val_eq (by
      change ¬ 0 < seg.text.val at htext
      change seg.text.val = 0
      omega)
    have edgeRoom : c.recv.next < c.recv.edge := by
      change c.recv.next.val < c.recv.edge.val
      omega
    have finLimit : c.recv.next.val + 1 < seq.LIMIT.val := by omega
    obtain ⟨final, finRun, finishRun⟩ := finTail_fin iR iM eR eM c edgeRoom hfresh finLimit
    have arriveRun := arrive_text_bare_fin iR iM eR eM c seg bytes hstate hfin' hsyn' hurg' hzero hpos
    refine ⟨old, c, final, arriveRun.trans finishRun, finRun, rfl, hfresh, by omega,
      rfl, rfl, hordered, ?_⟩
    have dataEmpty : x.seg.data.length = 0 := by rw [← hseg.text, hzero]; rfl
    rw [oldNext, dataEmpty]
    simp

/-- An ordered FIN in ESTABLISHED owes an ACK and enters CLOSE-WAIT. The
active incarnation has neither a sent FIN nor an application CLOSE. -/
theorem established_fin_of_active {M Rw Ow : Type} {mem : memory.Memory M B E Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s : Tcp M B E Rw Ow} {cs : Nat → List (TcpProtoSpec.HostForm.Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv}
    {i : Usize} {row finRow final : conn.Conn B E} {inc : TcpProtoSpec.HostForm.Inc Msg}
    {x : TcpProtoSpec.Rx} {old : TcpProtoSpec.ReceiveState}
    (rel : TcpTopRel mem laws config key s l h)
    (rows : RowsInv mem laws config key s cs l)
    (reads : TcpProtoSpec.HostForm.HostReads (tcpLocalConfigOf config.receive_bytes) key 0
      tcpEndpointConfig (toHostLog l) cs)
    (active : ActiveRowInc mem laws s cs l i row inc)
    (state : row.state = .Established) (keptState : finRow.state = row.state)
    (run : arrive.Conn.arrive_fin iR iM eR eM finRow = ok final)
    (fresh : finRow.recv.fin = false) (limit : finRow.recv.next.val < seq.LIMIT.val)
    (ordered : TcpLayerTopCloseArriveFinLog.FinInOrder inc.agreed inc.proto x old x.seg.data.length)
    (next : UInt32.ofNat finRow.recv.next.val = old.next + UInt32.ofNat x.seg.data.length) :
    TcpLayerTopCloseArriveFinStep.FinTaken finRow final ∧ final.state = .CloseWait ∧
      final.timers.retransmit = finRow.timers.retransmit ∧ final.timers.ack = finRow.timers.ack ∧
      final.timers.persist = finRow.timers.persist ∧ final.timers.time_wait = finRow.timers.time_wait ∧
      final.reopen = finRow.reopen ∧
      TcpLayerTopCloseArriveFinStep.StateSyncAt inc.agreed (inc.proto ++ [.received x]) final.state ∧
      TcpLayerTopCloseArriveFinStep.RcvFinAt inc.agreed (inc.proto ++ [.received x]) final ∧
      TcpProtoSpec.needsAck inc.agreed inc.proto x = true := by
  have live : HasFourTuple row.state := by simp [state, HasFourTuple]
  have noFin := (active.2.2.2.fin_sent_iff live).2
    (Or.inl (rows.est_fin_none i row active.1 state))
  have noClose := TcpLayerTopRecoverable.established_no_close_requested rows reads active state rel
  exact TcpLayerTopCloseArriveFinStep.established_fin iR iM eR eM finRow final inc.agreed inc.proto x
    old x.seg.data.length run (keptState.trans state) fresh limit ordered next noFin noClose

/-- The ACK check and ordered peer FIN together decide the FIN-WAIT-1
exit. The actual row goes through FIN-WAIT-2 if the ACK crosses our FIN.
Otherwise it enters CLOSING. -/
theorem finWait1_ordered_fin
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {Secret : Type} {cfgOf : Secret → TcpProtoSpec.LocalConfig} {secret : Secret}
    {net : TcpProtoSpec.Network} {tolPpm : Nat} {cfg : TcpProtoSpec.EndpointConfig} {reopened : Bool}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    {focus after finRow final : conn.Conn B E}
    {rs old : TcpProtoSpec.ReceiveState} {x : TcpProtoSpec.Rx} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (env : TcpLayerTopDataGeneralClassify.OpenEnv lwB lwE focus inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm focus inc) (state : focus.state = .FinWait1)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg inc.agreed (entries inc.log) reopened)
    (ackRun : arrive.Conn.arrive_ack_with iR iM eR eM focus seg sack sackLen = ok (.Go, after))
    (action : x.d.action = .process) (ackFlag : x.seg.header.flags.ack = true)
    (wireAck : x.seg.header.ack = UInt32.ofNat seg.ack.val)
    (finWf : ∀ at' : U64, focus.send.fin = .Sent at' →
      (focus.send.una.val ≤ at'.val → at'.val = textStart focus + focus.send.buffer.len.val) ∧
      (at'.val < focus.send.una.val → focus.send.buffer.len.val = 0))
    (maxBuf : focus.send.max.val ≤ textStart focus + focus.send.buffer.len.val +
      (match focus.send.fin with | .Sent at' => if focus.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (keptState : finRow.state = after.state) (keptSend : finRow.send = after.send)
    (keptClock : finRow.now = after.now) (time : x.t = focus.now.val)
    (finRun : arrive.Conn.arrive_fin iR iM eR eM finRow = ok final)
    (fresh : finRow.recv.fin = false) (limit : finRow.recv.next.val < seq.LIMIT.val)
    (ordered : TcpLayerTopCloseArriveFinLog.FinInOrder inc.agreed inc.proto x old x.seg.data.length)
    (next : UInt32.ofNat finRow.recv.next.val = old.next + UInt32.ofNat x.seg.data.length) :
    TcpLayerTopCloseArriveFinStep.FinTaken finRow final ∧
      TcpLayerTopCloseArriveFinStep.StateSyncAt inc.agreed (inc.proto ++ [.received x]) final.state ∧
      TcpLayerTopCloseArriveFinStep.RcvFinAt inc.agreed (inc.proto ++ [.received x]) final ∧
      TcpProtoSpec.needsAck inc.agreed inc.proto x = true ∧
      ((TcpProtoSpec.ourFinAcked inc.agreed (inc.proto ++ [.received x]) = false ∧
        final.state = .Closing ∧ final.timers.retransmit = finRow.timers.retransmit ∧
        final.timers.ack = finRow.timers.ack ∧ final.timers.persist = finRow.timers.persist ∧
        final.timers.time_wait = finRow.timers.time_wait ∧ final.reopen = finRow.reopen) ∨
       (TcpProtoSpec.ourFinAcked inc.agreed (inc.proto ++ [.received x]) = true ∧
        TcpLayerTopCloseArriveFinStep.TwEntered finRow final ∧
        TcpProtoSpec.twAnchor inc.agreed (inc.proto ++ [.received x]) = x.t ∧
        TcpLayerTopCloseArriveFinStep.TwExactAt inc.agreed (inc.proto ++ [.received x]) final)) := by
  obtain ⟨_, _, _, _, _, afterClock, afterFin, afterState⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.finWait1_native_go env state ackRun
  have acked := TcpLayerTopCloseArriveFinAckRfc.finWait1_fin_acked_of_go env matched state trace
    ackRun action ackFlag wireAck finWf maxBuf
  rw [← acked] at afterState
  have live : HasFourTuple focus.state := by simp [state, HasFourTuple]
  cases flag : TcpProtoSpec.ourFinAcked inc.agreed (inc.proto ++ [.received x]) with
  | false =>
    have state' : finRow.state = .FinWait1 := by
      rw [keptState, afterState, flag]
      rfl
    have hnot : ∀ at', finRow.send.fin = .Sent at' → ¬ finRow.send.una.val > at'.val := by
      intro at' fin past
      have orig : focus.send.fin = .Sent at' := by rw [← afterFin, ← keptSend]; exact fin
      have past' : at'.val < after.send.una.val := by rw [← keptSend]; exact past
      have contrad := acked.symm.trans flag
      simp [orig, past'] at contrad
    have calls := (matched.fin_called_iff live).1 (matched.fin_in_closing (Or.inl state))
    obtain ⟨entry, member, closeCall⟩ := List.any_eq_true.mp calls
    have called : ∃ time, TcpProtoSpec.Event.closeRequested time ∈ inc.proto := by
      cases entry with
      | user t call =>
        cases call <;> simp [TcpProtoSpec.Entry.closeCall] at closeCall
        exact ⟨t, List.mem_filterMap.mpr ⟨_, member, rfl⟩⟩
      | _ => simp [TcpProtoSpec.Entry.closeCall] at closeCall
    obtain ⟨_, close⟩ := called
    have beforePeerFin := (TcpLayerTopCloseArriveFinLog.peerFinSeq_fin ordered).1
    have active := TcpLayerTopCloseArriveFinStep.activeClose_of_closeRequested inc.agreed inc.proto
      close beforePeerFin
    obtain ⟨taken, closed, retransmit, delayAck, persist, timeWait, reopen, sync, recv, ack⟩ :=
      TcpLayerTopCloseArriveFinStep.finWait1_fin_closing iR iM eR eM finRow final inc.agreed inc.proto
        x old x.seg.data.length finRun state' fresh limit hnot ordered next active flag
    exact ⟨taken, sync, recv, ack, Or.inl ⟨rfl, closed, retransmit, delayAck, persist, timeWait, reopen⟩⟩
  | true =>
    have state' : finRow.state = .FinWait2 := by
      rw [keptState, afterState, flag]
      rfl
    have witness : ∃ at', focus.send.fin = .Sent at' := by
      have finAck := acked.symm.trans flag
      cases fin : focus.send.fin with
      | None | Queued => simp [fin] at finAck
      | Sent at' => exact ⟨at', rfl⟩
    obtain ⟨at', fin⟩ := witness
    have sent := (matched.fin_sent_iff live).1 at' fin
    have now' : x.t = finRow.now.val := by rw [keptClock, afterClock]; exact time
    obtain ⟨taken, entered, sync, recv, ack, anchor, exactTime⟩ :=
      TcpLayerTopCloseArriveFinStep.finWait2_fin iR iM eR eM finRow final inc.agreed inc.proto
        x old x.seg.data.length finRun state' fresh limit ordered next sent flag now'
    exact ⟨taken, sync, recv, ack, Or.inr ⟨rfl, entered, anchor, exactTime⟩⟩

/-- An ordered peer FIN in FIN-WAIT-2 enters TIME-WAIT. The matched log
already acknowledges our FIN and the new arrival keeps that acknowledgment. -/
theorem finWait2_ordered_fin
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {reopened : Bool}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg}
    {focus finRow final : conn.Conn B E} {old : ReceiveState} {x : Rx}
    (matched : RowMatchesInc lwB lwE l nm focus inc)
    (state : focus.state = .FinWait2) (keptState : finRow.state = focus.state)
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg inc.agreed (entries inc.log) reopened)
    (noSyn : x.seg.header.flags.syn = false) (time : x.t = finRow.now.val)
    (run : arrive.Conn.arrive_fin iR iM eR eM finRow = ok final)
    (fresh : finRow.recv.fin = false) (limit : finRow.recv.next.val < seq.LIMIT.val)
    (ordered : TcpLayerTopCloseArriveFinLog.FinInOrder inc.agreed inc.proto x old x.seg.data.length)
    (next : UInt32.ofNat finRow.recv.next.val = old.next + UInt32.ofNat x.seg.data.length) :
    TcpLayerTopCloseArriveFinStep.FinTaken finRow final ∧
      TcpLayerTopCloseArriveFinStep.TwEntered finRow final ∧
      TcpLayerTopCloseArriveFinStep.StateSyncAt inc.agreed (inc.proto ++ [.received x]) final.state ∧
      TcpLayerTopCloseArriveFinStep.RcvFinAt inc.agreed (inc.proto ++ [.received x]) final ∧
      needsAck inc.agreed inc.proto x = true ∧ twAnchor inc.agreed (inc.proto ++ [.received x]) = x.t ∧
      TcpLayerTopCloseArriveFinStep.TwExactAt inc.agreed (inc.proto ++ [.received x]) final := by
  have live : HasFourTuple focus.state := by simp [state, HasFourTuple]
  have acked := (matched.state_sync live).2.2.2
  rw [state] at acked
  obtain ⟨_, sent, acknowledged⟩ :=
    TcpLayerTopCloseArriveFinAckRfc.our_fin_stays_acked_on_arrival trace acked noSyn
  exact TcpLayerTopCloseArriveFinStep.finWait2_fin iR iM eR eM finRow final inc.agreed inc.proto x
    old x.seg.data.length run (keptState.trans state) fresh limit ordered next sent acknowledged time


end conn

end TcpLayerTopCloseArriveFinTake

#print axioms TcpLayerTopCloseArriveFinTake.take_general_established_spec
#print axioms TcpLayerTopCloseArriveFinTake.take_general_finWait1_spec
#print axioms TcpLayerTopCloseArriveFinTake.take_general_finWait2_spec
#print axioms TcpLayerTopCloseArriveFinTake.arrive_row_with_fin_spec
#print axioms TcpLayerTopCloseArriveFinTake.fin_not_predicted
#print axioms TcpLayerTopCloseArriveFinTake.arrive_open_fin
#print axioms TcpLayerTopCloseArriveFinTake.arrive_open_with_fin
#print axioms TcpLayerTopCloseArriveFinTake.arrive_text_bare_fin
#print axioms TcpLayerTopCloseArriveFinTake.arrive_text_fin_after_text
#print axioms TcpLayerTopCloseArriveFinTake.finTail_fin
#print axioms TcpLayerTopCloseArriveFinTake.arrive_text_ordered_fin
#print axioms TcpLayerTopCloseArriveFinTake.established_fin_of_active
#print axioms TcpLayerTopCloseArriveFinTake.finWait1_ordered_fin
#print axioms TcpLayerTopCloseArriveFinTake.finWait2_ordered_fin
