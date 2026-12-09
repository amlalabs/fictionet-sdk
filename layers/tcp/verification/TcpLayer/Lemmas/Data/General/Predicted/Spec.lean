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
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.Core.ArriveNoteUrgentSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Alive.Heard
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Arrive.NoteTimestamp
import TcpLayer.Effect.Arrive.PawsRejects
import TcpLayer.Effect.Seq.Le32
import TcpLayer.Effect.Seq.Sub0
import TcpLayer.Effect.Conn.ReceiveWindow
import TcpLayer.Effect.Conn.Room

/-! # Steps shared by `arrive_open`'s header-predicted branches and the general path

`Conn::arrive_open` takes two header-predicted branches on an ESTABLISHED row
(in-order data at SND.UNA, and a pure ACK that advances SND.UNA); every other
segment goes to `arrive_open_general_with`. The two paths call the same
functions in a slightly different order and inline some of them. These are
the own specs of the functions both paths call, in the form the comparison
needs: each unfolds only its own function.

* `pred_has`: the predicted control-bit test leaves only ACK among SYN, RST,
  FIN, URG, ECE, CWR, ACK.
* `idle_on_off`, `heard_off`: with the idle probe off and no keep-alive
  outstanding, `heard` changes nothing.
* `after_ack_none`: with no FIN queued or sent, the state steps after an ACK
  answer `Go` and change nothing.
* `tsAfter`, `note_timestamp_eq`: TS.Recent and its time after a segment at
  RCV.NXT (RFC 7323 section 4.3, and the 24-day idle rule of section 5.5).
* `take_text_inorder_eq`, `arrive_text_data_eq`, `arrive_text_empty_eq`:
  the text of a segment at RCV.NXT that fits the window and the ring, and a
  segment with no text.
* `Owing`: the row owing a segment after an arrival.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataGeneralPredictedSpec

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerAcceptable (ok_of_spec)

/-! ## Control bits -/

/-- The header-predicted test on the control bits (of SYN, RST, FIN, URG, ECE,
CWR and ACK only ACK is set) fixes each of them. -/
theorem pred_has (f : U8)
    (h : (f &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK) :
    arrive.has f arrive.SYN = ok false ∧ arrive.has f arrive.RST = ok false ∧
    arrive.has f arrive.FIN = ok false ∧ arrive.has f arrive.URG = ok false ∧
    arrive.has f arrive.ECE = ok false ∧ arrive.has f arrive.CWR = ok false ∧
    arrive.has f arrive.ACK = ok true := by
  have hm : ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
      arrive.ECE) ||| arrive.CWR) ||| arrive.ACK) = 247#u8 := by
    apply UScalar.eq_of_val_eq
    simp [arrive.SYN_eq, arrive.RST_eq, arrive.FIN_eq, arrive.URG_eq, arrive.ECE_eq, arrive.CWR_eq, arrive.ACK_eq,
      UScalar.val_or]
  rw [hm] at h
  have hv : f.val &&& 247 = 16 := by
    have := congrArg (fun x : U8 => x.val) h
    simpa [UScalar.val_and, arrive.ACK_eq] using this
  have hb : ∀ k, (247 : Nat).testBit k = true → f.val.testBit k = (16 : Nat).testBit k := by
    intro k hk
    have := congrArg (fun n : Nat => n.testBit k) hv
    simp only [Nat.testBit_and, hk, Bool.and_true] at this
    exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [TcpLayerHas.has_bit f _ 1 (by simp [arrive.SYN_eq]), hb 1 (by decide)]; rfl
  · rw [TcpLayerHas.has_bit f _ 2 (by simp [arrive.RST_eq]), hb 2 (by decide)]; rfl
  · rw [TcpLayerHas.has_bit f _ 0 (by simp [arrive.FIN_eq]), hb 0 (by decide)]; rfl
  · rw [TcpLayerHas.has_bit f _ 5 (by simp [arrive.URG_eq]), hb 5 (by decide)]; rfl
  · rw [TcpLayerHas.has_bit f _ 6 (by simp [arrive.ECE_eq]), hb 6 (by decide)]; rfl
  · rw [TcpLayerHas.has_bit f _ 7 (by simp [arrive.CWR_eq]), hb 7 (by decide)]; rfl
  · rw [TcpLayerHas.has_bit f _ 4 (by simp [arrive.ACK_eq]), hb 4 (by decide)]; rfl

/-! ## Arithmetic steps -/

theorem add_zero_ok (a : U64) : a + 0#u64 = ok a := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := 0#u64) (by scalar_tac))
  rw [hz]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [hzv]; simp))

theorem from_false : core.convert.num.FromU64Bool.from false = 0#u64 := rfl

/-! ## Row steps with nothing to do -/

theorem idle_on_off {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (h : x.idle = .Off) :
    alive.Conn.idle_on iR iM eR eM x = ok false := by
  exact TcpLayerIdleOn.idle_on_of_off _ _ _ _ h

/-- With the idle probe off and no keep-alive outstanding, hearing from the
peer changes nothing. -/
theorem heard_off {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (now : U64) (h : x.idle = .Off)
    (hk : x.incarnation.last_keep_alive = seq.FAR) :
    alive.Conn.heard iR iM eR eM x now = ok x :=
  TcpLayerHeard.heard_off_far iR iM eR eM x now h hk

theorem send_fin_eta {B E : Type} (x : conn.Conn B E) (f : conn.Fin) (h : x.send.fin = f) :
    ({ x with incarnation := { x.incarnation with send := { x.incarnation.send with fin := f } } } :
      conn.Conn B E) = x := by
  subst h; rfl

theorem agreed_stamps_eta {B E : Type} (x : conn.Conn B E) (s : conn.Stamps) (h : x.agreed.stamps = s) :
    ({ x with incarnation := { x.incarnation with
        agreed := { x.incarnation.agreed with stamps := s } } } : conn.Conn B E) = x := by
  subst h; rfl

theorem agreed_ecn_eta {B E : Type} (x : conn.Conn B E) (e : conn.Ecn) (h : x.agreed.ecn = e) :
    ({ x with incarnation := { x.incarnation with
        agreed := { x.incarnation.agreed with ecn := e }, ecn := x.incarnation.ecn } } :
      conn.Conn B E) = x := by
  subst h; rfl

/-- Timestamps agreed. -/
def stampsOn : conn.Stamps → Bool
  | .Off => false
  | .On => true

/-- With no FIN queued or sent, the states' steps after an ACK answer `Go` and
change nothing. -/
theorem after_ack_none {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (h : x.send.fin = .None) :
    arrive.Conn.after_ack iR iM eR eM x = ok (.Go, x) := by
  unfold arrive.Conn.after_ack
  have h' : x.incarnation.send.fin = .None := h
  simp only [h', bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
    send_fin_eta x .None h]

/-- `advance_una` is `advance_una_inner` with no ECN-Echo hold, after clearing the
recorded recovery exit. -/
theorem advance_una_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (ack : U64) (stamps : Option (U32 × U32)) :
    arrive.Conn.advance_una iR iM eR eM x ack stamps =
      arrive.Conn.advance_una_inner iR iM eR eM { x with recovery_exit := none } ack stamps false := by
  unfold arrive.Conn.advance_una
  rfl

theorem receive_window_congr {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x y : conn.Conn B E) (h : x.recv = y.recv) :
    conn.Conn.receive_window iR iM eR eM x = conn.Conn.receive_window iR iM eR eM y := by
  simp only [conn.Conn.receive_window_eq]
  have h' : x.incarnation.recv = y.incarnation.recv := h
  rw [h']

theorem room_congr {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x y : conn.Conn B E) (h : x.recv_buffer = y.recv_buffer) :
    conn.Conn.room iR iM eR eM x = conn.Conn.room iR iM eR eM y := by
  simp only [conn.Conn.room_eq]
  rw [h]

/-- What `update_window` answered: the input with only SND.WND, SND.WL1, SND.WL2 and
the output owed changed (a window that opens while a path repair is armed owes output),
SND.WND either the scaled field or as it was. -/
theorem update_window_out {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {x y : conn.Conn B E} {p a : U64} {f : U16} (hsh : x.agreed.send_shift.val ≤ 14)
    (h : arrive.Conn.update_window iR iM eR eM x p a f = ok y) :
    y = { x with
      incarnation.send := { x.send with window := y.send.window, wl1 := y.send.wl1, wl2 := y.send.wl2 },
      owes := y.owes } ∧
    (y.send.window.val = f.val * 2 ^ x.agreed.send_shift.val ∨ y.send.window = x.send.window) := by
  obtain ⟨c', hc', hce, hw, -⟩ :=
    TcpLayerTopDataArriveCore.arrive_update_window_spec iR iM eR eM x p a f hsh
  rw [h] at hc'
  have e := ok_inj hc'
  subst e
  exact ⟨hce, hw⟩

/-- A nonzero window field on a row whose send window is open leaves it open. -/
theorem update_window_ne_zero {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {x y : conn.Conn B E} {p a : U64} {f : U16} (hsh : x.agreed.send_shift.val ≤ 14)
    (h : arrive.Conn.update_window iR iM eR eM x p a f = ok y)
    (hf : f > 0#u16) (hx : x.send.window > 0#u64) :
    y.send.window ≠ 0#u64 := by
  obtain ⟨-, hv⟩ := update_window_out iR iM eR eM hsh h
  have hf' : 0 < f.val := by scalar_tac
  have hx' : 0 < x.send.window.val := by scalar_tac
  intro h0
  have h0v : y.send.window.val = 0 := by rw [h0]; rfl
  rcases hv with hv | hv
  · rw [h0v] at hv
    have : 0 < f.val * 2 ^ x.agreed.send_shift.val := Nat.mul_pos hf' (Nat.two_pow_pos _)
    omega
  · rw [hv] at h0v; omega

/-! ## TS.Recent -/

/-- TS.Recent and its time after a segment at RCV.NXT carrying `stamps`, when
Timestamps are agreed (RFC 7323 section 4.3: take TSval when the segment
covers Last.ACK.sent and TSval is not older than TS.Recent; section 5.5: or
when TS.Recent has been idle for more than 24 days). -/
def tsAfter {B E : Type} (x : conn.Conn B E) (stamps : Option (U32 × U32)) : conn.Conn B E :=
  match x.agreed.stamps, stamps with
  | .On, some (v, _) =>
    if x.recv.next ≤ x.last_ack_sent then
      if core.num.U32.wrapping_sub v x.ts_recent < 2147483648#u32 then
        { x with incarnation := { x.incarnation with
            ts_recent := v,
            recv_cold := { x.incarnation.recv_cold with ts_recent_at := x.now } } }
      else if core.num.U64.saturating_sub x.now x.recv_cold.ts_recent_at > 2073600000#u64 then
        { x with incarnation := { x.incarnation with
            ts_recent := v,
            recv_cold := { x.incarnation.recv_cold with ts_recent_at := x.now } } }
      else x
    else x
  | _, _ => x

theorem tsAfter_off {B E : Type} (x : conn.Conn B E) (stamps : Option (U32 × U32))
    (h : x.agreed.stamps = .Off) : tsAfter x stamps = x := by
  unfold tsAfter
  rw [h]

theorem tsAfter_none {B E : Type} (x : conn.Conn B E) : tsAfter x none = x := by
  unfold tsAfter
  cases x.agreed.stamps <;> rfl

theorem tsAfter_frame {B E : Type} (x : conn.Conn B E) (stamps : Option (U32 × U32)) :
    tsAfter x stamps =
      { x with incarnation := { x.incarnation with
          ts_recent := (tsAfter x stamps).ts_recent,
          recv_cold := (tsAfter x stamps).recv_cold } } := by
  unfold tsAfter
  cases x.agreed.stamps <;> cases stamps
  · rfl
  · rfl
  · rfl
  · rename_i p
    obtain ⟨v, e⟩ := p
    dsimp only
    split_ifs <;> rfl

/-- `note_timestamp` on a segment at RCV.NXT with Timestamps agreed. -/
theorem note_timestamp_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (seg : arrive.Seg) (hon : x.agreed.stamps = .On)
    (hpos : seq.lift_seq x.recv.next seg.seq = ok x.recv.next) :
    arrive.Conn.note_timestamp iR iM eR eM x seg = ok (tsAfter x seg.stamps) := by
  rw [TcpEffect.note_timestamp_effect]
  unfold tsAfter
  rw [hon]
  cases hs : seg.stamps with
  | none => exact .noStamp hs
  | some p =>
    obtain ⟨v, e⟩ := p
    have le32 : seq.le32 x.incarnation.ts_recent v =
        ok (decide (core.num.U32.wrapping_sub v x.incarnation.ts_recent < 2147483648#u32)) := by
      simp only [TcpEffect.le32_eq]
    have sub0 : seq.sub0 x.now x.incarnation.recv_cold.ts_recent_at =
        ok (core.num.U64.saturating_sub x.now x.incarnation.recv_cold.ts_recent_at) := by
      exact TcpEffect.sub0_eq _ _
    dsimp only
    split_ifs with covers newer idle
    · exact .newer hs hpos covers (by rw [le32, decide_eq_true newer])
    · exact .idle hs hpos covers (by rw [le32, decide_eq_false newer]) sub0
        arrive.TS_IDLE_LIMIT_MS_eq idle
    · exact .older hs hpos covers (by rw [le32, decide_eq_false newer]) sub0
        arrive.TS_IDLE_LIMIT_MS_eq (Nat.le_of_not_lt idle)
    · exact .past hs hpos (Nat.lt_of_not_le covers)

/-! ## The text -/

/-- `take_text` on a segment at RCV.NXT with nothing held out of order, whose
text fits the window and the ring: the ring takes all of it, RCV.NXT moves past
it, and `text_taken` runs. -/
theorem take_text_inorder_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x c2 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (w rm : U64) (i15 : Usize) (sl : Slice U8) (taken : Usize) (buf : ring.Ring B) (nxt : U64)
    (htpos : seg.text > 0#usize) (hearly : x.early.len = 0#usize)
    (hw : conn.Conn.receive_window iR iM eR eM x = ok w) (htw : UScalar.cast .U64 seg.text ≤ w)
    (hrm : conn.Conn.room iR iM eR eM x = ok rm) (htrm : UScalar.cast .U64 seg.text ≤ rm)
    (hi15 : seg.«at» + seg.text = ok i15)
    (hsl : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
      { start := seg.«at», «end» := i15 } = ok sl)
    (hwr : ring.Ring.write iR iM x.recv_buffer sl = ok (taken, buf))
    (hnxt : x.recv.next + UScalar.cast .U64 taken = ok nxt)
    (htt : arrive.Conn.text_taken iR iM eR eM
      { x with changed := true, incarnation := { x.incarnation with
          recv := { x.incarnation.recv with next := nxt } }, recv_buffer := buf } = ok c2) :
    ∃ b, arrive.Conn.take_text iR iM eR eM x seg bytes x.recv.next = ok (b, c2) := by
  have hnlt : ¬ (x.recv.next > x.recv.next) := by scalar_tac
  obtain ⟨z, hz, hzv, -⟩ :=
    ok_of_spec (UScalar.sub_spec (x := x.recv.next) (y := x.recv.next) (Nat.le_refl _))
  have hz0 : z.val = 0 := by rw [hzv]; omega
  cases x
  simp only [conn.Conn.recv] at hearly hw hrm hwr hnxt htt hnlt hz ⊢
  unfold arrive.Conn.take_text
  have hskip : (UScalar.cast .Usize z).val = 0 := by
    rw [UScalar.cast_val_eq, hz0]; simp
  have htv : 0 < seg.text.val := by scalar_tac
  have hnge : ¬ (UScalar.cast .Usize z ≥ seg.text) := by
    intro hge
    have : seg.text.val ≤ (UScalar.cast .Usize z).val := by scalar_tac
    omega
  obtain ⟨off, hoff, hoffv, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := seg.text) (y := UScalar.cast .Usize z) (by rw [hskip]; omega))
  have hoffe : off = seg.text := UScalar.eq_of_val_eq (by rw [hoffv, hskip]; omega)
  subst hoffe
  have hcnt : UScalar.cast .Usize (UScalar.cast .U64 seg.text) = seg.text := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, TcpLayerArrive.cast_usize_u64]
    exact Nat.mod_eq_of_lt seg.text.hBounds
  obtain ⟨fr, hfr, hfrv⟩ := ok_of_spec
    (UScalar.add_spec (x := seg.«at») (y := UScalar.cast .Usize z) (by
      have hb := seg.«at».hBounds
      rw [hskip]; simp only [UScalar.max]; omega))
  have hfre : fr = seg.«at» := UScalar.eq_of_val_eq (by rw [hfrv, hskip]; omega)
  subst hfre
  simp only [hnlt, ↓reduceIte, hz, bind_ok, lift, hnge, hw, hoff, TcpEffect.min64_of_le _ _ htw, hrm,
    TcpEffect.min64_of_le _ _ htrm, hcnt, hfr, hearly, hi15, hsl, hwr, uncurry_apply_pair, hnxt, htt]
  exact ⟨_, rfl⟩

/-- `arrive_text` on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row for a segment at RCV.NXT with text and
none of SYN, FIN or URG, when the window is open: `take_text`, then the reset
past the sequence-space limit. -/
theorem arrive_text_data_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x c2 : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (w : U64) (b : Bool)
    (hst : x.state = .Established)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hpos : seq.lift_seq x.recv.next seg.seq = ok x.recv.next)
    (htpos : seg.text > 0#usize)
    (hw : conn.Conn.receive_window iR iM eR eM x = ok w) (hw0 : w > 0#u64)
    (htt : arrive.Conn.take_text iR iM eR eM x seg bytes x.recv.next = ok (b, c2)) :
    arrive.Conn.arrive_text iR iM eR eM x seg bytes =
      (if c2.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM c2 else ok c2) := by
  obtain ⟨hsyn, -, hfin, hurg, -, -, -⟩ := pred_has seg.flags hflg
  have takes : TcpEffect.takesText x.incarnation.state = true := by
    rw [show x.incarnation.state = .Established from hst]; rfl
  have textAt : x.recv.next + core.convert.num.FromU64Bool.from false = ok x.recv.next := by
    rw [from_false, add_zero_ok]
  exact TcpEffect.arrive_text_limit_eq iR iM eR eM hpos hsyn textAt
    (.kept hurg (Or.inl rfl)) (.taken takes htpos hw hw0 htt) (.kept hfin (Or.inl rfl))

/-- `arrive_text` on an ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 row for a segment at RCV.NXT with no text
and none of SYN, FIN or URG (ECE and CWR may be set: `arrive_text` reads
only SYN, FIN and URG of the flags), whatever the row's retained FIN: nothing
but the reset past the sequence-space limit. -/
theorem arrive_text_empty_eq {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (x : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hst : x.state = .Established ∨ x.state = .FinWait1 ∨ x.state = .FinWait2)
    (hsyn : arrive.has seg.flags arrive.SYN = ok false)
    (hfin : arrive.has seg.flags arrive.FIN = ok false)
    (hurg : arrive.has seg.flags arrive.URG = ok false)
    (hpos : seq.lift_seq x.recv.next seg.seq = ok x.recv.next)
    (htz : ¬ seg.text > 0#usize) :
    arrive.Conn.arrive_text iR iM eR eM x seg bytes =
      (if x.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM x else ok x) := by
  have takes : TcpEffect.takesText x.incarnation.state = true := by
    rcases hst with e | e | e <;> (change x.incarnation.state = _ at e; rw [e]; rfl)
  have textAt : x.recv.next + core.convert.num.FromU64Bool.from false = ok x.recv.next := by
    rw [from_false, add_zero_ok]
  have empty : seg.text = 0#usize := by scalar_tac
  exact TcpEffect.arrive_text_limit_eq iR iM eR eM hpos hsyn textAt
    (.kept hurg (Or.inl rfl)) (.atNext takes empty rfl) (.kept hfin (Or.inl rfl))

/-! ## Owing a segment -/

/-- A resend is pending. -/
def resendPending : conn.Resend → Bool
  | .No => false
  | .First => true
  | .Lost => true

/-- A keep-alive is owed. -/
def keepAliveDue : conn.KeepAlive → Bool
  | .No => false
  | .Owed => true

/-- The row's last step after an arrival that leaves no FIN queued or sent:
owe a segment when an ACK is owed, data is unsent, a resend or a keep-alive is
pending, or nothing has been sent yet. -/
def Owing {B E : Type} (c : conn.Conn B E) (u : U64) : conn.Conn B E :=
  if (c.ack_owed || decide (u > 0#u64) || resendPending c.resend ||
      keepAliveDue c.keep_alive_owed || decide (c.send.next = c.send.iss)) = true
  then { c with owes := true } else c

end TcpLayerTopDataGeneralPredictedSpec
