import TcpLayer.Effect.Arrive.TakeText
import TcpLayer.Effect.Arrive.NoteUrgent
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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.RingWrite
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Ops
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveResetSyncRttSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Arrive.OfferSynWindow
import TcpLayer.Lemmas.Arrive.Text.SynTextAt
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Conn.WindowOffered

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopInv
open TcpLayerTopDataRing TcpLayerTopDataUser

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextNative

section
variable {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! # SYN-SENT `<SYN,ACK>` carrying text: `arrive_text` on the new ESTABLISHED row (`TcpLayerTopHandshakeSynSentEstTextNative`)

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: after the SYN's ACK has
moved the row to ESTABLISHED, "If there are other controls or text in the
segment, then continue processing at the sixth step under Section 3.10.7.4
where the URG bit is checked". The text starts one octet past SEG.SEQ, at
RCV.NXT = SEG.SEQ + 1, so `arrive_text` takes it in order from RCV.NXT, as
much as RCV.WND holds (section 3.10.7.4, seventh check).

* `take_text_at_next_empty`: `take_text` at RCV.NXT on a row with no held
  runs: the first min(SEG.LEN of the text, RCV.WND) octets are appended to the
  receive buffer and RCV.NXT advances over them.
* `arrive_text_synAck_plain`: `arrive_text` on the ESTABLISHED row of a
  `<SYN,ACK>` with neither URG nor FIN: the same, every other receive field
  kept.
-/

/-- `take_text` at RCV.NXT on a row with no held runs and at least one octet of
text: the first min(text, RCV.WND) octets are appended to the receive buffer
(the window fits the buffer's room), RCV.NXT advances over them, and
`text_taken` counts the segment. -/
theorem take_text_at_next_empty (lwB : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hearly : c.early.len = 0#usize) (hwf : RingWf lwB c.recv_buffer)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      c.recv_buffer.size.val - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (htext : 0 < seg.text.val) (hfit : seg.at.val + seg.text.val ≤ bytes.length) :
    ∃ (whole : Bool) (c' : conn.Conn B E),
      arrive.Conn.take_text bR bM eR eM c seg bytes c.recv.next = ok (whole, c') ∧
      c' = { c with
        changed := true
        incarnation.ack_owed := c'.ack_owed
        incarnation.timers := c'.timers
        incarnation.recv := { c.recv with
          next := c'.recv.next, unacknowledged := c'.recv.unacknowledged }
        recv_buffer := c'.recv_buffer } ∧
      c'.recv.next.val = c.recv.next.val + min seg.text.val (c.recv.edge.val - c.recv.next.val) ∧
      c'.recv_buffer.len.val =
        c.recv_buffer.len.val + min seg.text.val (c.recv.edge.val - c.recv.next.val) ∧
      RingWf lwB c'.recv_buffer ∧
      c'.recv_buffer.size.val = c.recv_buffer.size.val ∧
      (∀ k, k < c.recv_buffer.len.val →
        ringByteAt lwB c'.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
      (∀ j, j < min seg.text.val (c.recv.edge.val - c.recv.next.val) →
        ringByteAt lwB c'.recv_buffer (c.recv_buffer.len.val + j) =
          UInt8.ofNat (bytes.val.getD (seg.at.val + j) 0#u8).val) ∧
      c'.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8 ∧
      (c.ack_owed = true → c'.ack_owed = true) ∧
      c'.timers.retransmit = c.timers.retransmit ∧ c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.persist = c.timers.persist ∧ c'.timers.idle = c.timers.idle ∧
      (whole = true ↔ min seg.text.val (c.recv.edge.val - c.recv.next.val) = seg.text.val) := by
  have hlim_eq : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have hngt : ¬ (c.recv.next > c.recv.next) := by
    show ¬ (c.recv.next.val < c.recv.next.val); omega
  obtain ⟨diff, -, hdiffv, -⟩ :=
    ok_of_spec (UScalar.sub_spec (x := c.recv.next) (y := c.recv.next) (Nat.le_refl _))
  have hdiff0 : diff.val = 0 := by rw [hdiffv]; omega
  set skip := UScalar.cast .Usize diff with hskip_def
  have hskipv : skip.val = 0 := by
    rw [TcpLayerTopDataArriveText.cast_u64_usize diff (by rw [hdiff0]; exact Nat.zero_le _),
      hdiff0]
  have hsk : ¬ (skip >= seg.text) := by
    show ¬ (seg.text.val ≤ skip.val); omega
  obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM c
  change win.val = c.recv.edge.val - c.recv.next.val at hwinv
  obtain ⟨off, hoff, hoffv, -⟩ :=
    ok_of_spec (UScalar.sub_spec (x := seg.text) (y := skip) (by omega))
  obtain ⟨i2, hi2, hi2v⟩ := TcpEffect.min64_exists (UScalar.cast .U64 off) win
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM c hwf.sized
  obtain ⟨i4, hi4, hi4v⟩ := TcpEffect.min64_exists i2 rm
  have hoff64 : (UScalar.cast .U64 off).val = off.val := TcpLayerArrive.cast_usize_u64 off
  set k := min seg.text.val (c.recv.edge.val - c.recv.next.val) with hk_def
  have hi4_eq : i4.val = k := by
    rw [hi4v, hi2v, hoff64, hoffv, hwinv, hrmv, hskipv]; omega
  have hi4_us : i4.val ≤ Usize.max := by have := hwf.sized.1; omega
  set cnt := UScalar.cast .Usize i4 with hcnt_def
  have hcntv : cnt.val = k := by
    rw [TcpLayerTopDataArriveText.cast_u64_usize i4 hi4_us, hi4_eq]
  have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
  have hbytes_le : bytes.length ≤ Usize.max := by
    have := (Slice.len bytes).hBounds; rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
  obtain ⟨from_, hfrom, hfromv⟩ :=
    ok_of_spec (UScalar.add_spec (x := seg.at) (y := skip) (by rw [usize_max_eq]; omega))
  obtain ⟨i5, hi5, hi5v⟩ :=
    ok_of_spec (UScalar.add_spec (x := from_) (y := cnt) (by rw [usize_max_eq]; omega))
  obtain ⟨s_sl, hs_sl, hs_slv, hs_sll⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := from_, «end» := i5 } bytes (by change from_.val ≤ i5.val; omega)
      (by dsimp only; omega))
  dsimp only at hs_slv hs_sll
  have hs_get : ∀ j, j < k → s_sl.val[j]! = bytes.val.getD (seg.at.val + j) 0#u8 := by
    intro j hj
    have hjs : j < s_sl.val.length := by show j < s_sl.length; omega
    have hjb : seg.at.val + j < bytes.val.length := by show _ < bytes.length; omega
    rw [List.getD_eq_getElem _ _ hjb, getElem!_pos s_sl.val j hjs]
    have hg : s_sl.val[j]? = bytes.val[seg.at.val + j]? := by
      rw [hs_slv]
      simp only [List.slice, List.getElem?_take_of_lt (by omega : j < i5.val - from_.val),
        List.getElem?_drop]
      congr 1; omega
    rw [List.getElem?_eq_getElem hjs, List.getElem?_eq_getElem hjb] at hg
    exact Option.some.inj hg
  obtain ⟨r1, hwr, hr1_st, hr1_len, hr1_cap, hr1_wf, hr1_old, hr1_new⟩ :=
    TcpLayerTopCloseArriveTextSpec.ring_write_total_spec bR bM lwB c.recv_buffer s_sl hwf
      (by show s_sl.length ≤ _; omega)
  have hn64 : (UScalar.cast .U64 s_sl.len).val = k := by
    rw [TcpLayerArrive.cast_usize_u64, Slice.len_val]; omega
  obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
    (UScalar.add_spec (x := c.recv.next) (y := UScalar.cast .U64 s_sl.len)
      (by rw [u64_max_eq, hn64]; rw [U64.max_def]; simp only [U64.numBits, UScalarTy.numBits]
          omega))
  obtain ⟨ao, tm, htt, hrt, htw, hper, hidle, -, hao⟩ :=
    TcpLayerTopCloseArriveTextSpec.text_taken_total_spec bR bM eR eM
      { ({ c with incarnation.recv.next := i7, recv_buffer := r1 } : conn.Conn B E) with
        changed := true }
  have run := (TcpEffect.take_text_effect bR bM eR eM c seg bytes c.recv.next _ _).mpr (.new
    (skip := skip) (offered := off) (count := cnt) (start := from_)
    { notPast := hngt
      skipped := ⟨diff, hdiffv, rfl⟩
      someNew := hsk
      offered_val := hoffv
      count_val := ⟨win, rm, hwin, hrm, by
        rw [show cnt.val = i4.val from TcpLayerTopDataArriveText.cast_u64_usize i4 hi4_us, hi4v,
          hi2v, hoff64]⟩
      start_val := hfromv }
    (.plain hearly (by rw [TcpEffect.textFrom, hi5, bind_ok]; exact hs_sl) hwr
      (hi7v.trans (congrArg (_ + ·) (TcpLayerArrive.cast_usize_u64 _)))) htt)
  refine ⟨_, _, run, rfl, ?_, ?_, hr1_wf, hr1_cap, fun j hj => hr1_old j hj, ?_, rfl, hao, hrt,
    htw, hper, hidle, ?_⟩
  · show i7.val = _; rw [hi7v, hn64]
  · show r1.len.val = _; rw [hr1_len]; show c.recv_buffer.len.val + s_sl.length = _; omega
  · intro j hj
    show ringByteAt lwB r1 (c.recv_buffer.len.val + j) = _
    rw [hr1_new j (by show j < s_sl.length; omega), hs_get j hj]
  · have hlenv : s_sl.len.val = k := by rw [Slice.len_val]; omega
    rw [decide_eq_true_eq]
    constructor
    · intro he
      have := congrArg UScalar.val he
      omega
    · intro he
      exact UScalar.eq_of_val_eq (by omega)

/-- `arrive_text` on the ESTABLISHED row a `<SYN,ACK>` leaves (RCV.NXT =
SEG.SEQ + 1, no held runs), for a segment with neither URG nor
FIN: the first min(text, RCV.WND) octets of the text are appended to the
receive buffer and RCV.NXT advances over them (RFC 9293 section 3.10.7.4,
seventh check); RCV.UP, the FIN flag, RCV.WND's edge, IRS, the held runs and
the receive record's cold half are kept, and either nothing was taken or the
segment was counted unacknowledged. -/
theorem arrive_text_synAck_plain (lwB : PoolProofs.Lawful bR bM) {c c' : conn.Conn B E}
    {sg : arrive.Seg} {bytes : Slice U8}
    (hst : c.incarnation.state = .Established) (hearly : c.early.len = 0#usize)
    (hnext : c.incarnation.recv.next.val = seq.CYCLE.val + sg.seq.val + 1)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true)
    (hurg : (TcpProtoSpec.Flags.ofNat sg.flags.val).urg = false)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = false)
    (hwf : RingWf lwB c.recv_buffer)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      c.recv_buffer.size.val - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hfit : sg.at.val + sg.text.val ≤ bytes.length)
    (h : arrive.Conn.arrive_text bR bM eR eM c sg bytes = ok c') :
    c' = { c with
      changed := c'.changed
      incarnation.ack_owed := c'.ack_owed
      incarnation.timers := c'.timers
      incarnation.recv := { c.recv with
        next := c'.recv.next, unacknowledged := c'.recv.unacknowledged }
      recv_buffer := c'.recv_buffer } ∧
    c'.recv.next.val = c.recv.next.val + min sg.text.val (c.recv.edge.val - c.recv.next.val) ∧
    c'.recv_buffer.len.val =
      c.recv_buffer.len.val + min sg.text.val (c.recv.edge.val - c.recv.next.val) ∧
    RingWf lwB c'.recv_buffer ∧
    c'.recv_buffer.size.val = c.recv_buffer.size.val ∧
    (∀ k, k < c.recv_buffer.len.val →
      ringByteAt lwB c'.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
    (∀ j, j < min sg.text.val (c.recv.edge.val - c.recv.next.val) →
      ringByteAt lwB c'.recv_buffer (c.recv_buffer.len.val + j) =
        UInt8.ofNat (bytes.val.getD (sg.at.val + j) 0#u8).val) ∧
    ((c'.recv.unacknowledged = c.recv.unacknowledged ∧ c'.timers.ack = c.timers.ack) ∨
      c'.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8) ∧
    (c.ack_owed = true → c'.ack_owed = true) ∧
    c'.timers.retransmit = c.timers.retransmit ∧ c'.timers.persist = c.timers.persist := by
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hseq_lt : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hnext_lt : c.incarnation.recv.next.val < 2 ^ 62 := by omega
  have takes : TcpEffect.takesText c.incarnation.state = true := by rw [hst]; rfl
  cases (TcpEffect.arrive_text_effect bR bM eR eM c sg bytes c').mp h with
  | @run _ tp _ _ r1 r2 r3 _ liftSeq readSyn htp urgent text finStep limit =>
  have htp_eq : tp = c.incarnation.recv.next :=
    TcpLayerSynTextAt.syn_text_at c sg hnext hsyn liftSeq readSyn htp
  subst htp_eq
  have noUrg : c = r1 := by
    cases urgent with
    | kept => rfl
    | noted readUrg =>
      rw [TcpLayerArrive.has_urg, hurg] at readUrg
      exact absurd (ok_inj readUrg) (by decide)
  subst noUrg
  have noFin : r2 = r3 := by
    cases finStep with
    | kept => rfl
    | arrived readFin | acked readFin | held readFin =>
      rw [TcpLayerArrive.has_fin, hfin] at readFin
      exact absurd (ok_inj readFin) (by decide)
  subst noFin
  have hnotLim : ∀ n : U64, n.val ≤ c.recv.edge.val → ¬ (n >= seq.LIMIT) := by
    intro n hn hge
    have : seq.LIMIT.val ≤ n.val := hge
    omega
  by_cases htx : 0 < sg.text.val
  · have htx' : (sg.text > 0#usize) := htx
    obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM c
    change win.val = c.recv.edge.val - c.recv.next.val at hwinv
    by_cases hw : 0 < c.recv.edge.val - c.recv.next.val
    · have hw' : win > 0#u64 := by show (0#u64).val < win.val; rw [hwinv]; exact hw
      obtain ⟨whole, c3, htake, heq, hn3, hl3, hwf3, hcap3, hold3, hnew3, hun3, hao3, hrt3, -,
        hper3, -⟩ := take_text_at_next_empty lwB c sg bytes hearly hwf hroom hle hedge htx hfit
      have taken : c3 = r2 := by
        cases text with
        | taken _ _ _ _ take => exact (Prod.mk.inj (ok_inj (htake.symm.trans take))).2
        | shut _ _ readWindow shut =>
          obtain rfl := ok_inj (hwin.symm.trans readWindow)
          exact absurd hw' (by rw [shut]; decide)
        | atNext _ empty | away _ empty => exact absurd htx' (by rw [empty]; decide)
        | ignored notTakes => exact absurd (takes.symm.trans notTakes) (by decide)
      subst taken
      have hlim3 : ¬ (c3.recv.next >= seq.LIMIT) := hnotLim _ (by rw [hn3]; omega)
      cases limit with
      | reset past _ => exact absurd past hlim3
      | below => exact ⟨by rw [heq], hn3, hl3, hwf3, hcap3, hold3, hnew3, Or.inr hun3, hao3, hrt3, hper3⟩
    · have hw' : ¬ (win > 0#u64) := by
        show ¬ ((0#u64).val < win.val); rw [hwinv]; exact hw
      have shut : r2 = c := by
        cases text with
        | shut => rfl
        | taken _ _ readWindow open_ =>
          obtain rfl := ok_inj (hwin.symm.trans readWindow)
          exact absurd open_ hw'
        | atNext _ empty | away _ empty => exact absurd htx' (by rw [empty]; decide)
        | ignored notTakes => exact absurd (takes.symm.trans notTakes) (by decide)
      subst shut
      have hlim0 : ¬ (r2.recv.next >= seq.LIMIT) := hnotLim _ hle
      have hk0 : min sg.text.val (r2.recv.edge.val - r2.recv.next.val) = 0 := by omega
      cases limit with
      | reset past _ => exact absurd past hlim0
      | below =>
        rw [hk0]
        exact ⟨rfl, rfl, rfl, hwf, rfl, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _),
          Or.inl ⟨rfl, rfl⟩, id, rfl, rfl⟩
  · have htx' : ¬ (sg.text > 0#usize) := htx
    have atNext : r2 = c := by
      cases text with
      | atNext => rfl
      | taken _ text | shut _ text => exact absurd text htx'
      | away _ _ away => exact absurd rfl away
      | ignored notTakes => exact absurd (takes.symm.trans notTakes) (by decide)
    subst atNext
    have hlim0 : ¬ (r2.recv.next >= seq.LIMIT) := hnotLim _ hle
    have hk0 : min sg.text.val (r2.recv.edge.val - r2.recv.next.val) = 0 := by omega
    cases limit with
    | reset past _ => exact absurd past hlim0
    | below =>
      rw [hk0]
      exact ⟨rfl, rfl, rfl, hwf, rfl, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _),
        Or.inl ⟨rfl, rfl⟩, id, rfl, rfl⟩

/-- `offer_syn_window` on a row with an empty receive buffer: RCV.NXT + the
buffer, at most 65535 octets (RFC 7323 section 2.2). -/
theorem offer_syn_window_fresh (c : conn.Conn B E)
    (hwf : RingSized c.recv_buffer) (hlen0 : c.recv_buffer.len = 0#usize)
    (hnext : c.recv.next.val < 2 ^ 34) :
    ∃ edge' : U64,
      arrive.Conn.offer_syn_window bR bM eR eM c =
        ok { c with incarnation.recv := { c.recv with edge := edge' } } ∧
      edge'.val = c.recv.next.val + min c.recv_buffer.size.val 65535 := by
  obtain ⟨room, hroom, roomVal⟩ := conn_room_spec eR eM c hwf
  obtain ⟨window, hwindow, windowVal⟩ := TcpEffect.min64_exists room 65535#u64
  have full : (65535#u64 : U64).val = 65535 := rfl
  have empty : c.recv_buffer.len.val = 0 := by rw [hlen0]; rfl
  obtain ⟨edge, hedge, edgeVal⟩ := ok_of_spec
    (UScalar.add_spec (x := c.recv.next) (y := window) (by rw [u64_max_eq, U64.max_def]; simp only [U64.numBits, UScalarTy.numBits]; omega))
  refine ⟨edge, (TcpEffect.offer_syn_window_effect bR bM eR eM c _).mpr
    (.offer hroom hwindow hedge), ?_⟩
  rw [edgeVal, windowVal, roomVal, empty, full, Nat.sub_zero]

/-- `note_urgent` keeps the receive record's timestamp time and early FIN
marker. -/
theorem note_urgent_rest (c c' : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (h : arrive.Conn.note_urgent bR bM eR eM c seg base = ok c') :
    c'.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at ∧
      c'.recv_cold.early_fin = c.recv_cold.early_fin := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := TcpEffect.note_urgent_writes _ _ _ _ h
  exact ⟨rfl, rfl⟩

/-- `arrive_fin` on an ESTABLISHED row with no peer FIN: CLOSE-WAIT, RCV.NXT
past the FIN, the held runs cleared, an ACK owed (RFC 9293 section 3.10.7.4,
eighth check), the receive buffer, the unacknowledged count, the
retransmission and delayed-ACK timers kept. -/
theorem arrive_fin_closeWait {c c' : conn.Conn B E}
    (hst : c.incarnation.state = .Established) (hfin0 : c.incarnation.recv.fin = false)
    (hlim : c.incarnation.recv.next.val < seq.LIMIT.val)
    (h : arrive.Conn.arrive_fin bR bM eR eM c = ok c') :
    c' = { c with
      changed := true
      incarnation.ack_owed := true
      incarnation.timers := c'.timers
      incarnation.cold_mask := c'.cold_mask
      incarnation.state := .CloseWait
      incarnation.recv := { c.recv with next := c'.recv.next, fin := true }
      incarnation.keep_alive_at := c'.keep_alive_at
      incarnation.user_timeout_at := c'.user_timeout_at
      early := { c.early with len := 0#usize, dropped := 0#u64 } } ∧
    c'.recv.next.val = c.recv.next.val + 1 ∧
    c'.timers.retransmit = c.timers.retransmit ∧ c'.timers.ack = c.timers.ack ∧
    c'.timers.persist = c.timers.persist ∧
    (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
  obtain ⟨actual, actualRun, -, firstFin⟩ :=
    TcpLayerTopCloseArriveSpec.arrive_fin_spec bR bM eR eM c hlim
  rw [h] at actualRun
  obtain rfl := ok_inj actualRun
  obtain ⟨next1, next1Value, _, deferred, _, established, _⟩ := firstFin hfin0
  obtain ⟨off, on⟩ := established hst
  cases idle : c.incarnation.idle
  · rw [off idle]
    exact ⟨rfl, next1Value, rfl, rfl, rfl, deferred⟩
  · obtain ⟨_, _, shape, _⟩ := on idle
    rw [shape]
    exact ⟨rfl, next1Value, rfl, rfl, rfl, deferred⟩

/-- `arrive_text` on the ESTABLISHED row a `<SYN,ACK>` leaves for a segment
with FIN and no URG whose text reaches past RCV.WND (`hout`), the text
nonempty or the window zero (`htext`): the text is taken as in
`arrive_text_synAck_plain`, the FIN lies outside the window and is not taken
(RFC 9293 section 3.10.7.4, eighth check, reached only for a FIN in the
window), an ACK may be owed (it is for a FIN with no text on a zero window). -/
theorem arrive_text_synAck_finPast (lwB : PoolProofs.Lawful bR bM) {c c' : conn.Conn B E}
    {sg : arrive.Seg} {bytes : Slice U8}
    (hst : c.incarnation.state = .Established) (hearly : c.early.len = 0#usize)
    (hfin0 : c.incarnation.recv.fin = false)
    (hnext : c.incarnation.recv.next.val = seq.CYCLE.val + sg.seq.val + 1)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = true)
    (hurg : (TcpProtoSpec.Flags.ofNat sg.flags.val).urg = false)
    (hfin : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true)
    (hwf : RingWf lwB c.recv_buffer)
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      c.recv_buffer.size.val - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hout : c.recv.edge.val - c.recv.next.val ≤ sg.text.val)
    (hfit : sg.at.val + sg.text.val ≤ bytes.length)
    (htext : 0 < sg.text.val ∨ c.recv.edge.val = c.recv.next.val)
    (h : arrive.Conn.arrive_text bR bM eR eM c sg bytes = ok c') :
    c' = { c with
      changed := c'.changed
      incarnation.ack_owed := c'.ack_owed
      incarnation.timers := c'.timers
      incarnation.recv := { c.recv with
        next := c'.recv.next, unacknowledged := c'.recv.unacknowledged }
      recv_buffer := c'.recv_buffer } ∧
    c'.recv.next.val = c.recv.next.val + min sg.text.val (c.recv.edge.val - c.recv.next.val) ∧
    c'.recv_buffer.len.val =
      c.recv_buffer.len.val + min sg.text.val (c.recv.edge.val - c.recv.next.val) ∧
    RingWf lwB c'.recv_buffer ∧
    c'.recv_buffer.size.val = c.recv_buffer.size.val ∧
    (∀ k, k < c.recv_buffer.len.val →
      ringByteAt lwB c'.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
    (∀ j, j < min sg.text.val (c.recv.edge.val - c.recv.next.val) →
      ringByteAt lwB c'.recv_buffer (c.recv_buffer.len.val + j) =
        UInt8.ofNat (bytes.val.getD (sg.at.val + j) 0#u8).val) ∧
    ((c'.recv.unacknowledged = c.recv.unacknowledged ∧ c'.timers.ack = c.timers.ack) ∨
      c'.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8) ∧
    (c.ack_owed = true → c'.ack_owed = true) ∧
    c'.timers.retransmit = c.timers.retransmit ∧ c'.timers.persist = c.timers.persist := by
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hseq_lt : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hnext_lt : c.incarnation.recv.next.val < 2 ^ 62 := by omega
  have takes : TcpEffect.takesText c.incarnation.state = true := by rw [hst]; rfl
  cases (TcpEffect.arrive_text_effect bR bM eR eM c sg bytes c').mp h with
  | @run _ tp _ wholeRun r1 r2 r3 _ liftSeq readSyn htp urgent text finStep limit =>
  have htp_eq : tp = c.incarnation.recv.next :=
    TcpLayerSynTextAt.syn_text_at c sg hnext hsyn liftSeq readSyn htp
  subst htp_eq
  have noUrg : c = r1 := by
    cases urgent with
    | kept => rfl
    | noted readUrg =>
      rw [TcpLayerArrive.has_urg, hurg] at readUrg
      exact absurd (ok_inj readUrg) (by decide)
  subst noUrg
  have finFlag : arrive.has sg.flags arrive.FIN = ok true := by rw [TcpLayerArrive.has_fin, hfin]
  have hnotLim : ∀ n : U64, n.val ≤ c.recv.edge.val → ¬ (n >= seq.LIMIT) := by
    intro n hn hge
    have : seq.LIMIT.val ≤ n.val := hge
    omega
  -- A FIN past the window is not held: `hold_fin` keeps the row.
  have holdKeep : ∀ (y y' : conn.Conn B E) (at_ : U64), y.early.len = 0#usize →
      arrive.Conn.hold_fin bR bM eR eM y at_ = ok y' → y' = y := by
    intro y y' at_ hy hrun
    rcases TcpLayerTier1.hold_fin_cases bR bM eR eM y y' at_ hrun with same | ⟨_, n, -, pos0, le0⟩ |
      ⟨n, _, -, -, lt0⟩
    · exact same
    · rw [hy] at le0
      have : (0#usize : Usize).val = 0 := rfl
      omega
    · rw [hy] at lt0
      have : (0#usize : Usize).val = 0 := rfl
      omega
  -- After text not taken whole, the FIN is held, and `hold_fin` keeps a row with no runs.
  have heldKept : r2.early.len = 0#usize → wholeRun = false → r3 = r2 := by
    intro hy hw0
    cases finStep with
    | arrived _ whole_ | acked _ whole_ => exact absurd (hw0.symm.trans whole_) (by decide)
    | held _ _ _ _ hold => exact holdKeep _ _ _ hy hold
    | kept readFin skip =>
      obtain rfl := ok_inj (finFlag.symm.trans readFin)
      rcases skip with e | ⟨_, e⟩
      · cases e
      · exact absurd (takes.symm.trans e) (by decide)
  -- After whole text at the window's edge, the FIN owes an ACK.
  have wholeAcked : wholeRun = true → r2.incarnation.recv.fin = false →
      r2.incarnation.recv.edge.val ≤ r2.incarnation.recv.next.val →
      r3 = { r2 with incarnation.ack_owed := true } := by
    intro hw1 hf2 hedge2
    cases finStep with
    | acked => rfl
    | arrived _ _ pending =>
      exfalso
      rcases pending with p | p
      · exact absurd (hf2.symm.trans p) (by decide)
      · exact absurd hedge2 (Nat.not_le_of_gt p)
    | held _ part => exact absurd (hw1.symm.trans part) (by decide)
    | kept readFin skip =>
      obtain rfl := ok_inj (finFlag.symm.trans readFin)
      rcases skip with e | ⟨e, _⟩
      · cases e
      · exact absurd (hw1.symm.trans e) (by decide)
  by_cases htx : 0 < sg.text.val
  · have htx' : (sg.text > 0#usize) := htx
    obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM c
    change win.val = c.recv.edge.val - c.recv.next.val at hwinv
    by_cases hw : 0 < c.recv.edge.val - c.recv.next.val
    · have hw' : win > 0#u64 := by show (0#u64).val < win.val; rw [hwinv]; exact hw
      obtain ⟨whole, c3, htake, heq, hn3, hl3, hwf3, hcap3, hold3, hnew3, hun3, hao3, hrt3, -,
        hper3, -, hwhole⟩ := take_text_at_next_empty lwB c sg bytes hearly hwf hroom hle hedge htx hfit
      have taken : c3 = r2 ∧ whole = wholeRun := by
        cases text with
        | taken _ _ _ _ take =>
          obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj (htake.symm.trans take))
          exact ⟨e2, e1⟩
        | shut _ _ readWindow shut =>
          obtain rfl := ok_inj (hwin.symm.trans readWindow)
          exact absurd hw' (by rw [shut]; decide)
        | atNext _ empty | away _ empty => exact absurd htx' (by rw [empty]; decide)
        | ignored notTakes => exact absurd (takes.symm.trans notTakes) (by decide)
      obtain ⟨rfl, rfl⟩ := taken
      have hc3early : c3.early.len = 0#usize := by rw [heq]; exact hearly
      by_cases hall : min sg.text.val (c.recv.edge.val - c.recv.next.val) = sg.text.val
      · have hw1 : whole = true := hwhole.mpr hall
        have hf3 : c3.incarnation.recv.fin = false := by rw [heq]; exact hfin0
        have hedge3 : c3.incarnation.recv.edge.val ≤ c3.incarnation.recv.next.val := by
          have he : c3.incarnation.recv.edge = c.incarnation.recv.edge := by rw [heq]
          rw [he]
          show c.recv.edge.val ≤ c3.recv.next.val
          rw [hn3]; omega
        obtain rfl := wholeAcked hw1 hf3 hedge3
        have hlim3 : ¬ ((({ c3 with incarnation.ack_owed := true } : conn.Conn B E)).recv.next >=
            seq.LIMIT) := hnotLim _ (by show c3.recv.next.val ≤ _; rw [hn3]; omega)
        cases limit with
        | reset past _ => exact absurd past hlim3
        | below =>
          exact ⟨by rw [heq], hn3, hl3, hwf3, hcap3, hold3, hnew3, Or.inr hun3, fun _ => rfl, hrt3,
            hper3⟩
      · have hw0 : whole = false := by
          cases hwh : whole
          · rfl
          · exact absurd (hwhole.mp hwh) hall
        obtain rfl := heldKept hc3early hw0
        have hlim3 : ¬ (r3.recv.next >= seq.LIMIT) := hnotLim _ (by rw [hn3]; omega)
        cases limit with
        | reset past _ => exact absurd past hlim3
        | below => exact ⟨by rw [heq], hn3, hl3, hwf3, hcap3, hold3, hnew3, Or.inr hun3, hao3, hrt3, hper3⟩
    · have hw' : ¬ (win > 0#u64) := by
        show ¬ ((0#u64).val < win.val); rw [hwinv]; exact hw
      have shut : c = r2 ∧ false = wholeRun := by
        cases text with
        | shut => exact ⟨rfl, rfl⟩
        | taken _ _ readWindow open_ =>
          obtain rfl := ok_inj (hwin.symm.trans readWindow)
          exact absurd open_ hw'
        | atNext _ empty | away _ empty => exact absurd htx' (by rw [empty]; decide)
        | ignored notTakes => exact absurd (takes.symm.trans notTakes) (by decide)
      obtain ⟨rfl, rfl⟩ := shut
      obtain rfl := heldKept hearly rfl
      have hlim0 : ¬ (r3.recv.next >= seq.LIMIT) := hnotLim _ hle
      have hk0 : min sg.text.val (r3.recv.edge.val - r3.recv.next.val) = 0 := by omega
      cases limit with
      | reset past _ => exact absurd past hlim0
      | below =>
        rw [hk0]
        exact ⟨rfl, rfl, rfl, hwf, rfl, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _),
          Or.inl ⟨rfl, rfl⟩, id, rfl, rfl⟩
  · have htx' : ¬ (sg.text > 0#usize) := htx
    have hzero : c.recv.edge.val = c.recv.next.val := htext.resolve_left htx
    have atNext : c = r2 ∧ true = wholeRun := by
      cases text with
      | atNext => exact ⟨rfl, rfl⟩
      | taken _ text | shut _ text => exact absurd text htx'
      | away _ _ away => exact absurd rfl away
      | ignored notTakes => exact absurd (takes.symm.trans notTakes) (by decide)
    obtain ⟨rfl, rfl⟩ := atNext
    -- No text at RCV.NXT: the FIN is next, but the window is zero.
    obtain rfl := wholeAcked rfl hfin0 (by show c.recv.edge.val ≤ c.recv.next.val; omega)
    have hlim0 : ¬ ((({ c with incarnation.ack_owed := true } : conn.Conn B E)).recv.next >=
        seq.LIMIT) := hnotLim _ hle
    cases limit with
    | reset past _ => exact absurd past hlim0
    | below =>
      have hk0 : min sg.text.val (c.recv.edge.val - c.recv.next.val) = 0 := by omega
      rw [hk0]
      exact ⟨rfl, rfl, rfl, hwf, rfl, fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _),
        Or.inl ⟨rfl, rfl⟩, fun _ => rfl, rfl, rfl⟩

end

end TcpLayerTopHandshakeSynSentEstTextNative

#print axioms TcpLayerTopHandshakeSynSentEstTextNative.take_text_at_next_empty
#print axioms TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_plain
#print axioms TcpLayerTopHandshakeSynSentEstTextNative.arrive_fin_closeWait
#print axioms TcpLayerTopHandshakeSynSentEstTextNative.arrive_text_synAck_finPast
#print axioms TcpLayerTopHandshakeSynSentEstTextNative.offer_syn_window_fresh
