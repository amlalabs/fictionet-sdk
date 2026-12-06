import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Arrive.RecoveryAckedFrame
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Hold.Early
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Join
import TcpLayer.Lemmas.Close.Arrive.TextSpec.RingWrite
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Ops
import TcpLayer.Lemmas.Close.Arrive.TextSpec.WriteUncovered
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Runs.Mem.ArriveNoteUrgentExactSpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Min64

/-! # TcpLayerTopCloseArriveTextSpec: take_text split at the FIN -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopDataRunsMem (inBoard)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A count cut at the window, short of the segment's rest, leaves the
segment's end at or past the edge. -/
private theorem cut_at_edge_absurd {cn o e n f : Nat} (h1 : cn = min o (e - n)) (h2 : cn ≠ o)
    (h3 : o = f - n) (h4 : f < e) (h5 : n ≤ e) : False := by
  omega

/-- Receive-ring contents after taking the in-order text immediately before a peer FIN. -/
def FinTextReceiveBytes (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (position next : Nat) (result : ring.Ring B) : Prop :=
  c.recv.next.val ≤ next ∧
  (∀ q, c.recv.next.val ≤ q → q < next →
    inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) q ∨
      (max position c.recv.next.val ≤ q ∧ q < min (position + seg.text.val) c.recv.edge.val)) ∧
  RingWf lwB result ∧
  (lwB.view result.storage).length = (lwB.view c.recv_buffer.storage).length ∧
  result.start = c.recv_buffer.start ∧
  result.len.val = c.recv_buffer.len.val + (next - c.recv.next.val) ∧
  (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB result k = ringByteAt lwB c.recv_buffer k) ∧
  (∀ k, k < next - c.recv.next.val →
    let q := c.recv.next.val + k
    ringByteAt lwB result (c.recv_buffer.len.val + k) =
      if inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len) q then
        ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k)
      else UInt8.ofNat (bytes.val.getD (seg.at.val + (q - position)) 0#u8).val)

theorem finTextReceiveBytes_of_write (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (position next : Nat) (slice : Slice U8) (from_ to_ count : Usize)
    (buf1 buf2 : ring.Ring B)
    (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (room : count.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (edge : c.recv.edge.val ≤ seq.LIMIT.val) (inWindow : next ≤ c.recv.edge.val)
    (length : slice.length = count.val) (advance : next = c.recv.next.val + count.val)
    (inOrder : position ≤ c.recv.next.val) (textEnd : next = position + seg.text.val)
    (start : from_.val = seg.at.val + (c.recv.next.val - position))
    (finish : to_.val = from_.val + count.val) (withinBytes : to_.val ≤ bytes.length)
    (contents : slice.val = bytes.val.slice from_.val to_.val)
    (write : arrive.Conn.write_uncovered iR iM eR eM c c.recv.next slice =
      ok { c with recv_buffer := buf1 })
    (extend : ring.Ring.extend iR iM buf1 count = ok buf2) :
    FinTextReceiveBytes iR iM eR eM lwB lwE c seg bytes position next buf2 := by
  obtain ⟨written, writeRun, _, writtenWf, capacity, origin, len, _, oldBytes, newBytes⟩ :=
    TcpLayerTopDataRunsMem.arrive_write_uncovered_bytes_spec lwB lwE c c.recv.next slice
      c.recv.next.val c.recv.edge.val ringWf runs (Nat.le_refl _) (by omega) (by
        rw [U64.max_def]
        simp only [U64.numBits, UScalarTy.numBits]
        have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
        omega)
  have writtenBuf : written.recv_buffer = buf1 :=
    congrArg conn.Conn.recv_buffer (TcpLayerArrive.ok_inj (writeRun.symm.trans write))
  rw [writtenBuf] at writtenWf capacity origin len oldBytes newBytes
  obtain ⟨extended, extendRun, storage, sameStart, newLen, wf⟩ :=
    ring_extend_total_spec iR iM lwB buf1 count writtenWf (by rw [capacity, len]; exact room)
  have same := TcpLayerArrive.ok_inj (extendRun.symm.trans extend)
  subst extended
  have read (k : Nat) : ringByteAt lwB buf2 k = ringByteAt lwB buf1 k :=
    TcpLayerTopDataRunsMem.ringByteAt_of_storage_eq lwB _ _ k storage sameStart
  refine ⟨by omega, ?_, wf, by rw [storage]; exact capacity, sameStart.trans origin, ?_, ?_, ?_⟩
  · intro q lower upper
    exact Or.inr ⟨by omega, by omega⟩
  · rw [newLen, len]
    omega
  · exact fun k hk => (read k).trans (oldBytes k hk)
  · intro k hk
    dsimp only
    have within : k < slice.length := by omega
    rw [read, newBytes k (by omega), Nat.add_sub_cancel_left]
    by_cases held : inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
        (c.recv.next.val + k)
    · have noWrite : ¬ (c.recv.next.val ≤ c.recv.next.val + k ∧
          c.recv.next.val + k < c.recv.next.val + slice.length ∧
          ¬ inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
            (c.recv.next.val + k)) := fun writes => writes.2.2 held
      rw [ite_eq_right_of_eq_false _ _ (eq_false noWrite), ite_eq_left_of_eq_true _ _ (eq_true held)]
    · have writes : c.recv.next.val ≤ c.recv.next.val + k ∧
          c.recv.next.val + k < c.recv.next.val + slice.length ∧
          ¬ inBoard (TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len)
            (c.recv.next.val + k) := ⟨by omega, by omega, held⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true writes), ite_eq_right_of_eq_false _ _ (eq_false held)]
      have source : from_.val + k = seg.at.val + (c.recv.next.val + k - position) := by omega
      have originalIndex : from_.val + k < bytes.val.length := by
        change from_.val + k < bytes.length
        omega
      change k < slice.val.length at within
      have item : slice.val[k]? = bytes.val[from_.val + k]? := by
        rw [contents]
        have withinSlice : k < to_.val - from_.val := by omega
        simp only [List.slice, List.getElem?_take_of_lt withinSlice, List.getElem?_drop]
      rw [← source, List.getD_eq_getElem _ _ within, List.getD_eq_getElem _ _ originalIndex]
      rw [List.getElem?_eq_getElem within, List.getElem?_eq_getElem originalIndex] at item
      rw [Option.some.inj item]

/-- **The FIN bit in `take_text`.** `take_text` reads a segment's FIN only
to skip joining held text after in-order text that took the whole segment
below the window's edge (`fin_here`, arrive.rs `take_text`). So for a FIN
segment `seg` and a segment `seg0` with the same octets and no FIN, either
`take_text` answers the same on both, and then `whole` says the text ended
at RCV.NXT afterwards (`whole = false`: it did not, or RCV.NXT is at the
edge, and a segment end at or past the old RCV.NXT and below the edge is
past the new RCV.NXT: the text was held, or cut at the edge); or it is
that case: `seg` is taken whole with nothing joined, RCV.NXT moved to the
segment's end below the edge, the timers as `text_taken` leaves them
(`TakenTimers`). -/
theorem take_text_fin_split (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg seg0 : arrive.Seg) (bytes : Slice U8) (position : U64)
    (hat : seg0.at = seg.at) (htext : seg0.text = seg.text)
    (hfin0 : (seg0.flags &&& arrive.FIN) = 0#u8)
    (hb : ((seg.flags &&& arrive.FIN) != 0#u8) = true)
    (hcms : ColdMaskSound c) (hwfB : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val) (hedge_lim : c.recv.edge.val ≤ seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hskip_usize : c.recv.next.val - position.val < 2 ^ UScalarTy.Usize.numBits)
    (hnk : ¬ TcpLayerArrive.KeptFin c) :
    (arrive.Conn.take_text iR iM eR eM c seg bytes position =
        arrive.Conn.take_text iR iM eR eM c seg0 bytes position ∧
      ∀ whole x, arrive.Conn.take_text iR iM eR eM c seg bytes position = ok (whole, x) →
        (whole = true → x.recv.next.val = position.val + seg.text.val) ∧
        (whole = false → position.val + seg.text.val ≠ x.recv.next.val ∨
          x.recv.next.val = c.recv.edge.val) ∧
        (whole = false → c.recv.next.val ≤ position.val + seg.text.val →
          position.val + seg.text.val < c.recv.edge.val →
          x.recv.next.val < position.val + seg.text.val) ∧
        x.recv.next.val ≤ c.recv.edge.val) ∨
    ∃ (ao : Bool) (tm : conn.Timers) (nxt' : U64) (buf' : ring.Ring B),
      arrive.Conn.take_text iR iM eR eM c seg bytes position =
        ok (true, { c with
          incarnation.ack_owed := ao, changed := true, incarnation.cold_mask := c.cold_mask,
          incarnation.timers := tm,
          incarnation.recv := { c.recv with next := nxt', unacknowledged := core.num.U8.saturating_add c.recv.unacknowledged 1#u8 },
          recv_buffer := buf', early := c.early, incarnation.recv_cold := c.recv_cold }) ∧
      position.val ≤ c.recv.next.val ∧ nxt'.val = position.val + seg.text.val ∧
      nxt'.val < c.recv.edge.val ∧
      FinTextReceiveBytes iR iM eR eM lwB lwE c seg bytes position.val nxt'.val buf' ∧
      TakenTimers c tm := by
  have hroomE : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hearly : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))) := by
    rw [hroomE]; exact hruns
  have hfin0b : ((seg0.flags &&& arrive.FIN) != 0#u8) = false := by
    rw [hfin0]; exact bne_self_eq_false _
  by_cases hgt : position > c.recv.next
  · -- Ahead of RCV.NXT: held, nothing read of the FIN.
    have hgtv : c.recv.next.val < position.val := hgt
    left
    refine ⟨?_, ?_⟩
    · unfold arrive.Conn.take_text
      rw [hat, htext]
      simp only [hgt, ↓reduceIte]
    · intro whole x run
      obtain ⟨_, _, _, _, hhe, _⟩ :=
        hold_early_total_spec iR iM eR eM lwB lwE c seg.at seg.text bytes position hcms hwfB hearly
          hnext_le hedge_lim hgtv hat_fit
      unfold arrive.Conn.take_text at run
      simp only [hgt, ↓reduceIte, hhe, bind_ok] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
      refine ⟨(fun h => by cases h), fun _ => Or.inl ?_, fun _ _ _ => ?_, hnext_le⟩
      · show position.val + seg.text.val ≠ c.recv.next.val
        omega
      · show c.recv.next.val < position.val + seg.text.val
        omega
  have hle : position.val ≤ c.recv.next.val := by
    have : ¬ (c.recv.next.val < position.val) := hgt; omega
  obtain ⟨diff, hdiff, hdiffv⟩ := sub_ok c.recv.next position hle
  have hskip_v : (UScalar.cast .Usize diff).val = diff.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
  set skip := UScalar.cast .Usize diff
  by_cases hsk : skip >= seg.text
  · -- Old text only: an ACK, nothing read of the FIN.
    have hskv : seg.text.val ≤ skip.val := hsk
    have hrunS : ∀ s : arrive.Seg, s.text = seg.text →
        arrive.Conn.take_text iR iM eR eM c s bytes position =
          ok (decide (skip = seg.text), { c with incarnation.ack_owed := true }) := by
      intro s hs
      unfold arrive.Conn.take_text
      rw [hs]
      simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
      change (if skip >= seg.text then _ else _) = _
      simp only [hsk, ↓reduceIte]
      try rfl
    left
    refine ⟨(hrunS seg rfl).trans (hrunS seg0 htext).symm, ?_⟩
    intro whole x run
    rw [hrunS seg rfl] at run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
    refine ⟨fun h => ?_, fun h => Or.inl ?_, fun h _ _ => ?_, hnext_le⟩
    · have heq : skip = seg.text := of_decide_eq_true h
      have := congrArg UScalar.val heq
      show c.recv.next.val = position.val + seg.text.val
      omega
    · have hne : ¬ skip = seg.text := of_decide_eq_false h
      have hne' : skip.val ≠ seg.text.val := fun hv => hne (UScalar.eq_of_val_eq hv)
      show position.val + seg.text.val ≠ c.recv.next.val
      omega
    · have hne : ¬ skip = seg.text := of_decide_eq_false h
      have hne' : skip.val ≠ seg.text.val := fun hv => hne (UScalar.eq_of_val_eq hv)
      show c.recv.next.val < position.val + seg.text.val
      omega
  -- In-order text: the values `take_text` computes.
  have hsk_lt : skip.val < seg.text.val := by have : ¬ (seg.text.val ≤ skip.val) := hsk; omega
  obtain ⟨win, hwin', hwinv⟩ := receive_window_total iR iM eR eM c
  change win.val = c.recv.edge.val - c.recv.next.val at hwinv
  obtain ⟨offd, hoffd, hoffdv⟩ := sub_ok seg.text skip (by omega)
  obtain ⟨i2, hi2, hi2v⟩ := TcpEffect.min64_exists (UScalar.cast .U64 offd) win
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_total iR iM eR eM lwB c hwfB
  obtain ⟨i4, hi4, hi4v⟩ := TcpEffect.min64_exists i2 rm
  have hoffd_u64 : (UScalar.cast .U64 offd).val = offd.val := cast_u64_usize offd
  have hcap_lt : (lwB.view c.recv_buffer.storage).length < 2 ^ UScalarTy.Usize.numBits :=
    slice_len_lt_usize_bits _
  have hcnt_v : (UScalar.cast .Usize i4).val = i4.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
  set cnt := UScalar.cast .Usize i4
  have hmaxB := usize_max_ge_slice_len bytes
  obtain ⟨fr, hfr, hfrv⟩ := add_ok seg.at skip (by omega)
  obtain ⟨to_, hto, htov⟩ := add_ok fr cnt (by omega)
  obtain ⟨sl, hsl, hsl_eq, hsl_len⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := fr, «end» := to_ } bytes
      (by change fr.val ≤ to_.val; omega) (by change to_.val ≤ bytes.length; omega))
  dsimp only at hsl_eq hsl_len
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hcnt_u64 : (UScalar.cast .U64 cnt).val = cnt.val := cast_u64_usize cnt
  obtain ⟨nxt1, hnxt1, hnxt1v⟩ := add_ok c.recv.next (UScalar.cast .U64 cnt) (by rw [u64_max_eq]; omega)
  -- The count: the segment's rest, cut at the window (no larger than the room).
  have hcnt_eq : cnt.val = min offd.val (c.recv.edge.val - c.recv.next.val) := by
    rw [hcnt_v, hi4v, hi2v, hoffd_u64, hwinv, hrmv]; omega
  have hoffd_eq : offd.val = position.val + seg.text.val - c.recv.next.val := by
    rw [hoffdv, hskip_v, hdiffv]; omega
  have hnxt1_eq : nxt1.val = c.recv.next.val + cnt.val := by rw [hnxt1v, hcnt_u64]
  -- The step after the count, with the FIN bit `f` as the code reads it.
  have hinner : ∀ (f : U8) (ao1 : Bool) (cm1 : U8) (nxt' : U64) (buf' : ring.Ring B)
      (early' : assemble.Runs E),
      (if c.early.len = 0#usize then do
        let i5 ← fr + cnt
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i5 }
        let (n, r) ← ring.Ring.write iR iM c.recv_buffer s
        let i6 ← lift (UScalar.cast .U64 n)
        let i7 ← c.recv.next + i6
        ok ({ c with incarnation.recv.next := i7, recv_buffer := r }, n)
       else do
        let i5 ← lift (UScalar.cast .U64 cnt)
        let i6 ← arrive.Conn.fin_room iR iM eR eM c
        let i7 ← seq.min64 i5 i6
        let count1 ← lift (UScalar.cast .Usize i7)
        let i8 ← fr + count1
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i8 }
        let self2 ← arrive.Conn.write_uncovered iR iM eR eM c c.recv.next s
        let r ← ring.Ring.extend iR iM self2.recv_buffer count1
        let i9 ← lift (UScalar.cast .U64 count1)
        let i10 ← self2.recv.next + i9
        let b ← arrive.has f arrive.FIN
        let c' ← if (b && (count1 = offd)) && (i10 < self2.recv.edge) then
            ok { self2 with incarnation.recv.next := i10, recv_buffer := r }
          else arrive.Conn.join_early_held iR iM eR eM { self2 with incarnation.recv.next := i10, recv_buffer := r }
        ok (c', count1)) =
        ok ({ c with incarnation.ack_owed := ao1, incarnation.cold_mask := cm1, incarnation.recv.next := nxt', recv_buffer := buf', early := early' }, cnt) →
      ∀ s : arrive.Seg, s.at = seg.at → s.text = seg.text → s.flags = f →
      ∃ ao2 tm2,
        arrive.Conn.take_text iR iM eR eM c s bytes position =
          ok (decide (cnt = offd), { c with
            incarnation.ack_owed := ao2, changed := true, incarnation.cold_mask := cm1,
            incarnation.timers := tm2,
            incarnation.recv := { c.recv with next := nxt', unacknowledged := core.num.U8.saturating_add c.recv.unacknowledged 1#u8 },
            recv_buffer := buf', early := early', incarnation.recv_cold := c.recv_cold }) ∧
        TakenTimers c tm2 := by
    intro f ao1 cm1 nxt' buf' early' hmid_ok s hsat hstext hsf
    let c1 : conn.Conn B E := { c with
      incarnation.ack_owed := ao1, changed := true, incarnation.cold_mask := cm1,
      incarnation.recv.next := nxt', recv_buffer := buf', early := early' }
    obtain ⟨ao2, tm2, htt, t1, t2, t3, t4, t5, -⟩ := text_taken_total_spec iR iM eR eM c1
    refine ⟨ao2, tm2, ?_, ⟨t1, t2, t3, t4, t5⟩⟩
    unfold arrive.Conn.take_text
    rw [hsat, hstext, hsf]
    simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
    dsimp only [skip] at hsk hoffd hfr
    dsimp only [cnt] at hmid_ok
    simp only [hsk, ↓reduceIte, hwin', bind_ok, hoffd, lift, hi2, hrm, hi4, hfr]
    refine (congrArg (fun x => Std.bind x _) (by simpa only [lift, bind_ok] using hmid_ok)).trans ?_
    simp only [bind_ok, uncurry_apply_pair]
    rw [htt, bind_ok]
  by_cases he0 : c.early.len = 0#usize
  · -- No held text: written in order, nothing read of the FIN.
    obtain ⟨buf', hwr, _, _, _, _, _, _⟩ :=
      ring_write_total_spec iR iM lwB c.recv_buffer sl hwfB (by omega)
    have hsl_eq : sl.len = cnt := UScalar.eq_of_val_eq (by rw [Slice.len_val, hsl_len]; omega)
    have hmid : ∀ f : U8, (if c.early.len = 0#usize then do
        let i5 ← fr + cnt
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i5 }
        let (n, r) ← ring.Ring.write iR iM c.recv_buffer s
        let i6 ← lift (UScalar.cast .U64 n)
        let i7 ← c.recv.next + i6
        ok ({ c with incarnation.recv.next := i7, recv_buffer := r }, n)
       else do
        let i5 ← lift (UScalar.cast .U64 cnt)
        let i6 ← arrive.Conn.fin_room iR iM eR eM c
        let i7 ← seq.min64 i5 i6
        let count1 ← lift (UScalar.cast .Usize i7)
        let i8 ← fr + count1
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i8 }
        let self2 ← arrive.Conn.write_uncovered iR iM eR eM c c.recv.next s
        let r ← ring.Ring.extend iR iM self2.recv_buffer count1
        let i9 ← lift (UScalar.cast .U64 count1)
        let i10 ← self2.recv.next + i9
        let b ← arrive.has f arrive.FIN
        let c' ← if (b && (count1 = offd)) && (i10 < self2.recv.edge) then
            ok { self2 with incarnation.recv.next := i10, recv_buffer := r }
          else arrive.Conn.join_early_held iR iM eR eM { self2 with incarnation.recv.next := i10, recv_buffer := r }
        ok (c', count1)) =
        ok ({ c with incarnation.ack_owed := c.ack_owed, incarnation.cold_mask := c.cold_mask, incarnation.recv.next := nxt1, recv_buffer := buf', early := c.early }, cnt) := by
      intro f
      simp only [he0, ↓reduceIte, hto, bind_ok,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwr, hsl_eq, lift, hnxt1,
        uncurry_apply_pair]
    obtain ⟨ao2, tm2, hrunS, -⟩ := hinner seg.flags _ _ _ _ _ (hmid seg.flags) seg rfl rfl rfl
    left
    refine ⟨?_, ?_⟩
    · -- Both runs read the same: the branch without held text reads no FIN.
      unfold arrive.Conn.take_text
      rw [hat, htext]
      simp only [he0, ↓reduceIte]
    · intro whole x run
      rw [hrunS] at run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
      refine ⟨fun h => ?_, fun h => Or.inl ?_, fun h _ _ => ?_, ?_⟩
      · have heq := congrArg UScalar.val (of_decide_eq_true h)
        show nxt1.val = position.val + seg.text.val
        omega
      · have hne : ¬ cnt = offd := of_decide_eq_false h
        have hne' : cnt.val ≠ offd.val := fun hv => hne (UScalar.eq_of_val_eq hv)
        show position.val + seg.text.val ≠ nxt1.val
        omega
      · have hne : ¬ cnt = offd := of_decide_eq_false h
        have hne' : cnt.val ≠ offd.val := fun hv => hne (UScalar.eq_of_val_eq hv)
        show nxt1.val < position.val + seg.text.val
        omega
      · show nxt1.val ≤ c.recv.edge.val
        omega
  -- Held text: the FIN bit decides whether the held runs are joined.
  have hcap_win : cnt.val ≤ c.recv.edge.val - c.recv.next.val := by omega
  obtain ⟨buf1, hwu, _, hln1, hcp1, hwf1, _⟩ :=
    write_uncovered_total_spec iR iM eR eM lwB lwE c c.recv.next sl hwfB hearly.len_le
      (Nat.le_refl _) (by omega) (by omega)
  obtain ⟨buf2, hext, hst2, _, hln2, hwf2⟩ :=
    ring_extend_total_spec iR iM lwB buf1 cnt hwf1 (by rw [hcp1, hln1]; omega)
  by_cases hhere : cnt = offd ∧ nxt1 < c.recv.edge
  · -- `fin_here`: the FIN segment is taken whole, nothing joined.
    have hjoin : (((seg.flags &&& arrive.FIN) != 0#u8) && (cnt = offd)) && (nxt1 < c.recv.edge) := by
      rw [hb]; simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]; exact hhere
    have hmid : (if c.early.len = 0#usize then do
        let i5 ← fr + cnt
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i5 }
        let (n, r) ← ring.Ring.write iR iM c.recv_buffer s
        let i6 ← lift (UScalar.cast .U64 n)
        let i7 ← c.recv.next + i6
        ok ({ c with incarnation.recv.next := i7, recv_buffer := r }, n)
       else do
        let i5 ← lift (UScalar.cast .U64 cnt)
        let i6 ← arrive.Conn.fin_room iR iM eR eM c
        let i7 ← seq.min64 i5 i6
        let count1 ← lift (UScalar.cast .Usize i7)
        let i8 ← fr + count1
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i8 }
        let self2 ← arrive.Conn.write_uncovered iR iM eR eM c c.recv.next s
        let r ← ring.Ring.extend iR iM self2.recv_buffer count1
        let i9 ← lift (UScalar.cast .U64 count1)
        let i10 ← self2.recv.next + i9
        let b ← arrive.has seg.flags arrive.FIN
        let c' ← if (b && (count1 = offd)) && (i10 < self2.recv.edge) then
            ok { self2 with incarnation.recv.next := i10, recv_buffer := r }
          else arrive.Conn.join_early_held iR iM eR eM { self2 with incarnation.recv.next := i10, recv_buffer := r }
        ok (c', count1)) =
        ok ({ c with incarnation.ack_owed := c.ack_owed, incarnation.cold_mask := c.cold_mask, incarnation.recv.next := nxt1, recv_buffer := buf2, early := c.early }, cnt) := by
      rw [TcpLayerArrive.take_text_cap_nokept iR iM eR eM c cnt hcap_win hnk]
      simp only [he0, ↓reduceIte, hto, bind_ok,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwu, hext, lift,
        hnxt1, TcpLayerHas.has_eq, hjoin]
    obtain ⟨ao2, tm2, hrunS, htm⟩ := hinner seg.flags _ _ _ _ _ hmid seg rfl rfl rfl
    have textEnd : nxt1.val = position.val + seg.text.val := by
      have := congrArg UScalar.val hhere.1
      omega
    right
    refine ⟨ao2, tm2, nxt1, buf2, ?_, hle, textEnd, hhere.2, ?_, htm⟩
    · rw [hrunS]
      have : decide (cnt = offd) = true := decide_eq_true hhere.1
      rw [this]
    · exact finTextReceiveBytes_of_write iR iM eR eM lwB lwE c seg bytes
        position.val nxt1.val sl fr to_ cnt buf1 buf2 hwfB hruns (hcap_win.trans hwin)
        hedge_lim (Nat.le_of_lt hhere.2) (by rw [hsl_len, htov, Nat.add_sub_cancel_left])
        hnxt1_eq hle textEnd (by rw [hfrv, hskip_v, hdiffv]) htov
        (by omega) hsl_eq hwu hext
  · -- Not `fin_here`: both segments join the held runs.
    clear hsl_eq
    let c_mid : conn.Conn B E := { c with incarnation.recv.next := nxt1, recv_buffer := buf2 }
    have hcms_mid : ColdMaskSound c_mid := by constructor <;> [exact hcms.1; exact hcms.2]
    have hhi_eq : min c.recv.edge.val (nxt1.val + ((lwB.view buf2.storage).length - buf2.len.val)) =
        min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) := by
      rw [hst2, hcp1, hln2, hln1]; omega
    obtain ⟨cm', nxt', buf', early', hje, hge', hle', _⟩ :=
      join_early_held_total_spec iR iM eR eM lwB lwE c_mid c.recv.next.val hcms_mid hwf2
        (by change TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val _; rw [hhi_eq]; exact hearly)
        (by change c.recv.next.val ≤ nxt1.val; omega)
        (by change nxt1.val ≤ c.recv.edge.val; omega)
        (by
          change ¬ (nxt1.val ≤ c.recv_cold.early_fin.val ∧ c.recv_cold.early_fin.val < c.recv.edge.val)
          change ¬ (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧
            c.recv_cold.early_fin.val < c.recv.edge.val) at hnk
          omega)
    dsimp only [c_mid] at hge' hle'
    change nxt1.val ≤ nxt'.val at hge'
    have hle'' : nxt'.val ≤ c.recv.edge.val := (Nat.le_min.mp hle').1
    have hmid : ∀ f : U8,
        ¬ ((((f &&& arrive.FIN) != 0#u8) && (cnt = offd)) && (nxt1 < c.recv.edge)) = true →
        (if c.early.len = 0#usize then do
        let i5 ← fr + cnt
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i5 }
        let (n, r) ← ring.Ring.write iR iM c.recv_buffer s
        let i6 ← lift (UScalar.cast .U64 n)
        let i7 ← c.recv.next + i6
        ok ({ c with incarnation.recv.next := i7, recv_buffer := r }, n)
       else do
        let i5 ← lift (UScalar.cast .U64 cnt)
        let i6 ← arrive.Conn.fin_room iR iM eR eM c
        let i7 ← seq.min64 i5 i6
        let count1 ← lift (UScalar.cast .Usize i7)
        let i8 ← fr + count1
        let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes { start := fr, «end» := i8 }
        let self2 ← arrive.Conn.write_uncovered iR iM eR eM c c.recv.next s
        let r ← ring.Ring.extend iR iM self2.recv_buffer count1
        let i9 ← lift (UScalar.cast .U64 count1)
        let i10 ← self2.recv.next + i9
        let b ← arrive.has f arrive.FIN
        let c' ← if (b && (count1 = offd)) && (i10 < self2.recv.edge) then
            ok { self2 with incarnation.recv.next := i10, recv_buffer := r }
          else arrive.Conn.join_early_held iR iM eR eM { self2 with incarnation.recv.next := i10, recv_buffer := r }
        ok (c', count1)) =
        ok ({ c with incarnation.ack_owed := true, incarnation.cold_mask := cm', incarnation.recv.next := nxt', recv_buffer := buf', early := early' }, cnt) := by
      intro f hskip_join
      rw [TcpLayerArrive.take_text_cap_nokept iR iM eR eM c cnt hcap_win hnk]
      simp only [he0, ↓reduceIte, hto, bind_ok,
        core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice, hsl, hwu, hext, lift,
        hnxt1, TcpLayerHas.has_eq, hskip_join, Bool.false_eq_true, hje, c_mid]
    have hnot : ¬ ((((seg.flags &&& arrive.FIN) != 0#u8) && (cnt = offd)) && (nxt1 < c.recv.edge)) = true := by
      rw [hb]; simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]; exact hhere
    have hnot0 : ¬ ((((seg0.flags &&& arrive.FIN) != 0#u8) && (cnt = offd)) && (nxt1 < c.recv.edge)) = true := by
      rw [hfin0b]; simp only [Bool.false_and, Bool.false_eq_true, not_false_eq_true]
    obtain ⟨ao2, tm2, hrunS, -⟩ := hinner seg.flags _ _ _ _ _ (hmid seg.flags hnot) seg rfl rfl rfl
    left
    refine ⟨?_, ?_⟩
    · unfold arrive.Conn.take_text
      rw [hat, htext]
      simp only [hgt, ↓reduceIte, hdiff, bind_ok, lift]
      dsimp only [skip] at hsk hoffd hfr
      simp only [hsk, ↓reduceIte, hwin', bind_ok, hoffd, lift, hi2, hrm, hi4, hfr]
      have hL := hmid seg.flags hnot
      have hR := hmid seg0.flags hnot0
      dsimp only [cnt] at hL hR
      refine (congrArg (fun x => Std.bind x _) (by simpa only [lift, bind_ok] using hL)).trans ?_
      exact (congrArg (fun x => Std.bind x _) (by simpa only [lift, bind_ok] using hR)).symm
    · intro whole x run
      rw [hrunS] at run
      simp only [Result.ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl⟩ := run
      -- Not `fin_here` for the FIN segment: the whole segment did not end below the edge.
      have hedge_hit : cnt = offd → c.recv.edge.val ≤ nxt1.val := by
        intro hc
        by_contra hlt
        exact hhere ⟨hc, by change nxt1.val < c.recv.edge.val; omega⟩
      refine ⟨fun h => ?_, fun h => Or.inr ?_, fun h _ hlt => ?_, hle''⟩
      · have hc : cnt = offd := of_decide_eq_true h
        have e1 := congrArg UScalar.val hc
        have e2 := hedge_hit hc
        clear h hc hedge_hit hhere hnot hnot0 hrunS hmid hinner
        show nxt'.val = position.val + seg.text.val
        omega
      · have hne : ¬ cnt = offd := of_decide_eq_false h
        have hne' : cnt.val ≠ offd.val := fun hv => hne (UScalar.eq_of_val_eq hv)
        clear h hne hedge_hit hhere hnot hnot0 hrunS hmid hinner
        show nxt'.val = c.recv.edge.val
        have hmin : cnt.val = c.recv.edge.val - c.recv.next.val := by
          rw [hcnt_eq] at hne' ⊢
          rcases Nat.le_total offd.val (c.recv.edge.val - c.recv.next.val) with hle0 | hle0
          · exact absurd (Nat.min_eq_left hle0) hne'
          · exact Nat.min_eq_right hle0
        refine Nat.le_antisymm hle'' ?_
        calc c.recv.edge.val = c.recv.next.val + cnt.val := by
              rw [hmin]; exact (Nat.add_sub_cancel' hnext_le).symm
          _ = nxt1.val := hnxt1_eq.symm
          _ ≤ nxt'.val := hge'
      · -- A FIN segment not taken whole cut by the edge: its FIN is at or past the edge.
        have hne : ¬ cnt = offd := of_decide_eq_false h
        have hne' : cnt.val ≠ offd.val := fun hv => hne (UScalar.eq_of_val_eq hv)
        exact (cut_at_edge_absurd hcnt_eq hne' hoffd_eq hlt hnext_le).elim

end ConnText

end TcpLayerTopCloseArriveTextSpec

#print axioms TcpLayerTopCloseArriveTextSpec.take_text_fin_split
