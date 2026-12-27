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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Go.Text.OffNext.ReceiveOffNextKeptFin
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveSnocProcessAfterFin
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveStateQueuedInOrder
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRunsMem TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataProcPos TcpLayerTopDataProcRfc
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralGoTextSpec
open TcpLayerAcceptable (lifted)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerArrive (ofNat32 lt32_nat)
open TcpLayerTopDataRfcRx (withPrefix_snoc)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextOffNext

/-- **`receive_off_next_kept_fin` for a segment carrying a FIN the run does not take**: the FIN's
place is not RCV.NXT; the row keeps the old FIN, none, or the segment's FIN below the old one with
every held position below it (`hold_fin` cut the runs there). -/
theorem receive_off_next_kept_fin_fin {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hseg : SegRel sg x.seg)
    (hdata : ∀ i, i < sg.text.val →
      x.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : x.seg.header.flags.syn = false) (withFin : x.seg.header.flags.fin = true)
    (verdict : x.d.verdict = .accept) (action : x.d.action = .process)
    (rxNext : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (receiveWindow : x.d.rcvWnd = c.recv.edge.val - c.recv.next.val)
    (peer : (peerSyn p).isSome = true)
    (establishedAfter : (established a (p ++ [.received x]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (oldFin : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (liftable : 4294967296 ≤ c.recv.next.val)
    (span : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (edgeBound : c.recv.edge.val < seq.LIMIT.val)
    (queueHistory : ∀ before r after, p = before ++ .received r :: after → ReceiveQueueOk a before r)
    (sync : RcvSyncAt lwE c a p) (buffer : RecvBufAt lwB c a p dl) (early : RecvEarlyAt lwB lwE c a p)
    (runs : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (notAtNext : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    (backing : ∃ run ∈ boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val)
    (offNext : c.recv.next.val < lifted c.recv.next.val sg.seq.val ∨
      lifted c.recv.next.val sg.seq.val + sg.text.val ≤ c.recv.next.val)
    (outputQueue : x.d.queued = boardSeqs (boardOf (lwE.view final.early.rows) final.early.len) ++
      (keptPeerFin final).toList)
    (nextSame : final.recv.next = c.recv.next) (edgeSame : final.recv.edge = c.recv.edge)
    (irsSame : final.recv.irs = c.recv.irs) (finSame : final.recv.fin = c.recv.fin)
    (lenSame : final.recv_buffer.len = c.recv_buffer.len)
    (finalRuns : RunsInv lwE final.early c.recv.next.val c.recv.edge.val)
    (finNotNext : lifted c.recv.next.val sg.seq.val + sg.text.val ≠ c.recv.next.val)
    (marker : final.recv_cold.early_fin = c.recv_cold.early_fin ∨
      final.recv_cold.early_fin = seq.FAR ∨
      (final.recv_cold.early_fin.val = lifted c.recv.next.val sg.seq.val + sg.text.val ∧
        c.recv.next.val < lifted c.recv.next.val sg.seq.val + sg.text.val ∧
        lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv_cold.early_fin.val))
    (belowFin : c.recv.next.val < lifted c.recv.next.val sg.seq.val + sg.text.val →
      lifted c.recv.next.val sg.seq.val + sg.text.val < c.recv_cold.early_fin.val →
      ∀ q, inBoard (boardOf (lwE.view final.early.rows) final.early.len) q →
        q < lifted c.recv.next.val sg.seq.val + sg.text.val)
    (heldFrom : ∀ q, inBoard (boardOf (lwE.view final.early.rows) final.early.len) q →
      inBoard (boardOf (lwE.view c.early.rows) c.early.len) q ∨
        (max (lifted c.recv.next.val sg.seq.val) c.recv.next.val ≤ q ∧
          q < min (lifted c.recv.next.val sg.seq.val + sg.text.val) c.recv.edge.val))
    (heldBelow : ∀ q, inBoard (boardOf (lwE.view final.early.rows) final.early.len) q →
      ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) q → q < c.recv_cold.early_fin.val)
    (oldBytes : ∀ k, k < c.recv_buffer.len.val →
      ringByteAt lwB final.recv_buffer k = ringByteAt lwB c.recv_buffer k)
    (heldBytes : ∀ q, inBoard (boardOf (lwE.view final.early.rows) final.early.len) q →
      ringByteAt lwB final.recv_buffer (final.recv_buffer.len.val + (q - final.recv.next.val)) =
        if inBoard (boardOf (lwE.view c.early.rows) c.early.len) q then
          ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + (q - c.recv.next.val))
        else UInt8.ofNat (bytes.val.getD (sg.at.val + (q - lifted c.recv.next.val sg.seq.val)) 0#u8).val)
    (urgent : final.recv_cold.urgent_signaled = true →
      final.recv_cold.consumed.val = final.recv.irs.val + 1 + dl) :
    RcvSyncAt lwE final a (p ++ [.received x]) ∧
    RecvBufAt lwB final a (p ++ [.received x]) dl ∧ RecvEarlyAt lwB lwE final a (p ++ [.received x]) := by
  obtain ⟨rs, prior, priorNext, priorDone, priorFin, _, acks, remainder, priorQueue⟩ := sync
  have priorPending : rs.finDone = false := priorDone.trans oldFin
  have priorMarker : rs.fin = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
    rw [priorFin oldFin, keptPeerFin, ite_eq_left ⟨oldFin, kept.1, kept.2⟩]
  have queued := queued_iff_board_or_fin lwB lwE c a p rs prior priorPending priorQueue early
  let board := boardOf (lwE.view c.early.rows) c.early.len
  let remaining := boardOf (lwE.view final.early.rows) final.early.len
  have oldBounds : ∀ held ∈ board, c.recv.next.val ≤ held.1 ∧ held.2 ≤ c.recv.edge.val :=
    runs.within
  have newBounds : ∀ held ∈ remaining, c.recv.next.val ≤ held.1 ∧ held.2 ≤ c.recv.edge.val :=
    finalRuns.within
  have finishInside : c.recv_cold.early_fin.val < c.recv.edge.val := kept.2
  have finishAfter : c.recv.next.val ≤ c.recv_cold.early_fin.val := kept.1
  have receiveBounds : c.recv.next.val ≤ c.recv.edge.val := finishAfter.trans finishInside.le
  have markerUncovered : ¬ inBoard board c.recv_cold.early_fin.val := by
    obtain ⟨run, member, endAt⟩ := backing
    rw [← endAt]
    exact run_end_not_inBoard runs.apart member
  have finishAbove : c.recv.next.val < c.recv_cold.early_fin.val := by
    obtain ⟨run, member, endAt⟩ := backing
    have nonempty := TcpLayerTopDataEarlyAbove.apart_lt board runs.apart run member
    have low := (oldBounds run member).1
    omega
  have oldCap : ∀ q, inBoard board q → q < c.recv_cold.early_fin.val := by
    intro q covered
    obtain ⟨run, member, lo, hi⟩ := covered
    have bounds := oldBounds run member
    have low : c.recv.next.val ≤ q := bounds.1.trans lo
    have high : q < c.recv.edge.val := hi.trans_le bounds.2
    have old := (mem_boardSeqs_iff oldBounds (by omega) low high).mpr ⟨run, member, lo, hi⟩
    have queueMember := (queued _).mpr (Or.inl old)
    have ordered := (receiveState_queuedInOrder a p queueHistory rs prior _ queueMember).2 _ priorMarker
    by_contra! tooLate
    rcases Nat.eq_or_lt_of_le tooLate with rfl | beyond
    · exact markerUncovered ⟨run, member, lo, hi⟩
    · rw [le32_ofNat_false beyond (by omega)] at ordered
      exact Bool.false_ne_true ordered
  have remainingBelow : ∀ q, inBoard remaining q → q < c.recv_cold.early_fin.val := by
    intro q present
    by_cases old : inBoard board q
    · exact oldCap q old
    · exact heldBelow q present old
  -- The FIN the row keeps after the text stage: the same one, none, or the segment's below it.
  have keptAfter : keptPeerFin final = some (UInt32.ofNat c.recv_cold.early_fin.val) ∨
      keptPeerFin final = none ∨
      (keptPeerFin final = some (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) ∧
        c.recv.next.val < (lifted c.recv.next.val sg.seq.val + sg.text.val) ∧ (lifted c.recv.next.val sg.seq.val + sg.text.val) < c.recv_cold.early_fin.val) := by
    unfold keptPeerFin
    split
    · next inside =>
      rcases marker with same | far | ⟨at_, lo, hi⟩
      · left; rw [same]
      · exfalso
        have hk := inside.2.2
        rw [far, edgeSame] at hk
        have : seq.LIMIT.val ≤ seq.FAR.val := by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide
        omega
      · right; right; exact ⟨by rw [at_], lo, hi⟩
    · exact Or.inr (Or.inl rfl)
  have finishNotHeld : UInt32.ofNat c.recv_cold.early_fin.val ∉ boardSeqs remaining := by
    intro member
    obtain ⟨q, lo, hi, present, same⟩ := mem_boardSeqs_exists newBounds member
    have below := remainingBelow q present
    have equal := eq_of_ofNat_eq_in_window span finishAfter finishInside lo hi same
    omega
  have finNotHeld : c.recv.next.val < (lifted c.recv.next.val sg.seq.val + sg.text.val) → (lifted c.recv.next.val sg.seq.val + sg.text.val) < c.recv_cold.early_fin.val →
      UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val) ∉ boardSeqs remaining := by
    intro h1 h2 member
    obtain ⟨q, lo, hi, present, same⟩ := mem_boardSeqs_exists newBounds member
    have below := belowFin h1 h2 q present
    have equal := eq_of_ofNat_eq_in_window span h1.le (by omega) lo hi same
    omega
  have taken : x.taken = true := by simp [Rx.taken, verdict, action]
  have pos' : lifted c.recv.next.val sg.seq.val = lifted c.recv.next.val x.seg.header.seq.toNat := by
    rw [hseg.seq_toNat]
  have textLen : x.seg.data.length = sg.text.val := hseg.text.symm
  have textBound : x.seg.data.length ≤ 1073741824 := by rw [textLen]; have := hseg.text_le; omega
  have segLenEq : x.seg.segLen = x.seg.data.length + 1 := by
    simp [Segment.segLen, noSyn, withFin]
  have positions := (receivePositions_open a p x c.recv.next.val c.recv.edge.val peer noSyn
    rxNext receiveWindow liftable receiveBounds span textBound acks).2
  have hpos_mod : UInt32.ofNat (lifted c.recv.next.val x.seg.header.seq.toNat) = x.seg.header.seq :=
    ofNat32_lifted_eq c.recv.next.val x.seg.header.seq liftable
  have finAt : x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1) = UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val) := by
    rw [segLenEq, Nat.add_sub_cancel, ← hpos_mod, ofNat32_add_eq, ← pos', textLen]
  -- The segment's FIN offered: its place is in the window.
  have offeredAt : (receivePositions a p x).contains (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) = true →
      c.recv.next.val ≤ (lifted c.recv.next.val sg.seq.val + sg.text.val) ∧ (lifted c.recv.next.val sg.seq.val + sg.text.val) < c.recv.edge.val := by
    intro h
    obtain ⟨q, lo, hi, same⟩ := (positions _).mp (List.contains_iff_mem.mp h)
    have qLow := Nat.max_le.mp lo
    have qHigh := Nat.lt_min.mp hi
    rw [segLenEq, ← pos', textLen] at qHigh
    rw [← pos'] at qLow
    have e := eq_of_ofNat_eq_in_window (start := lifted c.recv.next.val sg.seq.val)
      (edge := (lifted c.recv.next.val sg.seq.val + sg.text.val) + 1)
      (by have := hseg.text_le; omega) (Nat.le_add_right _ _) (Nat.lt_succ_self _) qLow.1
      (by omega) same
    omega
  have offeredAhead : (receivePositions a p x).contains (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) = true →
      lt32 (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) rs.next = false := by
    intro h
    obtain ⟨lo, hi⟩ := offeredAt h
    rw [priorNext, lt32_nat, ofNat32, ofNat32]
    simp only [decide_eq_false_iff_not]
    omega
  have ltFin : lt32 (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) (UInt32.ofNat c.recv_cold.early_fin.val) = true →
      c.recv.next.val ≤ (lifted c.recv.next.val sg.seq.val + sg.text.val) → (lifted c.recv.next.val sg.seq.val + sg.text.val) < c.recv.edge.val → (lifted c.recv.next.val sg.seq.val + sg.text.val) < c.recv_cold.early_fin.val := by
    intro h lo hi
    rw [lt32_nat, ofNat32, ofNat32] at h
    simp only [decide_eq_true_eq] at h
    omega
  have absent : UInt32.ofNat c.recv.next.val ∉ rs.queued ∧
      UInt32.ofNat c.recv.next.val ∉ receivePositions a p x := by
    constructor
    · intro present
      rcases (queued _).mp present with member | finish
      · exact notAtNext ((mem_boardSeqs_iff oldBounds (by omega) (Nat.le_refl _)
          (finishAfter.trans_lt finishInside)).mp member)
      · rw [priorMarker] at finish
        have equal := eq_of_ofNat_eq_in_window span finishAfter finishInside (Nat.le_refl _)
          (finishAfter.trans_lt finishInside) (Option.some.inj finish)
        omega
    · intro member
      obtain ⟨q, lo, hi, same⟩ := (positions _).mp member
      have qLow := Nat.max_le.mp lo
      have qHigh := Nat.lt_min.mp hi
      have qIsCursor : q = c.recv.next.val :=
        eq_of_ofNat_eq_in_window span qLow.2 qHigh.2 (Nat.le_refl _)
          (finishAfter.trans_lt finishInside) same.symm
      subst qIsCursor
      have lo' := qLow.1
      have hi' := qHigh.1
      rw [segLenEq, ← pos', textLen] at hi'
      rw [← pos'] at lo'
      rcases offNext with h | h
      · omega
      · exact finNotNext (by omega)
  obtain ⟨after, peerFin, count⟩ :=
    receiveState_open_off_next_fin a p x rs c.recv.next.val c.recv_cold.early_fin.val (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val))
      taken withFin finAt establishedAfter prior priorNext priorPending priorMarker finishAbove
      (by omega) absent offeredAhead
  have finAfter : (if ((receivePositions a p x).contains (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) &&
        lt32 (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) (UInt32.ofNat c.recv_cold.early_fin.val) &&
        x.d.queued.contains (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val))) = true then some (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val))
      else (some (UInt32.ofNat c.recv_cold.early_fin.val)).filter (fun f => x.d.queued.contains f)) =
      keptPeerFin final := by
    have notQueued : (keptPeerFin final = some (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) →
          c.recv.next.val < (lifted c.recv.next.val sg.seq.val + sg.text.val) → (lifted c.recv.next.val sg.seq.val + sg.text.val) < c.recv_cold.early_fin.val → False) →
        ¬ ((receivePositions a p x).contains (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) &&
          lt32 (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) (UInt32.ofNat c.recv_cold.early_fin.val) &&
          x.d.queued.contains (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val))) = true := by
      intro hne hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨hoff, hlt⟩, hq⟩ := hc
      obtain ⟨flo, fhi⟩ := offeredAt hoff
      have fk := ltFin hlt flo fhi
      have fn : c.recv.next.val < (lifted c.recv.next.val sg.seq.val + sg.text.val) := by
        rcases Nat.lt_or_eq_of_le flo with h | h
        · exact h
        · exact absurd h.symm finNotNext
      rw [outputQueue, List.contains_iff_mem, List.mem_append] at hq
      rcases hq with held | kept'
      · exact finNotHeld fn fk held
      · exact hne (by simpa using kept') fn fk
    rcases keptAfter with hsome | hnone | ⟨hF, flo, fhi⟩
    · have hne : keptPeerFin final = some (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) →
          c.recv.next.val < (lifted c.recv.next.val sg.seq.val + sg.text.val) → (lifted c.recv.next.val sg.seq.val + sg.text.val) < c.recv_cold.early_fin.val → False := by
        rw [hsome]; intro he fn fk
        have := eq_of_ofNat_eq_in_window span finishAfter finishInside fn.le (by omega)
          (Option.some.inj he)
        omega
      rw [ite_eq_right (notQueued hne), hsome, outputQueue, hsome]
      simp [List.contains_iff_mem]
    · have hne : keptPeerFin final = some (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) →
          c.recv.next.val < (lifted c.recv.next.val sg.seq.val + sg.text.val) → (lifted c.recv.next.val sg.seq.val + sg.text.val) < c.recv_cold.early_fin.val → False := by
        rw [hnone]; intro he; cases he
      rw [ite_eq_right (notQueued hne), hnone]
      have notIn : (boardSeqs (boardOf (lwE.view final.early.rows) final.early.len) ++
          (keptPeerFin final).toList).contains (UInt32.ofNat c.recv_cold.early_fin.val) = false := by
        rw [hnone, Option.toList_none, List.append_nil]
        exact Bool.eq_false_iff.mpr (fun h => finishNotHeld (List.contains_iff_mem.mp h))
      rw [outputQueue]
      simp only [Option.filter_some, notIn]
      rfl
    · have hc : ((receivePositions a p x).contains (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) &&
          lt32 (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) (UInt32.ofNat c.recv_cold.early_fin.val) &&
          x.d.queued.contains (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val))) = true := by
        simp only [Bool.and_eq_true]
        refine ⟨⟨List.contains_iff_mem.mpr ((positions _).mpr ⟨(lifted c.recv.next.val sg.seq.val + sg.text.val), ?_, ?_, rfl⟩), ?_⟩, ?_⟩
        · rw [← pos']; exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, flo.le⟩
        · rw [segLenEq, ← pos', textLen, ← Nat.add_assoc]
          exact Nat.lt_min.mpr ⟨Nat.lt_succ_self _, fhi.trans finishInside⟩
        · rw [lt32_nat, ofNat32, ofNat32]
          simp only [decide_eq_true_eq]
          omega
        · rw [outputQueue, List.contains_iff_mem, List.mem_append, hF]
          exact Or.inr (List.mem_singleton_self _)
      rw [ite_eq_left hc, hF]
  -- The bytes: no octet is delivered; the held ones are the old runs' or the segment's.
  obtain ⟨oldCount, oldCursor, _, oldRing⟩ := buffer
  have cursor : c.recv.next.val = c.recv.irs.val + 1 + rcvdData a p := by
    simpa [oldFin] using oldCursor
  have heldWindow : ∀ q, inBoard remaining q → c.recv.next.val ≤ q ∧ q < c.recv.edge.val :=
    fun q ⟨s, hs, h1, h2⟩ => ⟨Nat.le_trans (newBounds s hs).1 h1,
      Nat.lt_of_lt_of_le h2 (newBounds s hs).2⟩
  have inWire : ∀ q, inBoard remaining q →
      inBoard board q ∨
        (max (lifted c.recv.next.val x.seg.header.seq.toNat) c.recv.next.val ≤ q ∧
         q < min (lifted c.recv.next.val x.seg.header.seq.toNat + x.seg.data.length) c.recv.edge.val) := by
    rw [← pos', textLen]
    exact heldFrom
  obtain ⟨accepted, prefixBytes, -, queuedBytes⟩ :=
    recvOctets_and_acceptedBytes_snoc_process_text_bound a p x rs board remaining
      c.recv.irs.val c.recv.next.val c.recv.next.val c.recv.edge.val
      (fun q => ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + (q - c.recv.next.val)))
      false (fin' := keptPeerFin final)
      (bound := match keptPeerFin final with | some f => some f | none => rs.fin)
      verdict action noSyn peer prior priorNext priorPending
      (fun impossible => Bool.false_ne_true impossible |>.elim)
      rfl
      (fun q lo hi => absurd hi (by omega))
      (fun q lo selected => by
        have present : inBoard remaining q := by
          rcases selected with early | present
          · omega
          · exact present
        have below : q < c.recv_cold.early_fin.val := remainingBelow q present
        rcases keptAfter with hsome | hnone | ⟨hF, flo, fhi⟩
        · rw [hsome]
          change lt32 (UInt32.ofNat q) (UInt32.ofNat c.recv_cold.early_fin.val) = true
          rw [lt32_nat, ofNat32, ofNat32]
          simp only [decide_eq_true_eq]
          omega
        · rw [hnone]
          change (match rs.fin with | none => true | some f => lt32 (UInt32.ofNat q) f) = true
          rw [priorMarker]
          change lt32 (UInt32.ofNat q) (UInt32.ofNat c.recv_cold.early_fin.val) = true
          rw [lt32_nat, ofNat32, ofNat32]
          simp only [decide_eq_true_eq]
          omega
        · have bf := belowFin flo fhi q present
          rw [hF]
          change lt32 (UInt32.ofNat q) (UInt32.ofNat (lifted c.recv.next.val sg.seq.val + sg.text.val)) = true
          rw [lt32_nat, ofNat32, ofNat32]
          simp only [decide_eq_true_eq]
          omega)
      (queue := x.d.queued)
      (by
        rw [after, finAfter, priorNext]
        simp)
      (fun q present => by
        rw [outputQueue]
        exact List.mem_append_left _ ((mem_boardSeqs_iff newBounds (by omega)
          (heldWindow q present).1 (heldWindow q present).2).mpr present))
      (fun q lo hi selected => by
        rw [queued, mem_boardSeqs_iff oldBounds (by omega) lo hi, priorMarker]
        have below : q < c.recv_cold.early_fin.val := by
          rcases selected with early | present
          · omega
          · exact remainingBelow q present
        have distinct : ¬ some (UInt32.ofNat c.recv_cold.early_fin.val) = some (UInt32.ofNat q) := by
          intro same
          have equal := eq_of_ofNat_eq_in_window span finishAfter finishInside lo hi
            (Option.some.inj same)
          omega
        simp [distinct])
      rxNext receiveWindow liftable receiveBounds span textBound acks (Nat.le_refl _) receiveBounds
      (fun q lo hi => absurd hi (by omega)) heldWindow inWire cursor
      (fun q ⟨r, found, lo, hi⟩ => early r found q lo hi)
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨left, right⟩ := sentAcks_advance a p x c.recv.next.val c.recv.next.val c.recv.edge.val
      peer rxNext (Nat.le_refl _) receiveBounds span remainder
    refine ⟨_, after, ?_, by rw [finSame, oldFin], fun _ => finAfter, ?_, ?_, ?_, ?_⟩
    · rw [priorNext, nextSame]
    · simp [peerFin, finSame, oldFin]
    · rw [nextSame, edgeSame]
      exact left
    · rw [nextSame, edgeSame]
      exact right
    · intro y member
      rw [outputQueue, List.mem_append] at member
      rcases member with run | finishing
      · exact Or.inl (exists_of_mem_boardSeqs run)
      · right
        rw [finAfter]
        simpa using finishing
  · refine ⟨by rw [count, oldCount, lenSame], ?_, fun signaled _ => urgent signaled, ?_⟩
    · rw [finSame, oldFin, nextSame, irsSame, count]
      simpa [oldFin] using oldCursor
    · intro k hk
      dsimp only
      rw [lenSame] at hk
      rw [oldBytes k hk, prefixBytes (dl + k) (by omega)]
      exact ⟨(oldRing k hk).1, accepted _ (oldRing k hk).2⟩
  · intro r member q lo hi
    have present : inBoard remaining q := ⟨r, member, lo, hi⟩
    obtain ⟨seen, received⟩ := queuedBytes q present
    dsimp only at seen received ⊢
    rw [heldBytes q present, irsSame]
    by_cases old : inBoard board q
    · have old' : inBoard (boardOf (lwE.view c.early.rows) c.early.len) q := old
      simp only [old, old', ↓reduceIte] at seen received ⊢
      exact ⟨seen, received⟩
    · have old' : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) q := old
      simp only [old, old', ↓reduceIte] at seen received ⊢
      have text := (inWire q present).resolve_left old
      have index : q - lifted c.recv.next.val sg.seq.val < sg.text.val := by
        rw [← pos', textLen] at text
        have := (Nat.max_le.mp text.1).1
        have := (Nat.lt_min.mp text.2).1
        omega
      rw [← hdata _ index, pos']
      exact ⟨seen, received⟩

#print axioms receive_off_next_kept_fin_fin

end TcpLayerTopDataGeneralGoTextOffNext
