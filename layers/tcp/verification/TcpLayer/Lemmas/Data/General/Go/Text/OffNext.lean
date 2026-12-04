import TcpLayer.Lemmas.Data.General.Go.Text.Open
/-! # Text off RCV.NXT on a row with a retained FIN (`TcpLayerTopDataGeneralGoTextOffNext`)

An accepted segment without SYN or FIN on a row in ESTABLISHED, FIN-WAIT-1 or
FIN-WAIT-2 that keeps a FIN ahead of RCV.NXT (`KeptFin`), whose text does not
reach RCV.NXT in order: it starts past RCV.NXT, or all of it lies below.
RCV.NXT stays (RFC 9293 section 3.10.7.4, seventh check: "Segments with higher
beginning sequence numbers SHOULD be held for later processing"). The text
held stops below the FIN; a full run table may evict the FIN's run and forget
the FIN with it (RFC 2018 section 8), and the decision's queue then omits it.

* `receiveState_open_off_next`: the log's receive state after such an
  arrival keeps RCV.NXT and keeps the FIN exactly when the queue names it.
* `receive_off_next_kept_fin`: the row after the text stage meets the
  receive-side clauses against the log with the arrival whose queue is the
  row's held positions and its kept FIN, if any.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRunsMem TcpLayerTopDataArriveRfcCore
open TcpLayerTopDataProcPos TcpLayerTopDataProcRfc TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralGoTextSpec
open TcpLayerAcceptable (lifted)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerArrive (ofNat32 lt32_nat)
open TcpLayerTopDataRfcRx (withPrefix_snoc)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoTextOffNext

private theorem eq_of_ofNat_eq_in_window {start edge first second : Nat}
    (span : edge - start ≤ 1073741824) (firstLo : start ≤ first) (firstHi : first < edge)
    (secondLo : start ≤ second) (secondHi : second < edge)
    (same : UInt32.ofNat first = UInt32.ofNat second) : first = second := by
  rcases Nat.le_total first second with order | order
  · have step := ofNat32_sub_toNat order (show second - first < 4294967296 by omega)
    rw [same] at step
    have zero : (UInt32.ofNat second - UInt32.ofNat second).toNat = 0 := by simp
    rw [zero] at step
    omega
  · have step := ofNat32_sub_toNat order (show first - second < 4294967296 by omega)
    rw [same] at step
    have zero : (UInt32.ofNat second - UInt32.ofNat second).toNat = 0 := by simp
    rw [zero] at step
    omega

/-- Text off RCV.NXT does not cover RCV.NXT. -/
private theorem off_next_not_cursor {nxt pos len : Nat} (off : nxt < pos ∨ pos + len ≤ nxt)
    (lo : max pos nxt ≤ nxt) (hi : nxt < pos + len) : False := by
  have := (Nat.max_le.mp lo).1
  omega

/-- A processed arrival that does not move RCV.NXT on a log with a pending FIN
ahead of RCV.NXT: the new receive state keeps RCV.NXT and the arrival's queue,
and keeps the FIN exactly when that queue names it. -/
theorem receiveState_open_off_next (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState) (nxt finish : Nat)
    (taken : r.taken = true) (noFin : r.seg.header.flags.fin = false)
    (establishedAfter : (established a (p ++ [.received r]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (before : receiveState a p = some rs) (next : rs.next = UInt32.ofNat nxt)
    (pending : rs.finDone = false) (marker : rs.fin = some (UInt32.ofNat finish))
    (stillAhead : nxt < finish) (span : finish - nxt < 2147483648)
    (gap : UInt32.ofNat nxt ∉ rs.queued ∧ UInt32.ofNat nxt ∉ receivePositions a p r)
    (keepsEligible : ∀ y ∈ r.d.queued,
      (y ∈ rs.queued ∨ y ∈ receivePositions a p r) ∧
      le32 rs.next y = true ∧ le32 y (UInt32.ofNat finish) = true) :
    ReceiveQueueOk a p r ∧
    receiveState a (p ++ [.received r]) =
      some {
        next := rs.next
        queued := r.d.queued
        fin := (some (UInt32.ofNat finish)).filter (fun f => r.d.queued.contains f)
        finDone := false } ∧
    peerFinSeq a (p ++ [.received r]) = none ∧
    rcvdData a (p ++ [.received r]) = rcvdData a p := by
  let qs := (rs.queued ++ receivePositions a p r).filter
    (fun y => le32 rs.next y && le32 y (UInt32.ofNat finish))
  have stops : UInt32.ofNat nxt ∉ qs := by
    intro member
    rcases List.mem_append.mp (List.mem_filter.mp member).1 with held | added
    · exact gap.1 held
    · exact gap.2 added
  have consumed : consumePositions qs.length rs.next qs = rs.next := by
    rw [next]
    exact (consumePositions_eq_of_prefix qs nxt nxt (Nat.le_refl _) (by omega)
      (fun q lo hi => absurd hi (by omega)) stops).2
  have notDone : lt32 (UInt32.ofNat finish) rs.next = false := by
    have reverse : le32 (UInt32.ofNat finish) (UInt32.ofNat nxt) = false :=
      le32_ofNat_false stillAhead (by omega)
    rw [next]
    apply Bool.eq_false_of_not_eq_true
    intro done
    simp [le32, done] at reverse
  have arrived : receiveArrival a p (some rs) r =
      some {
        next := rs.next
        queued := qs.filter (le32 rs.next)
        fin := some (UInt32.ofNat finish)
        finDone := false } := by
    have positions : (rs.queued ++ receivePositions a p r).filter
        (fun y => le32 rs.next y && le32 y (UInt32.ofNat finish)) = qs := rfl
    unfold receiveArrival
    simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
      pending, noFin, Bool.false_and, marker, positions, establishedAfter, Bool.true_or, consumed,
      Option.any_some, notDone]
  have after : receiveState a (p ++ [.received r]) =
      some {
        next := rs.next
        queued := r.d.queued
        fin := (some (UInt32.ofNat finish)).filter (fun f => r.d.queued.contains f)
        finDone := false } := by
    unfold receiveState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change receiveStep a (receiveState a p) (p, .received r) = _
    rw [before]
    simp only [receiveStep, arrived, Option.map_some, Bool.false_or]
  refine ⟨?_, after, ?_, ?_⟩
  · unfold ReceiveQueueOk
    rw [before, arrived]
    intro y member
    obtain ⟨origin, first, last⟩ := keepsEligible y member
    simp only [qs, List.mem_filter, List.mem_append, Bool.and_eq_true]
    exact ⟨⟨origin, first, last⟩, first⟩
  · unfold peerFinSeq
    rw [after]
    rfl
  · have zero : (rs.next - rs.next).toNat = 0 := by
      change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0
      simp
    unfold rcvdData
    rw [withPrefix_snoc, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    simp only [before, after, pending, Bool.not_false, Bool.true_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, zero, Nat.sub_zero, Nat.add_zero]

#print axioms receiveState_open_off_next

/-- **A processed FIN arrival that does not move RCV.NXT on a log with a pending FIN `K` ahead of
RCV.NXT**: the receive state after keeps RCV.NXT and takes the arrival's queue; its FIN is the
segment's `F` when `F` is offered below `K` and the queue names it (RFC 9293 section 3.10.7.4:
the earliest FIN ends the stream), else `K` when the queue names it, else none. -/
theorem receiveState_open_off_next_fin (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState) (nxt finish : Nat) (F : UInt32)
    (taken : r.taken = true) (withFin : r.seg.header.flags.fin = true)
    (finAt : r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1) = F)
    (establishedAfter : (established a (p ++ [.received r]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (before : receiveState a p = some rs) (next : rs.next = UInt32.ofNat nxt)
    (pending : rs.finDone = false) (marker : rs.fin = some (UInt32.ofNat finish))
    (stillAhead : nxt < finish) (span : finish - nxt < 2147483648)
    (gap : UInt32.ofNat nxt ∉ rs.queued ∧ UInt32.ofNat nxt ∉ receivePositions a p r)
    (offeredAhead : (receivePositions a p r).contains F = true → lt32 F rs.next = false) :
    receiveState a (p ++ [.received r]) =
      some {
        next := rs.next
        queued := r.d.queued
        fin := if ((receivePositions a p r).contains F && lt32 F (UInt32.ofNat finish) &&
            r.d.queued.contains F) = true then some F
          else (some (UInt32.ofNat finish)).filter (fun f => r.d.queued.contains f)
        finDone := false } ∧
    peerFinSeq a (p ++ [.received r]) = none ∧
    rcvdData a (p ++ [.received r]) = rcvdData a p := by
  have consumedAt : ∀ g : UInt32,
      consumePositions ((rs.queued ++ receivePositions a p r).filter
        (fun y => le32 rs.next y && le32 y g)).length rs.next
        ((rs.queued ++ receivePositions a p r).filter (fun y => le32 rs.next y && le32 y g)) =
        rs.next := by
    intro g
    have stops : UInt32.ofNat nxt ∉ (rs.queued ++ receivePositions a p r).filter
        (fun y => le32 rs.next y && le32 y g) := by
      intro member
      rcases List.mem_append.mp (List.mem_filter.mp member).1 with held | added
      · exact gap.1 held
      · exact gap.2 added
    have h := (consumePositions_eq_of_prefix _ nxt nxt (Nat.le_refl _) (by omega)
      (fun q lo hi => absurd hi (by omega)) stops).2
    rw [← next] at h
    exact h
  have notDone : lt32 (UInt32.ofNat finish) rs.next = false := by
    have reverse : le32 (UInt32.ofNat finish) (UInt32.ofNat nxt) = false :=
      le32_ofNat_false stillAhead (by omega)
    rw [next]
    apply Bool.eq_false_of_not_eq_true
    intro done
    simp [le32, done] at reverse
  have aheadK : le32 rs.next (UInt32.ofNat finish) = true := by
    rw [next]; exact le32_ofNat_true stillAhead.le (by omega)
  -- The arrival, by whether `F` is offered below `K` and queued.
  have arrived : ∃ q, receiveArrival a p (some rs) r =
      some {
        next := rs.next
        queued := q
        fin := if ((receivePositions a p r).contains F && lt32 F (UInt32.ofNat finish) &&
            r.d.queued.contains F) = true then some F else some (UInt32.ofNat finish)
        finDone := false } := by
    unfold receiveArrival
    cases hoff : (receivePositions a p r).contains F
    · simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
        pending, withFin, finAt, hoff, Bool.true_and, Bool.false_and, marker, establishedAfter,
        Bool.true_or, consumedAt, Option.any_some, notDone, Bool.and_false, ite_self]
      exact ⟨_, rfl⟩
    · have nd := offeredAhead hoff
      cases hlt : lt32 F (UInt32.ofNat finish)
      · simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
          pending, withFin, finAt, hoff, hlt, Bool.true_and, Bool.false_and, Bool.and_false,
          marker, establishedAfter, Bool.true_or, consumedAt, Option.any_some, notDone,
          bne_self_eq_false, ite_self]
        exact ⟨_, rfl⟩
      · have hne : (some F != some (UInt32.ofNat finish)) = true := by
          apply bne_iff_ne.mpr
          intro he
          rw [Option.some.injEq] at he
          rw [he, TcpLayerArrive.lt32_nat] at hlt
          simp only [decide_eq_true_eq] at hlt
          omega
        cases hq : r.d.queued.contains F
        · simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
            pending, withFin, finAt, hoff, hlt, hq, Bool.true_and, Bool.and_true, Bool.not_false,
            marker, establishedAfter, Bool.true_or, consumedAt, Option.any_some, nd, hne,
            Option.filter_some, aheadK]
          exact ⟨_, rfl⟩
        · simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
            pending, withFin, finAt, hoff, hlt, hq, Bool.true_and, Bool.and_true, Bool.not_true,
            Bool.and_false, marker, establishedAfter, Bool.true_or, consumedAt, Option.any_some, nd]
          exact ⟨_, rfl⟩
  have after : receiveState a (p ++ [.received r]) =
      some {
        next := rs.next
        queued := r.d.queued
        fin := if ((receivePositions a p r).contains F && lt32 F (UInt32.ofNat finish) &&
            r.d.queued.contains F) = true then some F
          else (some (UInt32.ofNat finish)).filter (fun f => r.d.queued.contains f)
        finDone := false } := by
    unfold receiveState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change receiveStep a (receiveState a p) (p, .received r) = _
    rw [before]
    obtain ⟨q, hq⟩ := arrived
    simp only [receiveStep, hq, Option.map_some, Bool.false_or]
    by_cases hc : ((receivePositions a p r).contains F && lt32 F (UInt32.ofNat finish) &&
        r.d.queued.contains F) = true
    · rw [ite_eq_left hc, ite_eq_left hc]
      simp only [Bool.and_eq_true] at hc
      simp only [Option.filter_some, hc.2, ↓reduceIte]
    · rw [ite_eq_right hc, ite_eq_right hc]
  refine ⟨after, ?_, ?_⟩
  · unfold peerFinSeq
    rw [after]
    rfl
  · have zero : (rs.next - rs.next).toNat = 0 := by
      change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0
      simp
    unfold rcvdData
    rw [withPrefix_snoc, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Nat.add_zero]
    simp only [before, after, pending, Bool.not_false, Bool.true_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, zero, Nat.sub_zero, Nat.add_zero]

#print axioms receiveState_open_off_next_fin

/-- The receive-side clauses after the text stage of a segment whose text does
not reach RCV.NXT in order, on a row with a retained FIN: RCV.NXT and the ring
stay, the held text lies below the FIN, and the FIN stays with its run or is
forgotten (`marker`). The decision's queue is the row's held positions and its
kept FIN, if any. -/
theorem receive_off_next_kept_fin {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {a : Agreed} {p : List Event} {dl : Nat} {x : Rx}
    (hseg : SegRel sg x.seg)
    (hdata : ∀ i, i < sg.text.val →
      x.seg.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (noSyn : x.seg.header.flags.syn = false) (noFin : x.seg.header.flags.fin = false)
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
    (marker : final.recv_cold.early_fin = c.recv_cold.early_fin ∨
      final.recv_cold.early_fin = seq.FAR)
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
    ReceiveQueueOk a p x ∧ RcvSyncAt lwE final a (p ++ [.received x]) ∧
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
  -- The FIN the row keeps after the text stage: the same one, or none.
  have keptAfter : keptPeerFin final = some (UInt32.ofNat c.recv_cold.early_fin.val) ∨
      keptPeerFin final = none := by
    unfold keptPeerFin
    split
    · next inside =>
      left
      rcases marker with same | far
      · rw [same]
      · exfalso
        have hk := inside.2.2
        rw [far, edgeSame] at hk
        have : seq.LIMIT.val ≤ seq.FAR.val := by unfold seq.LIMIT seq.FAR; decide
        omega
    · exact Or.inr rfl
  have finishNotHeld : UInt32.ofNat c.recv_cold.early_fin.val ∉ boardSeqs remaining := by
    intro member
    obtain ⟨q, lo, hi, present, same⟩ := mem_boardSeqs_exists newBounds member
    have below := remainingBelow q present
    have equal := eq_of_ofNat_eq_in_window span finishAfter finishInside lo hi same
    omega
  have taken : x.taken = true := by simp [Rx.taken, verdict, action]
  have pos' : lifted c.recv.next.val sg.seq.val = lifted c.recv.next.val x.seg.header.seq.toNat := by
    rw [hseg.seq_toNat]
  have textLen : x.seg.data.length = sg.text.val := hseg.text.symm
  have textBound : x.seg.data.length ≤ 1073741824 := by rw [textLen]; have := hseg.text_le; omega
  have positions := (receivePositions_open_nofin a p x c.recv.next.val c.recv.edge.val peer noSyn
    (Or.inl noFin) rxNext receiveWindow liftable receiveBounds span textBound acks).2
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
      have lo' := lo
      have hi' := (Nat.lt_min.mp hi).1
      rw [← pos'] at lo' hi'
      rw [textLen] at hi'
      exact off_next_not_cursor offNext lo' hi'
  have keepsEligible : ∀ y ∈ x.d.queued,
      (y ∈ rs.queued ∨ y ∈ receivePositions a p x) ∧
      le32 rs.next y = true ∧ le32 y (UInt32.ofNat c.recv_cold.early_fin.val) = true := by
    intro y member
    rw [outputQueue, List.mem_append] at member
    rw [priorNext]
    rcases member with held | finishing
    · obtain ⟨q, lo, hi, present, rfl⟩ := mem_boardSeqs_exists newBounds held
      have below := remainingBelow q present
      refine ⟨?_, le32_ofNat_true lo (by omega), le32_ofNat_true (by omega) (by omega)⟩
      rcases heldFrom q present with old | new
      · exact Or.inl ((queued _).mpr (Or.inl ((mem_boardSeqs_iff oldBounds (by omega) lo hi).mpr old)))
      · refine Or.inr ((positions _).mpr ⟨q, ?_, ?_, rfl⟩)
        · rw [← pos']; exact new.1
        · rw [← pos', textLen]; exact new.2
    · rcases keptAfter with hsome | hnone
      · rw [hsome] at finishing
        simp only [Option.mem_toList, Option.mem_def, Option.some.injEq] at finishing
        subst finishing
        exact ⟨Or.inl ((queued _).mpr (Or.inr priorMarker)),
          le32_ofNat_true finishAfter (by omega), le32_ofNat_true (Nat.le_refl _) (by omega)⟩
      · rw [hnone] at finishing
        cases finishing
  obtain ⟨queueOk, after, peerFin, count⟩ :=
    receiveState_open_off_next a p x rs c.recv.next.val c.recv_cold.early_fin.val taken noFin
      establishedAfter prior priorNext priorPending priorMarker finishAbove (by omega) absent
      keepsEligible
  have finAfter : (some (UInt32.ofNat c.recv_cold.early_fin.val)).filter
      (fun f => x.d.queued.contains f) = keptPeerFin final := by
    rw [outputQueue]
    rcases keptAfter with hsome | hnone
    · rw [hsome]
      simp [List.contains_iff_mem]
    · rw [hnone]
      have notIn : (boardSeqs (boardOf (lwE.view final.early.rows) final.early.len) ++
          (none : Option UInt32).toList).contains (UInt32.ofNat c.recv_cold.early_fin.val) = false := by
        rw [Option.toList_none, List.append_nil]
        exact Bool.eq_false_iff.mpr (fun h => finishNotHeld (List.contains_iff_mem.mp h))
      simp only [Option.filter_some, notIn]
      rfl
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
      false (fin' := keptPeerFin final) (bound := rs.fin)
      verdict action noSyn peer prior priorNext priorPending
      (fun impossible => Bool.false_ne_true impossible |>.elim)
      (by
        rcases keptAfter with hsome | hnone
        · rw [hsome, priorMarker]
        · rw [hnone])
      (fun q lo hi => absurd hi (by omega))
      (fun q lo selected => by
        have below : q < c.recv_cold.early_fin.val := by
          rcases selected with early | present
          · omega
          · exact remainingBelow q present
        have high := below.trans finishInside
        rw [priorMarker]
        change lt32 (UInt32.ofNat q) (UInt32.ofNat c.recv_cold.early_fin.val) = true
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
  refine ⟨queueOk, ?_, ?_, ?_⟩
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
        have e : (some (UInt32.ofNat c.recv_cold.early_fin.val)).filter
            (fun f => x.d.queued.contains f) = some y := by
          rw [finAfter]
          rcases keptAfter with hsome | hnone
          · rw [hsome] at finishing ⊢
            simp only [Option.mem_toList, Option.mem_def, Option.some.injEq] at finishing
            rw [finishing]
          · rw [hnone] at finishing
            cases finishing
        exact e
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

#print axioms receive_off_next_kept_fin

/-- **The held positions of a kept row lie below its FIN** (`KeptFin`, the FIN at the end of a held
run): the log's queue is ordered up to its FIN (`receiveState_queuedInOrder`). -/
theorem kept_board_below {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {c : conn.Conn B E} {a : Agreed} {p : List Event}
    (oldFin : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (span : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (queueHistory : ∀ before r after, p = before ++ .received r :: after → ReceiveQueueOk a before r)
    (sync : RcvSyncAt lwE c a p) (early : RecvEarlyAt lwB lwE c a p)
    (runs : RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (backing : ∃ run ∈ boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val) :
    ∀ q, inBoard (boardOf (lwE.view c.early.rows) c.early.len) q → q < c.recv_cold.early_fin.val := by
  obtain ⟨rs, prior, -, priorDone, priorFin, _, -, -, priorQueue⟩ := sync
  have priorPending : rs.finDone = false := priorDone.trans oldFin
  have priorMarker : rs.fin = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
    rw [priorFin oldFin, keptPeerFin, ite_eq_left ⟨oldFin, kept.1, kept.2⟩]
  have queued := queued_iff_board_or_fin lwB lwE c a p rs prior priorPending priorQueue early
  let board := boardOf (lwE.view c.early.rows) c.early.len
  have oldBounds : ∀ held ∈ board, c.recv.next.val ≤ held.1 ∧ held.2 ≤ c.recv.edge.val :=
    runs.within
  have finishInside : c.recv_cold.early_fin.val < c.recv.edge.val := kept.2
  have finishAfter : c.recv.next.val ≤ c.recv_cold.early_fin.val := kept.1
  have markerUncovered : ¬ inBoard board c.recv_cold.early_fin.val := by
    obtain ⟨run, member, endAt⟩ := backing
    rw [← endAt]
    exact run_end_not_inBoard runs.apart member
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

#print axioms kept_board_below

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
        have : seq.LIMIT.val ≤ seq.FAR.val := by unfold seq.LIMIT seq.FAR; decide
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
