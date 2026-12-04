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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Lists.RecvOctetsHeldSubsetQueued
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Proc.Rfc.ReceiveArrivalOpenNofin
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRing
open TcpLayerTopDataRunsMem
open TcpLayerTopDataArriveRfcCore TcpLayerTopDataProcPos

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataProcRfc

open TcpLayerAcceptable (lifted ok_of_spec lift_seq_spec)
open TcpLayerArrive (ofNat32 le32_nat lt32_nat cast_usize_u64)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRfcRx (withPrefix_snoc)

private def acceptedBytesAcc (a : Agreed) (p : List Event) : Nat × List (Nat × UInt8) :=
  (withPrefix p).foldl (fun (acc : Nat × List (Nat × UInt8)) pe =>
    match pe.2 with
    | .received r =>
      let base := acc.1
      let stBefore := receiveState a pe.1
      let stAfter := receiveState a (pe.1 ++ [pe.2])
      let adv := match stBefore, stAfter with
        | some b, some c => (c.next - b.next).toNat - (if !b.finDone && c.finDone then 1 else 0)
        | none, some c => (c.next - (r.seg.header.seq + 1)).toNat - (if c.finDone then 1 else 0)
        | _, none => 0
      let added :=
        if !r.taken then []
        else
          let oldNext := match stBefore with
            | some b => b.next
            | none => r.seg.header.seq + 1
          let finDone := match stBefore with
            | some b => b.finDone
            | none => false
          if finDone then []
          else
            let pos := receivePositions a pe.1 r
            let finBound := match stAfter.bind (·.fin) with
              | some f => some f
              | none => stBefore.bind (·.fin)
            (List.range r.seg.data.length).filterMap fun j =>
              let y := r.seg.firstDataSeq + UInt32.ofNat j
              if pos.contains y && le32 oldNext y &&
                  (match finBound with | none => true | some f => lt32 y f) then
                some (base + (y - oldNext).toNat, r.seg.data.getD j 0)
              else none
      (base + adv, acc.2 ++ added)
    | _ => acc) (0, [])

theorem acceptedBytes_fst_eq_rcvdData (a : Agreed) (p : List Event) :
    (acceptedBytesAcc a p).1 = rcvdData a p := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs e ih =>
    unfold acceptedBytesAcc rcvdData
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    cases e with
    | received r =>
      dsimp only
      change (acceptedBytesAcc a xs).1 + _ = rcvdData a xs + (_ + 0)
      rw [ih, Nat.add_zero]
      cases receiveState a xs <;> cases receiveState a (xs ++ [.received r]) <;> rfl
    | sent _ | closed _ _ | cwndReduced _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closeRequested _ =>
      dsimp only
      change (acceptedBytesAcc a xs).1 = rcvdData a xs + (0 + 0)
      rw [ih, Nat.add_zero]

theorem receiveArrival_queuedInOrder (a : Agreed) (p : List Event)
    (st : Option ReceiveState) (r : Rx) (out : ReceiveState)
    (wasOrdered : ∀ rs, st = some rs → queuedInOrder rs)
    (arrived : receiveArrival a p st r = some out) :
    queuedInOrder out := by
  by_cases taken : r.taken = true
  · unfold receiveArrival at arrived
    simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at arrived
    let old := st.getD { next := r.seg.header.seq + 1, queued := [], fin := none, finDone := false }
    change (if old.finDone then some old else _) = some out at arrived
    have ordered : queuedInOrder old := by
      cases state : st with
      | none =>
        intro y member
        simp [old, state] at member
      | some rs =>
        simpa only [old, state, Option.getD_some] using wasOrdered rs state
    by_cases done : old.finDone = true
    · rw [ite_eq_left done] at arrived
      obtain rfl := Option.some.inj arrived
      exact ordered
    · rw [ite_eq_right done] at arrived
      let added := receivePositions a p r
      let position := r.seg.header.seq + UInt32.ofNat (r.seg.segLen - 1)
      let offers := r.seg.header.flags.fin && added.contains position
      let candidate := if offers then
        match old.fin with
        | some f => some (if lt32 position f then position else f)
        | none => some position
        else old.fin
      let eligible (fin : Option UInt32) (positions : List UInt32) :=
        (old.queued ++ positions).filter fun y =>
          le32 old.next y && (match fin with | none => true | some f => le32 y f)
      let queue := eligible candidate added
      let next := if (established a (p ++ [.received r]) ||
          ((peerSyn p).isSome && (ourFinSeq p).isSome)) then
        consumePositions queue.length old.next queue else old.next
      let finished := candidate.any (fun f => lt32 f next)
      let discard := offers && (candidate != old.fin) && !finished && !r.d.queued.contains position
      change some ({
        next := next
        queued := if discard then (eligible old.fin (added.filter (· != position))).filter (le32 next)
          else queue.filter (le32 next)
        fin := if discard then old.fin.filter (le32 next) else candidate
        finDone := finished } : ReceiveState) = some out at arrived
      obtain rfl := Option.some.inj arrived
      intro y member
      by_cases drops : discard = true
      · simp only [drops, ↓reduceIte, eligible, List.mem_filter] at member
        refine ⟨member.2, fun f finish => ?_⟩
        simp only [drops, ↓reduceIte, Option.filter_eq_some_iff] at finish
        have cap := ((Bool.and_eq_true _ _).mp member.1.2).2
        rw [finish.1] at cap
        exact cap
      · simp only [drops, Bool.false_eq_true, ↓reduceIte, queue, eligible, List.mem_filter] at member
        refine ⟨member.2, fun f finish => ?_⟩
        simp only [drops, Bool.false_eq_true, ↓reduceIte] at finish
        have cap := ((Bool.and_eq_true _ _).mp member.1.2).2
        rw [finish] at cap
        exact cap
  · have untaken := Bool.eq_false_of_not_eq_true taken
    rw [receiveArrival, untaken] at arrived
    exact wasOrdered out (by simpa using arrived)

/-- A processed arrival with no new receive positions leaves the pending
queue, including its FIN, in place when nothing reaches RCV.NXT: the new
state is the old one with the arrival's queue, which holds the same
positions. -/
theorem receiveState_open_keeps_pending_fin (a : Agreed) (p : List Event) (r : Rx)
    (rs : ReceiveState)
    (before : receiveState a p = some rs) (pending : rs.finDone = false)
    (taken : r.taken = true) (noFin : r.seg.header.flags.fin = false)
    (nothing : receivePositions a p r = [])
    (gap : rs.next ∉ rs.queued)
    (eligible : ∀ y ∈ rs.queued, (le32 rs.next y &&
      match rs.fin with | none => true | some f => le32 y f) = true)
    (finAhead : rs.fin.any (fun f => lt32 f rs.next) = false)
    (keepsQueue : ∀ y, y ∈ r.d.queued ↔ y ∈ rs.queued) :
    ReceiveQueueOk a p r ∧ receiveState a (p ++ [.received r]) = some { rs with queued := r.d.queued } := by
  have filterFront : rs.queued.filter (le32 rs.next) = rs.queued :=
    List.filter_eq_self.mpr fun y member => ((Bool.and_eq_true _ _).mp (eligible y member)).1
  have filterBoth : (rs.queued.filter fun y => le32 rs.next y &&
      match rs.fin with | none => true | some f => le32 y f) = rs.queued :=
    List.filter_eq_self.mpr eligible
  have consumed : consumePositions rs.queued.length rs.next rs.queued = rs.next := by
    have absent : rs.queued.contains rs.next = false := by simpa using gap
    cases rs.queued.length <;> simp only [consumePositions, absent, Bool.false_eq_true, ↓reduceIte]
  have unchanged : (if (established a (p ++ [.received r]) ||
          ((peerSyn p).isSome && (ourFinSeq p).isSome)) then
      consumePositions rs.queued.length rs.next rs.queued else rs.next) = rs.next := by
    rw [consumed, ite_self]
  have arrival : receiveArrival a p (some rs) r = some rs := by
    clear keepsQueue
    unfold receiveArrival
    simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
      pending, noFin, Bool.false_and, nothing, List.append_nil]
    let queue := rs.queued.filter fun y => le32 rs.next y &&
      match rs.fin with | none => true | some f => le32 y f
    let next := if (established a (p ++ [.received r]) ||
          ((peerSyn p).isSome && (ourFinSeq p).isSome)) then
      consumePositions queue.length rs.next queue else rs.next
    change some ({
      next := next
      queued := queue.filter (le32 next)
      fin := rs.fin
      finDone := rs.fin.any (fun f => lt32 f next) } : ReceiveState) = some rs
    have queueEq : queue = rs.queued := filterBoth
    have nextEq : next = rs.next := by unfold next; rw [queueEq, unchanged]
    rw [nextEq, queueEq, finAhead, filterFront]
    cases rs
    simp_all
  have finKept : (rs.fin.filter fun f => rs.finDone || r.d.queued.contains f) = rs.fin := by
    cases fin : rs.fin with
    | none => rfl
    | some f =>
      have present := receiveState_fin_contained a p rs before f fin
      rw [pending] at present
      have held : rs.queued.contains f = true := present.resolve_left (by decide)
      simp [pending, (keepsQueue f).mpr (List.contains_iff_mem.mp held)]
  refine ⟨?_, ?_⟩
  · unfold ReceiveQueueOk
    rw [before, arrival]
    exact fun y member => (keepsQueue y).mp member
  · unfold receiveState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change receiveStep a (receiveState a p) (p, .received r) = _
    simp only [before, receiveStep, arrival, Option.map_some, finKept]

#print axioms receiveState_open_keeps_pending_fin

private theorem list_lookup_append {α β : Type} [BEq α] (l1 l2 : List (α × β)) (k : α) :
    (l1 ++ l2).lookup k = match l1.lookup k with | some v => some v | none => l2.lookup k := by
  induction l1 with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨a, b⟩
    simp only [List.cons_append, List.lookup_cons]
    cases (k == a) <;> simp [ih]

/-- The receive octets and accepted bytes after a processed open-row
arrival that moves RCV.NXT from `nxt` to `nxt'` (and over a FIN at `nxt'`
when `completed`), with the receive state after it `fin'`, and `bound` the
FIN the accepted octets stop at: `fin'`, or the old FIN marker when the
arrival's queue dropped it (RFC 2018 section 8). The segment may carry a
FIN: its place has no octet. -/
theorem recvOctets_and_acceptedBytes_snoc_process_text_bound
    (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (b0 b1 : Board) (irs nxt nxt' edge : Nat) (oldByte : Nat → UInt8) (completed : Bool)
    {fin' : Option UInt32}
    (hverd : r.d.verdict = .accept)
    (hact : r.d.action = .process)
    (hnosyn : r.seg.header.flags.syn = false)
    (hpeer : (peerSyn p).isSome = true)
    (hrs : receiveState a p = some rs)
    (hrn : rs.next = UInt32.ofNat nxt)
    (hrfd : rs.finDone = false)
    (hrfin : completed = true → fin' = some (UInt32.ofNat nxt'))
    {bound : Option UInt32}
    (hbound : (match (generalizing := false) fin' with
        | some f => some f | none => rs.fin) = bound)
    (beforeFin : ∀ q, nxt ≤ q → q < nxt' →
      (match (generalizing := false) fin' with
        | none => true | some f => lt32 (UInt32.ofNat q) f) = true)
    (beforeBound : ∀ q, nxt ≤ q → (q < nxt' ∨ inBoard b1 q) →
      (match (generalizing := false) bound with
        | none => true | some f => lt32 (UInt32.ofNat q) f) = true)
    {queue : List UInt32}
    (hrs' : receiveState a (p ++ [.received r]) = some
      { next := UInt32.ofNat (nxt' + if completed then 1 else 0),
        queued := queue, fin := fin', finDone := completed })
    (queuedBytes : ∀ q, inBoard b1 q → UInt32.ofNat q ∈ queue)
    (hq0 : ∀ q, nxt ≤ q → q < edge → (q < nxt' ∨ inBoard b1 q) →
      (UInt32.ofNat q ∈ rs.queued ↔ inBoard b0 q))
    (hnxt : r.d.rcvNxt = UInt32.ofNat nxt)
    (hwnd : r.d.rcvWnd = edge - nxt)
    (hnxt_ge : 4294967296 ≤ nxt)
    (hle : nxt ≤ edge)
    (hspan : edge - nxt ≤ 1073741824)
    (hdlen : r.seg.data.length ≤ 1073741824)
    (hsa : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true)
    (hnxt'_ge : nxt ≤ nxt') (hnxt'_le : nxt' ≤ edge)
    (hcov : ∀ q, nxt ≤ q → q < nxt' →
      inBoard b0 q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (hb1_win : ∀ q, inBoard b1 q → nxt' ≤ q ∧ q < edge)
    (hb1_sub : ∀ q, inBoard b1 q →
      inBoard b0 q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (hrcvd_eq : nxt = irs + 1 + rcvdData a p)
    (hprev_held : ∀ q, inBoard b0 q →
      (recvOctets a p).held.lookup (UInt32.ofNat q) = some (oldByte q) ∧
      (q - (irs + 1), oldByte q) ∈ acceptedBytes a p) :
    let pos := lifted nxt r.seg.header.seq.toNat
    let byteAt := fun q => if inBoard b0 q then oldByte q else r.seg.data.getD (q - pos) 0
    (∀ x ∈ acceptedBytes a p, x ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ k, k < rcvdData a p → (peerOctets a (p ++ [.received r]))[k]? = (peerOctets a p)[k]?) ∧
    (∀ k, k < nxt' - nxt →
      (peerOctets a (p ++ [.received r]))[rcvdData a p + k]? = some (some (byteAt (nxt + k))) ∧
      (rcvdData a p + k, byteAt (nxt + k)) ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ q, inBoard b1 q →
      (recvOctets a (p ++ [.received r])).held.lookup (UInt32.ofNat q) = some (byteAt q) ∧
      (q - (irs + 1), byteAt q) ∈ acceptedBytes a (p ++ [.received r])) := by
  dsimp only
  have htak : r.taken = true := by unfold Rx.taken; rw [hverd, hact]; rfl
  have hpos_res := receivePositions_open a p r nxt edge hpeer hnosyn hnxt hwnd
    hnxt_ge hle hspan hdlen hsa
  have hseglen : r.seg.data.length ≤ r.seg.segLen := by
    cases hfn : r.seg.header.flags.fin <;> simp [Segment.segLen, hnosyn, hfn]
  have hpos_nd := hpos_res.1
  have hpos_mem := hpos_res.2
  have hpos_mod : UInt32.ofNat (lifted nxt r.seg.header.seq.toNat) = r.seg.header.seq :=
    ofNat32_lifted_eq nxt r.seg.header.seq hnxt_ge
  generalize lifted nxt r.seg.header.seq.toNat = pos at hpos_mem hpos_mod hcov hb1_sub ⊢
  set byteAt := fun q => if inBoard b0 q then oldByte q else r.seg.data.getD (q - pos) 0
  have hfirst_seq : r.seg.firstDataSeq = r.seg.header.seq := by
    unfold Segment.firstDataSeq; simp [hnosyn]
  -- Characterize `fresh` and `held_mid = (recvOctets a p).held ++ fresh`:
  set fresh := (receivePositions a p r).filterMap fun y =>
    if le32 rs.next y && !rs.queued.contains y then (octetAt r.seg y).map (y, ·) else none
  have hfresh_nd : (fresh.map Prod.fst).Nodup := by
    have hsub : ∀ (l : List UInt32), l.Nodup →
        ((l.filterMap fun y => if le32 rs.next y && !rs.queued.contains y then (octetAt r.seg y).map (y, ·) else none).map Prod.fst).Nodup := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons hd tl ih =>
        intro hnd
        have hnd' := List.nodup_cons.mp hnd
        by_cases hc : (le32 rs.next hd && !rs.queued.contains hd) = true
        · simp only [List.filterMap_cons, hc, ↓reduceIte]
          cases ho : octetAt r.seg hd with
          | none => simp only [Option.map_none]; exact ih hnd'.2
          | some b =>
            simp only [Option.map_some, List.map_cons, List.nodup_cons]
            refine ⟨?_, ih hnd'.2⟩
            intro hmem
            rw [List.mem_map] at hmem
            obtain ⟨⟨y', b'⟩, hy', heq⟩ := hmem
            dsimp only at heq; subst heq
            rw [List.mem_filterMap] at hy'
            obtain ⟨z, hz, hz_eq⟩ := hy'
            split at hz_eq
            · cases hz_o : octetAt r.seg z with
              | none => simp [hz_o] at hz_eq
              | some bz =>
                simp only [hz_o, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hz_eq
                exact hnd'.1 (hz_eq.1 ▸ hz)
            · cases hz_eq
        · simp only [List.filterMap_cons, hc, Bool.false_eq_true, ↓reduceIte]
          exact ih hnd'.2
    exact hsub _ hpos_nd
  have hheld_mid_lookup : ∀ q, nxt ≤ q → q < edge →
      (q < nxt' ∨ inBoard b1 q) →
      (inBoard b0 q ∨ (max pos nxt ≤ q ∧ q < min (pos + r.seg.data.length) edge)) →
      ((recvOctets a p).held ++ fresh).lookup (UInt32.ofNat q) = some (byteAt q) := by as_aux_lemma =>
    intro q hq1 hq2 scope hdisj
    rw [list_lookup_append]
    by_cases hin0 : inBoard b0 q
    · have hl := (hprev_held q hin0).1
      rw [hl]
      simp [byteAt, hin0]
    · obtain ⟨hacc1, hacc2⟩ : max pos nxt ≤ q ∧ q < min (pos + r.seg.data.length) edge := by
        rcases hdisj with h0 | h1
        · exact absurd h0 hin0
        · exact h1
      have hacc1' := Nat.max_le.mp hacc1
      have hacc2' := Nat.lt_min.mp hacc2
      have hnot_q0 : UInt32.ofNat q ∉ rs.queued := by
        exact fun mem => hin0 ((hq0 q hq1 hq2 scope).mp mem)
      have hold_none : (recvOctets a p).held.lookup (UInt32.ofNat q) = none := by
        apply list_lookup_none_of_not_mem
        intro x hx heq
        have hmem_q : x.1 ∈ rs.queued := by
          simpa [List.contains_eq_mem] using recvOctets_held_subset_queued a p rs hrs x hx
        exact hnot_q0 (heq ▸ hmem_q)
      rw [hold_none]
      have hmem_fresh : (UInt32.ofNat q, r.seg.data.getD (q - pos) 0) ∈ fresh := by
        rw [List.mem_filterMap]
        refine ⟨UInt32.ofNat q, (hpos_mem _).mpr
          ⟨q, hacc1, Nat.lt_min.mpr ⟨by have := hacc2'.1; omega, hacc2'.2⟩, rfl⟩, ?_⟩
        have hle_t : le32 rs.next (UInt32.ofNat q) = true := by rw [hrn]; exact le32_ofNat_true hq1 (by omega)
        have hnc : rs.queued.contains (UInt32.ofNat q) = false := by
          simp [List.contains_eq_mem, hnot_q0]
        simp only [hle_t, hnc, Bool.not_false, Bool.and_self, ↓reduceIte]
        have hoct : octetAt r.seg (UInt32.ofNat q) = some (r.seg.data.getD (q - pos) 0) := by
          unfold octetAt
          have hq_sub_lt : q - pos < r.seg.data.length := by have := hacc1'.1; have := hacc2'.1; omega
          rw [hfirst_seq, ← hpos_mod, ofNat32_sub_toNat hacc1'.1 (by omega)]
          rw [List.getElem?_eq_getElem hq_sub_lt, List.getD_eq_getElem _ _ hq_sub_lt]
        simp [hoct]
      have hl_f := list_lookup_of_mem_of_nodup fresh (UInt32.ofNat q) (r.seg.data.getD (q - pos) 0) hfresh_nd hmem_fresh
      rw [hl_f]; simp [byteAt, hin0]
  -- Unfold `recvOctets` and `acceptedBytes` at `p ++ [.received r]`:
  have hro_snoc : recvOctets a (p ++ [.received r]) =
      ⟨((recvOctets a p).held ++ fresh).filter (fun h => queue.contains h.1),
       (recvOctets a p).stream ++
         (List.range (nxt' - nxt)).map (fun k => ((recvOctets a p).held ++ fresh).lookup (UInt32.ofNat (nxt + k)))⟩ := by as_aux_lemma =>
    have step : recvOctets a (p ++ [.received r]) =
        recvOctetStep a (recvOctets a p) (p, .received r) := by
      unfold recvOctets
      rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [step]
    simp only [recvOctetStep, hrs', hrs, Option.getD_some, htak, hrfd, Bool.not_false,
      Bool.and_self, ↓reduceIte, hrn]
    have hfresh_eq : List.filterMap
        (fun x => if (le32 (UInt32.ofNat nxt) x && !rs.queued.contains x) = true then
            Option.map (fun x_1 => (x, x_1)) (octetAt r.seg x) else none)
        (receivePositions a p r) = fresh := by
      dsimp only [fresh]; rw [hrn]
    rw [hfresh_eq]
    simp only [RecvOctets.mk.injEq]
    refine ⟨trivial, congrArg (fun tail => (recvOctets a p).stream ++ tail) ?_⟩
    refine receiveTextLookupPrefix nxt nxt' completed fin'
      (fun y => ((recvOctets a p).held ++ fresh).lookup y) hnxt'_ge (by omega) ?_ hrfin
    intro q lo hi equals
    have before := beforeFin q lo hi
    rw [equals] at before
    change lt32 (UInt32.ofNat q) (UInt32.ofNat q) = true at before
    rw [TcpProtoSpec.SendStream.lt32_self] at before
    cases before
  have hab_step : acceptedBytes a (p ++ [.received r]) =
      acceptedBytes a p ++
        (List.range r.seg.data.length).filterMap (fun j =>
          let y := r.seg.firstDataSeq + UInt32.ofNat j
          if (receivePositions a p r).contains y && le32 rs.next y &&
              (match (generalizing := false) bound with | none => true | some f => lt32 y f) then
            some (rcvdData a p + (y - rs.next).toNat, r.seg.data.getD j 0)
          else none) := by as_aux_lemma =>
    have hacc_eq : ∀ q_ev, acceptedBytes a q_ev = (acceptedBytesAcc a q_ev).2 := fun _ => rfl
    rw [hacc_eq, hacc_eq]
    unfold acceptedBytesAcc
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (acceptedBytesAcc a p).2 ++
        (if !r.taken then []
         else
           let oldNext := match receiveState a p with | some b => b.next | none => r.seg.header.seq + 1
           let finDone := match receiveState a p with | some b => b.finDone | none => false
           if finDone then []
           else
             let pos := receivePositions a p r
             let finBound := match (receiveState a (p ++ [.received r])).bind (·.fin) with
               | some f => some f
               | none => (receiveState a p).bind (·.fin)
             (List.range r.seg.data.length).filterMap fun j =>
               let y := r.seg.firstDataSeq + UInt32.ofNat j
               if pos.contains y && le32 oldNext y &&
                   (match finBound with | none => true | some f => lt32 y f) then
                 some ((acceptedBytesAcc a p).1 + (y - oldNext).toNat, r.seg.data.getD j 0)
               else none) = (acceptedBytesAcc a p).2 ++ _
    rw [hrs, hrs', acceptedBytes_fst_eq_rcvdData]
    simp only [htak, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hrfd, Option.bind_some]
    rw [hbound]
  have hab_mono : ∀ x ∈ acceptedBytes a p, x ∈ acceptedBytes a (p ++ [.received r]) := by
    intro x hx; rw [hab_step]; exact List.mem_append_left _ hx
  have hab_byteAt : ∀ q, nxt ≤ q → q < edge →
      (q < nxt' ∨ inBoard b1 q) →
      (inBoard b0 q ∨ (max pos nxt ≤ q ∧ q < min (pos + r.seg.data.length) edge)) →
      (q - (irs + 1), byteAt q) ∈ acceptedBytes a (p ++ [.received r]) := by as_aux_lemma =>
    intro q hq1 hq2 scope hdisj
    by_cases hin0 : inBoard b0 q
    · simp only [byteAt, hin0, ↓reduceIte]
      exact hab_mono _ (hprev_held q hin0).2
    · obtain ⟨hacc1, hacc2⟩ : max pos nxt ≤ q ∧ q < min (pos + r.seg.data.length) edge := by
        rcases hdisj with h0 | h1
        · exact absurd h0 hin0
        · exact h1
      have hacc1' := Nat.max_le.mp hacc1
      have hacc2' := Nat.lt_min.mp hacc2
      simp only [byteAt, hin0, ↓reduceIte]
      rw [hab_step]
      apply List.mem_append_right
      rw [List.mem_filterMap]
      have hq_sub_lt : q - pos < r.seg.data.length := by have := hacc1'.1; have := hacc2'.1; omega
      refine ⟨q - pos, List.mem_range.mpr hq_sub_lt, ?_⟩
      have hy_eq : r.seg.firstDataSeq + UInt32.ofNat (q - pos) = UInt32.ofNat q := by
        rw [hfirst_seq, ← hpos_mod, ofNat32_add_eq]; congr 1; have := hacc1'.1; omega
      have hcon_pos : (receivePositions a p r).contains (UInt32.ofNat q) = true := by
        rw [List.contains_eq_mem, decide_eq_true_eq]
        exact (hpos_mem _).mpr ⟨q, hacc1, Nat.lt_min.mpr ⟨by have := hacc2'.1; omega, hacc2'.2⟩, rfl⟩
      have hle_t : le32 (UInt32.ofNat nxt) (UInt32.ofNat q) = true := le32_ofNat_true hq1 (by omega)
      have belowFin := beforeBound q hq1 scope
      simp only [hy_eq, hcon_pos, hrn, hle_t, belowFin, Bool.and_self, ↓reduceIte,
        ofNat32_sub_toNat hq1 (by omega), Option.some.injEq, Prod.mk.injEq, and_true]
      show rcvdData a p + (q - nxt) = q - (irs + 1)
      rw [hrcvd_eq] at hq1 ⊢
      omega
  have hplen : (recvOctets a p).stream.length = rcvdData a p := peerOctets_length_eq_rcvdData a p
  refine ⟨hab_mono, ?_, ?_, ?_⟩
  · intro k hk
    unfold peerOctets
    rw [hro_snoc]; dsimp only
    rw [List.getElem?_append_left (by omega)]
  · intro k hk
    refine ⟨?_, ?_⟩
    · unfold peerOctets
      rw [hro_snoc]; dsimp only
      rw [List.getElem?_append_right (by omega), hplen, Nat.add_sub_cancel_left]
      have hget : ((List.range (nxt' - nxt)).map (fun k => ((recvOctets a p).held ++ fresh).lookup (UInt32.ofNat (nxt + k))))[k]? =
          some (((recvOctets a p).held ++ fresh).lookup (UInt32.ofNat (nxt + k))) := by
        simp [hk]
      rw [hget, hheld_mid_lookup (nxt + k) (by omega) (by omega) (Or.inl (by omega)) (hcov (nxt + k) (by omega) (by omega))]
    · have hidx : rcvdData a p + k = (nxt + k) - (irs + 1) := by omega
      rw [hidx]
      exact hab_byteAt (nxt + k) (by omega) (by omega) (Or.inl (by omega)) (hcov (nxt + k) (by omega) (by omega))
  · intro q hq_in1
    obtain ⟨seg, hseg_mem, hs1, hs2⟩ := hq_in1
    have hbd := hb1_win q ⟨seg, hseg_mem, hs1, hs2⟩
    have hq_sub := hb1_sub q ⟨seg, hseg_mem, hs1, hs2⟩
    refine ⟨?_, hab_byteAt q (by omega) (by omega) (Or.inr ⟨seg, hseg_mem, hs1, hs2⟩) hq_sub⟩
    rw [hro_snoc]; dsimp only
    have hcon1 : queue.contains (UInt32.ofNat q) = true :=
      List.contains_iff_mem.mpr (queuedBytes q ⟨seg, hseg_mem, hs1, hs2⟩)
    rw [list_lookup_filter_of_pred _ (fun x => queue.contains x) (UInt32.ofNat q) hcon1]
    exact hheld_mid_lookup q (by omega) (by omega) (Or.inr ⟨seg, hseg_mem, hs1, hs2⟩) hq_sub

/-- `recvOctets_and_acceptedBytes_snoc_process_text_bound` when the receive
state after the arrival keeps its FIN marker (`hfinKeep`: a FIN marker is
never dropped here). -/
theorem recvOctets_and_acceptedBytes_snoc_process_text
    (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (b0 b1 : Board) (irs nxt nxt' edge : Nat) (oldByte : Nat → UInt8) (completed : Bool)
    {fin' : Option UInt32}
    (hverd : r.d.verdict = .accept)
    (hact : r.d.action = .process)
    (hnosyn : r.seg.header.flags.syn = false)
    (hpeer : (peerSyn p).isSome = true)
    (hrs : receiveState a p = some rs)
    (hrn : rs.next = UInt32.ofNat nxt)
    (hrfd : rs.finDone = false)
    (hrfin : completed = true → fin' = some (UInt32.ofNat nxt'))
    (hfinKeep : fin' = none → rs.fin = none)
    (beforeFin : ∀ q, nxt ≤ q → (q < nxt' ∨ inBoard b1 q) →
      (match (generalizing := false) fin' with
        | none => true | some f => lt32 (UInt32.ofNat q) f) = true)
    {queue : List UInt32}
    (hrs' : receiveState a (p ++ [.received r]) = some
      { next := UInt32.ofNat (nxt' + if completed then 1 else 0),
        queued := queue, fin := fin', finDone := completed })
    (queuedBytes : ∀ q, inBoard b1 q → UInt32.ofNat q ∈ queue)
    (hq0 : ∀ q, nxt ≤ q → q < edge → (q < nxt' ∨ inBoard b1 q) →
      (UInt32.ofNat q ∈ rs.queued ↔ inBoard b0 q))
    (hnxt : r.d.rcvNxt = UInt32.ofNat nxt)
    (hwnd : r.d.rcvWnd = edge - nxt)
    (hnxt_ge : 4294967296 ≤ nxt)
    (hle : nxt ≤ edge)
    (hspan : edge - nxt ≤ 1073741824)
    (hdlen : r.seg.data.length ≤ 1073741824)
    (hsa : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true)
    (hnxt'_ge : nxt ≤ nxt') (hnxt'_le : nxt' ≤ edge)
    (hcov : ∀ q, nxt ≤ q → q < nxt' →
      inBoard b0 q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (hb1_win : ∀ q, inBoard b1 q → nxt' ≤ q ∧ q < edge)
    (hb1_sub : ∀ q, inBoard b1 q →
      inBoard b0 q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (hrcvd_eq : nxt = irs + 1 + rcvdData a p)
    (hprev_held : ∀ q, inBoard b0 q →
      (recvOctets a p).held.lookup (UInt32.ofNat q) = some (oldByte q) ∧
      (q - (irs + 1), oldByte q) ∈ acceptedBytes a p) :
    let pos := lifted nxt r.seg.header.seq.toNat
    let byteAt := fun q => if inBoard b0 q then oldByte q else r.seg.data.getD (q - pos) 0
    (∀ x ∈ acceptedBytes a p, x ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ k, k < rcvdData a p → (peerOctets a (p ++ [.received r]))[k]? = (peerOctets a p)[k]?) ∧
    (∀ k, k < nxt' - nxt →
      (peerOctets a (p ++ [.received r]))[rcvdData a p + k]? = some (some (byteAt (nxt + k))) ∧
      (rcvdData a p + k, byteAt (nxt + k)) ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ q, inBoard b1 q →
      (recvOctets a (p ++ [.received r])).held.lookup (UInt32.ofNat q) = some (byteAt q) ∧
      (q - (irs + 1), byteAt q) ∈ acceptedBytes a (p ++ [.received r])) := by
  have hbound : (match (generalizing := false) fin' with
      | some f => some f | none => rs.fin) = fin' := by
    cases fin' with
    | some _ => rfl
    | none => exact hfinKeep rfl
  exact recvOctets_and_acceptedBytes_snoc_process_text_bound a p r rs b0 b1 irs nxt nxt' edge oldByte
    completed hverd hact hnosyn hpeer hrs hrn hrfd hrfin hbound
    (fun q lo hi => beforeFin q lo (.inl hi)) beforeFin hrs' queuedBytes hq0 hnxt hwnd hnxt_ge hle
    hspan hdlen hsa hnxt'_ge hnxt'_le hcov hb1_win hb1_sub hrcvd_eq hprev_held

theorem recvOctets_and_acceptedBytes_snoc_process_nofin
    (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (b0 b1 : Board) (irs nxt nxt' edge : Nat) (oldByte : Nat → UInt8)
    (hverd : r.d.verdict = .accept)
    (hact : r.d.action = .process)
    (hnosyn : r.seg.header.flags.syn = false)
    (hnoOffer : FinNotOffered r nxt edge)
    (hpeer : (peerSyn p).isSome = true)
    (hest : (established a (p ++ [.received r]) || ((peerSyn p).isSome && (ourFinSeq p).isSome)) = true)
    (hrs : receiveState a p = some rs)
    (hrn : rs.next = UInt32.ofNat nxt)
    (hrfd : rs.finDone = false)
    (hrfin : rs.fin = none)
    (hb0_win : ∀ seg ∈ b0, nxt ≤ seg.1 ∧ seg.2 ≤ edge)
    (hq0 : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs b0)
    (hnxt : r.d.rcvNxt = UInt32.ofNat nxt)
    (hwnd : r.d.rcvWnd = edge - nxt)
    (hnxt_ge : 4294967296 ≤ nxt)
    (hle : nxt ≤ edge)
    (hspan : edge - nxt ≤ 1073741824)
    (hdlen : r.seg.data.length ≤ 1073741824)
    (hsa : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true)
    (hnxt'_ge : nxt ≤ nxt') (hnxt'_le : nxt' ≤ edge)
    (hcov : ∀ q, nxt ≤ q → q < nxt' →
      inBoard b0 q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (hstop : ¬ (inBoard b0 nxt' ∨
      (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ nxt' ∧
       nxt' < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge)))
    (hb1_win : ∀ seg ∈ b1, nxt' ≤ seg.1 ∧ seg.2 ≤ edge)
    (hb1_sub : ∀ q, inBoard b1 q →
      inBoard b0 q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (hq1 : r.d.queued = boardSeqs b1)
    (hrcvd_eq : nxt = irs + 1 + rcvdData a p)
    (hprev_held : ∀ q, inBoard b0 q →
      (recvOctets a p).held.lookup (UInt32.ofNat q) = some (oldByte q) ∧
      (q - (irs + 1), oldByte q) ∈ acceptedBytes a p) :
    let pos := lifted nxt r.seg.header.seq.toNat
    let byteAt := fun q => if inBoard b0 q then oldByte q else r.seg.data.getD (q - pos) 0
    (∀ x ∈ acceptedBytes a p, x ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ k, k < rcvdData a p → (peerOctets a (p ++ [.received r]))[k]? = (peerOctets a p)[k]?) ∧
    (∀ k, k < nxt' - nxt →
      (peerOctets a (p ++ [.received r]))[rcvdData a p + k]? = some (some (byteAt (nxt + k))) ∧
      (rcvdData a p + k, byteAt (nxt + k)) ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ q, inBoard b1 q →
      (recvOctets a (p ++ [.received r])).held.lookup (UInt32.ofNat q) = some (byteAt q) ∧
      (q - (irs + 1), byteAt q) ∈ acceptedBytes a (p ++ [.received r])) := by
  obtain ⟨-, after, -, -⟩ := receiveArrival_open_nofin a p r rs b0 b1 nxt nxt' edge
    hverd hact hnosyn hnoOffer hpeer hest hrs hrn hrfd hrfin hb0_win hq0 hnxt hwnd hnxt_ge hle hspan hdlen
    hsa hnxt'_ge hnxt'_le hcov hstop hb1_win hb1_sub hq1
  apply recvOctets_and_acceptedBytes_snoc_process_text a p r rs b0 b1 irs nxt nxt' edge oldByte
    false (fin' := rs.fin) hverd hact hnosyn hpeer hrs hrn hrfd
    (fun impossible => Bool.false_ne_true impossible |>.elim) id
    (by intros; rw [hrfin]) (queue := boardSeqs b1) (by simpa [hrfin] using after)
    (fun _ => boardSeqs_mem_of_inBoard) ?_ hnxt hwnd hnxt_ge hle hspan hdlen hsa
    hnxt'_ge hnxt'_le hcov
    (fun q ⟨s, hs, h1, h2⟩ => ⟨Nat.le_trans (hb1_win s hs).1 h1, Nat.lt_of_lt_of_le h2 (hb1_win s hs).2⟩)
    hb1_sub
    hrcvd_eq hprev_held
  intro q lo hi _
  rw [hq0, mem_boardSeqs_iff hb0_win (by omega) lo hi]

/-- Receive octets still extend the stream and retain the queued bytes when
an open receive step stops before the pending peer FIN. -/
theorem recvOctets_and_acceptedBytes_snoc_process_before_pending_fin
    (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (oldBoard remaining : Board) (irs nxt joined finish edge : Nat) (oldByte : Nat → UInt8)
    (verdict : r.d.verdict = .accept) (action : r.d.action = .process)
    (noSyn : r.seg.header.flags.syn = false)
    (peer : (peerSyn p).isSome = true)
    (before : receiveState a p = some rs) (next : rs.next = UInt32.ofNat nxt)
    (pending : rs.finDone = false) (marker : rs.fin = some (UInt32.ofNat finish))
    (after : receiveState a (p ++ [.received r]) =
      some {
        next := UInt32.ofNat joined,
        queued := boardSeqs remaining ++ [UInt32.ofNat finish],
        fin := some (UInt32.ofNat finish), finDone := false })
    (boardWindow : ∀ run ∈ oldBoard, nxt ≤ run.1 ∧ run.2 ≤ edge)
    (queued : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs oldBoard ∨ y = UInt32.ofNat finish)
    (rxNext : r.d.rcvNxt = UInt32.ofNat nxt) (window : r.d.rcvWnd = edge - nxt)
    (liftable : 4294967296 ≤ nxt) (within : nxt ≤ joined)
    (keepsFin : joined < finish) (finishBound : finish ≤ edge)
    (span : edge - nxt ≤ 1073741824) (dataLength : r.seg.data.length ≤ 1073741824)
    (acks : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true)
    (cover : ∀ q, nxt ≤ q → q < joined →
      inBoard oldBoard q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (keptWithin : ∀ run ∈ remaining, joined ≤ run.1 ∧ run.2 ≤ finish)
    (keptFrom : ∀ q, inBoard remaining q →
      inBoard oldBoard q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (byteCount : nxt = irs + 1 + rcvdData a p)
    (held : ∀ q, inBoard oldBoard q →
      (recvOctets a p).held.lookup (UInt32.ofNat q) = some (oldByte q) ∧
      (q - (irs + 1), oldByte q) ∈ acceptedBytes a p) :
    let pos := lifted nxt r.seg.header.seq.toNat
    let byteAt := fun q => if inBoard oldBoard q then oldByte q else r.seg.data.getD (q - pos) 0
    (∀ x ∈ acceptedBytes a p, x ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ k, k < rcvdData a p → (peerOctets a (p ++ [.received r]))[k]? = (peerOctets a p)[k]?) ∧
    (∀ k, k < joined - nxt →
      (peerOctets a (p ++ [.received r]))[rcvdData a p + k]? = some (some (byteAt (nxt + k))) ∧
      (rcvdData a p + k, byteAt (nxt + k)) ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ q, inBoard remaining q →
      (recvOctets a (p ++ [.received r])).held.lookup (UInt32.ofNat q) = some (byteAt q) ∧
      (q - (irs + 1), byteAt q) ∈ acceptedBytes a (p ++ [.received r])) := by
  have below : ∀ q, q < joined ∨ inBoard remaining q → q < finish := by
    rintro q (beforeJoin | ⟨run, member, _, upper⟩)
    · exact beforeJoin.trans keepsFin
    · exact upper.trans_le (keptWithin run member).2
  have beforeMarker : ∀ q, nxt ≤ q → q < joined ∨ inBoard remaining q →
      (match rs.fin with | none => true | some f => lt32 (UInt32.ofNat q) f) = true := by
    intro q lo selected
    have hi := below q selected
    rw [marker]
    change lt32 (UInt32.ofNat q) (UInt32.ofNat finish) = true
    rw [lt32_nat, ofNat32, ofNat32]
    simp only [decide_eq_true_eq]
    omega
  have remainingWindow : ∀ run ∈ remaining, joined ≤ run.1 ∧ run.2 ≤ edge :=
    fun run member => ⟨(keptWithin run member).1, (keptWithin run member).2.trans finishBound⟩
  refine recvOctets_and_acceptedBytes_snoc_process_text a p r rs oldBoard remaining irs nxt joined edge
    oldByte false (fin' := rs.fin) verdict action noSyn peer before next pending
    (fun impossible => Bool.false_ne_true impossible |>.elim) id beforeMarker
    (queue := boardSeqs remaining ++ [UInt32.ofNat finish]) (by simpa [marker] using after)
    ?_ ?_ rxNext window liftable (by omega) span dataLength acks
    within (keepsFin.le.trans finishBound) cover
    (fun q ⟨s, hs, h1, h2⟩ => ⟨Nat.le_trans (remainingWindow s hs).1 h1,
      Nat.lt_of_lt_of_le h2 (remainingWindow s hs).2⟩) keptFrom byteCount held
  · intro q covered
    exact List.mem_append_left _ (boardSeqs_mem_of_inBoard covered)
  · intro q lower upper selected
    have strict := below q selected
    have distinct : UInt32.ofNat q ≠ UInt32.ofNat finish := by
      intro same
      have modulo := congrArg UInt32.toNat same
      simp only [ofNat32] at modulo
      omega
    rw [queued, mem_boardSeqs_iff boardWindow (by omega) lower upper]
    simp [distinct]

#print axioms recvOctets_and_acceptedBytes_snoc_process_before_pending_fin

/-- Finishing an already backed peer FIN delivers the covered text and
consumes the FIN position without adding it to the byte stream. -/
theorem recvOctets_and_acceptedBytes_snoc_process_backed_fin
    (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (board : Board) (irs nxt finish edge : Nat) (oldByte : Nat → UInt8)
    (verdict : r.d.verdict = .accept) (action : r.d.action = .process)
    (noSyn : r.seg.header.flags.syn = false)
    (peer : (peerSyn p).isSome = true)
    (before : receiveState a p = some rs) (next : rs.next = UInt32.ofNat nxt)
    (pending : rs.finDone = false) (marker : rs.fin = some (UInt32.ofNat finish))
    (after : receiveState a (p ++ [.received r]) =
      some {
        next := UInt32.ofNat (finish + 1), queued := [],
        fin := some (UInt32.ofNat finish), finDone := true })
    (boardWindow : ∀ run ∈ board, nxt ≤ run.1 ∧ run.2 ≤ edge)
    (queued : ∀ y, y ∈ rs.queued ↔ y ∈ boardSeqs board ∨ y = UInt32.ofNat finish)
    (rxNext : r.d.rcvNxt = UInt32.ofNat nxt) (window : r.d.rcvWnd = edge - nxt)
    (liftable : 4294967296 ≤ nxt) (within : nxt ≤ finish) (finishBound : finish ≤ edge)
    (span : edge - nxt ≤ 1073741824) (dataLength : r.seg.data.length ≤ 1073741824)
    (acks : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true)
    (cover : ∀ q, nxt ≤ q → q < finish →
      inBoard board q ∨
        (max (lifted nxt r.seg.header.seq.toNat) nxt ≤ q ∧
         q < min (lifted nxt r.seg.header.seq.toNat + r.seg.data.length) edge))
    (byteCount : nxt = irs + 1 + rcvdData a p)
    (held : ∀ q, inBoard board q →
      (recvOctets a p).held.lookup (UInt32.ofNat q) = some (oldByte q) ∧
      (q - (irs + 1), oldByte q) ∈ acceptedBytes a p) :
    let pos := lifted nxt r.seg.header.seq.toNat
    let byteAt := fun q => if inBoard board q then oldByte q else r.seg.data.getD (q - pos) 0
    (∀ x ∈ acceptedBytes a p, x ∈ acceptedBytes a (p ++ [.received r])) ∧
    (∀ k, k < rcvdData a p → (peerOctets a (p ++ [.received r]))[k]? = (peerOctets a p)[k]?) ∧
    (∀ k, k < finish - nxt →
      (peerOctets a (p ++ [.received r]))[rcvdData a p + k]? = some (some (byteAt (nxt + k))) ∧
      (rcvdData a p + k, byteAt (nxt + k)) ∈ acceptedBytes a (p ++ [.received r])) := by
  have boardAt : ∀ q, nxt ≤ q → q < edge → (q < finish ∨ inBoard [] q) →
      (UInt32.ofNat q ∈ rs.queued ↔ inBoard board q) := by
    intro q lo hi scope
    have lt : q < finish := by
      rcases scope with beforeFin | ⟨run, noRun, -⟩
      · exact beforeFin
      · cases noRun
    have distinct : UInt32.ofNat q ≠ UInt32.ofNat finish := by
      intro same
      have modulo := congrArg UInt32.toNat same
      simp only [ofNat32] at modulo
      omega
    rw [queued, mem_boardSeqs_iff boardWindow (by omega) lo hi]
    simp [distinct]
  have bytes := recvOctets_and_acceptedBytes_snoc_process_text a p r rs board [] irs nxt finish edge
    oldByte true (fin' := rs.fin) verdict action noSyn peer before next pending (fun _ => marker) id
    (by
      intro q lower scope
      rcases scope with upper | ⟨run, absent, -⟩
      · rw [marker]
        change lt32 (UInt32.ofNat q) (UInt32.ofNat finish) = true
        rw [lt32_nat, ofNat32, ofNat32]
        simp only [decide_eq_true_eq]
        omega
      · cases absent) (queue := []) (by simpa [marker] using after) (by
      rintro _ ⟨run, absent, -⟩
      cases absent) boardAt rxNext window liftable
    (by omega) span dataLength acks within finishBound cover
    (by rintro q ⟨run, noRun, -⟩; cases noRun) (by
      rintro q ⟨run, noRun, -⟩
      cases noRun) byteCount held
  exact ⟨bytes.1, bytes.2.1, bytes.2.2.1⟩

/-! ## Post-FIN `.process` arrivals (`CloseWait`/`Closing`/`LastAck`/`TimeWait`) -/

theorem receive_snoc_process_after_fin (a : Agreed) (p : List Event) (r : Rx) (rs : ReceiveState)
    (hrs : receiveState a p = some rs)
    (hfd : rs.finDone = true)
    (hpfin_some : (peerFinSeq a p).isSome = true)
    (hq : r.d.queued = rs.queued) :
    ReceiveQueueOk a p r ∧
    receiveState a (p ++ [.received r]) = some rs ∧
    peerFinSeq a (p ++ [.received r]) = peerFinSeq a p ∧
    rcvdData a (p ++ [.received r]) = rcvdData a p ∧
    recvOctets a (p ++ [.received r]) = recvOctets a p ∧
    acceptedBytes a (p ++ [.received r]) = acceptedBytes a p ∧
    rcvUpOffset a (p ++ [.received r]) = rcvUpOffset a p := by
  have harr : receiveArrival a p (some rs) r = some rs := by
    unfold receiveArrival
    by_cases ht : (!r.taken) = true
    · simp [ht]
    · simp [ht, hfd]
  have hrq : ReceiveQueueOk a p r := by
    unfold ReceiveQueueOk; rw [hrs, harr, hq]; intro y hy; exact hy
  have hrs' : receiveState a (p ++ [.received r]) = some rs := by
    unfold receiveState
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change receiveStep a (receiveState a p) (p, .received r) = some rs
    rw [hrs]
    simp only [receiveStep, harr, Option.map_some, hq]
    cases rs with
    | mk n q f fd =>
      dsimp only at hfd; subst hfd
      cases f <;> simp
  have hpfin : peerFinSeq a (p ++ [.received r]) = peerFinSeq a p := by
    unfold peerFinSeq; rw [hrs', hrs]
  have hsub0 : (rs.next - rs.next).toNat = 0 := by
    change (rs.next.toBitVec - rs.next.toBitVec).toNat = 0; simp
  have hrcvd : rcvdData a (p ++ [.received r]) = rcvdData a p := by
    unfold rcvdData
    rw [withPrefix_snoc, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]
    simp only [hrs, hrs', hsub0, hfd, Bool.not_true, Bool.false_and, Bool.false_eq_true,
      ↓reduceIte, Nat.sub_zero, Nat.add_zero]
  have hro : recvOctets a (p ++ [.received r]) = recvOctets a p := by
    unfold recvOctets
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change recvOctetStep a (recvOctets a p) (p, .received r) = recvOctets a p
    simp only [recvOctetStep, hrs', hrs, Option.getD_some, hfd, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, List.append_nil, hsub0, List.range_zero, List.filterMap_nil]
    cases ho : recvOctets a p with
    | mk held stream =>
      simp only [RecvOctets.mk.injEq, and_true]
      apply List.filter_eq_self.mpr
      intro h hh
      exact recvOctets_held_subset_queued a p rs hrs h (by rw [ho]; exact hh)
  have hab : acceptedBytes a (p ++ [.received r]) = acceptedBytes a p := by
    have hacc_eq : ∀ q_ev, acceptedBytes a q_ev = (acceptedBytesAcc a q_ev).2 := fun _ => rfl
    rw [hacc_eq, hacc_eq]
    unfold acceptedBytesAcc
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rw [hrs]
    by_cases ht : (!r.taken) = true
    · simp only [ht, ↓reduceIte, List.append_nil]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, hfd, List.append_nil]
  have hrup : rcvUpOffset a (p ++ [.received r]) = rcvUpOffset a p := by
    unfold rcvUpOffset
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hpfin_none : (peerFinSeq a p).isNone = false := by
      cases h : peerFinSeq a p <;> simp [h] at hpfin_some ⊢
    simp [hpfin_none]
  exact ⟨hrq, hrs', hpfin, hrcvd, hro, hab, hrup⟩

#print axioms acceptedBytes_fst_eq_rcvdData
#print axioms recvOctets_and_acceptedBytes_snoc_process_nofin
#print axioms recvOctets_and_acceptedBytes_snoc_process_backed_fin
#print axioms receive_snoc_process_after_fin
end TcpLayerTopDataProcRfc
