import TcpLayerTopCloseArriveRfc
import TcpLayerArrive
import TcpProtoSpec.SendStream

/-! # Phase 3 (close): the peer's FIN in the receive log (RFC 9293 §3.10.7.4, eighth check)

RFC 9293 §3.10.7.4, eighth check: "If the FIN bit is set, signal the user
"connection closing" and return any pending RECEIVEs with same message,
advance RCV.NXT over the FIN, and send an acknowledgment for the FIN."

`receiveArrival` (rfc/tcp) takes the FIN's position `f = SEG.SEQ + SEG.LEN - 1`
when the segment's accepted positions hold it, and advances RCV.NXT over every
queued position from RCV.NXT on. This module proves what that does when the
FIN is in order: every position from the old RCV.NXT up to the FIN is held
(in the old queue or in this segment), so RCV.NXT moves to `f + 1`, the FIN
is recorded at `f`, and it is done.

* `consume_run`: `consumePositions` walks a run of held positions and stops
  right after it.
* `cover_length`: a list holding `d + 1` consecutive positions has at least
  `d + 1` elements (the fuel `consumePositions` is given).
* `FinInOrder`: the FIN-in-order premise on the log (the old receive state
  has no FIN, and every position from its RCV.NXT up to the FIN is held).
* `receiveArrival_fin`: RCV.NXT moves to `f + 1`, the FIN is at `f` and done.
* `receiveState_fin`, `peerFinSeq_fin`: the same on the log with the arrival
  appended; the peer's FIN is at `f`.
* `needsAck_fin`: the arrival owes an ACK (`needsAck`).
* `bare_fin_in_order`: a FIN with no text and no SYN at RCV.NXT, with an open
  receive window, meets `FinInOrder` with `d = 0`.
-/

open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveFinLog

open TcpLayerArrive (lt32_nat le32_nat ofNat32)

/-! ## Serial-number facts -/

private theorem add_toNat (n : UInt32) (i : Nat) :
    (n + UInt32.ofNat i).toNat = (n.toNat + i % 4294967296) % 4294967296 := by
  rw [UInt32.toNat_add, ofNat32]

theorem le32_add (n : UInt32) (i : Nat) (hi : i < 2147483648) :
    le32 n (n + UInt32.ofNat i) = true := by
  rw [le32_nat, add_toNat]
  have := n.toNat_lt
  simp only [decide_eq_true_eq]
  omega

theorem le32_add_add (n : UInt32) (i d : Nat) (hid : i ≤ d) (hd : d < 2147483648) :
    le32 (n + UInt32.ofNat i) (n + UInt32.ofNat d) = true := by
  rw [le32_nat, add_toNat, add_toNat]
  have := n.toNat_lt
  simp only [decide_eq_true_eq]
  omega

theorem lt32_add (n : UInt32) (i : Nat) (hi0 : 0 < i) (hi : i < 2147483648) :
    lt32 n (n + UInt32.ofNat i) = true := by
  rw [lt32_nat, add_toNat]
  have := n.toNat_lt
  simp only [decide_eq_true_eq]
  omega

theorem le32_succ_false (f : UInt32) : le32 (f + 1) f = false := by
  rw [le32_nat]
  have h1 : (f + 1).toNat = (f.toNat + 1) % 4294967296 := by
    rw [UInt32.toNat_add]; rfl
  rw [h1]
  have := f.toNat_lt
  simp only [decide_eq_false_iff_not]
  omega

theorem add_succ (n : UInt32) (i : Nat) :
    n + UInt32.ofNat i + 1 = n + UInt32.ofNat (i + 1) := by
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_add, UInt32.toNat_add, add_toNat, ofNat32]
  have : (1 : UInt32).toNat = 1 := rfl
  rw [this]
  omega

/-! ## `consumePositions` over a run of held positions -/

/-- `consumePositions` from `n` over a list holding `n, n + 1, …, n + d` and
not `n + d + 1` stops at `n + d + 1`, given enough fuel. -/
theorem consume_run (qs : List UInt32) :
    ∀ (d : Nat) (n : UInt32) (fuel : Nat),
      (∀ i ≤ d, qs.contains (n + UInt32.ofNat i) = true) →
      qs.contains (n + UInt32.ofNat (d + 1)) = false →
      d + 1 ≤ fuel →
      consumePositions fuel n qs = n + UInt32.ofNat (d + 1)
  | d, n, 0, _, _, hf => absurd hf (by omega)
  | 0, n, fuel + 1, hcov, hstop, _ => by
    have h0 : qs.contains n = true := by simpa using hcov 0 (le_refl _)
    unfold consumePositions
    rw [h0, ite_eq_left rfl]
    have hn1 : n + 1 = n + UInt32.ofNat (0 + 1) := rfl
    cases fuel with
    | zero => unfold consumePositions; exact hn1
    | succ k =>
      unfold consumePositions
      rw [hn1, hstop]
      simp
  | d + 1, n, fuel + 1, hcov, hstop, hf => by
    have h0 : qs.contains n = true := by simpa using hcov 0 (Nat.zero_le _)
    unfold consumePositions
    rw [h0, ite_eq_left rfl]
    have hshift : ∀ i, n + 1 + UInt32.ofNat i = n + UInt32.ofNat (i + 1) := by
      intro i
      rw [← add_succ]
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add, UInt32.toNat_add]
      omega
    have ih := consume_run qs d (n + 1) fuel
      (fun i hi => by rw [hshift]; exact hcov (i + 1) (by omega))
      (by rw [hshift]; exact hstop) (by omega)
    rw [ih, hshift]

/-- A list holding the `d + 1` consecutive positions `n, …, n + d` (with
`d` below one cycle) has at least `d + 1` elements. -/
theorem cover_length (qs : List UInt32) (n : UInt32) (d : Nat) (hd : d < 4294967296)
    (hcov : ∀ i ≤ d, n + UInt32.ofNat i ∈ qs) : d + 1 ≤ qs.length := by
  let L := (List.range (d + 1)).map (fun i => n + UInt32.ofNat i)
  have hnd : L.Nodup := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    have h := congrArg UInt32.toNat hij
    rw [add_toNat, add_toNat] at h
    have := n.toNat_lt
    omega
  have hsub : L ⊆ qs := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact hcov i (by rw [List.mem_range] at hi; omega)
  have hle := (hnd.subperm hsub).length_le
  simpa [L] using hle

/-! ## The FIN in order -/

private theorem withPrefixAux_snoc_fin (acc xs : List Event) (e : Event) :
    withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
  induction xs generalizing acc with
  | nil => simp [withPrefixAux]
  | cons u v ih =>
    simp only [List.cons_append, withPrefixAux]
    rw [ih (acc ++ [u])]
    simp [List.append_assoc]

private theorem withPrefix_snoc_fin (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  simpa [withPrefix] using withPrefixAux_snoc_fin [] p e

/-- The FIN of `x` lies in order after the log `p`: the receive state before
it has no FIN, and every position from its RCV.NXT up to the FIN's position
`f = SEG.SEQ + SEG.LEN - 1` is held, the FIN's position among this segment's
accepted positions (`receivePositions`) and the ones before it in the old
queue or this segment; the log is synchronized after the arrival. `d` is the
distance from RCV.NXT to the FIN (the text taken in order). -/
structure FinInOrder (a : Agreed) (p : List Event) (x : Rx) (old : ReceiveState) (d : Nat) :
    Prop where
  state : receiveState a p = some old
  fin_none : old.fin = none
  not_done : old.finDone = false
  taken : x.taken = true
  fin_bit : x.seg.header.flags.fin = true
  ready : established a (p ++ [.received x]) = true
  dist : d + 1 < 2147483648
  at_fin : x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1) = old.next + UInt32.ofNat d
  fin_added : (receivePositions a p x).contains (old.next + UInt32.ofNat d) = true
  cover : ∀ i < d, old.next + UInt32.ofNat i ∈ old.queued ++ receivePositions a p x

private theorem consume_covered_fin (old : ReceiveState) (positions : List UInt32) (d : Nat)
    (dist : d + 1 < 2147483648)
    (cover : ∀ i ≤ d, old.next + UInt32.ofNat i ∈ old.queued ++ positions) :
    let f := old.next + UInt32.ofNat d
    let qs := (old.queued ++ positions).filter (fun y => le32 old.next y && le32 y f)
    consumePositions qs.length old.next qs = old.next + UInt32.ofNat (d + 1) ∧
      lt32 f (consumePositions qs.length old.next qs) = true := by
  intro f qs
  have hd : d < 2147483648 := by omega
  have hcovq : ∀ i ≤ d, old.next + UInt32.ofNat i ∈ qs := by
    intro i hi
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · exact cover i hi
    · rw [le32_add old.next i (by omega), le32_add_add old.next i d hi hd]; rfl
  have hstop : qs.contains (old.next + UInt32.ofNat (d + 1)) = false := by
    rw [← add_succ]
    apply Bool.eq_false_iff.mpr
    intro hc
    have hm := List.contains_iff_mem.mp hc
    rw [List.mem_filter] at hm
    have h2 := hm.2
    rw [le32_succ_false, Bool.and_false] at h2
    exact Bool.false_ne_true h2
  have hlen := cover_length qs old.next d (by omega) hcovq
  have hcons := consume_run qs d old.next qs.length
    (fun i hi => List.contains_iff_mem.mpr (hcovq i hi)) hstop hlen
  refine ⟨hcons, ?_⟩
  rw [hcons, ← add_succ]
  rw [lt32_nat]
  have h1 : (f + 1).toNat = (f.toNat + 1) % 4294967296 := by rw [UInt32.toNat_add]; rfl
  rw [h1]
  have := f.toNat_lt
  simp only [decide_eq_true_eq]
  omega

/-- **The eighth check in the receive log:** with the FIN in order, the
arrival moves RCV.NXT over the FIN (to `f + 1`), and records the FIN at `f`
as done. -/
theorem receiveArrival_fin {a : Agreed} {p : List Event} {x : Rx} {old : ReceiveState} {d : Nat}
    (h : FinInOrder a p x old d) :
    ∃ q, receiveArrival a p (some old) x = some q ∧
      q.next = old.next + UInt32.ofNat (d + 1) ∧
      q.fin = some (old.next + UInt32.ofNat d) ∧
      q.finDone = true := by
  have covered : ∀ i ≤ d, old.next + UInt32.ofNat i ∈ old.queued ++ receivePositions a p x := by
    intro i within
    rcases Nat.lt_or_eq_of_le within with before | rfl
    · exact h.cover i before
    · exact List.mem_append_right _ (List.contains_iff_mem.mp h.fin_added)
  obtain ⟨next, done⟩ := consume_covered_fin old (receivePositions a p x) d h.dist covered
  unfold receiveArrival
  simp only [h.taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
    h.not_done, h.at_fin, h.fin_bit, h.fin_added, h.fin_none, Bool.and_self, h.ready]
  exact ⟨_, rfl, next, rfl, done⟩

/-- A taken segment that supplies the gap before a queued FIN consumes it
without carrying a FIN itself. -/
theorem receiveArrival_pending_fin {a : Agreed} {p : List Event} {x : Rx}
    {old : ReceiveState} {d : Nat}
    (taken : x.taken = true) (noFin : x.seg.header.flags.fin = false)
    (pending : old.fin = some (old.next + UInt32.ofNat d)) (notDone : old.finDone = false)
    (ready : established a (p ++ [.received x]) = true) (dist : d + 1 < 2147483648)
    (heldMarker : old.next + UInt32.ofNat d ∈ old.queued)
    (cover : ∀ i < d, old.next + UInt32.ofNat i ∈ old.queued ++ receivePositions a p x) :
    ∃ q, receiveArrival a p (some old) x = some q ∧
      q.next = old.next + UInt32.ofNat (d + 1) ∧
      q.fin = some (old.next + UInt32.ofNat d) ∧ q.finDone = true := by
  have covered : ∀ i ≤ d, old.next + UInt32.ofNat i ∈ old.queued ++ receivePositions a p x := by
    intro i within
    rcases Nat.lt_or_eq_of_le within with before | rfl
    · exact cover i before
    · exact List.mem_append_left _ heldMarker
  obtain ⟨next, done⟩ := consume_covered_fin old (receivePositions a p x) d dist covered
  unfold receiveArrival
  simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
    notDone, noFin, Bool.false_and, pending, ready]
  exact ⟨_, rfl, next, rfl, done⟩

/-- Appending the actual FIN-free gap fill keeps the consumed FIN in
the receive log and owes an ACK for the advance past it. -/
theorem receiveState_pending_fin {a : Agreed} {p : List Event} {x : Rx}
    {old : ReceiveState} {d : Nat}
    (state : receiveState a p = some old)
    (taken : x.taken = true) (noFin : x.seg.header.flags.fin = false)
    (pending : old.fin = some (old.next + UInt32.ofNat d)) (notDone : old.finDone = false)
    (ready : established a (p ++ [.received x]) = true) (dist : d + 1 < 2147483648)
    (heldMarker : old.next + UInt32.ofNat d ∈ old.queued)
    (cover : ∀ i < d, old.next + UInt32.ofNat i ∈ old.queued ++ receivePositions a p x) :
    ∃ final, receiveState a (p ++ [.received x]) = some final ∧
      final.next = old.next + UInt32.ofNat (d + 1) ∧
      final.fin = some (old.next + UInt32.ofNat d) ∧ final.finDone = true ∧
      needsAck a p x = true := by
  obtain ⟨q, arrival, next, fin, done⟩ :=
    receiveArrival_pending_fin taken noFin pending notDone ready dist heldMarker cover
  have step : receiveState a (p ++ [.received x]) =
      receiveStep a (receiveState a p) (p, .received x) := by
    unfold receiveState
    rw [withPrefix_snoc_fin, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have ack : needsAck a p x = true := by
    unfold needsAck
    rw [taken, state, arrival]
    simp only [Bool.true_and, Option.map_some, Option.getD_some]
    rw [next]
    exact lt32_add old.next (d + 1) (by omega) dist
  rw [step, state]
  unfold receiveStep
  simp only [arrival, Option.map_some]
  exact ⟨_, rfl, next, by simp [fin, done], done, ack⟩

/-- The receive state of the log with the in-order FIN appended: RCV.NXT is
`f + 1`, the FIN is at `f` and done. -/
theorem receiveState_fin {a : Agreed} {p : List Event} {x : Rx} {old : ReceiveState} {d : Nat}
    (h : FinInOrder a p x old d) :
    ∃ rs, receiveState a (p ++ [.received x]) = some rs ∧
      rs.next = old.next + UInt32.ofNat (d + 1) ∧
      rs.fin = some (old.next + UInt32.ofNat d) ∧
      rs.finDone = true := by
  obtain ⟨q, hq, hnext, hfin, hdone⟩ := receiveArrival_fin h
  have hstep : receiveState a (p ++ [.received x]) =
      receiveStep a (receiveState a p) (p, .received x) := by
    unfold receiveState
    rw [withPrefix_snoc_fin, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  rw [hstep, h.state]
  unfold receiveStep
  simp only [hq, Option.map_some]
  refine ⟨_, rfl, hnext, ?_, hdone⟩
  simp [hfin, hdone]

/-- The peer's FIN of the log with the in-order FIN appended is at `f`. -/
theorem peerFinSeq_fin {a : Agreed} {p : List Event} {x : Rx} {old : ReceiveState} {d : Nat}
    (h : FinInOrder a p x old d) :
    peerFinSeq a p = none ∧
      peerFinSeq a (p ++ [.received x]) = some (old.next + UInt32.ofNat d) := by
  obtain ⟨rs, hrs, -, hfin, hdone⟩ := receiveState_fin h
  refine ⟨?_, ?_⟩
  · unfold peerFinSeq; rw [h.state]; simp [h.not_done]
  · unfold peerFinSeq; rw [hrs]; simp [hdone, hfin]

/-- **"Send an acknowledgment for the FIN"**: the in-order FIN moves RCV.NXT,
so the arrival owes an ACK (`needsAck`). -/
theorem needsAck_fin {a : Agreed} {p : List Event} {x : Rx} {old : ReceiveState} {d : Nat}
    (h : FinInOrder a p x old d) : needsAck a p x = true := by
  obtain ⟨q, hq, hnext, -, -⟩ := receiveArrival_fin h
  unfold needsAck
  rw [h.taken, h.state, hq]
  simp only [Bool.true_and, Option.map_some, Option.getD_some]
  rw [hnext]
  exact lt32_add old.next (d + 1) (by omega) h.dist

/-- A FIN with all of its text inside the receive window, starting at
RCV.NXT, supplies every position through the FIN. -/
theorem fin_in_order_at_next {a : Agreed} {p : List Event} {x : Rx} {old : ReceiveState}
    (hst : receiveState a p = some old) (hfn : old.fin = none) (hfd : old.finDone = false)
    (htk : x.taken = true) (hfin : x.seg.header.flags.fin = true)
    (hsyn : x.seg.header.flags.syn = false)
    (hready : established a (p ++ [.received x]) = true)
    (hpeer : (peerSyn p).isSome = true)
    (hseq : x.seg.header.seq = old.next) (hnxt : x.d.rcvNxt = old.next)
    (hwnd : x.seg.data.length + 1 ≤ x.d.rcvWnd)
    (hdist : x.seg.data.length + 1 < 2147483648) :
    FinInOrder a p x old x.seg.data.length := by
  have hlen : x.seg.segLen = x.seg.data.length + 1 := by
    simp [Segment.segLen, hsyn, hfin]
  have hpos (i : Nat) (hi : i ≤ x.seg.data.length) :
      old.next + UInt32.ofNat i ∈ receivePositions a p x := by
    have hnone : (peerSyn p).isNone = false := by
      cases h : peerSyn p with
      | none => rw [h] at hpeer; cases hpeer
      | some _ => rfl
    unfold receivePositions
    rw [List.mem_filter, hnone, hseq, hnxt]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩, ?_⟩
    rw [le32_add _ _ (by omega), Bool.true_and]
    have hin : inRange32 old.next x.d.rcvWnd (old.next + UInt32.ofNat i) = true := by
      rw [TcpProtoSpec.SendStream.inRange32_toNat, UInt32.add_comm old.next, UInt32.add_sub_cancel]
      simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
      rw [Nat.mod_eq_of_lt (by omega : i < 2 ^ 32)]
      omega
    simp [hin]
  refine ⟨hst, hfn, hfd, htk, hfin, hready, hdist, ?_, ?_, ?_⟩
  · rw [hlen, hseq, Nat.add_sub_cancel]
  · exact List.contains_iff_mem.mpr (hpos _ (Nat.le_refl _))
  · intro i hi
    exact List.mem_append_right _ (hpos i (Nat.le_of_lt hi))

/-- A bare FIN at RCV.NXT is in order when the receive window is open. -/
theorem bare_fin_in_order {a : Agreed} {p : List Event} {x : Rx} {old : ReceiveState}
    (hst : receiveState a p = some old) (hfn : old.fin = none) (hfd : old.finDone = false)
    (htk : x.taken = true) (hfin : x.seg.header.flags.fin = true)
    (hsyn : x.seg.header.flags.syn = false) (hdata : x.seg.data = [])
    (hready : established a (p ++ [.received x]) = true)
    (hpeer : (peerSyn p).isSome = true)
    (hseq : x.seg.header.seq = old.next) (hnxt : x.d.rcvNxt = old.next)
    (hwnd : 0 < x.d.rcvWnd) :
    FinInOrder a p x old 0 := by
  simpa [hdata] using fin_in_order_at_next hst hfn hfd htk hfin hsyn hready hpeer hseq hnxt
    (by simp only [hdata, List.length_nil, Nat.zero_add]; omega) (by simp [hdata])

#print axioms receiveArrival_pending_fin
#print axioms receiveState_pending_fin

end TcpLayerTopCloseArriveFinLog

#print axioms TcpLayerTopCloseArriveFinLog.consume_run
#print axioms TcpLayerTopCloseArriveFinLog.cover_length
#print axioms TcpLayerTopCloseArriveFinLog.receiveArrival_fin
#print axioms TcpLayerTopCloseArriveFinLog.receiveState_fin
#print axioms TcpLayerTopCloseArriveFinLog.peerFinSeq_fin
#print axioms TcpLayerTopCloseArriveFinLog.needsAck_fin
#print axioms TcpLayerTopCloseArriveFinLog.fin_in_order_at_next
#print axioms TcpLayerTopCloseArriveFinLog.bare_fin_in_order
