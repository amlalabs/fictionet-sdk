import TcpLayer.Lemmas.Handshake.SynSent.Est.Log
import TcpLayer.Lemmas.Data.Proc.Pos
/-! # SYN-SENT `<SYN,ACK>` carrying text: the receive side of the log (`TcpLayerTopHandshakeSynSentEstTextRecv`)

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: once the SYN's ACK is
acceptable, "If there are other controls or text in the segment, then
continue processing at the sixth step under Section 3.10.7.4 where the URG bit
is checked". The log takes the SYN and its text as one event: the receive
state starts at RCV.NXT = SEG.SEQ + 1 (`receiveArrival` with no prior state)
and the text is taken in order from there, trimmed to the window our SYN
offered, unscaled (RFC 7323 section 2.2; `receivePositions` when no peer SYN
has been processed).

For a `<SYN,ACK>` `x` that is the first segment processed (`NoProc p`),
carries no FIN, and whose receive positions are the first `k` octets after
SEG.SEQ (`synTextPositions`):

* `receivePositions_synText`: the positions are SEG.SEQ + 1 .. SEG.SEQ + k
  with k = min(SEG.LEN - 1, the window of our last SYN);
* `receiveState_synText`: RCV.NXT = SEG.SEQ + 1 + k, no FIN;
* `rcvdData_synText`: k data octets received;
* `peerOctets_synText`: the stream holds the k octets of the text in order;
* `acceptedBytes_synText`: each of them is an accepted octet at its offset;
* `peerFinSeq_synText`: no peer FIN.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc receiveState_none_of_noProc)
open TcpLayerArrive (ofNat32 le32_nat)
open TcpLayerTopDataProcPos (ofNat32_add_eq ofNat32_sub_toNat le32_ofNat_true le32_ofNat_false
  inRange32_iff_nat consumePositions_eq_of_prefix)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentEstTextRecv

/-- The sequence numbers of the first `k` octets after SEG.SEQ = `s`. -/
def synTextPositions (s : UInt32) (k : Nat) : List UInt32 :=
  (List.range k).map (fun j => UInt32.ofNat (s.toNat + 1 + j))

theorem length_synTextPositions (s : UInt32) (k : Nat) : (synTextPositions s k).length = k := by
  simp [synTextPositions]

theorem ofNat_toNat_succ (s : UInt32) : UInt32.ofNat (s.toNat + 1) = s + 1 := by
  rw [← ofNat32_add_eq, UInt32.ofNat_toNat]
  rfl

theorem ofNat_toNat_succ_add (s : UInt32) (j : Nat) :
    UInt32.ofNat (s.toNat + 1 + j) = s + 1 + UInt32.ofNat j := by
  rw [← ofNat32_add_eq, ofNat_toNat_succ]

/-- `(List.range d).filter (· < w)` is `List.range (min d w)`. -/
theorem filter_range_lt (d w : Nat) :
    (List.range d).filter (fun j => decide (j < w)) = List.range (min d w) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : d < w
    · rw [show min (d + 1) w = min d w + 1 by omega, List.range_succ,
        show min d w = d by omega]
      simp [h]
    · rw [show min (d + 1) w = min d w by omega]
      simp [h]

/-- The receive positions of a `<SYN,ACK>` that is the first segment processed
and carries no FIN: SEG.SEQ + 1 up to the window of our last SYN (RFC 7323
section 2.2: the window field of a SYN is never scaled). -/
theorem receivePositions_synText {a : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (hsyn : x.seg.header.flags.syn = true) (hfin : x.seg.header.flags.fin = false)
    {syn : Segment} (hlast : (ourSyns p).getLast? = some syn)
    (hd : x.seg.data.length < 2147483648) :
    receivePositions a p x =
      synTextPositions x.seg.header.seq (min x.seg.data.length syn.header.window.toNat) := by
  have hlen : x.seg.segLen = x.seg.data.length + 1 := by
    unfold Segment.segLen
    rw [hsyn, hfin]
    rfl
  have hs := x.seg.header.seq.toNat_lt
  unfold receivePositions
  rw [TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp, hlast, hlen,
    List.range_succ_eq_map]
  simp only [Option.isNone_none, ↓reduceIte, List.map_cons, List.map_map, List.filter_cons]
  have h0 : (x.seg.header.seq + UInt32.ofNat 0 != x.seg.header.seq) = false := by simp
  rw [h0]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  unfold synTextPositions
  have hfun : ((fun i => x.seg.header.seq + UInt32.ofNat i) ∘ Nat.succ) =
      (fun j => UInt32.ofNat (x.seg.header.seq.toNat + 1 + j)) := by
    funext j
    apply UInt32.toNat_inj.mp
    simp only [Function.comp_apply, UInt32.toNat_add, ofNat32, Nat.reducePow]
    omega
  rw [hfun, ← filter_range_lt, List.filter_map]
  congr 1
  apply List.filter_congr
  intro j hj
  have hj' : j < x.seg.data.length := List.mem_range.mp hj
  simp only [Function.comp_apply]
  have hne : (UInt32.ofNat (x.seg.header.seq.toNat + 1 + j) != x.seg.header.seq) = true := by
    rw [bne_iff_ne]
    intro heq
    have := congrArg UInt32.toNat heq
    rw [ofNat32] at this
    omega
  have hin : inRange32 (x.seg.header.seq + 1) syn.header.window.toNat
      (UInt32.ofNat (x.seg.header.seq.toNat + 1 + j)) = decide (j < syn.header.window.toNat) := by
    rw [Bool.eq_iff_iff, inRange32_iff_nat, decide_eq_true_eq, ← ofNat_toNat_succ,
      ofNat32_sub_toNat (by omega) (by omega)]
    omega
  rw [hne, hin, Bool.true_and]

/-- RCV.NXT passes the in-order positions: SEG.SEQ + 1 + k. -/
theorem consumePositions_synText (s : UInt32) (k : Nat) (hk : k < 2147483648) :
    consumePositions (synTextPositions s k).length (s + 1) (synTextPositions s k) =
      UInt32.ofNat (s.toNat + 1 + k) := by
  have hs := s.toNat_lt
  rw [← ofNat_toNat_succ]
  refine (consumePositions_eq_of_prefix (synTextPositions s k) (s.toNat + 1) (s.toNat + 1 + k)
    (by omega) (by omega) ?_ ?_).2
  · intro q h1 h2
    unfold synTextPositions
    refine List.mem_map.mpr ⟨q - (s.toNat + 1), List.mem_range.mpr (by omega), ?_⟩
    congr 1
    omega
  · intro hmem
    unfold synTextPositions at hmem
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp hmem
    have hj' := List.mem_range.mp hj
    have := congrArg UInt32.toNat heq
    rw [ofNat32, ofNat32] at this
    omega

/-- The positions all lie at or past SEG.SEQ + 1. -/
theorem le32_synTextPositions (s : UInt32) (k : Nat) (hk : k < 2147483648) :
    ∀ y ∈ synTextPositions s k, le32 (s + 1) y = true := by
  intro y hy
  unfold synTextPositions at hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  have hj' := List.mem_range.mp hj
  rw [← ofNat_toNat_succ]
  exact le32_ofNat_true (by omega) (by omega)

/-- No position lies at or past SEG.SEQ + 1 + k. -/
theorem le32_synTextPositions_next (s : UInt32) (k : Nat) (hk : k < 2147483648) :
    ∀ y ∈ synTextPositions s k, le32 (UInt32.ofNat (s.toNat + 1 + k)) y = false := by
  intro y hy
  unfold synTextPositions at hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  have hj' := List.mem_range.mp hj
  exact le32_ofNat_false (by omega) (by omega)

/-- The arrival of a `<SYN,ACK>` with no prior receive state and no FIN, whose
receive positions are the first `k` octets after SEG.SEQ. -/
theorem receiveArrival_synText {a' : Agreed} {p : List Event} {x : Rx}
    (htaken : x.taken = true) (hfin : x.seg.header.flags.fin = false)
    {k : Nat} (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    receiveArrival a' p none x =
      some { next := UInt32.ofNat (x.seg.header.seq.toNat + 1 + k), queued := [],
             fin := none, finDone := false } := by
  have hle := le32_synTextPositions x.seg.header.seq k hk
  have hqs : (([] : List UInt32) ++ synTextPositions x.seg.header.seq k).filter
      (fun y => le32 (x.seg.header.seq + 1) y &&
        (match (none : Option UInt32) with | none => true | some f => le32 y f)) =
      synTextPositions x.seg.header.seq k := by
    rw [List.nil_append]
    apply List.filter_eq_self.mpr
    intro y hy
    simp [hle y hy]
  have hnext := consumePositions_synText x.seg.header.seq k hk
  have hdrop : (synTextPositions x.seg.header.seq k).filter
      (le32 (UInt32.ofNat (x.seg.header.seq.toNat + 1 + k))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    rw [le32_synTextPositions_next x.seg.header.seq k hk y hy]
    simp
  unfold receiveArrival
  simp only [htaken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_none, hfin,
    Bool.false_and, hpos, hest, Bool.true_or]
  rw [hqs, hnext, hdrop]
  simp

/-- The receive state after such a `<SYN,ACK>` that is the first segment
processed: RCV.NXT = SEG.SEQ + 1 + k, no FIN (RFC 9293 sections 3.10.7.3 and
3.10.7.4, seventh check). -/
theorem receiveState_synText {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hfin : x.seg.header.flags.fin = false)
    {k : Nat} (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    receiveState a' (p ++ [.received x]) =
      some { next := UInt32.ofNat (x.seg.header.seq.toNat + 1 + k), queued := x.d.queued,
             fin := none, finDone := false } := by
  have h0 : receiveState a' p = none := receiveState_none_of_noProc a' p hnp
  unfold receiveState
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  change receiveStep a' (receiveState a' p) (p, .received x) = _
  rw [h0]
  simp only [receiveStep, receiveArrival_synText htaken hfin hpos hk hest, Option.map_some]
  simp

/-- No peer FIN after it. -/
theorem peerFinSeq_synText {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hfin : x.seg.header.flags.fin = false)
    {k : Nat} (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    peerFinSeq a' (p ++ [.received x]) = none := by
  unfold peerFinSeq
  rw [receiveState_synText hnp htaken hfin hpos hk hest]
  rfl

/-- k data octets received. -/
theorem rcvdData_synText {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hfin : x.seg.header.flags.fin = false)
    {k : Nat} (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    rcvdData a' (p ++ [.received x]) = k := by
  have hs := x.seg.header.seq.toNat_lt
  unfold rcvdData
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.map_append, List.sum_append,
    List.sum_eq_zero (l := List.map _ (withPrefix p)), Nat.zero_add]
  rotate_left
  · intro n hn
    obtain ⟨⟨q, e⟩, hpe, rfl⟩ := List.mem_map.mp hn
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      dsimp only
      rw [receiveState_none_of_noProc a' _ hq]
      cases receiveState a' q <;> rfl
    | _ => rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [receiveState_synText hnp htaken hfin hpos hk hest, receiveState_none_of_noProc a' p hnp]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
  rw [← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega)]
  omega

/-- The receiver's octets are empty while no segment is processed. -/
theorem recvOctets_noProc (a : Agreed) {p : List Event} (hnp : NoProc p) :
    recvOctets a p = ⟨[], []⟩ := by
  unfold recvOctets
  apply TcpLayerTopHandshakeSynSentEstKept.foldl_keep
  intro pe hpe acc
  obtain ⟨q, e⟩ := pe
  have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
  have hnone : receiveState a (q ++ [e]) = none := receiveState_none_of_noProc a _ hq
  cases e with
  | received r => simp only [recvOctetStep]; rw [hnone]
  | sent t => simp only [recvOctetStep]; rw [hnone]
  | _ => rfl

theorem filterMap_eq_map_of {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ (l : List α), (∀ y ∈ l, f y = some (g y)) → l.filterMap f = l.map g
  | [], _ => rfl
  | y :: ys, h => by
    rw [List.filterMap_cons, h y List.mem_cons_self, List.map_cons,
      filterMap_eq_map_of f g ys (fun z hz => h z (List.mem_cons_of_mem _ hz))]

/-- The octet of the text at its place after SEG.SEQ. -/
theorem octetAt_synText {s : Segment} (hsyn : s.header.flags.syn = true) (j : Nat)
    (hj : j < s.data.length) (hd : s.data.length < 4294967296) :
    octetAt s (UInt32.ofNat (s.header.seq.toNat + 1 + j)) = some (s.data.getD j 0) := by
  have hs := s.header.seq.toNat_lt
  unfold octetAt Segment.firstDataSeq
  rw [hsyn]
  simp only [↓reduceIte]
  rw [← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega),
    show s.header.seq.toNat + 1 + j - (s.header.seq.toNat + 1) = j by omega,
    List.getD_eq_getElem _ _ hj, List.getElem?_eq_getElem hj]

/-- `lookup` of a position in the held octets the text brings. -/
theorem lookup_synText (s : UInt32) (f : Nat → UInt8) (k : Nat) (hk : k < 2147483648) :
    ∀ j < k, ((List.range k).map (fun i => (UInt32.ofNat (s.toNat + 1 + i), f i))).lookup
      (UInt32.ofNat (s.toNat + 1 + j)) = some (f j) := by
  have hs := s.toNat_lt
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    rw [List.range_succ, List.map_append, List.lookup_append]
    by_cases hjk : j < k
    · rw [ih (by omega) j hjk]
      rfl
    · have hj : j = k := by omega
      subst hj
      have hnone : ((List.range j).map (fun i => (UInt32.ofNat (s.toNat + 1 + i), f i))).lookup
          (UInt32.ofNat (s.toNat + 1 + j)) = none := by
        rw [List.lookup_eq_none_iff]
        intro q hq
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
        have hi' := List.mem_range.mp hi
        rw [bne_iff_ne]
        intro heq
        have := congrArg UInt32.toNat heq
        rw [ofNat32, ofNat32] at this
        omega
      rw [hnone]
      simp

/-- The stream the receiver holds after such a `<SYN,ACK>`: the first `k`
octets of its text, in order. -/
theorem peerOctets_synText {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true)
    (hfin : x.seg.header.flags.fin = false)
    {k : Nat} (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length) (hd : x.seg.data.length < 4294967296)
    (hest : established a' (p ++ [.received x]) = true) :
    ∀ j < k, (peerOctets a' (p ++ [.received x]))[j]? = some (some (x.seg.data.getD j 0)) := by
  have hs := x.seg.header.seq.toNat_lt
  have hrs := receiveState_synText hnp htaken hfin hpos hk hest
  have h0 : receiveState a' p = none := receiveState_none_of_noProc a' p hnp
  have hfresh : (receivePositions a' p x).filterMap (fun y =>
      if le32 (x.seg.header.seq + 1) y && !([] : List UInt32).contains y then
        (octetAt x.seg y).map (y, ·) else none) =
      (List.range k).map (fun i =>
        (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i), x.seg.data.getD i 0)) := by
    rw [hpos]
    unfold synTextPositions
    rw [List.filterMap_map]
    apply filterMap_eq_map_of
    intro i hi
    have hi' := List.mem_range.mp hi
    have hle : le32 (x.seg.header.seq + 1) (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i)) = true := by
      rw [← ofNat_toNat_succ]; exact le32_ofNat_true (by omega) (by omega)
    simp only [Function.comp_apply, hle, List.contains_nil, Bool.not_false, Bool.and_self,
      ↓reduceIte, octetAt_synText hsyn i (by omega) hd, Option.map_some]
  intro j hj
  unfold peerOctets recvOctets
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  have hpre : (withPrefix p).foldl (recvOctetStep a') ⟨[], []⟩ = ⟨[], []⟩ := recvOctets_noProc a' hnp
  rw [hpre]
  simp only [recvOctetStep, hrs, h0, Option.getD_none, htaken, Bool.not_false, Bool.and_self,
    ↓reduceIte, List.nil_append, hfresh]
  rw [← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega),
    show x.seg.header.seq.toNat + 1 + k - (x.seg.header.seq.toNat + 1) = k by omega]
  rw [filterMap_eq_map_of _ (fun i => List.lookup
      (UInt32.ofNat (x.seg.header.seq.toNat + 1) + UInt32.ofNat i)
      (List.map (fun i => (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i), List.getD x.seg.data i 0))
        (List.range k))) _ (fun i _ => by simp)]
  rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, ofNat32_add_eq,
    lookup_synText _ _ k hk j hj]

/-- Each of those octets is an accepted octet at its stream offset. -/
theorem acceptedBytes_synText {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true)
    (hfin : x.seg.header.flags.fin = false)
    {k : Nat} (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length)
    (hest : established a' (p ++ [.received x]) = true) :
    ∀ j < k, (j, x.seg.data.getD j 0) ∈ acceptedBytes a' (p ++ [.received x]) := by
  have hs := x.seg.header.seq.toNat_lt
  have hrs := receiveState_synText hnp htaken hfin hpos hk hest
  have h0 : receiveState a' p = none := receiveState_none_of_noProc a' p hnp
  intro j hj
  have hfd : x.seg.firstDataSeq = x.seg.header.seq + 1 := by
    unfold Segment.firstDataSeq; rw [hsyn]; rfl
  have hy : x.seg.header.seq + 1 + UInt32.ofNat j = UInt32.ofNat (x.seg.header.seq.toNat + 1 + j) :=
    (ofNat_toNat_succ_add _ _).symm
  have hmem : (synTextPositions x.seg.header.seq k).contains
      (x.seg.header.seq + 1 + UInt32.ofNat j) = true := by
    rw [hy, List.contains_iff_mem]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hle' : le32 (x.seg.header.seq + 1) (x.seg.header.seq + 1 + UInt32.ofNat j) = true := by
    rw [hy, ← ofNat_toNat_succ]; exact le32_ofNat_true (by omega) (by omega)
  have hsub : (x.seg.header.seq + 1 + UInt32.ofNat j - (x.seg.header.seq + 1)).toNat = j := by
    rw [hy, ← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega)]
    omega
  unfold acceptedBytes
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil, TcpLayerTopHandshakeSynSentEstKept.foldl_keep _ _ (withPrefix p)]
  · simp only [h0, hrs, htaken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
      Option.bind_none, List.nil_append, hpos]
    refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
    simp only [hfd, hmem, hle', Bool.and_true, Bool.true_and, eq_self_iff_true, ↓reduceIte,
      hsub, Nat.zero_add]
  · intro pe hpe acc
    obtain ⟨q, e⟩ := pe
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      have hr : r.taken = false := TcpLayerTopHandshakeSynSentAgreedBase.taken_false_of_ne
        (TcpLayerTopHandshakeSynSentAgreedBase.noProc_snoc_received hq)
      have hq0 : receiveState a' q = none :=
        receiveState_none_of_noProc a' q
          (TcpLayerTopHandshakeSynSentAgreedBase.noProc_append_left hq)
      dsimp only
      rw [receiveState_none_of_noProc a' _ hq, hq0, hr]
      simp
    | _ => rfl

/-! ### The same with a FIN outside the positions -/

/-- The arrival of a `<SYN,ACK>` with no prior receive state and no FIN, whose
receive positions are the first `k` octets after SEG.SEQ. -/
theorem receiveArrival_synText' {a' : Agreed} {p : List Event} {x : Rx}
    (htaken : x.taken = true) {k : Nat}
    (hoff : (x.seg.header.flags.fin &&
      (synTextPositions x.seg.header.seq k).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    receiveArrival a' p none x =
      some { next := UInt32.ofNat (x.seg.header.seq.toNat + 1 + k), queued := [],
             fin := none, finDone := false } := by
  have hle := le32_synTextPositions x.seg.header.seq k hk
  have hqs : (([] : List UInt32) ++ synTextPositions x.seg.header.seq k).filter
      (fun y => le32 (x.seg.header.seq + 1) y &&
        (match (none : Option UInt32) with | none => true | some f => le32 y f)) =
      synTextPositions x.seg.header.seq k := by
    rw [List.nil_append]
    apply List.filter_eq_self.mpr
    intro y hy
    simp [hle y hy]
  have hnext := consumePositions_synText x.seg.header.seq k hk
  have hdrop : (synTextPositions x.seg.header.seq k).filter
      (le32 (UInt32.ofNat (x.seg.header.seq.toNat + 1 + k))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    rw [le32_synTextPositions_next x.seg.header.seq k hk y hy]
    simp
  unfold receiveArrival
  simp only [htaken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_none, hoff,
    Bool.false_and, hpos, hest, Bool.true_or]
  rw [hqs, hnext, hdrop]
  simp

/-- The receive state after such a `<SYN,ACK>` that is the first segment
processed: RCV.NXT = SEG.SEQ + 1 + k, no FIN (RFC 9293 sections 3.10.7.3 and
3.10.7.4, seventh check). -/
theorem receiveState_synText' {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) {k : Nat}
    (hoff : (x.seg.header.flags.fin &&
      (synTextPositions x.seg.header.seq k).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    receiveState a' (p ++ [.received x]) =
      some { next := UInt32.ofNat (x.seg.header.seq.toNat + 1 + k), queued := x.d.queued,
             fin := none, finDone := false } := by
  have h0 : receiveState a' p = none := receiveState_none_of_noProc a' p hnp
  unfold receiveState
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  change receiveStep a' (receiveState a' p) (p, .received x) = _
  rw [h0]
  simp only [receiveStep, receiveArrival_synText' htaken hoff hpos hk hest, Option.map_some]
  simp

/-- No peer FIN after it. -/
theorem peerFinSeq_synText' {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) {k : Nat}
    (hoff : (x.seg.header.flags.fin &&
      (synTextPositions x.seg.header.seq k).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    peerFinSeq a' (p ++ [.received x]) = none := by
  unfold peerFinSeq
  rw [receiveState_synText' hnp htaken hoff hpos hk hest]
  rfl

/-- k data octets received. -/
theorem rcvdData_synText' {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) {k : Nat}
    (hoff : (x.seg.header.flags.fin &&
      (synTextPositions x.seg.header.seq k).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    rcvdData a' (p ++ [.received x]) = k := by
  have hs := x.seg.header.seq.toNat_lt
  unfold rcvdData
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.map_append, List.sum_append,
    List.sum_eq_zero (l := List.map _ (withPrefix p)), Nat.zero_add]
  rotate_left
  · intro n hn
    obtain ⟨⟨q, e⟩, hpe, rfl⟩ := List.mem_map.mp hn
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      dsimp only
      rw [receiveState_none_of_noProc a' _ hq]
      cases receiveState a' q <;> rfl
    | _ => rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [receiveState_synText' hnp htaken hoff hpos hk hest, receiveState_none_of_noProc a' p hnp]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
  rw [← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega)]
  omega

/-- The stream the receiver holds after such a `<SYN,ACK>`: the first `k`
octets of its text, in order. -/
theorem peerOctets_synText' {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true) {k : Nat}
    (hoff : (x.seg.header.flags.fin &&
      (synTextPositions x.seg.header.seq k).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length) (hd : x.seg.data.length < 4294967296)
    (hest : established a' (p ++ [.received x]) = true) :
    ∀ j < k, (peerOctets a' (p ++ [.received x]))[j]? = some (some (x.seg.data.getD j 0)) := by
  have hs := x.seg.header.seq.toNat_lt
  have hrs := receiveState_synText' hnp htaken hoff hpos hk hest
  have h0 : receiveState a' p = none := receiveState_none_of_noProc a' p hnp
  have hfresh : (receivePositions a' p x).filterMap (fun y =>
      if le32 (x.seg.header.seq + 1) y && !([] : List UInt32).contains y then
        (octetAt x.seg y).map (y, ·) else none) =
      (List.range k).map (fun i =>
        (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i), x.seg.data.getD i 0)) := by
    rw [hpos]
    unfold synTextPositions
    rw [List.filterMap_map]
    apply filterMap_eq_map_of
    intro i hi
    have hi' := List.mem_range.mp hi
    have hle : le32 (x.seg.header.seq + 1) (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i)) = true := by
      rw [← ofNat_toNat_succ]; exact le32_ofNat_true (by omega) (by omega)
    simp only [Function.comp_apply, hle, List.contains_nil, Bool.not_false, Bool.and_self,
      ↓reduceIte, octetAt_synText hsyn i (by omega) hd, Option.map_some]
  intro j hj
  unfold peerOctets recvOctets
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  have hpre : (withPrefix p).foldl (recvOctetStep a') ⟨[], []⟩ = ⟨[], []⟩ := recvOctets_noProc a' hnp
  rw [hpre]
  simp only [recvOctetStep, hrs, h0, Option.getD_none, htaken, Bool.not_false, Bool.and_self,
    ↓reduceIte, List.nil_append, hfresh]
  rw [← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega),
    show x.seg.header.seq.toNat + 1 + k - (x.seg.header.seq.toNat + 1) = k by omega]
  rw [filterMap_eq_map_of _ (fun i => List.lookup
      (UInt32.ofNat (x.seg.header.seq.toNat + 1) + UInt32.ofNat i)
      (List.map (fun i => (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i), List.getD x.seg.data i 0))
        (List.range k))) _ (fun i _ => by simp)]
  rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, ofNat32_add_eq,
    lookup_synText _ _ k hk j hj]
/-- Each of those octets is an accepted octet at its stream offset. -/
theorem acceptedBytes_synText' {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true) {k : Nat}
    (hoff : (x.seg.header.flags.fin &&
      (synTextPositions x.seg.header.seq k).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1))) = false)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq k)
    (hk : k < 2147483648) (hkd : k ≤ x.seg.data.length)
    (hest : established a' (p ++ [.received x]) = true) :
    ∀ j < k, (j, x.seg.data.getD j 0) ∈ acceptedBytes a' (p ++ [.received x]) := by
  have hs := x.seg.header.seq.toNat_lt
  have hrs := receiveState_synText' hnp htaken hoff hpos hk hest
  have h0 : receiveState a' p = none := receiveState_none_of_noProc a' p hnp
  intro j hj
  have hfd : x.seg.firstDataSeq = x.seg.header.seq + 1 := by
    unfold Segment.firstDataSeq; rw [hsyn]; rfl
  have hy : x.seg.header.seq + 1 + UInt32.ofNat j = UInt32.ofNat (x.seg.header.seq.toNat + 1 + j) :=
    (ofNat_toNat_succ_add _ _).symm
  have hmem : (synTextPositions x.seg.header.seq k).contains
      (x.seg.header.seq + 1 + UInt32.ofNat j) = true := by
    rw [hy, List.contains_iff_mem]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩
  have hle' : le32 (x.seg.header.seq + 1) (x.seg.header.seq + 1 + UInt32.ofNat j) = true := by
    rw [hy, ← ofNat_toNat_succ]; exact le32_ofNat_true (by omega) (by omega)
  have hsub : (x.seg.header.seq + 1 + UInt32.ofNat j - (x.seg.header.seq + 1)).toNat = j := by
    rw [hy, ← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega)]
    omega
  unfold acceptedBytes
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil, TcpLayerTopHandshakeSynSentEstKept.foldl_keep _ _ (withPrefix p)]
  · simp only [h0, hrs, htaken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
      Option.bind_none, List.nil_append, hpos]
    refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
    simp only [hfd, hmem, hle', Bool.and_true, Bool.true_and, eq_self_iff_true, ↓reduceIte,
      hsub, Nat.zero_add]
  · intro pe hpe acc
    obtain ⟨q, e⟩ := pe
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      have hr : r.taken = false := TcpLayerTopHandshakeSynSentAgreedBase.taken_false_of_ne
        (TcpLayerTopHandshakeSynSentAgreedBase.noProc_snoc_received hq)
      have hq0 : receiveState a' q = none :=
        receiveState_none_of_noProc a' q
          (TcpLayerTopHandshakeSynSentAgreedBase.noProc_append_left hq)
      dsimp only
      rw [receiveState_none_of_noProc a' _ hq, hq0, hr]
      simp
    | _ => rfl

/-- No data octet is received while no segment is processed. -/
theorem rcvdData_noProc (a : Agreed) {p : List Event} (hnp : NoProc p) : rcvdData a p = 0 := by
  unfold rcvdData
  apply List.sum_eq_zero
  intro n hn
  obtain ⟨⟨q, e⟩, hpe, rfl⟩ := List.mem_map.mp hn
  have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
  cases e with
  | received r =>
    dsimp only
    rw [receiveState_none_of_noProc a _ hq]
    cases receiveState a q <;> rfl
  | _ => rfl

/-- The receive urgent pointer after a `<SYN,ACK>` with URG that is the first
segment processed: SEG.UP - 1 octets past SEG.SEQ + 1 (RFC 9293 section
3.10.7.3: RCV.UP from SEG.SEQ + SEG.UP, and the stream starts at SEG.SEQ + 1;
an urgent pointer at or before SEG.SEQ + 1 is offset 0). -/
theorem rcvUpOffset_synText_urg {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (hact : x.d.action = .process) (hest : established a' (p ++ [.received x]) = true)
    (hph : phase a' p = .synSent) (hurg : x.seg.header.flags.urg = true) :
    rcvUpOffset a' (p ++ [.received x]) = some (x.seg.header.urgent.toNat - 1) := by
  have hpf : peerFinSeq a' p = none := by
    unfold peerFinSeq; rw [receiveState_none_of_noProc a' p hnp]; rfl
  have hrd : rcvdData a' p = 0 := rcvdData_noProc a' hnp
  have hs := x.seg.header.seq.toNat_lt
  have hU := x.seg.header.urgent.toNat_lt
  unfold rcvUpOffset
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil, TcpLayerTopHandshakeSynSentEstKept.foldl_keep _ _ (withPrefix p)]
  · simp only [hact, beq_self_eq_true, phase_synchronized_of_established hest, hpf, Option.isNone_none,
      Bool.and_self, ↓reduceIte]
    unfold rxUrgentOffset rxUrgent
    simp only [hurg, ↓reduceIte, hph, beq_self_eq_true, hrd, Nat.zero_add]
    by_cases h0 : x.seg.header.urgent.toNat = 0
    · have hle : le32 (x.seg.header.seq + 1)
          (x.seg.header.seq + UInt32.ofNat x.seg.header.urgent.toNat) = false := by
        rw [h0]
        simpa using TcpLayerTopDataProcPos.le32_succ_self_false x.seg.header.seq
      rw [hle, h0]
      simp
    · have hle : le32 (x.seg.header.seq + 1)
          (x.seg.header.seq + UInt32.ofNat x.seg.header.urgent.toNat) = true := by
        rw [le32_nat, decide_eq_true_eq]
        simp only [UInt32.toNat_add, ofNat32, UInt32.toNat_one, Nat.reducePow]
        omega
      rw [hle]
      simp only [↓reduceIte, Option.some.injEq]
      rw [UInt32.toNat_sub]
      simp only [UInt32.toNat_add, ofNat32, UInt32.toNat_one, Nat.reducePow]
      omega
  · intro pe hpe acc
    obtain ⟨q, e⟩ := pe
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      have hb : (r.d.action == .process) = false :=
        beq_false_of_ne (TcpLayerTopHandshakeSynSentAgreedBase.noProc_snoc_received hq)
      simp [hb]
    | _ => rfl

/-! ## A `<SYN,ACK>` whose FIN lies in the window -/

/-- The receive positions of a `<SYN,ACK>` of SEG.LEN `n + 1` that is the first
segment processed: SEG.SEQ + 1 up to the window of our last SYN. -/
theorem receivePositions_synSeg {a : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    {n : Nat} (hlen : x.seg.segLen = n + 1)
    {syn : Segment} (hlast : (ourSyns p).getLast? = some syn) (hn : n < 2147483648) :
    receivePositions a p x =
      synTextPositions x.seg.header.seq (min n syn.header.window.toNat) := by
  have hs := x.seg.header.seq.toNat_lt
  unfold receivePositions
  rw [TcpLayerTopHandshakeSynSentAgreedBase.peerSyn_none_of_noProc hnp, hlast, hlen,
    List.range_succ_eq_map]
  simp only [Option.isNone_none, ↓reduceIte, List.map_cons, List.map_map, List.filter_cons]
  have h0 : (x.seg.header.seq + UInt32.ofNat 0 != x.seg.header.seq) = false := by simp
  rw [h0]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  unfold synTextPositions
  have hfun : ((fun i => x.seg.header.seq + UInt32.ofNat i) ∘ Nat.succ) =
      (fun j => UInt32.ofNat (x.seg.header.seq.toNat + 1 + j)) := by
    funext j
    apply UInt32.toNat_inj.mp
    simp only [Function.comp_apply, UInt32.toNat_add, ofNat32, Nat.reducePow]
    omega
  rw [hfun, ← filter_range_lt, List.filter_map]
  congr 1
  apply List.filter_congr
  intro j hj
  have hj' : j < n := List.mem_range.mp hj
  simp only [Function.comp_apply]
  have hne : (UInt32.ofNat (x.seg.header.seq.toNat + 1 + j) != x.seg.header.seq) = true := by
    rw [bne_iff_ne]
    intro heq
    have := congrArg UInt32.toNat heq
    rw [ofNat32] at this
    omega
  have hin : inRange32 (x.seg.header.seq + 1) syn.header.window.toNat
      (UInt32.ofNat (x.seg.header.seq.toNat + 1 + j)) = decide (j < syn.header.window.toNat) := by
    rw [Bool.eq_iff_iff, inRange32_iff_nat, decide_eq_true_eq, ← ofNat_toNat_succ,
      ofNat32_sub_toNat (by omega) (by omega)]
    omega
  rw [hne, hin, Bool.true_and]

/-- The FIN of a `<SYN,ACK>` with `d` octets of text is the octet after them. -/
theorem finPosition_synText {x : Rx} {d : Nat} (hlen : x.seg.segLen = d + 2) :
    x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1) =
      UInt32.ofNat (x.seg.header.seq.toNat + 1 + d) := by
  have hs := x.seg.header.seq.toNat_lt
  apply UInt32.toNat_inj.mp
  rw [hlen]
  simp only [UInt32.toNat_add, ofNat32, Nat.reducePow]
  omega

/-- Every position lies at or before the last one. -/
theorem le32_synTextPositions_last (s : UInt32) (d : Nat) (hd : d + 1 < 2147483648) :
    ∀ y ∈ synTextPositions s (d + 1), le32 y (UInt32.ofNat (s.toNat + 1 + d)) = true := by
  intro y hy
  unfold synTextPositions at hy
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
  have hj' := List.mem_range.mp hj
  exact le32_ofNat_true (by omega) (by omega)

/-- The arrival of a `<SYN,ACK>` with no prior receive state whose `d` octets of
text and FIN all lie in the window: RCV.NXT passes the text and the FIN. -/
theorem receiveArrival_synTextFin {a' : Agreed} {p : List Event} {x : Rx}
    (htaken : x.taken = true) (hfin : x.seg.header.flags.fin = true)
    {d : Nat} (hlen : x.seg.segLen = d + 2)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq (d + 1))
    (hd : d + 1 < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    receiveArrival a' p none x =
      some { next := UInt32.ofNat (x.seg.header.seq.toNat + 1 + (d + 1)), queued := [],
             fin := some (UInt32.ofNat (x.seg.header.seq.toNat + 1 + d)), finDone := true } := by
  have hs := x.seg.header.seq.toNat_lt
  have hle := le32_synTextPositions x.seg.header.seq (d + 1) hd
  have hlast := le32_synTextPositions_last x.seg.header.seq d hd
  have hfp := finPosition_synText hlen
  have hcont : (synTextPositions x.seg.header.seq (d + 1)).contains
      (UInt32.ofNat (x.seg.header.seq.toNat + 1 + d)) = true := by
    rw [List.contains_iff_mem]
    exact List.mem_map.mpr ⟨d, List.mem_range.mpr (by omega), rfl⟩
  have hqs : (([] : List UInt32) ++ synTextPositions x.seg.header.seq (d + 1)).filter
      (fun y => le32 (x.seg.header.seq + 1) y &&
        (match (some (UInt32.ofNat (x.seg.header.seq.toNat + 1 + d)) : Option UInt32) with
         | none => true | some f => le32 y f)) =
      synTextPositions x.seg.header.seq (d + 1) := by
    rw [List.nil_append]
    apply List.filter_eq_self.mpr
    intro y hy
    have h2 := hlast y hy
    rw [ofNat_toNat_succ_add] at h2
    simp [hle y hy, h2]
  have hnext := consumePositions_synText x.seg.header.seq (d + 1) hd
  have hdrop : (synTextPositions x.seg.header.seq (d + 1)).filter
      (le32 (UInt32.ofNat (x.seg.header.seq.toNat + 1 + (d + 1)))) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro y hy
    rw [le32_synTextPositions_next x.seg.header.seq (d + 1) hd y hy]
    simp
  have hlt : lt32 (UInt32.ofNat (x.seg.header.seq.toNat + 1 + d))
      (UInt32.ofNat (x.seg.header.seq.toNat + 1 + (d + 1))) = true := by
    rw [TcpLayerArrive.lt32_nat, decide_eq_true_eq, ofNat32, ofNat32]
    omega
  have hlt' := hlt
  rw [ofNat_toNat_succ_add, ofNat_toNat_succ_add, UInt32.ofNat_add, UInt32.ofNat_one] at hlt'
  unfold receiveArrival
  simp only [htaken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_none, hfin,
    Bool.true_and, hpos, hest, Bool.true_or, hfp, hcont]
  rw [hqs, hnext, hdrop]
  simp [hlt, hlt']

/-- The receive state after such a `<SYN,ACK>`: RCV.NXT past the FIN, the FIN
taken (RFC 9293 section 3.10.7.4, eighth check). -/
theorem receiveState_synTextFin {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hfin : x.seg.header.flags.fin = true)
    {d : Nat} (hlen : x.seg.segLen = d + 2)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq (d + 1))
    (hd : d + 1 < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    receiveState a' (p ++ [.received x]) =
      some { next := UInt32.ofNat (x.seg.header.seq.toNat + 1 + (d + 1)), queued := x.d.queued,
             fin := some (UInt32.ofNat (x.seg.header.seq.toNat + 1 + d)), finDone := true } := by
  have h0 : receiveState a' p = none := receiveState_none_of_noProc a' p hnp
  unfold receiveState
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  change receiveStep a' (receiveState a' p) (p, .received x) = _
  rw [h0]
  simp only [receiveStep, receiveArrival_synTextFin htaken hfin hlen hpos hd hest, Option.map_some]
  simp

/-- The peer's FIN is the octet after the text. -/
theorem peerFinSeq_synTextFin {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hfin : x.seg.header.flags.fin = true)
    {d : Nat} (hlen : x.seg.segLen = d + 2)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq (d + 1))
    (hd : d + 1 < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    peerFinSeq a' (p ++ [.received x]) = some (UInt32.ofNat (x.seg.header.seq.toNat + 1 + d)) := by
  unfold peerFinSeq
  rw [receiveState_synTextFin hnp htaken hfin hlen hpos hd hest]
  rfl

/-- `d` data octets received: RCV.NXT passed the text and the FIN. -/
theorem rcvdData_synTextFin {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hfin : x.seg.header.flags.fin = true)
    {d : Nat} (hlen : x.seg.segLen = d + 2)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq (d + 1))
    (hd : d + 1 < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    rcvdData a' (p ++ [.received x]) = d := by
  have hs := x.seg.header.seq.toNat_lt
  unfold rcvdData
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.map_append, List.sum_append,
    List.sum_eq_zero (l := List.map _ (withPrefix p)), Nat.zero_add]
  rotate_left
  · intro n hn
    obtain ⟨⟨q, e⟩, hpe, rfl⟩ := List.mem_map.mp hn
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      dsimp only
      rw [receiveState_none_of_noProc a' _ hq]
      cases receiveState a' q <;> rfl
    | _ => rfl
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [receiveState_synTextFin hnp htaken hfin hlen hpos hd hest,
    receiveState_none_of_noProc a' p hnp]
  simp only [↓reduceIte]
  rw [← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega)]
  omega

/-- The FIN's position carries no octet of text. -/
theorem octetAt_synText_end {s : Segment} (hsyn : s.header.flags.syn = true)
    (hd : s.data.length < 4294967296) :
    octetAt s (UInt32.ofNat (s.header.seq.toNat + 1 + s.data.length)) = none := by
  have hs := s.header.seq.toNat_lt
  unfold octetAt Segment.firstDataSeq
  rw [hsyn]
  simp only [↓reduceIte]
  rw [← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega),
    show s.header.seq.toNat + 1 + s.data.length - (s.header.seq.toNat + 1) = s.data.length by omega]
  simp

/-- The stream after a `<SYN,ACK>` whose text and FIN were taken: its `d`
octets of text, in order (the FIN's position carries none). -/
theorem peerOctets_synTextFin {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true)
    (hfin : x.seg.header.flags.fin = true)
    {d : Nat} (hdd : x.seg.data.length = d) (hlen : x.seg.segLen = d + 2)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq (d + 1))
    (hd : d + 1 < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    ∀ j < d, (peerOctets a' (p ++ [.received x]))[j]? = some (some (x.seg.data.getD j 0)) := by
  have hs := x.seg.header.seq.toNat_lt
  have hrs := receiveState_synTextFin hnp htaken hfin hlen hpos hd hest
  have h0 : receiveState a' p = none := receiveState_none_of_noProc a' p hnp
  have hend : octetAt x.seg (UInt32.ofNat (x.seg.header.seq.toNat + 1 + d)) = none := by
    rw [← hdd]; exact octetAt_synText_end hsyn (by omega)
  have hfresh : (receivePositions a' p x).filterMap (fun y =>
      if le32 (x.seg.header.seq + 1) y && !([] : List UInt32).contains y then
        (octetAt x.seg y).map (y, ·) else none) =
      (List.range d).map (fun i =>
        (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i), x.seg.data.getD i 0)) := by
    rw [hpos]
    unfold synTextPositions
    rw [List.range_succ, List.map_append, List.filterMap_append]
    simp only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil, hend,
      Option.map_none, ite_self, List.append_nil]
    rw [List.filterMap_map]
    apply filterMap_eq_map_of
    intro i hi
    have hi' := List.mem_range.mp hi
    have hle : le32 (x.seg.header.seq + 1) (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i)) = true := by
      rw [← ofNat_toNat_succ]; exact le32_ofNat_true (by omega) (by omega)
    simp only [Function.comp_apply, hle, List.contains_nil, Bool.not_false, Bool.and_self,
      ↓reduceIte, octetAt_synText hsyn i (by omega) (by omega), Option.map_some]
  intro j hj
  unfold peerOctets recvOctets
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil]
  have hpre : (withPrefix p).foldl (recvOctetStep a') ⟨[], []⟩ = ⟨[], []⟩ := recvOctets_noProc a' hnp
  rw [hpre]
  simp only [recvOctetStep, hrs, h0, Option.getD_none, htaken, Bool.not_false, Bool.and_self,
    ↓reduceIte, List.nil_append, hfresh]
  rw [← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega),
    show x.seg.header.seq.toNat + 1 + (d + 1) - (x.seg.header.seq.toNat + 1) = d + 1 by omega,
    List.range_succ, List.filterMap_append]
  have heqd : (some (UInt32.ofNat (x.seg.header.seq.toNat + 1 + d)) ==
      some (UInt32.ofNat (x.seg.header.seq.toNat + 1) + UInt32.ofNat d)) = true := by
    rw [ofNat32_add_eq]; simp
  simp only [List.filterMap_cons, List.filterMap_nil, heqd, ↓reduceIte, List.append_nil]
  rw [filterMap_eq_map_of _ (fun i => List.lookup
      (UInt32.ofNat (x.seg.header.seq.toNat + 1) + UInt32.ofNat i)
      (List.map (fun i => (UInt32.ofNat (x.seg.header.seq.toNat + 1 + i), List.getD x.seg.data i 0))
        (List.range d))) _ (fun i hi => by
          have hi' := List.mem_range.mp hi
          have hne : (some (UInt32.ofNat (x.seg.header.seq.toNat + 1 + d)) ==
              some (UInt32.ofNat (x.seg.header.seq.toNat + 1) + UInt32.ofNat i)) = false := by
            rw [ofNat32_add_eq]
            simp only [beq_iff_eq, Option.some.injEq, beq_eq_false_iff_ne, ne_eq]
            intro heq
            have := congrArg UInt32.toNat heq
            rw [ofNat32, ofNat32] at this
            omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte])]
  rw [List.getElem?_map, List.getElem?_range hj, Option.map_some, ofNat32_add_eq,
    lookup_synText _ _ d (by omega) j hj]

/-- Each of those octets is an accepted octet at its offset (the FIN bounds
them). -/
theorem acceptedBytes_synTextFin {a' : Agreed} {p : List Event} {x : Rx} (hnp : NoProc p)
    (htaken : x.taken = true) (hsyn : x.seg.header.flags.syn = true)
    (hfin : x.seg.header.flags.fin = true)
    {d : Nat} (hdd : x.seg.data.length = d) (hlen : x.seg.segLen = d + 2)
    (hpos : receivePositions a' p x = synTextPositions x.seg.header.seq (d + 1))
    (hd : d + 1 < 2147483648)
    (hest : established a' (p ++ [.received x]) = true) :
    ∀ j < d, (j, x.seg.data.getD j 0) ∈ acceptedBytes a' (p ++ [.received x]) := by
  have hs := x.seg.header.seq.toNat_lt
  have hrs := receiveState_synTextFin hnp htaken hfin hlen hpos hd hest
  have h0 : receiveState a' p = none := receiveState_none_of_noProc a' p hnp
  intro j hj
  have hfd : x.seg.firstDataSeq = x.seg.header.seq + 1 := by
    unfold Segment.firstDataSeq; rw [hsyn]; rfl
  have hy : x.seg.header.seq + 1 + UInt32.ofNat j = UInt32.ofNat (x.seg.header.seq.toNat + 1 + j) :=
    (ofNat_toNat_succ_add _ _).symm
  have hmem : (synTextPositions x.seg.header.seq (d + 1)).contains
      (x.seg.header.seq + 1 + UInt32.ofNat j) = true := by
    rw [hy, List.contains_iff_mem]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), rfl⟩
  have hle' : le32 (x.seg.header.seq + 1) (x.seg.header.seq + 1 + UInt32.ofNat j) = true := by
    rw [hy, ← ofNat_toNat_succ]; exact le32_ofNat_true (by omega) (by omega)
  have hlt' : lt32 (x.seg.header.seq + 1 + UInt32.ofNat j)
      (UInt32.ofNat (x.seg.header.seq.toNat + 1 + d)) = true := by
    rw [hy, TcpLayerArrive.lt32_nat, decide_eq_true_eq, ofNat32, ofNat32]
    omega
  have hsub : (x.seg.header.seq + 1 + UInt32.ofNat j - (x.seg.header.seq + 1)).toNat = j := by
    rw [hy, ← ofNat_toNat_succ, ofNat32_sub_toNat (by omega) (by omega)]
    omega
  unfold acceptedBytes
  rw [TcpLayerTopHandshakeReclaim.withPrefix_snoc, List.foldl_append, List.foldl_cons,
    List.foldl_nil, TcpLayerTopHandshakeSynSentEstKept.foldl_keep _ _ (withPrefix p)]
  · simp only [h0, hrs, htaken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.bind_some,
      Option.bind_none, List.nil_append, hpos]
    refine List.mem_filterMap.mpr ⟨j, List.mem_range.mpr (by omega), ?_⟩
    simp only [hfd, hmem, hle', hlt', Bool.and_true, Bool.true_and, eq_self_iff_true, ↓reduceIte,
      hsub, Nat.zero_add]
  · intro pe hpe acc
    obtain ⟨q, e⟩ := pe
    have hq := TcpLayerTopHandshakeSynSentAgreedEventCommon.noProc_of_mem_withPrefix hnp hpe
    cases e with
    | received r =>
      have hr : r.taken = false := TcpLayerTopHandshakeSynSentAgreedBase.taken_false_of_ne
        (TcpLayerTopHandshakeSynSentAgreedBase.noProc_snoc_received hq)
      have hq0 : receiveState a' q = none :=
        receiveState_none_of_noProc a' q
          (TcpLayerTopHandshakeSynSentAgreedBase.noProc_append_left hq)
      dsimp only
      rw [receiveState_none_of_noProc a' _ hq, hq0, hr]
      simp
    | _ => rfl

/-- The octet after the first `d` lies outside the first `k ≤ d` positions. -/
theorem contains_synTextPositions_end (s : UInt32) {k d : Nat} (hk : k ≤ d)
    (hd : d < 2147483648) :
    (synTextPositions s k).contains (UInt32.ofNat (s.toNat + 1 + d)) = false := by
  have hs := s.toNat_lt
  cases hc : (synTextPositions s k).contains (UInt32.ofNat (s.toNat + 1 + d))
  · rfl
  · exfalso
    rw [List.contains_iff_mem] at hc
    unfold synTextPositions at hc
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp hc
    have hj' := List.mem_range.mp hj
    have := congrArg UInt32.toNat heq
    rw [ofNat32, ofNat32] at this
    omega

end TcpLayerTopHandshakeSynSentEstTextRecv

#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.receivePositions_synText
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.receiveState_synText
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.rcvdData_synText
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.peerOctets_synText
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.acceptedBytes_synText
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.peerFinSeq_synText
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.rcvUpOffset_synText_urg
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.receivePositions_synSeg
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.receiveState_synTextFin
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.peerFinSeq_synTextFin
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.rcvdData_synTextFin
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.peerOctets_synTextFin
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.acceptedBytes_synTextFin
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.receiveState_synText'
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.peerOctets_synText'
#print axioms TcpLayerTopHandshakeSynSentEstTextRecv.acceptedBytes_synText'
