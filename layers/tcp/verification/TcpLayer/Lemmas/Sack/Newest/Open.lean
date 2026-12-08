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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Sack.Newest

/-! # The newest octets of an arrival on a synchronized row (`TcpLayerTopSackNewestOpen`)

An arrival on a row whose peer SYN is processed brings the positions from `max pos RCV.NXT` to
`min (pos + SEG.LEN) RCV.EDGE` (`receivePositions_open`, `pos` the segment's start lifted at
RCV.NXT). `sackTrigger` keeps those in the segment's text and before a FIN kept before the
arrival, a run of consecutive positions, and of a segment that does not reach RCV.NXT only the
prefix the arrival retained. When the arrival did not advance the Acknowledgment
Number and names a newest octet, the segment starts past RCV.NXT and the octet is one of that
run (`newestOctet_snoc_open`): at or past `pos`, in the text, below RCV.EDGE and below the kept
FIN. Such an arrival leaves RCV.NXT where it was, so it consumes no FIN: after an arrival that
consumed the peer's FIN there is no newest octet (`newestOctet_snoc_open_finDone`). -/

open TcpProtoSpec
open TcpLayerTopInv
open TcpLayerTopDataProcPos (inRange32_iff_nat ofNat32_add_eq ofNat32_sub_toNat lifted_bounds
  ofNat32_lifted_eq receivePositions_open)
open TcpLayerArrive (ofNat32 lt32_nat)
open TcpLayerAcceptable (lifted)

set_option autoImplicit false

namespace TcpLayerTopSackNewest

/-- Filtering `range n` by a test that holds exactly on `[lo, hi)` leaves `[lo, hi)`. -/
private theorem range_filter_interval (n lo hi : Nat) (R : Nat → Bool)
    (hR : ∀ i, i < n → (R i = true ↔ lo ≤ i ∧ i < hi)) :
    ∀ m, m ≤ n → (List.range m).filter R = List.range' lo (min m hi - lo) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    rw [List.range_succ, List.filter_append, ih (by omega)]
    by_cases hin : lo ≤ m ∧ m < hi
    · have hr : R m = true := (hR m (by omega)).mpr hin
      have e : min (m + 1) hi - lo = (min m hi - lo) + 1 := by omega
      rw [e, List.range'_concat]
      simp only [List.filter_cons, hr, ↓reduceIte, List.filter_nil, Nat.one_mul]
      congr 2
      omega
    · have hr : R m = false := by
        cases h : R m with
        | false => rfl
        | true => exact absurd ((hR m (by omega)).mp h) hin
      have e : min (m + 1) hi - lo = min m hi - lo := by omega
      rw [e]
      simp [hr]

/-- An element at index `k < (l.takeWhile P).length` of `l.takeWhile P` is `l[k]` and satisfies `P`. -/
private theorem getElem_takeWhile_of_lt {α : Type} (l : List α) (P : α → Bool) {k : Nat}
    (hk : k < (l.takeWhile P).length) :
    ∃ hkl : k < l.length, (l.takeWhile P)[k]'hk = l[k]'hkl ∧ P (l[k]'hkl) = true := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases hp : P a
    · simp [hp] at hk
    · cases k with
      | zero => exact ⟨Nat.zero_lt_succ _, by simp [hp], hp⟩
      | succ k =>
        simp only [List.takeWhile_cons, hp, ↓reduceIte, List.length_cons] at hk
        obtain ⟨hkt, heq, hpk⟩ := ih (Nat.lt_of_succ_lt_succ hk)
        exact ⟨Nat.succ_lt_succ hkt, by simp [hp, heq], hpk⟩

/-- An octet in the range of a prefix `takeWhile` keeps is in the range of the whole list. -/
private theorem inRange32_takeWhile (l : List UInt32) (P : UInt32 → Bool) (d y : UInt32)
    (h : inRange32 ((l.takeWhile P).headD d) (l.takeWhile P).length y = true) :
    inRange32 (l.headD d) l.length y = true := by
  cases l with
  | nil =>
    rw [inRange32_iff_nat] at h
    simp at h
  | cons z t =>
    rw [inRange32_iff_nat] at h ⊢
    cases hp : P z
    · simp [hp] at h
    · simp only [List.takeWhile_cons, hp, ↓reduceIte, List.headD_cons, List.length_cons] at h ⊢
      have := (List.takeWhile_sublist (l := t) P).length_le
      omega

/-- The newest octets after an arrival on a row whose peer SYN is processed (RFC 2018 sections
4 and 8): when there is one, the segment starts past RCV.NXT, and the octet is the position `q`
of the segment's text with `q` below RCV.EDGE and below a FIN kept before the arrival, retained
in `x.d.queued`. -/
theorem newestOctet_snoc_open (a : Agreed) (p : List Event) (x : Rx) (nxt edge fin : Nat)
    (hpeer : (peerSyn p).isSome = true)
    (hnosyn : x.seg.header.flags.syn = false)
    (hnxt : x.d.rcvNxt = UInt32.ofNat nxt)
    (hwnd : x.d.rcvWnd = edge - nxt)
    (hnxt_ge : 4294967296 ≤ nxt)
    (hle : nxt ≤ edge)
    (hspan : edge - nxt ≤ 1073741824)
    (hdlen : x.seg.data.length ≤ 1073741824)
    (hsa : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true)
    (hfin : (receiveState a p).bind (·.fin) = none ∨
      ((receiveState a p).bind (·.fin) = some (UInt32.ofNat fin) ∧ nxt ≤ fin ∧ fin < edge))
    (y : UInt32) (hy : newestOctet a (p ++ [.received x]) y = true) :
    nxt < lifted nxt x.seg.header.seq.toNat ∧
      ∃ q, lifted nxt x.seg.header.seq.toNat ≤ q ∧
        q < lifted nxt x.seg.header.seq.toNat + x.seg.data.length ∧ q < edge ∧
        ((receiveState a p).bind (·.fin) = some (UInt32.ofNat fin) → q < fin) ∧
        y = UInt32.ofNat q ∧ y ∈ x.d.queued := by
  have hbd := lifted_bounds nxt x.seg.header.seq.toNat hnxt_ge x.seg.header.seq.toBitVec.isLt
  have hpos_mod : UInt32.ofNat (lifted nxt x.seg.header.seq.toNat) = x.seg.header.seq :=
    ofNat32_lifted_eq nxt x.seg.header.seq hnxt_ge
  generalize hposq : lifted nxt x.seg.header.seq.toNat = pos at hbd hpos_mod ⊢
  have hfirst : x.seg.firstDataSeq = x.seg.header.seq := by
    simp [Segment.firstDataSeq, hnosyn]
  have hseglen : x.seg.segLen ≤ x.seg.data.length + 1 := by
    cases hf : x.seg.header.flags.fin <;> simp [Segment.segLen, hnosyn, hf]
  have hg : ∀ i, x.seg.header.seq + UInt32.ofNat i = UInt32.ofNat (pos + i) := fun i => by
    rw [← hpos_mod, ofNat32_add_eq]
  have hposs := (receivePositions_open a p x nxt edge hpeer hnosyn hnxt hwnd hnxt_ge hle hspan
    hdlen hsa).2
  rw [hposq] at hposs
  -- the positions `sackTrigger` keeps, read on the index `i` of the segment's octets
  let F : UInt32 → Bool := fun y => match (receiveState a p).bind (·.fin) with
    | some f => lt32 y f
    | none => true
  let T : UInt32 → Bool := fun y => inRange32 x.seg.firstDataSeq x.seg.data.length y && F y
  obtain ⟨P, hrp⟩ : ∃ P : UInt32 → Bool, receivePositions a p x =
      ((List.range x.seg.segLen).map (fun i => x.seg.header.seq + UInt32.ofNat i)).filter P :=
    ⟨_, rfl⟩
  have htp : acceptedPositions a p x = (receivePositions a p x).filter T := rfl
  let hi := min (min x.seg.data.length (edge - pos))
    (match (receiveState a p).bind (·.fin) with
     | some _ => fin - pos
     | none => x.seg.segLen)
  have hR : ∀ i, i < x.seg.segLen →
      ((P (x.seg.header.seq + UInt32.ofNat i) && T (x.seg.header.seq + UInt32.ofNat i)) = true ↔
        nxt - pos ≤ i ∧ i < min x.seg.segLen hi) := by
    intro i hi_lt
    have hmemP : P (x.seg.header.seq + UInt32.ofNat i) = true ↔
        nxt ≤ pos + i ∧ pos + i < edge := by
      have hmem : x.seg.header.seq + UInt32.ofNat i ∈ receivePositions a p x ↔
          P (x.seg.header.seq + UInt32.ofNat i) = true := by
        rw [hrp, List.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨List.mem_map.mpr ⟨i, List.mem_range.mpr hi_lt, rfl⟩, h⟩⟩
      rw [← hmem, hposs, hg]
      constructor
      · rintro ⟨q, h1, h2, heq⟩
        have hmod : (pos + i) % 4294967296 = q % 4294967296 := by
          have := congrArg UInt32.toNat heq
          simpa [ofNat32] using this
        have h1' := Nat.max_le.mp h1
        have h2' := Nat.lt_min.mp h2
        have hqq : q = pos + i := by omega
        subst hqq
        exact ⟨h1'.2, h2'.2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨pos + i, Nat.max_le.mpr ⟨by omega, h1⟩, Nat.lt_min.mpr ⟨by omega, h2⟩, rfl⟩
    have hdata : inRange32 x.seg.firstDataSeq x.seg.data.length
        (x.seg.header.seq + UInt32.ofNat i) = true ↔ i < x.seg.data.length := by
      rw [inRange32_iff_nat, hfirst, hg, ← hpos_mod,
        ofNat32_sub_toNat (Nat.le_add_right pos i) (by omega)]
      simp only [Nat.add_sub_cancel_left]
    have hF : nxt ≤ pos + i → pos + i < edge →
        (F (x.seg.header.seq + UInt32.ofNat i) = true ↔
          (match (receiveState a p).bind (·.fin) with
           | some _ => pos + i < fin
           | none => True)) := by
      intro hl hr
      rcases hfin with hnone | ⟨hsome, hf1, hf2⟩
      · simp only [F, hnone]
      · simp only [F, hsome, hg]
        rw [lt32_nat, ofNat32, ofNat32]
        simp only [decide_eq_true_eq]
        constructor <;> intro h <;> omega
    simp only [T, Bool.and_eq_true]
    constructor
    · rintro ⟨hp, hd, hf⟩
      obtain ⟨h1, h2⟩ := hmemP.mp hp
      have hd' := hdata.mp hd
      have hf' := (hF h1 h2).mp hf
      refine ⟨by omega, Nat.lt_min.mpr ⟨hi_lt, ?_⟩⟩
      rcases hfin with hnone | ⟨hsome, -, -⟩
      · simp only [hi, hnone]; omega
      · have hf'' : pos + i < fin := by rw [hsome] at hf'; exact hf'
        simp only [hi, hsome]; omega
    · rintro ⟨h1, h2⟩
      have h2' := Nat.lt_min.mp h2
      have hlo : nxt ≤ pos + i := by omega
      have hhi : pos + i < edge := by simp only [hi] at h2'; omega
      refine ⟨hmemP.mpr ⟨hlo, hhi⟩, hdata.mpr (by simp only [hi] at h2'; omega),
        (hF hlo hhi).mpr ?_⟩
      rcases hfin with hnone | ⟨hsome, -, -⟩
      · rw [hnone]; trivial
      · rw [hsome]; show pos + i < fin; simp only [hi, hsome] at h2'; omega
  have hshape : acceptedPositions a p x =
      (List.range' (nxt - pos) (min x.seg.segLen hi - (nxt - pos))).map
        (fun i => x.seg.header.seq + UInt32.ofNat i) := by
    rw [htp, hrp, List.filter_filter, List.filter_map,
      range_filter_interval x.seg.segLen (nxt - pos) (min x.seg.segLen hi) _ (fun i hi_lt => ?_)
        x.seg.segLen (Nat.le_refl _)]
    · have e : min x.seg.segLen (min x.seg.segLen hi) = min x.seg.segLen hi := by omega
      rw [e]
    · simp only [Function.comp_apply]
      rw [Bool.and_comm]
      exact hR i hi_lt
  rw [newestOctet_snoc_received] at hy
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy
  obtain ⟨⟨-, hadv⟩, hretained⟩ := hy
  have hin := inRange32_takeWhile _ _ _ _ hretained
  rw [hshape, List.length_map, List.length_range'] at hin
  -- no octet once the segment reaches RCV.NXT: an advance, or every position below it
  have hpast : nxt < pos := by
    by_contra hge
    have hge' : pos ≤ nxt := by omega
    by_cases hreach : nxt - pos < x.seg.data.length
    · have htrue : inRange32 x.seg.firstDataSeq x.seg.data.length x.d.rcvNxt = true := by
        rw [hfirst, hnxt, inRange32_iff_nat, ← hpos_mod, ofNat32_sub_toNat hge' (by omega)]
        exact hreach
      rw [htrue] at hadv
      cases hadv
    · have hzero : min x.seg.segLen hi - (nxt - pos) = 0 := by simp only [hi]; omega
      rw [hzero, inRange32_iff_nat] at hin
      exact absurd hin (by simp)
  have hlo0 : nxt - pos = 0 := by omega
  rw [hlo0] at hin
  have hhead : (List.map (fun i => x.seg.header.seq + UInt32.ofNat i)
      (List.range' 0 (min x.seg.segLen hi))).headD x.seg.firstDataSeq = x.seg.header.seq := by
    cases h : min x.seg.segLen hi with
    | zero => simp [hfirst]
    | succ k => simp [List.range'_succ]
  rw [Nat.sub_zero, hhead, inRange32_iff_nat] at hin
  have hy_queued : y ∈ x.d.queued := by
    have hshape0 : acceptedPositions a p x =
        (List.range' 0 (min x.seg.segLen hi)).map (fun i => x.seg.header.seq + UInt32.ofNat i) := by
      simpa [hlo0] using hshape
    rw [inRange32_iff_nat] at hretained
    have htlen : 0 < (triggerPositions a p x).length := by omega
    have hthead : (triggerPositions a p x).headD x.seg.firstDataSeq = x.seg.header.seq := by
      obtain ⟨h0l, h0eq, -⟩ := getElem_takeWhile_of_lt (acceptedPositions a p x)
        (fun z => inRange32 x.seg.firstDataSeq x.seg.data.length x.d.rcvNxt || x.d.queued.contains z)
        htlen
      have hheadD : ∀ (l : List UInt32) (hl : 0 < l.length), l.headD x.seg.firstDataSeq = l[0]'hl := by
        intro l hl
        cases l with
        | nil => simp at hl
        | cons _ _ => rfl
      rw [hheadD (triggerPositions a p x) htlen]
      change (List.takeWhile _ (acceptedPositions a p x))[0]'htlen = x.seg.header.seq
      rw [h0eq]
      simp [hshape0]
    rw [hthead] at hretained
    obtain ⟨hkl, -, hpk⟩ := getElem_takeWhile_of_lt (acceptedPositions a p x)
      (fun z => inRange32 x.seg.firstDataSeq x.seg.data.length x.d.rcvNxt || x.d.queued.contains z)
      hretained
    have helem : (acceptedPositions a p x)[(y - x.seg.header.seq).toNat]'hkl = y := by
      simp only [hshape0, List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul,
        UInt32.ofNat_toNat]
      rw [UInt32.add_comm, UInt32.sub_add_cancel]
    rw [helem, hadv, Bool.false_or] at hpk
    exact List.contains_iff_mem.mp hpk
  refine ⟨hpast, pos + (y - x.seg.header.seq).toNat, Nat.le_add_right _ _, ?_, ?_, ?_, ?_, hy_queued⟩
  · have := Nat.lt_min.mp hin; simp only [hi] at this; omega
  · have := Nat.lt_min.mp hin; simp only [hi] at this; omega
  · intro hsome
    have := (Nat.lt_min.mp hin).2
    simp only [hi, hsome] at this
    omega
  · rw [← hg, UInt32.ofNat_toNat, UInt32.add_comm, UInt32.sub_add_cancel]


/-- Consuming from a cursor no queued position names stays at the cursor. -/
private theorem consumePositions_stop (k : Nat) (n : UInt32) (qs : List UInt32) (h : n ∉ qs) :
    consumePositions k n qs = n := by
  cases k with
  | zero => rfl
  | succ k => simp [consumePositions, h]

/-- An arrival on a pending receive state that names no position at RCV.NXT and whose FIN, and
the FIN kept before it, lie ahead of RCV.NXT leaves the peer's FIN unconsumed. -/
private theorem receiveArrival_pending (a : Agreed) (p : List Event) (x : Rx) (rs : ReceiveState)
    (htaken : x.taken = true) (hpend : rs.finDone = false)
    (hstop : rs.next ∉ rs.queued ++ receivePositions a p x)
    (hold : ∀ f, rs.fin = some f → lt32 f rs.next = false)
    (hseg : (receivePositions a p x).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1)) = true →
      lt32 (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1)) rs.next = false) :
    ∃ q, receiveArrival a p (some rs) x = some q ∧ q.finDone = false := by
  have hcons : ∀ P : UInt32 → Bool,
      consumePositions ((rs.queued ++ receivePositions a p x).filter P).length rs.next
        ((rs.queued ++ receivePositions a p x).filter P) = rs.next :=
    fun P => consumePositions_stop _ _ _ (fun hm => hstop (List.mem_filter.mp hm).1)
  unfold receiveArrival
  simp only [htaken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some, hpend]
  refine ⟨_, rfl, ?_⟩
  dsimp only
  simp only [hcons, ite_self]
  split
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    have hfp := hseg hc.2
    split
    · rename_i f hf
      simp only [Option.any_some]
      split <;> simp [hfp, hold f hf]
    · simp [hfp]
  · cases hf : rs.fin with
    | none => rfl
    | some f => simp [hold f hf]

/-- **No newest octet after the peer's FIN is consumed** by an arrival on a synchronized row
whose FIN was pending, with the queue and the kept FIN strictly ahead of RCV.NXT: a newest octet
needs a segment that starts past RCV.NXT (`newestOctet_snoc_open`), and such a segment leaves
RCV.NXT and the FIN where they were. -/
theorem newestOctet_snoc_open_finDone (a : Agreed) (p : List Event) (x : Rx) (nxt edge : Nat)
    (hpeer : (peerSyn p).isSome = true)
    (hnosyn : x.seg.header.flags.syn = false)
    (hnxt : x.d.rcvNxt = UInt32.ofNat nxt)
    (hwnd : x.d.rcvWnd = edge - nxt)
    (hnxt_ge : 4294967296 ≤ nxt)
    (hle : nxt ≤ edge)
    (hspan : edge - nxt ≤ 1073741824)
    (hdlen : x.seg.data.length ≤ 1073741824)
    (hsa : ∀ w ∈ sentAcks a p, ∀ y,
      le32 (UInt32.ofNat nxt) y = true →
      inRange32 w.1 w.2 y = true →
      inRange32 (UInt32.ofNat nxt) (edge - nxt) y = true)
    (rs : ReceiveState) (hrs : receiveState a p = some rs) (hnext : rs.next = UInt32.ofNat nxt)
    (hpend : rs.finDone = false)
    (hrsfin : rs.fin = none ∨ ∃ F, nxt < F ∧ F < edge ∧ rs.fin = some (UInt32.ofNat F))
    (hqueued : ∀ y ∈ rs.queued, ∃ q, nxt < q ∧ q < edge ∧ y = UInt32.ofNat q)
    (hdone : ∃ rs', receiveState a (p ++ [.received x]) = some rs' ∧ rs'.finDone = true)
    (y : UInt32) : newestOctet a (p ++ [.received x]) y = false := by
  cases hy : newestOctet a (p ++ [.received x]) y
  · rfl
  exfalso
  have htaken : x.taken = true := by
    rw [newestOctet_snoc_received] at hy
    simp only [Bool.and_eq_true] at hy
    exact hy.1.1
  obtain ⟨fin, hfin⟩ : ∃ fin, (receiveState a p).bind (·.fin) = none ∨
      ((receiveState a p).bind (·.fin) = some (UInt32.ofNat fin) ∧ nxt ≤ fin ∧ fin < edge) := by
    rcases hrsfin with hn | ⟨F, h1, h2, hF⟩
    · exact ⟨0, Or.inl (by rw [hrs, Option.bind_some, hn])⟩
    · exact ⟨F, Or.inr ⟨by rw [hrs, Option.bind_some, hF], h1.le, h2⟩⟩
  obtain ⟨hpast, -⟩ := newestOctet_snoc_open a p x nxt edge fin hpeer hnosyn hnxt hwnd hnxt_ge hle
    hspan hdlen hsa hfin y hy
  have hposs := (receivePositions_open a p x nxt edge hpeer hnosyn hnxt hwnd hnxt_ge hle hspan
    hdlen hsa).2
  -- every position the arrival brings lies past RCV.NXT and below RCV.EDGE
  have habove : ∀ z ∈ receivePositions a p x, ∃ q, nxt < q ∧ q < edge ∧ z = UInt32.ofNat q := by
    intro z hz
    obtain ⟨q, h1, h2, rfl⟩ := (hposs z).mp hz
    exact ⟨q, by have := Nat.max_le.mp h1; omega, (Nat.lt_min.mp h2).2, rfl⟩
  have hne : ∀ q, nxt < q → q < edge → UInt32.ofNat q ≠ UInt32.ofNat nxt := by
    intro q h1 h2 he
    have := congrArg UInt32.toNat he
    rw [ofNat32, ofNat32] at this
    omega
  have hnotlt : ∀ q, nxt < q → q < edge → lt32 (UInt32.ofNat q) (UInt32.ofNat nxt) = false := by
    intro q h1 h2
    rw [lt32_nat, ofNat32, ofNat32]
    simp only [decide_eq_false_iff_not]
    omega
  have hstop : rs.next ∉ rs.queued ++ receivePositions a p x := by
    rw [hnext]
    intro hm
    rcases List.mem_append.mp hm with hq | hq
    · obtain ⟨q, h1, h2, he⟩ := hqueued _ hq
      exact hne q h1 h2 he.symm
    · obtain ⟨q, h1, h2, he⟩ := habove _ hq
      exact hne q h1 h2 he.symm
  have hold : ∀ f, rs.fin = some f → lt32 f rs.next = false := by
    intro f hf
    rcases hrsfin with hn | ⟨F, h1, h2, hF⟩
    · rw [hn] at hf; cases hf
    · rw [hF] at hf
      obtain rfl := Option.some.inj hf
      rw [hnext]
      exact hnotlt F h1 h2
  have hsegfin : (receivePositions a p x).contains
        (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1)) = true →
      lt32 (x.seg.header.seq + UInt32.ofNat (x.seg.segLen - 1)) rs.next = false := by
    intro hc
    obtain ⟨q, h1, h2, he⟩ := habove _ (List.contains_iff_mem.mp hc)
    rw [he, hnext]
    exact hnotlt q h1 h2
  obtain ⟨q, harr, hq⟩ := receiveArrival_pending a p x rs htaken hpend hstop hold hsegfin
  obtain ⟨rs', hrs', hdone'⟩ := hdone
  have hafter : (receiveState a (p ++ [.received x])).map (·.finDone) = some q.finDone := by
    unfold receiveState
    rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change (receiveStep a (receiveState a p) (p, .received x)).map (·.finDone) = _
    rw [hrs]
    simp only [receiveStep, harr, Option.map_some]
  rw [hrs', Option.map_some, hq, hdone'] at hafter
  cases hafter

end TcpLayerTopSackNewest
