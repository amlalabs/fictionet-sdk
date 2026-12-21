import RfcFormTcpReading
import TcpProtoSpec.ResetProgress
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Base
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.User.Common

/-! # Phase 1 (`Handshake`), SYN-SENT: the congestion functions do not read the agreed values

Before the peer's SYN is processed (RFC 9293 §3.10.7.3) no received segment
of the log was processed (`NoProc`). Then `sndShiftNow` is 0 for every
`Agreed`, so the send state after any one more entry is the same for any two
`Agreed` values (`sndState_snoc_eqA`), and every rfc/tcp function the
congestion, ECN and loss rules read gives the same value for any two
`Agreed` values on every prefix of such a log. RFC 6675 §4 `IsLost`
(`sackIsLost`) reads `Agreed.sendMss` only to size the SACKed octets, and no
SACK block was processed, so it is `false` for every `Agreed`.

Each lemma is stated for one log with `NoProc` (for a protocol log) or
`NoProc (proj tr)` (for an endpoint log); the `*_take` forms state it for every
prefix `tr.take k` of an endpoint log, the shape the rules read.
-/

open TcpProtoSpec TcpLayerTopHandshakeSynSentAgreedBase TcpLayerTopHandshakeSynSentAgreedEventCommon

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentAgreedCongFns

variable {Message : Type}

/-! ## Prefixes of a log with `NoProc` -/

theorem map_congr_mem {α β : Type} :
    ∀ {l : List α} {f g : α → β}, (∀ x ∈ l, f x = g x) → l.map f = l.map g
  | [], _, _, _ => rfl
  | x :: t, f, g, h => by
    simp only [List.map_cons]
    rw [h x (by simp), map_congr_mem (l := t) (f := f) (g := g) (fun y hy => h y (by simp [hy]))]

theorem filterMap_congr_mem {α β : Type} :
    ∀ {l : List α} {f g : α → Option β}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _, _, _ => rfl
  | x :: t, f, g, h => by
    simp only [List.filterMap_cons]
    rw [h x (by simp), filterMap_congr_mem (l := t) (f := f) (g := g) (fun y hy => h y (by simp [hy]))]

theorem foldl_fix {α β : Type} (f : β → α → β) (b : β) :
    ∀ (l : List α), (∀ x ∈ l, f b x = b) → l.foldl f b = b
  | [], _ => rfl
  | x :: t, h => by
    simp only [List.foldl_cons]
    rw [h x (by simp)]
    exact foldl_fix f b t (fun y hy => h y (by simp [hy]))

theorem prefixesAux_mem {α : Type} :
    ∀ (acc l : List α) (pe : List α × α), pe ∈ prefixesAux acc l → ∃ r, pe.1 ++ pe.2 :: r = acc ++ l
  | _, [], _, h => by simp [prefixesAux] at h
  | acc, e :: l, pe, h => by
    simp only [prefixesAux, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨l, rfl⟩
    · obtain ⟨r, hr⟩ := prefixesAux_mem (acc ++ [e]) l pe h
      exact ⟨r, by rw [hr]; simp⟩

theorem prefixes_mem {α : Type} {l : List α} {pe : List α × α} (h : pe ∈ prefixes l) :
    ∃ r, pe.1 ++ pe.2 :: r = l := by
  simpa using prefixesAux_mem [] l pe h

theorem proj_app (q r : List (Entry Message)) : proj (q ++ r) = proj q ++ proj r := by
  simp only [proj, List.filterMap_append]

theorem np_prefix {tr q : List (Entry Message)} (h : NoProc (proj tr)) (hq : ∃ r, q ++ r = tr) :
    NoProc (proj q) := by
  obtain ⟨r, rfl⟩ := hq
  rw [proj_app] at h
  exact noProc_append_left h

theorem np_take {tr : List (Entry Message)} (h : NoProc (proj tr)) (k : Nat) :
    NoProc (proj (tr.take k)) :=
  np_prefix h ⟨tr.drop k, List.take_append_drop k tr⟩

theorem np_prefixes {tr : List (Entry Message)} {pe : List (Entry Message) × Entry Message}
    (h : NoProc (proj tr)) (hpe : pe ∈ prefixes tr) : NoProc (proj pe.1) := by
  obtain ⟨r, hr⟩ := prefixes_mem hpe
  exact np_prefix h ⟨pe.2 :: r, hr⟩

theorem np_prefixes_snoc {tr : List (Entry Message)} {pe : List (Entry Message) × Entry Message}
    (h : NoProc (proj tr)) (hpe : pe ∈ prefixes tr) : NoProc (proj (pe.1 ++ [pe.2])) := by
  obtain ⟨r, hr⟩ := prefixes_mem hpe
  exact np_prefix h ⟨r, by rw [← hr]; simp⟩

/-- A received entry of an endpoint log with `NoProc` was not processed. -/
theorem notProc_of_mem {tr : List (Entry Message)} (h : NoProc (proj tr)) {x : Rx} {m : RecvMore}
    (hm : Entry.received x m ∈ tr) : x.d.action ≠ .process :=
  h x (by
    simp only [rxs, proj, List.mem_filterMap]
    exact ⟨.received x, ⟨.received x m, hm, rfl⟩, rfl⟩)

theorem notProc_of_getElem {tr : List (Entry Message)} (h : NoProc (proj tr)) {i : Nat} {x : Rx}
    {m : RecvMore} (hi : tr[i]? = some (.received x m)) : x.d.action ≠ .process :=
  notProc_of_mem h (List.mem_of_getElem? hi)

/-! ## Functions of the protocol log -/

theorem sndStep_eqA (a a' : Agreed) (pe : List Event × Event) (h : NoProc pe.1) (st : SndState) :
    sndStep a st pe = sndStep a' st pe := by
  unfold sndStep
  simp only [sndShiftNow_noProc a h, sndShiftNow_noProc a' h]

/-- The send state after one more entry, whatever it is. -/
theorem sndState_snoc_eqA (a a' : Agreed) {p : List Event} (h : NoProc p) (e : Event) :
    sndState a (p ++ [e]) = sndState a' (p ++ [e]) := by
  have h1 : List.foldl (sndStep a) SndState.init (withPrefix p) =
      List.foldl (sndStep a') SndState.init (withPrefix p) := sndState_agreed_noProc a a' p h
  simp only [sndState, Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [h1]
  exact sndStep_eqA a a' (p, e) h _

theorem established_eqA (a a' : Agreed) {p : List Event} (h : NoProc p) :
    established a p = established a' p := by
  rw [established_false a h, established_false a' h]

theorem streamSend_eqA (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    streamSend a p s = streamSend a' p s := by
  simp only [streamSend, sndState_agreed_noProc a a' p h]

theorem earliestOutstanding_eqA (a a' : Agreed) {p : List Event} (h : NoProc p) :
    earliestOutstanding a p = earliestOutstanding a' p := by
  simp only [earliestOutstanding, sndState_agreed_noProc a a' p h]

theorem flightSize_eqA (a a' : Agreed) {p : List Event} (h : NoProc p) :
    flightSize a p = flightSize a' p := by
  simp only [flightSize, sndState_agreed_noProc a a' p h]

theorem isDuplicateAck_eqA (a a' : Agreed) {p : List Event} (h : NoProc p) (x : Rx) :
    isDuplicateAck a p x = isDuplicateAck a' p x := by
  simp only [isDuplicateAck, sndState_agreed_noProc a a' p h]

theorem newSackInfo_eqA (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr)) :
    newSackInfo a tr = newSackInfo a' tr := by
  have hf : ∀ b : Agreed, (prefixes tr).filter (dupAckEntry b) = [] := by
    intro b
    rw [List.filter_eq_nil_iff]
    intro q hq
    obtain ⟨q1, e⟩ := q
    cases e with
    | received x m =>
      obtain ⟨r, hr⟩ := prefixes_mem hq
      have he : Entry.received x m ∈ tr := by rw [← hr]; simp
      have hp : (x.d.action == .process) = false := beq_false_of_ne (notProc_of_mem h he)
      simp [dupAckEntry, isDuplicateAck, hp]
    | _ => simp [dupAckEntry]
  unfold newSackInfo
  rw [hf a, hf a']; rfl

theorem acksNew_eqA (a a' : Agreed) {p : List Event} (h : NoProc p) (x : Rx) :
    acksNew a p x = acksNew a' p x := by
  simp only [acksNew, sndState_agreed_noProc a a' p h, sndState_snoc_eqA a a' h]

theorem newOctets_eqA (a a' : Agreed) {p : List Event} (h : NoProc p) (s : Segment) :
    newOctets a p s = newOctets a' p s := by
  simp only [newOctets, streamSend_eqA a a' h, sentBefore_agreed a a' h]

theorem ackedStreamOffset_eqA (a a' : Agreed) {p : List Event} (h : NoProc p) :
    ackedStreamOffset a p = ackedStreamOffset a' p := by
  unfold ackedStreamOffset
  apply foldl_congr_mem
  intro acc pe hpe
  have hq := noProc_fst_of_mem_withPrefix h hpe
  simp only [sndState_agreed_noProc a a' _ hq, sndStep_eqA a a' pe hq]

/-! ## Functions of the endpoint log -/

section Entries

variable (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
include h

theorem dupAcks_eqA : dupAcks a tr = dupAcks a' tr := by
  unfold dupAcks
  apply foldl_congr_mem
  intro n pe hpe
  have hq := np_prefixes h hpe
  simp only [acksNew_eqA a a' hq, isDuplicateAck_eqA a a' hq]

theorem sackDupAcks_zero : sackDupAcks a tr = 0 := by
  have aux : ∀ {q : List (Entry Message)}, NoProc (proj q) → sackDupAcks a q = 0 := by
    intro q
    induction q using List.reverseRecOn with
    | nil => intro _; rfl
    | append_singleton q e ih =>
      intro hq'
      have hq : NoProc (proj q) := fun x hx =>
        hq' x (by simp only [proj, rxs, List.filterMap_append, List.mem_append] at hx ⊢; exact Or.inl hx)
      have hih := ih hq
      unfold sackDupAcks at hih ⊢
      rw [prefixes_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, hih]
      cases e with
      | received r m =>
        have hr : (r.d.action == .process) = false :=
          beq_false_of_ne (hq' r (by simp [proj, Entry.event?, rxs, Event.rx?]))
        have hsd : isSackDupAck a q r = false := by unfold isSackDupAck; simp [hr]
        simp [hsd]
      | timerExpired _ => rfl
      | _ => rfl
  exact aux h

theorem sackDupAcks_eqA : sackDupAcks a tr = sackDupAcks a' tr := by
  rw [sackDupAcks_zero a h, sackDupAcks_zero a' h]

theorem inRecovery_eqA : inRecovery a tr = inRecovery a' tr := by
  unfold inRecovery
  apply foldl_congr_mem
  intro r pe hpe
  have hq := np_prefixes h hpe
  simp only [acksNew_eqA a a' hq,
    TcpLayerTopHandshakeSynSentAgreedUserCommon.fastRetransmitRecord_noProc a hq,
    TcpLayerTopHandshakeSynSentAgreedUserCommon.fastRetransmitRecord_noProc a' hq]

theorem outstandingSegments_eqA : outstandingSegments a tr = outstandingSegments a' tr := by
  simp only [outstandingSegments, sndState_agreed_noProc a a' _ h]
  refine congrArg (fun l : List UInt32 => (List.eraseDups l).length) ?_
  apply filterMap_congr_mem
  intro pe hpe
  have hq := np_prefixes h hpe
  simp only [streamSend_eqA a a' hq]

theorem lossEpisode_eqA : lossEpisode a tr = lossEpisode a' tr := by
  unfold lossEpisode
  apply foldl_congr_mem
  intro acc pe hpe
  have hq := np_prefixes h hpe
  have hqe := np_prefixes_snoc h hpe
  simp only [sndState_agreed_noProc a a' _ hq, sndState_agreed_noProc a a' _ hqe,
    outstandingSegments_eqA a a' hq, streamSend_eqA a a' hq, acksNew_eqA a a' hq]

theorem repairs_eqA (x : Rx) : repairs a tr x = repairs a' tr x := by
  unfold repairs
  simp only [lossEpisode_eqA a a' h, sndState_snoc_eqA a a' h, acksNew_eqA a a' h]

theorem caGrowth_eqA : caGrowth a tr = caGrowth a' tr := by
  unfold caGrowth
  cases lastTrigger tr with
  | none => rfl
  | some p =>
    obtain ⟨j, e⟩ := p
    cases e with
    | received x m =>
      have hj := np_take h j
      simp only [acksNew_eqA a a' hj, inRecovery_eqA a a' hj, lossEpisode_eqA a a' hj]
    | _ => rfl

/-- No SACK block of a processed segment: the log has none. -/
theorem sackedBlocksSinceRto_nil : sackedBlocksSinceRto a tr = [] := by
  unfold sackedBlocksSinceRto
  apply foldl_fix
  intro pe hpe
  obtain ⟨r, hr⟩ := prefixes_mem hpe
  obtain ⟨q, e⟩ := pe
  have he : e ∈ tr := by rw [← hr]; simp
  cases e
  case received x m =>
    have hb : (x.d.action == .process) = false := beq_false_of_ne (notProc_of_mem h he)
    simp [sackHistStep, hb]
  all_goals rfl

/-- RFC 6675 §4 `IsLost` is false while no SACK block was processed, for every `Agreed`. -/
theorem sackIsLost_false (y : UInt32) : sackIsLost a tr y = false := by
  simp [sackIsLost, sackedBlocksSinceRto_nil a h, mergeSackIntervals]

theorem sackIsLost_eqA (y : UInt32) : sackIsLost a tr y = sackIsLost a' tr y := by
  rw [sackIsLost_false a h, sackIsLost_false a' h]

theorem rtoRecoveryPoint_eqA : rtoRecoveryPoint a tr = rtoRecoveryPoint a' tr := by
  unfold rtoRecoveryPoint
  apply foldl_congr_mem
  intro acc pe hpe
  have hq := np_prefixes h hpe
  have hqe := np_prefixes_snoc h hpe
  simp only [earliestOutstanding_eqA a a' hq, sndState_agreed_noProc a a' _ hq,
    sndState_agreed_noProc a a' _ hqe, acksNew_eqA a a' hq]

theorem sentNew_eqA : sentNew a tr = sentNew a' tr := by
  unfold sentNew
  refine congrArg List.sum ?_
  apply map_congr_mem
  intro pe hpe
  have hq := np_prefixes h hpe
  simp only [newOctets_eqA a a' hq]

theorem limitedSent_eqA : limitedSent a tr = limitedSent a' tr := by
  unfold limitedSent
  apply foldl_congr_mem
  intro count pe hpe
  have hq := np_prefixes h hpe
  rcases pe with ⟨pre, event⟩
  cases event <;> simp only [limitedTransmitAllowed, dupAcks_eqA a a' hq, inRecovery_eqA a a' hq,
    newSackInfo_eqA a a' hq, flightSize_eqA a a' hq, sndState_agreed_noProc a a' _ hq,
    acksNew_eqA a a' hq, newOctets_eqA a a' hq]
  split_ifs with allowed
  · exact (ite_eq_left_of_eq_true _ _ (eq_true allowed)).symm
  · exact (ite_eq_right_of_eq_false _ _ (eq_false allowed)).symm

theorem firstTransmissionIdx_eqA (y : UInt32) :
    firstTransmissionIdx a tr y = firstTransmissionIdx a' tr y := by
  unfold firstTransmissionIdx
  apply foldl_congr_mem
  intro acc pe hpe
  have hq := np_prefixes h hpe
  have hqe := np_prefixes_snoc h hpe
  simp only [streamSend_eqA a a' hq, sndState_agreed_noProc a a' _ hqe]

theorem resentByTimer_eqA : resentByTimer a tr = resentByTimer a' tr := by
  simp only [resentByTimer, earliestOutstanding_eqA a a' h]
  split
  · rfl
  · apply congrArg Prod.snd
    unfold timerResentPosition
    apply foldl_congr_mem
    intro acc pe hpe
    have hq := np_prefixes h hpe
    rcases pe with ⟨pre, e⟩
    cases e <;> simp only [zeroWindowRegime_agreed_noProc a a' hq, earliestOutstanding_eqA a a' hq,
      retransmits, streamSend_eqA a a' hq, acksNew_eqA a a' hq,
      sndState_agreed_noProc a a' _ hq, sndState_snoc_eqA a a' hq]

end Entries

/-! ## The `*_take` forms: every prefix `tr.take k` -/

section Takes

variable (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
include h

theorem sndState_take (k : Nat) : sndState a (proj (tr.take k)) = sndState a' (proj (tr.take k)) :=
  sndState_agreed_noProc a a' _ (np_take h k)

theorem established_take (k : Nat) :
    established a (proj (tr.take k)) = established a' (proj (tr.take k)) :=
  established_eqA a a' (np_take h k)

theorem streamSend_take (k : Nat) (s : Segment) :
    streamSend a (proj (tr.take k)) s = streamSend a' (proj (tr.take k)) s :=
  streamSend_eqA a a' (np_take h k) s

theorem earliestOutstanding_take (k : Nat) :
    earliestOutstanding a (proj (tr.take k)) = earliestOutstanding a' (proj (tr.take k)) :=
  earliestOutstanding_eqA a a' (np_take h k)

theorem flightSize_take (k : Nat) :
    flightSize a (proj (tr.take k)) = flightSize a' (proj (tr.take k)) :=
  flightSize_eqA a a' (np_take h k)

theorem isDuplicateAck_take (k : Nat) (x : Rx) :
    isDuplicateAck a (proj (tr.take k)) x = isDuplicateAck a' (proj (tr.take k)) x :=
  isDuplicateAck_eqA a a' (np_take h k) x

theorem acksNew_take (k : Nat) (x : Rx) :
    acksNew a (proj (tr.take k)) x = acksNew a' (proj (tr.take k)) x :=
  acksNew_eqA a a' (np_take h k) x

theorem newData_take (k : Nat) (s : Segment) :
    newData a (proj (tr.take k)) s = newData a' (proj (tr.take k)) s :=
  newData_agreed a a' (np_take h k) s

theorem isProbe_take (k : Nat) (s : Segment) :
    isProbe a (proj (tr.take k)) s = isProbe a' (proj (tr.take k)) s :=
  isProbe_agreed a a' (np_take h k) s

theorem sendCount_take (k : Nat) (y : UInt32) :
    sendCount a (proj (tr.take k)) y = sendCount a' (proj (tr.take k)) y :=
  sendCount_agreed a a' (np_take h k) y

theorem newOctets_take (k : Nat) (s : Segment) :
    newOctets a (proj (tr.take k)) s = newOctets a' (proj (tr.take k)) s :=
  newOctets_eqA a a' (np_take h k) s

theorem dupAcks_take (k : Nat) : dupAcks a (tr.take k) = dupAcks a' (tr.take k) :=
  dupAcks_eqA a a' (np_take h k)

theorem inRecovery_take (k : Nat) : inRecovery a (tr.take k) = inRecovery a' (tr.take k) :=
  inRecovery_eqA a a' (np_take h k)

theorem lossEpisode_take (k : Nat) : lossEpisode a (tr.take k) = lossEpisode a' (tr.take k) :=
  lossEpisode_eqA a a' (np_take h k)

theorem caGrowth_take (k : Nat) : caGrowth a (tr.take k) = caGrowth a' (tr.take k) :=
  caGrowth_eqA a a' (np_take h k)

theorem repairs_take (k : Nat) (x : Rx) : repairs a (tr.take k) x = repairs a' (tr.take k) x :=
  repairs_eqA a a' (np_take h k) x

theorem limitedSent_take (k : Nat) : limitedSent a (tr.take k) = limitedSent a' (tr.take k) :=
  limitedSent_eqA a a' (np_take h k)

theorem resentByTimer_take (k : Nat) :
    resentByTimer a (tr.take k) = resentByTimer a' (tr.take k) :=
  resentByTimer_eqA a a' (np_take h k)

end Takes

/-! ## The ECN and reduction bookkeeping -/

section Reductions

variable (a a' : Agreed) {tr : List (Entry Message)} (h : NoProc (proj tr))
include h

theorem isRecoveryDeflation_eqA : isRecoveryDeflation a tr = isRecoveryDeflation a' tr := by
  unfold isRecoveryDeflation
  simp only [acksNew_take a a' h, inRecovery_take a a' h,
    lossEpisode_take a a' h]

omit h in
private theorem onlyZeroWindowProbeOutstanding_eqA (a a' : Agreed) {p : List Event}
    (hp : NoProc p) :
    onlyZeroWindowProbeOutstanding a p = onlyZeroWindowProbeOutstanding a' p := by
  have zero : ∀ {q : List Event}, NoProc q → adoptedZero a q = adoptedZero a' q := by
    intro q hq'; unfold adoptedZero effectiveWindow; rw [sndState_agreed_noProc a a' q hq']
  unfold onlyZeroWindowProbeOutstanding
  dsimp only
  rw [zero hp, flightSize_eqA a a' hp]
  congr 1
  apply foldl_congr_mem
  intro _ q hqm
  have hq := noProc_fst_of_mem_withPrefix hp hqm
  simp only [sndState_agreed_noProc a a' _ hq, zero hq, sndStep_eqA a a' q hq]

theorem congestionSignal_eqA : congestionSignal a tr = congestionSignal a' tr := by
  unfold congestionSignal
  split
  · rename_i j x m found
    have received := lastTrigger_getElem? found
    rw [TcpLayerTopHandshakeSynSentAgreedUserCommon.entersFastRecovery_noProc a h received,
      TcpLayerTopHandshakeSynSentAgreedUserCommon.entersFastRecovery_noProc a' h received]
  · rename_i j t found
    rw [onlyZeroWindowProbeOutstanding_eqA a a' (np_take h j)]
  · rfl
  · rfl

theorem cubicCaBounds_eqA : cubicCaBounds a tr = cubicCaBounds a' tr := by
  unfold cubicCaBounds
  apply foldl_congr_mem
  intro acc pe member
  obtain ⟨pre, entry⟩ := pe
  have hpre := np_prefixes h member
  cases entry <;> try rfl
  case received =>
    simp only [acksNew_eqA a a' hpre, inRecovery_eqA a a' hpre, lossEpisode_eqA a a' hpre,
      sndState_agreed_noProc a a' _ hpre, sndState_snoc_eqA a a' hpre]
  case timerExpired =>
    simp only [earliestOutstanding_eqA a a' hpre, zeroWindowRegime_agreed_noProc a a' hpre]

theorem lastReductionOffset_eqA : lastReductionOffset a tr = lastReductionOffset a' tr := by
  unfold lastReductionOffset
  apply foldl_congr_mem
  intro acc pe hpe
  have hq := np_prefixes h hpe
  simp only [TcpLayerTopDataAgreedIndep.repeatsOutstandingSynAck_agreed_indep a a',
    sentNew_eqA a a' hq, isRecoveryDeflation_eqA a a' hq, congestionSignal_eqA a a' hq,
    onlyZeroWindowProbeOutstanding_eqA a a' hq,
    fun j => onlyZeroWindowProbeOutstanding_eqA a a' (np_take hq j),
    fun j => sentNew_eqA a a' (np_take hq j), fun j => ackedStreamOffset_eqA a a' (np_take hq j)]

theorem reducedThisWindow_eqA : reducedThisWindow a tr = reducedThisWindow a' tr := by
  simp only [reducedThisWindow, lastReductionOffset_eqA a a' h, ackedStreamOffset_eqA a a' h,
    sentNew_eqA a a' h]

theorem isRecoveryDeflation_take (k : Nat) :
    isRecoveryDeflation a (tr.take k) = isRecoveryDeflation a' (tr.take k) :=
  isRecoveryDeflation_eqA a a' (np_take h k)

theorem reducedThisWindow_take (k : Nat) :
    reducedThisWindow a (tr.take k) = reducedThisWindow a' (tr.take k) :=
  reducedThisWindow_eqA a a' (np_take h k)

/-- One congestion record's rule (RFC 5681 §§3.1, 3.2, 4.3) reads the same for any two `Agreed`. -/
theorem congestionStepOk_eqA (pc : Option CongestionVars) (c : CongestionVars) :
    CongestionStepOk a tr pc c = CongestionStepOk a' tr pc c := by
  unfold CongestionStepOk
  simp only [established_eqA a a' h, isDuplicateAck_take a a' h,
    dupAcks_take a a' h, earliestOutstanding_take a a' h, acksNew_take a a' h,
    lossEpisode_take a a' h, repairs_take a a' h, inRecovery_take a a' h, flightSize_take a a' h,
    limitedSent_take a a' h, resentByTimer_take a a' h, cubicCaBounds_eqA a a' h]
  cases hlast : lastTrigger tr with
  | none => rfl
  | some trigger =>
    obtain ⟨j, e⟩ := trigger
    cases e with
    | received x m =>
      have hx := lastTrigger_getElem? hlast
      have hBefore := np_take h j
      simp only [sndState_agreed_noProc a a' _ hBefore, sndState_snoc_eqA a a' hBefore]
      simp only [TcpLayerTopHandshakeSynSentAgreedUserCommon.entersFastRecovery_noProc a h hx,
        TcpLayerTopHandshakeSynSentAgreedUserCommon.entersFastRecovery_noProc a' h hx]
    | lossDetected t y =>
      have hpre := TcpLayerTopHandshakeSynSentAgreedUserCommon.noProc_take h j
      simp only [TcpLayerTopHandshakeSynSentAgreedUserCommon.fastRetransmitLoss_noProc a hpre t y,
        TcpLayerTopHandshakeSynSentAgreedUserCommon.fastRetransmitLoss_noProc a' hpre t y]
    | _ => rfl

end Reductions

end TcpLayerTopHandshakeSynSentAgreedCongFns
