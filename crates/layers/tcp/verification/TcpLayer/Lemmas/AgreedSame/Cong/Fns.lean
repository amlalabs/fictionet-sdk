import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.AgreedSame.Base
import TcpLayer.Lemmas.AgreedSame.Event.Common
import TcpLayer.Lemmas.AgreedSame.Rtt.Fns
import TcpLayer.Lemmas.Handshake.SynSent.Agreed.Event.Common

/-! # The congestion functions under `Same`

Every `rfc/tcp` function the congestion, ECN and loss rules read gives the
same value under `a` and `a'` on every prefix of a log they read the same
(`TcpLayerTopAgreedSameBase.Same`). Each lemma is stated for one protocol log
or endpoint log (`Same a a' (proj tr)`); the `*_take` forms state it for every
prefix `tr.take k` of an endpoint log, the shape the rules read.
-/

open TcpProtoSpec TcpLayerTopAgreedSameBase TcpLayerTopAgreedSameEventCommon

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopAgreedSameCongFns

variable {Message : Type}

variable {a a' : Agreed}

/-! ## Prefixes of a log `a` and `a'` read the same -/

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

theorem np_prefix {tr q : List (Entry Message)} (h : Same a a' (proj tr)) (hq : ∃ r, q ++ r = tr) :
    Same a a' (proj q) := by
  obtain ⟨r, rfl⟩ := hq
  rw [proj_app] at h
  exact same_append_left h

theorem np_take {tr : List (Entry Message)} (h : Same a a' (proj tr)) (k : Nat) :
    Same a a' (proj (tr.take k)) :=
  np_prefix h ⟨tr.drop k, List.take_append_drop k tr⟩

theorem np_prefixes {tr : List (Entry Message)} {pe : List (Entry Message) × Entry Message}
    (h : Same a a' (proj tr)) (hpe : pe ∈ prefixes tr) : Same a a' (proj pe.1) := by
  obtain ⟨r, hr⟩ := prefixes_mem hpe
  exact np_prefix h ⟨pe.2 :: r, hr⟩

theorem np_prefixes_snoc {tr : List (Entry Message)} {pe : List (Entry Message) × Entry Message}
    (h : Same a a' (proj tr)) (hpe : pe ∈ prefixes tr) : Same a a' (proj (pe.1 ++ [pe.2])) := by
  obtain ⟨r, hr⟩ := prefixes_mem hpe
  exact np_prefix h ⟨r, by rw [← hr]; simp⟩

/-! ## Functions of the protocol log -/

theorem sndStep_eqA (a a' : Agreed) (pe : List Event × Event) (h : Same a a' pe.1) (st : SndState) :
    sndStep a st pe = sndStep a' st pe := by
  unfold sndStep
  simp only [sndShiftNow_same a a' h]

/-- The send state after one more entry, whatever it is. -/
theorem sndState_snoc_eqA (a a' : Agreed) {p : List Event} (h : Same a a' p) (e : Event) :
    sndState a (p ++ [e]) = sndState a' (p ++ [e]) := by
  have h1 : List.foldl (sndStep a) SndState.init (withPrefix p) =
      List.foldl (sndStep a') SndState.init (withPrefix p) := sndState_agreed_same a a' p h
  simp only [sndState, Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rw [h1]
  exact sndStep_eqA a a' (p, e) h _

theorem established_eqA (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    established a p = established a' p := by
  rw [established_agreed a a' h]

theorem streamSend_eqA (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    streamSend a p s = streamSend a' p s := by
  simp only [streamSend, sndState_agreed_same a a' p h]

theorem earliestOutstanding_eqA (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    earliestOutstanding a p = earliestOutstanding a' p := by
  simp only [earliestOutstanding, sndState_agreed_same a a' p h]

theorem flightSize_eqA (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    flightSize a p = flightSize a' p := by
  simp only [flightSize, sndState_agreed_same a a' p h]

theorem isDuplicateAck_eqA (a a' : Agreed) {p : List Event} (h : Same a a' p) (x : Rx) :
    isDuplicateAck a p x = isDuplicateAck a' p x := by
  simp only [isDuplicateAck, sndState_agreed_same a a' p h]

private theorem any_getLast_congr {α : Type} {l : List α} {f g : α → Bool}
    (same : ∀ q ∈ l, f q = g q) : l.getLast?.any f = l.getLast?.any g := by
  cases last : l.getLast? with
  | none => rfl
  | some q => exact same q (List.mem_of_getLast? last)

theorem newSackInfo_eqA (a a' : Agreed) {tr : List (Entry Message)} (h : Same a a' (proj tr)) :
    newSackInfo a tr = newSackInfo a' tr := by
  unfold newSackInfo
  have news : ∀ q ∈ prefixes tr, (match q.2 with
      | .received x _ => isSackDupAck a q.1 x
      | _ => false) = (match q.2 with
      | .received x _ => isSackDupAck a' q.1 x
      | _ => false) := fun q hq => by
    split
    · exact TcpLayerTopAgreedSameRttFns.isSackDupAck_same a a' (np_prefixes h hq) _
    · rfl
  have duplicates : ∀ q ∈ prefixes tr, dupAckEntry a q = dupAckEntry a' q := fun q hq => by
    unfold dupAckEntry
    split
    · exact isDuplicateAck_eqA a a' (np_prefixes h hq) _
    · rfl
  have filtered := List.filter_congr fun q hq => congrArg₂ (· || ·) (duplicates q hq) (news q hq)
  exact (congrArg (fun found => Option.any _ (List.getLast? found)) filtered).trans
    (any_getLast_congr fun q hq => news q (List.mem_filter.mp hq).1)

theorem acksNew_eqA (a a' : Agreed) {p : List Event} (h : Same a a' p) (x : Rx) :
    acksNew a p x = acksNew a' p x := by
  simp only [acksNew, sndState_agreed_same a a' p h, sndState_snoc_eqA a a' h]

theorem newOctets_eqA (a a' : Agreed) {p : List Event} (h : Same a a' p) (s : Segment) :
    newOctets a p s = newOctets a' p s := by
  simp only [newOctets, streamSend_eqA a a' h, sentBefore_agreed a a' h]

theorem ackedStreamOffset_eqA (a a' : Agreed) {p : List Event} (h : Same a a' p) :
    ackedStreamOffset a p = ackedStreamOffset a' p := by
  unfold ackedStreamOffset
  apply foldl_congr_mem
  intro acc pe hpe
  have hq := same_fst_of_mem_withPrefix h hpe
  simp only [sndState_agreed_same a a' _ hq, sndStep_eqA a a' pe hq]

/-! ## Functions of the endpoint log -/

section Entries

variable (a a') {tr : List (Entry Message)} (h : Same a a' (proj tr))
include h

theorem dupAcks_eqA : dupAcks a tr = dupAcks a' tr := by
  unfold dupAcks
  apply foldl_congr_mem
  intro n pe hpe
  have hq := np_prefixes h hpe
  simp only [acksNew_eqA a a' hq, isDuplicateAck_eqA a a' hq]

theorem sackDupAcks_eqA : sackDupAcks a tr = sackDupAcks a' tr :=
  TcpLayerTopAgreedSameRttFns.sackDupAcks_same a a' h

theorem inRecovery_eqA : inRecovery a tr = inRecovery a' tr := by
  unfold inRecovery
  apply foldl_congr_mem
  intro r pe hpe
  have hq := np_prefixes h hpe
  simp only [acksNew_eqA a a' hq,
    TcpLayerTopAgreedSameRttFns.fastRetransmitRecord_same a a' hq]

theorem outstandingSegments_eqA : outstandingSegments a tr = outstandingSegments a' tr := by
  simp only [outstandingSegments, sndState_agreed_same a a' _ h]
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
  simp only [sndState_agreed_same a a' _ hq, sndState_agreed_same a a' _ hqe,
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

theorem sackIsLost_eqA (y : UInt32) : sackIsLost a tr y = sackIsLost a' tr y :=
  TcpLayerTopAgreedSameRttFns.sackIsLost_same a a' h y

theorem rtoRecoveryPoint_eqA : rtoRecoveryPoint a tr = rtoRecoveryPoint a' tr := by
  unfold rtoRecoveryPoint
  apply foldl_congr_mem
  intro acc pe hpe
  have hq := np_prefixes h hpe
  have hqe := np_prefixes_snoc h hpe
  simp only [earliestOutstanding_eqA a a' hq, sndState_agreed_same a a' _ hq,
    sndState_agreed_same a a' _ hqe, acksNew_eqA a a' hq]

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
  cases event <;> simp only [limitedTransmitAllowed, dupAcks_eqA a a' hq,
    sackDupAcks_eqA a a' hq, inRecovery_eqA a a' hq, newSackInfo_eqA a a' hq,
    flightSize_eqA a a' hq, sndState_agreed_same a a' _ hq,
    acksNew_eqA a a' hq, newOctets_eqA a a' hq]
  split_ifs <;> rfl

theorem firstTransmissionIdx_eqA (y : UInt32) :
    firstTransmissionIdx a tr y = firstTransmissionIdx a' tr y := by
  unfold firstTransmissionIdx
  apply foldl_congr_mem
  intro acc pe hpe
  have hq := np_prefixes h hpe
  have hqe := np_prefixes_snoc h hpe
  simp only [streamSend_eqA a a' hq, sndState_agreed_same a a' _ hqe]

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
    cases e <;> simp only [zeroWindowRegime_agreed_same a a' hq, earliestOutstanding_eqA a a' hq,
      retransmits, streamSend_eqA a a' hq, acksNew_eqA a a' hq,
      sndState_agreed_same a a' _ hq, sndState_snoc_eqA a a' hq]

end Entries

/-! ## The `*_take` forms: every prefix `tr.take k` -/

section Takes

variable (a a') {tr : List (Entry Message)} (h : Same a a' (proj tr))
include h

theorem sndState_take (k : Nat) : sndState a (proj (tr.take k)) = sndState a' (proj (tr.take k)) :=
  sndState_agreed_same a a' _ (np_take h k)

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

variable (a a') {tr : List (Entry Message)} (h : Same a a' (proj tr))
include h

theorem isRecoveryDeflation_eqA : isRecoveryDeflation a tr = isRecoveryDeflation a' tr := by
  unfold isRecoveryDeflation
  simp only [acksNew_take a a' h, inRecovery_take a a' h,
    lossEpisode_take a a' h]

omit h in
private theorem onlyZeroWindowProbeOutstanding_eqA (a a' : Agreed) {p : List Event}
    (hp : Same a a' p) :
    onlyZeroWindowProbeOutstanding a p = onlyZeroWindowProbeOutstanding a' p := by
  unfold onlyZeroWindowProbeOutstanding
  dsimp only
  rw [TcpLayerTopAgreedSameRttFns.adoptedZero_same a a' hp, flightSize_eqA a a' hp]
  congr 1
  apply foldl_congr_mem
  intro _ q hqm
  have hq := same_fst_of_mem_withPrefix hp hqm
  simp only [sndState_agreed_same a a' _ hq, TcpLayerTopAgreedSameRttFns.adoptedZero_same a a' hq,
    sndStep_eqA a a' q hq]

theorem congestionSignal_eqA : congestionSignal a tr = congestionSignal a' tr := by
  unfold congestionSignal
  split
  · rename_i j x m found
    rw [TcpLayerTopAgreedSameRttFns.entersFastRecovery_same a a' (np_take h j) x]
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
      sndState_agreed_same a a' _ hpre, sndState_snoc_eqA a a' hpre]
  case timerExpired =>
    simp only [earliestOutstanding_eqA a a' hpre, zeroWindowRegime_agreed_same a a' hpre]

theorem lastReductionOffset_eqA : lastReductionOffset a tr = lastReductionOffset a' tr := by
  unfold lastReductionOffset
  apply foldl_congr_mem
  intro acc pe hpe
  have hq := np_prefixes h hpe
  simp only [repeatsOutstandingSynAck, sndState_agreed_same a a' _ hq,
    sentNew_eqA a a' hq, isRecoveryDeflation_eqA a a' hq, congestionSignal_eqA a a' hq,
    onlyZeroWindowProbeOutstanding_eqA a a' hq,
    fun j => onlyZeroWindowProbeOutstanding_eqA a a' (np_take hq j),
    fun j => sentNew_eqA a a' (np_take hq j), fun j => ackedStreamOffset_eqA a a' (np_take hq j)]
  cases pe.2 <;> rfl

theorem reducedThisWindow_eqA : reducedThisWindow a tr = reducedThisWindow a' tr := by
  simp only [reducedThisWindow, lastReductionOffset_eqA a a' h, ackedStreamOffset_eqA a a' h,
    sentNew_eqA a a' h]

theorem isRecoveryDeflation_take (k : Nat) :
    isRecoveryDeflation a (tr.take k) = isRecoveryDeflation a' (tr.take k) :=
  isRecoveryDeflation_eqA a a' (np_take h k)

theorem reducedThisWindow_take (k : Nat) :
    reducedThisWindow a (tr.take k) = reducedThisWindow a' (tr.take k) :=
  reducedThisWindow_eqA a a' (np_take h k)

/-- One congestion record's rule (RFC 5681 §§3.1, 3.2, 4.3) reads the same under `a` and `a'`. -/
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
      have hBefore := np_take h j
      simp only [sndState_agreed_same a a' _ hBefore, sndState_snoc_eqA a a' hBefore,
        TcpLayerTopAgreedSameRttFns.entersFastRecovery_same a a' hBefore]
    | lossDetected t y =>
      have hpre := np_take h j
      simp only [TcpLayerTopAgreedSameRttFns.fastRetransmitLoss_same a a' hpre t y]
    | _ => rfl

end Reductions

end TcpLayerTopAgreedSameCongFns
