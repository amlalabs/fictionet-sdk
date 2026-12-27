import RfcFormTcpR3Relisten
import TcpProtoSpec.R1R2TimeWaitWitnesses

/-! # Witnesses: host TIME-WAIT stale SYN and the listener Timestamps offer -/

namespace TcpProtoSpec
namespace R3Witnesses

open Lookup
open HostForm

/-! ## Host TIME-WAIT stale SYN and matching listener Timestamps offer -/

private def withOffer (x : Rx) (offer : Bool) : Rx :=
  { x with d := { x.d with timestampOffer := offer } }

private def listenerEvs (t : Nat) (offer : Bool) : List (Ev Unit) :=
  [(evOpenPassiveTag (some addr1) t).ev, .entry (.user t (.setTimestampOffer offer))]

private def listenerInc (t : Nat) (offer : Bool) : Inc Unit :=
  ⟨⟨.fresh, exWireAgreed, [], listenerEvs t offer⟩, p1⟩

private def twDropInc (rowOffer dropOffer : Bool) (syn : Rx) : Inc Unit :=
  let preEntries : List (Entry Unit) :=
    .user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr
  let evs : List (Ev Unit) :=
    (preEntries ++ [Entry.received (withOffer syn dropOffer) recvMore1]).map Ev.entry
  ⟨⟨.fresh, TcpAuditR3Witnesses.agreedTs, [], evs⟩, p1⟩

private def twHostLog (listener0 : Option Bool) (listener2 : Option Bool)
    (rowOffer dropOffer : Bool) (syn : Rx) : List (HostEv Unit) :=
  let l0 := match listener0 with
    | some o =>
      [ HostEv.conn 0 (evOpenPassiveTag (some addr1) 0)
      , HostEv.conn 0 ⟨none, none, .entry (.user 0 (.setTimestampOffer o))⟩ ]
    | none => []
  let l2 := match listener2 with
    | some o =>
      [ HostEv.conn 2 (evOpenPassiveTag (some addr1) 0)
      , HostEv.conn 2 ⟨none, none, .entry (.user 0 (.setTimestampOffer o))⟩ ]
    | none => []
  let tw := (twDropInc rowOffer dropOffer syn).own.map fun e => HostEv.conn 1 ⟨some p1, none, e⟩
  l0 ++ l2 ++ tw

private def twHostCs (listener0 : Option Bool) (listener2 : Option Bool)
    (rowOffer dropOffer : Bool) (syn : Rx) : Nat → List (Inc Unit)
  | 0 => match listener0 with | some o => [listenerInc 0 o] | none => []
  | 1 => [twDropInc rowOffer dropOffer syn]
  | 2 => match listener2 with | some o => [listenerInc 0 o] | none => []
  | _ => []

theorem incPriorLens_singleton_self {M : Type} (x : Inc M) :
    incPriorLens [x] x = [0] := by
  simp [incPriorLens, incPriorLens.go]

theorem awaits_listener_takes_p1 :
    decide ((⟨some addr1, 12345, none⟩ : Awaits AddressesRoutes.Address).takes p1) = true :=
  decide_eq_true ⟨rfl, fun _ h => (Option.some.inj h).symm, fun _ h => by cases h⟩

theorem entries_map_entry {M : Type} (xs : List (Entry M)) :
    entries (xs.map Ev.entry) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [entries, ih]

private theorem proj_setTs_cons {M : Type} (t : Nat) (b : Bool) (xs : List (Entry M)) :
    proj (.user t (.setTimestampOffer b) :: xs) = proj xs := rfl

private theorem tw_recAt_1_not_listening (o0 o2 : Option Bool) (rowOffer dropOffer : Bool) (syn : Rx)
    (hpre : List (HostEv Unit))
    (hsub : (subLog 1 hpre).length = 8) :
    (recordAt (twHostCs o0 o2 rowOffer dropOffer syn) hpre 1).listening = [] := by
  have htake : (twDropInc rowOffer dropOffer syn).own.take 8 =
      ((.user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr).map Ev.entry) := by
    unfold twDropInc
    dsimp only
    rw [List.map_append, List.map_cons, List.take_append_of_le_length (by simp [R1R2TimeWaitWitnesses.tsTwTr])]
    exact List.take_of_length_le (by simp [R1R2TimeWaitWitnesses.tsTwTr])
  have hent : entries ((.user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr).map Ev.entry) =
      .user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr :=
    entries_map_entry _
  have hend : ended (proj R1R2TimeWaitWitnesses.tsTwTr) = false := by decide +kernel
  have htw : phase TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr) ≠ .start := by
    decide +kernel
  have hcar : (twDropInc rowOffer dropOffer syn).carried = [] := rfl
  have hag : (twDropInc rowOffer dropOffer syn).agreed = TcpAuditR3Witnesses.agreedTs := rfl
  unfold recordAt stateOf
  rw [hsub]
  simp only [current, twHostCs, htake, hcar, List.nil_append, hent, proj_setTs_cons, hag, hend,
    Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (by simp [htw])]

private theorem listener_recAt_listening (nm : Nat) (o : Bool) (o0 o2 : Option Bool)
    (rowOffer dropOffer : Bool) (syn : Rx) (hpre : List (HostEv Unit))
    (hnm : nm = 0 ∨ nm = 2)
    (hcs : twHostCs o0 o2 rowOffer dropOffer syn nm = [listenerInc 0 o])
    (hsub : subLog nm hpre =
      [ ⟨none, some (.passive ⟨some addr1, 12345, none⟩), (evOpenPassiveTag (some addr1) 0).ev⟩
      , ⟨none, none, .entry (.user 0 (.setTimestampOffer o))⟩ ]) :
    (recordAt (twHostCs o0 o2 rowOffer dropOffer syn) hpre nm).listening = [⟨some addr1, 12345, none⟩] := by
  have _ := hnm
  have haw : awaitsAt nm hpre = some ⟨some addr1, 12345, none⟩ := by
    simp [awaitsAt, hsub, evOpenPassiveTag, Ev.isOpen]
  have hlen : (subLog nm hpre).length = 2 := by rw [hsub]; rfl
  have hevs : (listenerInc 0 o).own.take 2 = listenerEvs 0 o := rfl
  have hcar : (listenerInc 0 o).carried = [] := rfl
  have hag : (listenerInc 0 o).agreed = exWireAgreed := rfl
  have hproj : proj (entries (listenerEvs 0 o)) = [] := rfl
  have hlst : listens (listenerEvs 0 o) = true := by
    simp [listens, listenerEvs, evOpenPassiveTag, entries, lastCall]
  simp [recordAt, hcs, hlen, stateOf, current, hevs, hcar, hag, hproj, ended_nil,
    show phase exWireAgreed [] = .start from rfl, hlst, haw]

private def twDropEntries (rowOffer dropOffer : Bool) (syn : Rx) : List (Entry Unit) :=
  (.user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr) ++
    [Entry.received (withOffer syn dropOffer) recvMore1]

private theorem entries_twDropInc_eq (rowOffer dropOffer : Bool) (syn : Rx) :
    entries (twDropInc rowOffer dropOffer syn).log = twDropEntries rowOffer dropOffer syn := by
  unfold Conn.log twDropInc twDropEntries
  dsimp only
  rw [List.nil_append, entries_map_entry]

private theorem twDropEntries_take8 (rowOffer dropOffer : Bool) (syn : Rx) :
    (twDropEntries rowOffer dropOffer syn).take 8 =
      .user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr := by
  simp [twDropEntries, R1R2TimeWaitWitnesses.tsTwTr]

private theorem twDropEntries_get8 (rowOffer dropOffer : Bool) (syn : Rx) :
    (twDropEntries rowOffer dropOffer syn)[8]? =
      some (Entry.received (withOffer syn dropOffer) recvMore1) := by
  simp [twDropEntries, R1R2TimeWaitWitnesses.tsTwTr]

private theorem tsTw_not_drop_lt8 (rowOffer dropOffer : Bool) (syn : Rx)
    (i : Nat) (hi : i < 8) (x : Rx) (m : RecvMore)
    (hget : (twDropEntries rowOffer dropOffer syn)[i]? = some (Entry.received x m)) :
    ¬ (timeWait TcpAuditR3Witnesses.agreedTs (proj ((twDropEntries rowOffer dropOffer syn).take i)) = true ∨
      phase TcpAuditR3Witnesses.agreedTs (proj ((twDropEntries rowOffer dropOffer syn).take i)) = .start ∧
        x.seg.isInitialSyn = true ∧ x.d.action = .replyRst) := by
  have hlen_pre : (.user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr).length = 8 := by
    simp [R1R2TimeWaitWitnesses.tsTwTr]
  unfold twDropEntries at hget ⊢
  rw [List.getElem?_append_left (by omega)] at hget
  rw [List.take_append_of_le_length (by omega)]
  cases i with
  | zero => simp at hget
  | succ k =>
    simp only [List.take_succ_cons, proj_setTs_cons, List.getElem?_cons_succ] at hget ⊢
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [R1R2TimeWaitWitnesses.tsTwTr, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, reduceCtorEq] at hget
    all_goals obtain ⟨rfl, rfl⟩ := hget; intro hc; revert hc; decide +kernel

private theorem twDropEntries_no_synAck (rowOffer dropOffer : Bool) (syn : Rx)
    (j : Nat) (x : Tx) (m : SendMore)
    (hget : (twDropEntries rowOffer dropOffer syn)[j]? = some (Entry.sent x m)) :
    x.seg.isSynAck = false := by
  have hlt : j < 9 := by
    have := (List.getElem?_eq_some_iff.1 hget).1
    simp [twDropEntries, R1R2TimeWaitWitnesses.tsTwTr] at this
    omega
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [twDropEntries, R1R2TimeWaitWitnesses.tsTwTr] at hget
  all_goals obtain ⟨rfl, rfl⟩ := hget; decide +kernel

private def dropSideSilentRx : Rx := R1R2TimeWaitWitnesses.dropSideSyn .dropSilent
private def noRoomReplyAckRx : Rx := R1R2TimeWaitWitnesses.twSyn 4000 (some 200) .replyAck (mss := 12)
private def noRoomDropSilentRx : Rx := R1R2TimeWaitWitnesses.twSyn 4000 (some 200) .dropSilent (mss := 12)
private def cfg5961Host : LocalConfig := { R1R2TimeWaitWitnesses.cfg6191 with rfc5961Syn := true, ackThrottle := true }

private theorem tsTw_offer_true :
    timestampOfferNow TcpAuditR3Witnesses.agreedTs
      (.user 0 (.setTimestampOffer true) :: R1R2TimeWaitWitnesses.tsTwTr) = true := by
  decide +kernel

private theorem tsTw_offer_false :
    timestampOfferNow TcpAuditR3Witnesses.agreedTs
      (.user 0 (.setTimestampOffer false) :: R1R2TimeWaitWitnesses.tsTwTr) = false := by
  decide +kernel

private theorem twDrop_timestampOfferOkWith_of_host (s : Nat → List (Option Bool))
    (rowOffer dropOffer : Bool) (syn : Rx) (obs : Bool)
    (hdrop : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer syn dropOffer) = true)
    (hs : s 8 = [some obs]) (heq : obs = dropOffer) :
    TimestampOfferOkWith s TcpAuditR3Witnesses.agreedTs
      (twDropEntries rowOffer dropOffer syn) false := by
  refine ⟨fun j x m hj hsa => absurd hsa (by simp [twDropEntries_no_synAck rowOffer dropOffer syn j x m hj]),
    fun i x m hi htw => ?_⟩
  have hlt : i < 9 := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    simp [twDropEntries, R1R2TimeWaitWitnesses.tsTwTr] at this; omega
  by_cases hi8 : i < 8
  · exact absurd htw (tsTw_not_drop_lt8 rowOffer dropOffer syn i hi8 x m hi)
  · have hieq : i = 8 := by omega
    subst hieq
    have hmatch : some (Entry.received (withOffer syn dropOffer) recvMore1) = some (Entry.received x m) :=
      (twDropEntries_get8 rowOffer dropOffer syn).symm.trans hi
    have ⟨hx, _⟩ := Entry.received.inj (Option.some.inj hmatch)
    subst hx
    rw [twDropEntries_take8, proj_setTs_cons, hdrop]
    simp only [↓reduceIte, hs, withOffer]
    intro o ho; simp at ho; subst ho; exact heq.symm

private theorem twDrop_timestampOfferOkWith_of_nonDrop (s : Nat → List (Option Bool))
    (rowOffer dropOffer : Bool) (syn : Rx)
    (hndrop : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer syn dropOffer) = false)
    (hrow : dropOffer = timestampOfferNow TcpAuditR3Witnesses.agreedTs
      (.user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr)) :
    TimestampOfferOkWith s TcpAuditR3Witnesses.agreedTs
      (twDropEntries rowOffer dropOffer syn) false := by
  refine ⟨fun j x m hj hsa => absurd hsa (by simp [twDropEntries_no_synAck rowOffer dropOffer syn j x m hj]),
    fun i x m hi htw => ?_⟩
  have hlt : i < 9 := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    simp [twDropEntries, R1R2TimeWaitWitnesses.tsTwTr] at this; omega
  by_cases hi8 : i < 8
  · exact absurd htw (tsTw_not_drop_lt8 rowOffer dropOffer syn i hi8 x m hi)
  · have hieq : i = 8 := by omega
    subst hieq
    have hmatch : some (Entry.received (withOffer syn dropOffer) recvMore1) = some (Entry.received x m) :=
      (twDropEntries_get8 rowOffer dropOffer syn).symm.trans hi
    have ⟨hx, _⟩ := Entry.received.inj (Option.some.inj hmatch)
    subst hx
    rw [twDropEntries_take8, proj_setTs_cons, hndrop]
    simpa [withOffer, Bool.false_eq_true, ↓reduceIte, tsOfferSetting, timestampOfferNow] using hrow

private theorem timestampOfferOkWith_at_twSynDrop {M : Type}
    {s : Nat → List (Option Bool)} {agreed : Agreed} {tr : List (Entry M)} {reopened : Bool}
    {i : Nat} {x : Rx} {m : RecvMore}
    (hoff : TimestampOfferOkWith s agreed tr reopened)
    (hi : tr[i]? = some (.received x m))
    (htw : timeWait agreed (proj (tr.take i)) = true)
    (hdrop : isTwSynDrop agreed (proj (tr.take i)) x = true) :
    match s i with
    | [] => x.d.timestampOffer = tsOfferSetting agreed (tr.take i) reopened
    | opts => ∀ o ∈ opts, x.d.timestampOffer = o.getD (tsOfferSetting agreed (tr.take i) reopened) := by
  have h := hoff.2 i x m hi (Or.inl htw)
  rwa [hdrop, ite_eq_left rfl] at h

private theorem twDrop_timestampOfferOkWith_at8 (s : Nat → List (Option Bool))
    (rowOffer dropOffer : Bool) (syn : Rx)
    (hdrop : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer syn dropOffer) = true)
    (hoff : TimestampOfferOkWith s TcpAuditR3Witnesses.agreedTs
      (twDropEntries rowOffer dropOffer syn) false) :
    match s 8 with
    | [] => dropOffer = timestampOfferNow TcpAuditR3Witnesses.agreedTs
        (.user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr)
    | opts => ∀ o ∈ opts, dropOffer = o.getD (timestampOfferNow TcpAuditR3Witnesses.agreedTs
        (.user 0 (.setTimestampOffer rowOffer) :: R1R2TimeWaitWitnesses.tsTwTr)) := by
  have htw8 : timeWait TcpAuditR3Witnesses.agreedTs
      (proj ((twDropEntries rowOffer dropOffer syn).take 8)) = true := by
    rw [twDropEntries_take8, proj_setTs_cons]
    exact R1R2TimeWaitWitnesses.tsTw_state.1
  have hdrop8 : isTwSynDrop TcpAuditR3Witnesses.agreedTs
      (proj ((twDropEntries rowOffer dropOffer syn).take 8)) (withOffer syn dropOffer) = true := by
    rw [twDropEntries_take8, proj_setTs_cons]
    exact hdrop
  have h8 := timestampOfferOkWith_at_twSynDrop hoff
    (twDropEntries_get8 rowOffer dropOffer syn) htw8 hdrop8
  rw [twDropEntries_take8] at h8
  simpa only [withOffer, tsOfferSetting, timestampOfferNow] using h8

/-- **Host Positive Witness.** Record `0` (lowest row index) passively listens
with Timestamps offer `false`, record `2` (higher row index) listens with offer
`true`, and TIME-WAIT record `1` has row offer `true` with Timestamps used. A
newer-TSval, lower-seq bare non-RST `<SYN>` dropped silently at `1` selects
listener `0` (`tsForNewAt = false`), so `hostStaleOffer` supplies `[some false]`:
`TimestampOfferOkWith` and `ActionOk` BOTH hold on record `1` (even though
standalone `TimestampOfferOk` rejects `false`). -/
theorem tw_stale_syn_host_pos :
    let syn := dropSideSilentRx
    let inc := twDropInc true false syn
    let log := twHostLog (some false) (some true) true false syn
    let cs := twHostCs (some false) (some true) true false syn
    let pre := log.take (log.length - 1)
    firstMatchingListener cs pre p1 = some 0 ∧
    tsForNewAt cs pre 0 = false ∧
    TimestampOfferOkWith (hostStaleOffer log cs 1 inc) TcpAuditR3Witnesses.agreedTs (entries inc.log) false ∧
    ActionOk TcpProtoSpec.exNet R1R2TimeWaitWitnesses.cfg6191 TcpAuditR3Witnesses.agreedTs
      (proj R1R2TimeWaitWitnesses.tsTwOfferTr) (withOffer syn false) ∧
    ¬ TimestampOfferOk TcpAuditR3Witnesses.agreedTs (entries inc.log) false := by
  intro syn inc log cs pre
  have hpre_names : (names pre).eraseDups = [0, 2, 1] := by
    simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, names]
    decide +kernel
  have hrec0 : (recordAt cs pre 0).listening = [⟨some addr1, 12345, none⟩] :=
    listener_recAt_listening 0 false (some false) (some true) true false syn pre (Or.inl rfl) rfl
      (by simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog, evOpenPassiveTag])
  have hrec2 : (recordAt cs pre 2).listening = [⟨some addr1, 12345, none⟩] :=
    listener_recAt_listening 2 true (some false) (some true) true false syn pre (Or.inr rfl) rfl
      (by simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog, evOpenPassiveTag])
  have hrec1 : (recordAt cs pre 1).listening = [] :=
    tw_recAt_1_not_listening (some false) (some true) true false syn pre
      (by simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog])
  have hml : firstMatchingListener cs pre p1 = some 0 := by
    unfold firstMatchingListener boundListeners matchingListeners
    rw [hpre_names]
    simp [hrec0, hrec2, hrec1, awaits_listener_takes_p1, pickMin]
  have hts0 : tsForNewAt cs pre 0 = false := by
    have hsub0 : (subLog 0 pre).length = 2 := by
      simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog]
    simp [tsForNewAt, cs, twHostCs, hsub0, current, listenerInc, listenerEvs,
      evOpenPassiveTag, entries, timestampOfferNow, lastCall]
  have hoff : hostStaleOffer log cs 1 inc 8 = [some false] := by
    change (incPriorLens (cs 1) inc).map (fun prior => hostOfferAtOffset log cs 1 prior inc 8) = [some false]
    have hpr : incPriorLens (cs 1) inc = [0] := incPriorLens_singleton_self inc
    rw [hpr]
    have hlen_c : (entries inc.carried).length = 0 := rfl
    have hev8 : evIdxOfEntry inc.own 8 = some 8 := rfl
    have hh : hostIdxOfSub 1 log (0 + 8) = some pre.length := by
      simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, hostIdxOfSub]
    have htk : log.take pre.length = pre := by simp [pre]
    have hp1 : inc.pair = p1 := rfl
    simp [hostOfferAtOffset, hlen_c, hev8, hh, htk, hp1, hml, hts0]
  have hdrop : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer syn false) = true := by decide +kernel
  refine ⟨hml, hts0, ?_, by decide +kernel, fun h => ?_⟩
  · rw [entries_twDropInc_eq]
    exact twDrop_timestampOfferOkWith_of_host _ true false syn false hdrop hoff rfl
  · rw [entries_twDropInc_eq] at h
    have hbad := twDrop_timestampOfferOkWith_at8 (fun _ => []) true false syn hdrop h
    dsimp only at hbad
    rw [tsTw_offer_true] at hbad
    cases hbad

/-- **Host Negative Witness.** Selected listener `0` offers Timestamps `true`,
whereas TIME-WAIT record `1` has row offer `false`. Falsely recording `b = false`
as the drop offer fails `TimestampOfferOkWith (hostStaleOffer ...)` (since
listener `0` offers `true`), and recording `b = true` fails `ActionOk` (since
RFC 6191 honors the newer-TS SYN). -/
theorem tw_stale_syn_host_neg_false_when_listener_on (b : Bool) :
    let syn := dropSideSilentRx
    let inc := twDropInc false b syn
    let log := twHostLog (some true) none false b syn
    let cs := twHostCs (some true) none false b syn
    ¬ (TimestampOfferOkWith (hostStaleOffer log cs 1 inc) TcpAuditR3Witnesses.agreedTs (entries inc.log) false ∧
      ActionOk TcpProtoSpec.exNet R1R2TimeWaitWitnesses.cfg6191 TcpAuditR3Witnesses.agreedTs
        (proj (R1R2TimeWaitWitnesses.tsTwOfferTr.set 0 (.user 0 (.setTimestampOffer false))))
        (withOffer syn b)) := by
  intro syn inc log cs
  rintro ⟨hoff, hact⟩
  cases b
  · rw [entries_twDropInc_eq] at hoff
    have hdrop : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
        (withOffer syn false) = true := by decide +kernel
    have h8 := twDrop_timestampOfferOkWith_at8 (hostStaleOffer log cs 1 inc) false false syn hdrop hoff
    have hpre_names : (names (log.take 10)).eraseDups = [0, 1] := by
      simp [log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, names]
      decide +kernel
    have hrec0 : (recordAt cs (log.take 10) 0).listening = [⟨some addr1, 12345, none⟩] :=
      listener_recAt_listening 0 true (some true) none false false syn (log.take 10) (Or.inl rfl) rfl
        (by simp [log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog, evOpenPassiveTag])
    have hrec1 : (recordAt cs (log.take 10) 1).listening = [] :=
      tw_recAt_1_not_listening (some true) none false false syn (log.take 10)
        (by simp [log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog])
    have hml : firstMatchingListener cs (log.take 10) p1 = some 0 := by
      unfold firstMatchingListener boundListeners matchingListeners
      rw [hpre_names]
      simp [hrec0, hrec1, awaits_listener_takes_p1, pickMin]
    have hts0 : tsForNewAt cs (log.take 10) 0 = true := by
      have hsub0 : (subLog 0 (log.take 10)).length = 2 := by
        simp [log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog]
      simp [tsForNewAt, cs, twHostCs, hsub0, current, listenerInc, listenerEvs,
        evOpenPassiveTag, entries, timestampOfferNow, lastCall]
    have hst : hostStaleOffer log cs 1 inc 8 = [some true] := by
      change (incPriorLens (cs 1) inc).map (fun prior => hostOfferAtOffset log cs 1 prior inc 8) = [some true]
      have hpr : incPriorLens (cs 1) inc = [0] := incPriorLens_singleton_self inc
      rw [hpr]
      have hlen_c : (entries inc.carried).length = 0 := rfl
      have hev8 : evIdxOfEntry inc.own 8 = some 8 := rfl
      have hh : hostIdxOfSub 1 log (0 + 8) = some 10 := by
        simp [log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, hostIdxOfSub]
      have hp1 : inc.pair = p1 := rfl
      simp [hostOfferAtOffset, hlen_c, hev8, hh, hp1, hml, hts0]
    rw [hst] at h8
    have hbad := h8 (some true) List.mem_cons_self
    cases hbad
  · revert hact; decide +kernel

/-- **No-listener fallback witness.** With no matching live listener on the
host, `firstMatchingListener` returns `none` and `hostStaleOffer` returns
`[none]`: the TIME-WAIT row's own pre-arrival setting (`true` here) is checked,
rejecting `dropOffer = false`. -/
theorem tw_stale_syn_host_no_listener_fallback :
    let syn := dropSideSilentRx
    let inc := twDropInc true false syn
    let log := twHostLog none none true false syn
    let cs := twHostCs none none true false syn
    let pre := log.take (log.length - 1)
    firstMatchingListener cs pre p1 = none ∧
    hostStaleOffer log cs 1 inc 8 = [none] ∧
    ¬ TimestampOfferOkWith (hostStaleOffer log cs 1 inc) TcpAuditR3Witnesses.agreedTs (entries inc.log) false := by
  intro syn inc log cs pre
  have hpre_names : (names pre).eraseDups = [1] := by
    simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, names]
    decide +kernel
  have hrec1 : (recordAt cs pre 1).listening = [] :=
    tw_recAt_1_not_listening none none true false syn pre
      (by simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog])
  have hml : firstMatchingListener cs pre p1 = none := by
    unfold firstMatchingListener boundListeners matchingListeners
    rw [hpre_names]
    simp [hrec1, pickMin]
  have hst : hostStaleOffer log cs 1 inc 8 = [none] := by
    change (incPriorLens (cs 1) inc).map (fun prior => hostOfferAtOffset log cs 1 prior inc 8) = [none]
    have hpr : incPriorLens (cs 1) inc = [0] := incPriorLens_singleton_self inc
    rw [hpr]
    have hlen_c : (entries inc.carried).length = 0 := rfl
    have hev8 : evIdxOfEntry inc.own 8 = some 8 := rfl
    have hh : hostIdxOfSub 1 log (0 + 8) = some pre.length := by
      simp [pre, log, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, hostIdxOfSub]
    have htk : log.take pre.length = pre := by simp [pre]
    have hp1 : inc.pair = p1 := rfl
    simp [hostOfferAtOffset, hlen_c, hev8, hh, htk, hp1, hml]
  refine ⟨hml, hst, fun hoff => ?_⟩
  rw [entries_twDropInc_eq] at hoff
  have hdrop : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer syn false) = true := by decide +kernel
  have h8 := twDrop_timestampOfferOkWith_at8 (hostStaleOffer log cs 1 inc) true false syn hdrop hoff
  rw [hst] at h8
  have hbad := h8 none List.mem_cons_self
  dsimp only [Option.getD] at hbad
  rw [tsTw_offer_true] at hbad
  cases hbad

/-- **No-send-room non-handoff branch.** On a bare SYN with an MSS option of
12, which with the floor leaves send room whether or not Timestamps are used
(`mss := 12` counts as `minSendMss`, `noSendRoom true seg = false`), when
selected listener `0` offers `true` and the TIME-WAIT row offers `false`:
- Unthrottled RFC 5961 Challenge ACK (`.replyAck`) has `isTwSynDrop = false`, so
  `TimestampOfferOkWith` checks the TIME-WAIT row's own offer (`false`), NOT
  listener `0`'s (`true`), and `ActionOk` holds.
- Throttled Challenge ACK (`.dropSilent`) has `isTwSynDrop = true`, so
  `TimestampOfferOkWith` checks selected listener `0`'s offer (`true`) while
  `ActionOk` ALSO holds. -/
theorem tw_noSendRoom_non_handoff_branch :
    let cfg5961 := cfg5961Host
    let synAck := noRoomReplyAckRx
    let synDrop := noRoomDropSilentRx
    let incAck := twDropInc false false synAck
    let logAck := twHostLog (some true) none false false synAck
    let csAck := twHostCs (some true) none false false synAck
    let incDrop := twDropInc false true synDrop
    let logDrop := twHostLog (some true) none false true synDrop
    let csDrop := twHostCs (some true) none false true synDrop
    noSendRoom (cfg5961.mmsSAtOpen .v4) true synAck.seg = false ∧
    noSendRoom (cfg5961.mmsSAtOpen .v4) false synAck.seg = false ∧
    TimestampOfferOkWith (hostStaleOffer logAck csAck 1 incAck) TcpAuditR3Witnesses.agreedTs (entries incAck.log) false ∧
    ActionOk TcpProtoSpec.exNet cfg5961 TcpAuditR3Witnesses.agreedTs
      (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer synAck false) ∧
    TimestampOfferOkWith (hostStaleOffer logDrop csDrop 1 incDrop) TcpAuditR3Witnesses.agreedTs (entries incDrop.log) false ∧
    ActionOk TcpProtoSpec.exNet cfg5961 TcpAuditR3Witnesses.agreedTs
      (proj R1R2TimeWaitWitnesses.tsTwTr)
      { withOffer synDrop true with d := { (withOffer synDrop true).d with throttled := true } } := by
  intro cfg5961 synAck synDrop incAck logAck csAck incDrop logDrop csDrop
  have hns_t : noSendRoom (cfg5961.mmsSAtOpen .v4) true synAck.seg = false := by decide +kernel
  have hns_f : noSendRoom (cfg5961.mmsSAtOpen .v4) false synAck.seg = false := by decide +kernel
  have hpre_names : (names (logDrop.take 10)).eraseDups = [0, 1] := by
    simp [logDrop, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, names]
    decide +kernel
  have hrec0 : (recordAt csDrop (logDrop.take 10) 0).listening = [⟨some addr1, 12345, none⟩] :=
    listener_recAt_listening 0 true (some true) none false true synDrop (logDrop.take 10) (Or.inl rfl) rfl
      (by simp [logDrop, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog, evOpenPassiveTag])
  have hrec1 : (recordAt csDrop (logDrop.take 10) 1).listening = [] :=
    tw_recAt_1_not_listening (some true) none false true synDrop (logDrop.take 10)
      (by simp [logDrop, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog])
  have hmlDrop : firstMatchingListener csDrop (logDrop.take 10) p1 = some 0 := by
    unfold firstMatchingListener boundListeners matchingListeners
    rw [hpre_names]
    simp [hrec0, hrec1, awaits_listener_takes_p1, pickMin]
  have hts0Drop : tsForNewAt csDrop (logDrop.take 10) 0 = true := by
    have hsub0 : (subLog 0 (logDrop.take 10)).length = 2 := by
      simp [logDrop, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, subLog]
    simp [tsForNewAt, csDrop, twHostCs, hsub0, current, listenerInc, listenerEvs,
      evOpenPassiveTag, entries, timestampOfferNow, lastCall]
  have hstDrop : hostStaleOffer logDrop csDrop 1 incDrop 8 = [some true] := by
    change (incPriorLens (csDrop 1) incDrop).map
      (fun prior => hostOfferAtOffset logDrop csDrop 1 prior incDrop 8) = [some true]
    have hpr : incPriorLens (csDrop 1) incDrop = [0] := incPriorLens_singleton_self incDrop
    rw [hpr]
    have hlen_c : (entries incDrop.carried).length = 0 := rfl
    have hev8 : evIdxOfEntry incDrop.own 8 = some 8 := rfl
    have hh : hostIdxOfSub 1 logDrop (0 + 8) = some 10 := by
      simp [logDrop, twHostLog, twDropInc, R1R2TimeWaitWitnesses.tsTwTr, hostIdxOfSub]
    have hp1 : incDrop.pair = p1 := rfl
    simp [hostOfferAtOffset, hlen_c, hev8, hh, hp1, hmlDrop, hts0Drop]
  have hndropAck : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer synAck false) = false := by decide +kernel
  have hdropDrop : isTwSynDrop TcpAuditR3Witnesses.agreedTs (proj R1R2TimeWaitWitnesses.tsTwTr)
      (withOffer synDrop true) = true := by decide +kernel
  refine ⟨hns_t, hns_f, ?_, Or.inr (by decide +kernel), ?_, Or.inr (by decide +kernel)⟩
  · rw [entries_twDropInc_eq]
    exact twDrop_timestampOfferOkWith_of_nonDrop _ false false synAck hndropAck tsTw_offer_false.symm
  · rw [entries_twDropInc_eq]
    exact twDrop_timestampOfferOkWith_of_host _ false true synDrop true hdropDrop hstDrop rfl

end R3Witnesses
end TcpProtoSpec
