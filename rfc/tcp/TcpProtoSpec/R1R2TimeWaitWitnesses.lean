import TcpProtoSpec.R1R2TimeWaitWitnesses.Helpers
import TcpProtoSpec.R1R2TimeWaitWitnesses.R1

namespace TcpProtoSpec.R1R2TimeWaitWitnesses

open PrivateHelpers

open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.TcpAuditR3Witnesses TcpProtoSpec.Progress

/-! ## TIME-WAIT reopen (RFC 6191 §2) -/

/-- An endpoint that implements RFC 6191, as the reading's does. -/
def cfg6191 : LocalConfig := { exWireConfig with rfc6191 := true }

/-- A <SYN> in TIME-WAIT at `seq`, with TSval `ts` when given, MSS `mss`,
taken with `act`. -/
def twSyn (seq : UInt32) (ts : Option UInt32) (act : RxAction) (mss : UInt16 := 536) : Rx :=
  mkRx 40 seq 0 fSyn 5002
    (opts := [.mss mss] ++ (match ts with | some v => [.timestamps v 0] | none => []))
    (action := act) (inWindow := false) (tsVal := ts)

private def withTimestampOffer (x : Rx) (offer : Bool) : Rx :=
  { x with d := { x.d with timestampOffer := offer } }

/-- The new incarnation's <SYN,ACK>, with Timestamps when `ts`. -/
def twSynAck (ts : Bool) : Tx :=
  mkTx 41 7000 4001 fSynAck (opts := [.mss 1460] ++ (if ts then [.timestamps 41 7] else []))

/-- The new incarnation's log starts with the SYN, processed, and its first
<SYN,ACK>. When that <SYN,ACK> carries no Timestamps option, the new
incarnation does not use Timestamps (`AgreedOk`, RFC 7323 §3.2: negotiated
when "both <SYN> and <SYN,ACK> contain TSopt"). -/
private theorem synAck_without_ts_rejects_tsOk {Secret : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {net : Network} {tolPpm : Nat} {aNew : Agreed} (y : Rx) (sa : Tx)
    (hv : ValidTrace cfgOf secret net tolPpm aNew [.received y, .sent sa])
    (hseen : handshakeSeen [Event.received y, .sent sa] = true)
    (hcross : crossingSyns [Event.received y, .sent sa] = false)
    (hours : (ourSyns [Event.received y, .sent sa]).any (fun o => !o.tsValues.isEmpty) = false) :
    aNew.tsOk = false := by
  have hev := hv.2.2.2.2.2.2.2.2.2.2.2 ([.received y], .sent sa) (by
    rw [show [Event.received y, .sent sa] = [.received y] ++ [.sent sa] from rfl, withPrefix_append]
    simp)
  have hag := hev.1
  simp only [List.cons_append, List.nil_append] at hag
  have h2 := hag.2 hseen
  dsimp only at h2
  have hts := h2.2
  split at hts
  · rename_i hc
    rw [hcross] at hc
    cases hc
  · rcases hts with ⟨hf, -⟩ | ⟨-, -, ho⟩
    · exact hf
    · rw [hours] at ho
      cases ho

/-! ### The old incarnation without Timestamps (`c4ActiveTr`, the peer's FIN at 5001) -/

/-- The SYN carries Timestamps and a sequence number (4000)
below the old FIN; the new incarnation processes it. -/
def row10Syn : Rx := twSyn 4000 (some 7) .reopen
def row10SynNew : Rx := twSyn 4000 (some 7) .process

/-- **Negative.** The old incarnation did not use
Timestamps; a SYN with Timestamps and a lower sequence number reopens it, and
the new incarnation's <SYN,ACK> carries no Timestamps option. Timestamps would
not be enabled for the new incarnation, so RFC 6191 §2 honors the SYN only if
its sequence number is greater: it must be dropped. Whatever the old
incarnation observes as the offer, `ReopenOk` rejects it: `true` makes the new
incarnation use Timestamps (`ReopenTsForNewOk`), which its <SYN,ACK> denies;
`false` leaves the reopen outside `ActionOk`. -/
theorem audit2_row10_no_ts_old_ts_syn_lower_seq_reopen_rejected
    (secret : Nat) (net : Network) (tolPpm : Nat) (b : Bool) (aNew : Agreed)
    (rest : List Event) :
    ¬ ReopenOk (fun _ => cfg6191) secret net tolPpm agreed
      (proj c4ActiveTr ++ [.received (withTimestampOffer row10Syn b)]) aNew
      [.received row10SynNew, .sent (twSynAck false)] rest := by
  rintro ⟨hvOld, hvNew, -, -, -, htie⟩
  cases b
  · exact absurd (actionOk_of_validTrace_last hvOld (by decide)) (not_actionOk_of_versions (by decide +kernel) (by decide +kernel) net)
  · have hts : aNew.tsOk = true := by
      rw [htie (withTimestampOffer row10Syn true) (by simp)]
      decide +kernel
    have hf := synAck_without_ts_rejects_tsOk row10SynNew (twSynAck false) hvNew
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [hts] at hf
    cases hf

/-- **Positive.** The same SYN, with the new incarnation's
<SYN,ACK> carrying Timestamps: Timestamps would be enabled, and RFC 6191 §2
honors the SYN whatever its sequence number. The recorded offer matches,
`ActionOk` takes the reopen, and the <SYN,ACK> meets `TimestampOfferOk`. -/
theorem audit2_row10_ts_syn_ack_reopen_allowed :
    ReopenTsForNewOk (proj c4ActiveTr ++ [.received (withTimestampOffer row10Syn true)])
      { agreed with tsOk := true } ∧
    ActionOk TcpProtoSpec.exNet cfg6191 agreed (proj c4ActiveTr) (withTimestampOffer row10Syn true) ∧
    TimestampOfferOk { agreed with tsOk := true }
      ([.user 0 (.setTimestampOffer true), .received row10SynNew rMore,
        .sent (twSynAck true) sMore] : List (Entry Unit)) true := by
  refine ⟨?_, by decide +kernel, ?_⟩
  · intro x hx
    simp at hx
    subst hx
    decide +kernel
  · refine ⟨fun j x m hj hsa _ s hs => ?_, fun i x m hi htw => ?_⟩
    swap
    · have hlt : i < 3 := (List.getElem?_eq_some_iff.1 hi).1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · simp at hi
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Entry.received.injEq] at hi
        obtain ⟨rfl, rfl⟩ := hi
        exact absurd htw (by decide +kernel)
      · simp at hi
    have hlt : j < 3 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
      (simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        reduceCtorEq, Entry.sent.injEq] at hj)
    obtain ⟨rfl, rfl⟩ := hj
    have hs' : peerInitialSyn (proj (List.take 2
        ([Entry.user 0 (.setTimestampOffer true), .received row10SynNew rMore,
          .sent (twSynAck true) sMore] : List (Entry Unit)))) =
        some row10SynNew.seg := by decide +kernel
    rw [hs'] at hs
    cases hs
    decide +kernel

/-- In TIME-WAIT (no Timestamps on the old incarnation), a
SYN with MSS 12 and Timestamps answered with a reset as leaving no room, then
a SYN with MSS 536 above the FIN reopening, its <SYN,ACK> without Timestamps. -/
def row11cTiny : Rx := twSyn 6000 (some 7) .replyRst (mss := 12)
def row11cReopen : Rx := twSyn 6001 (some 8) .reopen
def row11cReopenNew : Rx := twSyn 6001 (some 8) .process

/-- **Negative.** The reset counted twelve octets of
Timestamps in TCPhdrsize, but the new incarnation's <SYN,ACK> shows that
Timestamps would not be used, so Eff.snd.MSS was twelve and the reset had no
cause. With the offer enabled the new incarnation must use Timestamps, which
its <SYN,ACK> denies; with it false the reset fails `ActionOk`. -/
theorem audit2_row11c_tw_zero_mss_reset_without_ts_syn_ack_rejected
    (secret : Nat) (net : Network) (tolPpm : Nat) (b : Bool) (aNew : Agreed)
    (rest : List Event) :
    ¬ ReopenOk (fun _ => cfg6191) secret net tolPpm agreed
      (proj c4ActiveTr ++ [.received (withTimestampOffer row11cTiny b),
        .received (withTimestampOffer row11cReopen b)]) aNew
      [.received row11cReopenNew, .sent (twSynAck false)] rest := by
  rintro ⟨hvOld, hvNew, -, -, -, htie⟩
  cases b
  · have hmem : (proj c4ActiveTr, Event.received (withTimestampOffer row11cTiny false)) ∈
        withPrefix (proj c4ActiveTr ++ [.received (withTimestampOffer row11cTiny false),
          .received (withTimestampOffer row11cReopen false)]) := by
      rw [show proj c4ActiveTr ++ [Event.received (withTimestampOffer row11cTiny false),
          .received (withTimestampOffer row11cReopen false)] =
          (proj c4ActiveTr ++ [.received (withTimestampOffer row11cTiny false)]) ++
            [.received (withTimestampOffer row11cReopen false)] by simp,
        withPrefix_append, withPrefix_append]
      simp
    exact absurd (actionOk_of_validTrace_mem hvOld hmem (by decide)) (not_actionOk_of_versions (by decide +kernel) (by decide +kernel) net)
  · have hts : aNew.tsOk = true := by
      rw [htie (withTimestampOffer row11cReopen true) (by simp)]
      decide +kernel
    have hf := synAck_without_ts_rejects_tsOk row11cReopenNew (twSynAck false) hvNew
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [hts] at hf
    cases hf

/-! ### The old incarnation with Timestamps -/

def tsSyn : Tx := mkTx 1 1000 0 fSyn (opts := [.timestamps 10 0])
def tsSynAck : Rx := mkRx 10 5000 1001 fSynAck 0 (opts := [.timestamps 90 10]) (tsVal := some 90)
def tsAck : Tx := mkTx 11 1001 5001 fAck (opts := [.timestamps 11 90])
def tsPeerFin : Rx :=
  mkRx 20 5001 1001 fAckFin 5001 (opts := [.timestamps 95 11]) (tsVal := some 95)
def tsOurFin : Tx := mkTx 25 1001 5002 fAckFin (opts := [.timestamps 25 95])
def tsPeerAck : Rx :=
  mkRx 30 5002 1002 fAck 5002 (opts := [.timestamps 96 25]) (tsVal := some 96)

/-- An active close with Timestamps in use: TIME-WAIT, the peer's FIN at
5001, its last timestamp seen 96. -/
def tsTwTr : List (Entry Unit) :=
  [.sent tsSyn sMore, .received tsSynAck rMore, .sent tsAck sMore, .user 15 .close,
   .received tsPeerFin rMore, .sent tsOurFin sMore, .received tsPeerAck rMore]

theorem tsTw_state :
    timeWait agreedTs (proj tsTwTr) = true ∧ tsOkNow agreedTs (proj tsTwTr) = true ∧
    lastTsVal agreedTs (proj tsTwTr) = some 96 ∧
    peerFinSeq agreedTs (proj tsTwTr) = some 5001 := by
  decide +kernel

/-- A fresh SYN that the selected listener cannot take (MSS 1 leaves it no
send room). Ruling M (2026-12-08): a refused hand-off leaves ordinary
TIME-WAIT processing in effect, so the old connection answers with its
ordinary acknowledgment; the reset this record used to owe is rejected. -/
private def rejectedFreshSyn : Rx :=
  withTimestampOffer (twSyn 6000 (some 200) .replyAck 1) true

/-- The same SYN classified for the reset of the old rule. -/
private def rejectedFreshSynRst : Rx :=
  withTimestampOffer (twSyn 6000 (some 200) .replyRst 1) true

/-- The retained connection's acknowledgment: SND.NXT 1002, RCV.NXT 5002,
echoing TS.Recent 96. -/
private def rejectedFreshSynAck : Tx :=
  mkTx 40 1002 5002 fAck (opts := [.timestamps 40 96])

/-- A connection acknowledgment still moves the timestamp checkpoint when it
announces the peer's newly consumed sequence position. -/
theorem ordinary_ack_advances_timestamp_checkpoint :
    let before := proj (tsTwTr.take 5)
    let after := before ++ [.sent tsOurFin]
    (tsState agreedTs before).map (·.st.lastAckSent) = some 5001 ∧
    (tsState agreedTs after).map (·.st.lastAckSent) = some 5002 ∧
    lastAckSentIn after = some 5002 := by
  decide +kernel

/-- The ordinary acknowledgment of the refused SYN keeps the acknowledgment
checkpoint at the retained connection's own RCV.NXT. -/
theorem time_wait_refused_ack_keeps_timestamp_checkpoint :
    let before := proj tsTwTr ++ [.received rejectedFreshSyn]
    let after := before ++ [.sent rejectedFreshSynAck]
    rejectedFreshSynAck.seg.header.ack = 5002 ∧
    (tsState agreedTs after).map (·.st.lastAckSent) = some 5002 ∧
    lastAckSentIn after = some 5002 := by
  decide +kernel

/-- Ruling M: the refused SYN is answered by the old connection's ordinary
acknowledgment, which leaves the TIME-WAIT record running; classifying it
for a reset is rejected. -/
theorem time_wait_refused_syn_ordinary_ack :
    let before := proj tsTwTr ++ [.received rejectedFreshSyn]
    let after := before ++ [.sent rejectedFreshSynAck]
    ActionOk TcpProtoSpec.exNet cfg6191 agreedTs (proj tsTwTr) rejectedFreshSyn ∧
    ¬ ActionOk TcpProtoSpec.exNet cfg6191 agreedTs (proj tsTwTr) rejectedFreshSynRst ∧
    timeWait agreedTs after = true ∧ ended after = false ∧ pendingAbort agreedTs after = false := by
  decide +kernel

/-- A SYN with a newer TSval (200) and a lower sequence
number (4000), and the new incarnation's <SYN,ACK> without Timestamps. -/
def item16Syn : Rx := twSyn 4000 (some 200) .reopen
def item16SynNew : Rx := twSyn 4000 (some 200) .process

/-- **Negative.** The previous incarnation used Timestamps
and the SYN's TSval is newer, but the new incarnation's <SYN,ACK> carries no
Timestamps option: Timestamps would not be enabled, so only a greater
sequence number honors the SYN, and this one is lower. `ReopenOk` rejects the
reopen for either arrival offer. -/
theorem audit1_item16_newer_tsval_lower_seq_reopen_without_ts_syn_ack_rejected
    (secret : Nat) (net : Network) (tolPpm : Nat) (b : Bool) (aNew : Agreed)
    (rest : List Event) :
    ¬ ReopenOk (fun _ => cfg6191) secret net tolPpm agreedTs
      (proj tsTwTr ++ [.received (withTimestampOffer item16Syn b)]) aNew
      [.received item16SynNew, .sent (twSynAck false)] rest := by
  rintro ⟨hvOld, hvNew, -, -, -, htie⟩
  cases b
  · exact absurd (actionOk_of_validTrace_last hvOld (by decide)) (not_actionOk_of_versions (by decide +kernel) (by decide +kernel) net)
  · have hts : aNew.tsOk = true := by
      rw [htie (withTimestampOffer item16Syn true) (by simp)]
      decide +kernel
    have hf := synAck_without_ts_rejects_tsOk item16SynNew (twSynAck false) hvNew
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [hts] at hf
    cases hf

/-- **Positive.** The same SYN with the <SYN,ACK> carrying
Timestamps: a newer TSval honors it regardless of the sequence number. -/
theorem audit1_item16_newer_tsval_lower_seq_reopen_with_ts_syn_ack_allowed :
    ActionOk TcpProtoSpec.exNet cfg6191 agreedTs (proj tsTwTr) (withTimestampOffer item16Syn true) := by
  decide +kernel

/-! ### The setting the TIME-WAIT connection decides with (drop side) -/

/-- The active close with Timestamps in use, by a host that set its
Timestamps offer before its <SYN>. -/
def tsTwOfferTr : List (Entry Unit) := .user 0 (.setTimestampOffer true) :: tsTwTr

/-- The SYN on the drop side: Timestamps with a newer TSval
(200 > 96) and a lower sequence number (4000 < 5001), taken with `act`. -/
def dropSideSyn (act : RxAction) : Rx := twSyn 4000 (some 200) act

/-- **Negative, drop side.** The previous incarnation used
Timestamps, the SYN carries a newer TSval and a lower sequence number, and the
host offers Timestamps, so they would be enabled for the new incarnation: RFC
6191 §2 honors the SYN. Silently dropping it is rejected whatever the
connection records as the arrival offer: `false` is not its setting
(`TimestampOfferOk`), and with `true` the drop fails `ActionOk`. -/
theorem audit2_row10_drop_side_honor_required_rejected (b : Bool) :
    ¬ (TimestampOfferOk agreedTs
        (tsTwOfferTr ++ [.received (withTimestampOffer (dropSideSyn .dropSilent) b) rMore]) false ∧
      ActionOk TcpProtoSpec.exNet cfg6191 agreedTs (proj tsTwOfferTr)
        (withTimestampOffer (dropSideSyn .dropSilent) b)) := by
  rintro ⟨hoff, hact⟩
  cases b
  · have h := hoff.2 tsTwOfferTr.length (withTimestampOffer (dropSideSyn .dropSilent) false) rMore (by simp)
      (by decide +kernel)
    revert h
    decide +kernel
  · revert hact
    decide +kernel

/-- **Positive, drop side.** The same SYN honored: the
connection decides with its own enabled setting, and `ActionOk`
takes the reopen. -/
theorem audit2_row10_drop_side_honored_allowed :
    TimestampOfferOk agreedTs
      (tsTwOfferTr ++ [.received (withTimestampOffer (dropSideSyn .reopen) true) rMore]) false ∧
    ActionOk TcpProtoSpec.exNet cfg6191 agreedTs (proj tsTwOfferTr)
      (withTimestampOffer (dropSideSyn .reopen) true) := by
  refine ⟨⟨fun j x m hj hsa _ s hs => ?_, fun i x m hi htw => ?_⟩, by decide +kernel⟩
  · have hlt : j < 9 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [tsTwOfferTr, tsTwTr, List.cons_append, List.nil_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq, Entry.sent.injEq] at hj) <;>
      (obtain ⟨rfl, rfl⟩ := hj) <;> exact absurd hsa (by decide +kernel)
  · have hlt : i < 9 := (List.getElem?_eq_some_iff.1 hi).1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [tsTwOfferTr, tsTwTr, List.cons_append, List.nil_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq, Entry.received.injEq] at hi
    all_goals obtain ⟨rfl, rfl⟩ := hi
    all_goals first | exact absurd htw (by decide +kernel) | decide +kernel

/-! ### Every branch of RFC 6191 §2 -/

/-- **Positive, each honoring branch.** Previous incarnation with
Timestamps: Timestamps enabled for the new one and a newer TSval, whatever
the sequence number; an equal TSval and a greater sequence number;
Timestamps not enabled for the new one and a greater sequence number.
Previous incarnation without Timestamps: Timestamps enabled for the new one,
whatever the sequence number; not enabled and a greater sequence number. -/
theorem rfc6191_honor_branches :
    rfc6191Honor true agreedTs (proj tsTwTr) (twSyn 4000 (some 200) .reopen).seg = true ∧
    rfc6191Honor true agreedTs (proj tsTwTr) (twSyn 6000 (some 96) .reopen).seg = true ∧
    rfc6191Honor false agreedTs (proj tsTwTr) (twSyn 6000 (some 50) .reopen).seg = true ∧
    rfc6191Honor true agreedTs (proj tsTwTr) (twSyn 6000 none .reopen).seg = true ∧
    rfc6191Honor true agreed (proj c4ActiveTr) (twSyn 4000 (some 7) .reopen).seg = true ∧
    rfc6191Honor false agreed (proj c4ActiveTr) (twSyn 6000 (some 7) .reopen).seg = true ∧
    rfc6191Honor true agreed (proj c4ActiveTr) (twSyn 6000 none .reopen).seg = true := by
  decide +kernel

/-- **Negative, each dropping case.** Previous incarnation with Timestamps:
Timestamps enabled and an older TSval, even with a greater sequence number;
an equal TSval without a greater sequence number; Timestamps not enabled
(the <SYN,ACK> would carry none, or the SYN has none) without a greater
sequence number, even with a newer TSval. Previous incarnation without
Timestamps: Timestamps not enabled and no greater sequence number. -/
theorem rfc6191_drop_branches :
    rfc6191Honor true agreedTs (proj tsTwTr) (twSyn 6000 (some 50) .reopen).seg = false ∧
    rfc6191Honor true agreedTs (proj tsTwTr) (twSyn 5001 (some 96) .reopen).seg = false ∧
    rfc6191Honor false agreedTs (proj tsTwTr) (twSyn 4000 (some 200) .reopen).seg = false ∧
    rfc6191Honor true agreedTs (proj tsTwTr) (twSyn 4000 none .reopen).seg = false ∧
    rfc6191Honor false agreed (proj c4ActiveTr) (twSyn 4000 (some 7) .reopen).seg = false ∧
    rfc6191Honor true agreed (proj c4ActiveTr) (twSyn 4000 none .reopen).seg = false := by
  decide +kernel

/-- **Positive, silent drop.** A SYN that meets no branch (previous
incarnation with Timestamps, older TSval, greater sequence number) is
silently dropped: `TimeWaitReuseOk` allows it, and the drop owes no reply
(`owedReplies` stays empty: no ACK, no challenge ACK). -/
theorem rfc6191_silent_drop_allowed :
    TimeWaitReuseOk (cfg6191.mmsSAtOpen .v4) agreedTs
      (tsTwOfferTr ++ [.received (twSyn 6000 (some 50) .dropSilent) rMore]) ∧
    owedReplies agreedTs
      (proj (tsTwOfferTr ++ [.received (twSyn 6000 (some 50) .dropSilent) rMore])) = [] := by
  refine ⟨?_, by decide +kernel⟩
  intro pe hpe
  have hp : prefixes (tsTwOfferTr ++ [.received (twSyn 6000 (some 50) .dropSilent) rMore]) =
      [([], .user 0 (.setTimestampOffer true)),
       (tsTwOfferTr.take 1, .sent tsSyn sMore),
       (tsTwOfferTr.take 2, .received tsSynAck rMore),
       (tsTwOfferTr.take 3, .sent tsAck sMore),
       (tsTwOfferTr.take 4, .user 15 .close),
       (tsTwOfferTr.take 5, .received tsPeerFin rMore),
       (tsTwOfferTr.take 6, .sent tsOurFin sMore),
       (tsTwOfferTr.take 7, .received tsPeerAck rMore),
       (tsTwOfferTr, .received (twSyn 6000 (some 50) .dropSilent) rMore)] := rfl
  rw [hp] at hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpe
  rcases hpe with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    trivial

/-- **Negative, silent drop.** The same SYN answered with an ACK (a challenge
ACK is `RxAction.replyAck` too), or taken to reopen, violates
`TimeWaitReuseOk`: RFC 6191 §2 "Otherwise, silently drop the incoming SYN
segment". -/
theorem rfc6191_drop_with_ack_or_reopen_rejected :
    ¬ TimeWaitReuseOk (cfg6191.mmsSAtOpen .v4) agreedTs
      (tsTwOfferTr ++ [.received (twSyn 6000 (some 50) .replyAck) rMore]) ∧
    ¬ TimeWaitReuseOk (cfg6191.mmsSAtOpen .v4) agreedTs
      (tsTwOfferTr ++ [.received (twSyn 6000 (some 50) .reopen) rMore]) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := h _ (mem_prefixes_snoc tsTwOfferTr (.received (twSyn 6000 (some 50) .replyAck) rMore))
    revert h1
    decide +kernel
  · have h1 := h _ (mem_prefixes_snoc tsTwOfferTr (.received (twSyn 6000 (some 50) .reopen) rMore))
    revert h1
    decide +kernel

/-- **Negative, a SYN that must be honored.** With Timestamps not enabled for
the new incarnation and a greater sequence number, dropping the SYN violates
`TimeWaitReuseOk`. -/
theorem rfc6191_honor_required_drop_rejected :
    ¬ TimeWaitReuseOk (cfg6191.mmsSAtOpen .v4) agreedTs
      (tsTwTr ++ [.received (twSyn 6000 (some 50) .dropSilent) rMore]) := by
  intro h
  have h1 := h _ (mem_prefixes_snoc tsTwTr (.received (twSyn 6000 (some 50) .dropSilent) rMore))
  revert h1
  decide +kernel

/-! ### The listener's <SYN,ACK> -/

/-- A <SYN> to a listener, with Timestamps when `ts`. -/
def lSyn (ts : Bool) : Rx :=
  mkRx 5 5000 0 fSyn 0 (opts := (if ts then [.timestamps 7 0] else []))

/-- The listener's <SYN,ACK>, with Timestamps when `ts`. -/
def lSynAck (ts : Bool) : Tx :=
  mkTx 6 1000 5001 fSynAck (opts := (if ts then [.timestamps 6 7] else []))

/-- A passive open with the Timestamps offer `offer`, a SYN with Timestamps
when `synTs`, and the <SYN,ACK> with Timestamps when `ackTs`. -/
def listenTr (offer synTs ackTs : Bool) : List (Entry Unit) :=
  [.user 1 (.openPassive none), .user 2 (.setTimestampOffer offer),
   .received (lSyn synTs) rMore, .sent (lSynAck ackTs) sMore]

private theorem listenTr_rule (offer synTs ackTs : Bool) :
    TimestampOfferOk agreed (listenTr offer synTs ackTs) false ↔
      ((!(lSynAck ackTs).seg.tsValues.isEmpty) =
        (timestampOfferNow agreed ((listenTr offer synTs ackTs).take 2) &&
          !(lSyn synTs).seg.tsValues.isEmpty)) := by
  constructor
  · intro h
    exact h.1 3 _ _ rfl (by cases ackTs <;> decide +kernel) (by cases offer <;> cases synTs <;> cases ackTs <;> decide +kernel)
      (lSyn synTs).seg (by cases offer <;> cases synTs <;> cases ackTs <;> decide +kernel)
  · intro h
    refine ⟨fun j x m hj hsa _ s hs => ?_, fun i x m hi htw => ?_⟩
    swap
    · have hlt : i < 4 := (List.getElem?_eq_some_iff.1 hi).1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
        simp only [listenTr, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          reduceCtorEq, Entry.received.injEq] at hi
      obtain ⟨rfl, rfl⟩ := hi
      exact absurd htw (by cases offer <;> cases synTs <;> cases ackTs <;> decide +kernel)
    have hlt : j < 4 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl <;>
      (simp only [listenTr, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
        reduceCtorEq, Entry.sent.injEq] at hj)
    obtain ⟨rfl, rfl⟩ := hj
    have hs' : peerInitialSyn (proj ((listenTr offer synTs ackTs).take 3)) = some (lSyn synTs).seg := by
      cases offer <;> cases synTs <;> cases ackTs <;> decide +kernel
    rw [hs'] at hs
    cases hs
    exact h

/-- **Positive.** The listener's <SYN,ACK> carries
Timestamps exactly when its offer is on and the SYN carried them. -/
theorem audit2_row11b_syn_ack_follows_offer_allowed :
    TimestampOfferOk agreed (listenTr true true true) false ∧
    TimestampOfferOk agreed (listenTr true false false) false ∧
    TimestampOfferOk agreed (listenTr false true false) false ∧
    TimestampOfferOk agreed (listenTr false false false) false := by
  refine ⟨(listenTr_rule _ _ _).2 (by decide +kernel), (listenTr_rule _ _ _).2 (by decide +kernel),
    (listenTr_rule _ _ _).2 (by decide +kernel), (listenTr_rule _ _ _).2 (by decide +kernel)⟩

/-- **Negative.** A listener whose offer is on, answering a
SYN with Timestamps with a <SYN,ACK> that carries none (the implementation
that ignores its setting, and could then reset a SYN with MSS 12 and
Timestamps as leaving no room), is rejected; so is a <SYN,ACK> with
Timestamps when the offer is off. -/
theorem audit2_row11b_offer_on_syn_ack_without_ts_rejected :
    ¬ TimestampOfferOk agreed (listenTr true true false) false ∧
    ¬ TimestampOfferOk agreed (listenTr false true true) false := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := (listenTr_rule _ _ _).1 h
    revert this; decide +kernel
  · have := (listenTr_rule _ _ _).1 h
    revert this; decide +kernel

private def futureOfferAgreed (initial : Bool) : Agreed :=
  { agreed with tsOk := initial, pawsEnabled := initial }

private def passiveTimeWaitTrace (initial : Bool) : List (Entry Unit) :=
  let options v e := if initial then [.timestamps v e] else []
  let timestamp v := if initial then some v else none
  listenTr initial true initial ++
    [.user 7 (.setTimestampOffer (!initial)),
     .received (mkRx 8 5001 1001 fAck 5001 (opts := options 8 6) (tsVal := timestamp 8)) rMore,
     .user 9 .close,
     .sent (mkTx 10 1001 5001 fAckFin (opts := options 10 8)) sMore,
     .received (mkRx 11 5001 1002 fAckFin 5001 (opts := options 11 10) (tsVal := timestamp 11)) rMore,
     .sent (mkTx 12 1002 5002 fAck (opts := options 12 11)) sMore]

private def nextPassiveSyn (initial : Bool) : Rx :=
  { withTimestampOffer (twSyn 4000 (some 200) (if initial then .dropSilent else .reopen))
      (!initial) with t := 13 }

private theorem passive_time_wait_reads_future_offer (initial : Bool) :
    TimestampOfferOk (futureOfferAgreed initial)
      (passiveTimeWaitTrace initial ++ [.received (nextPassiveSyn initial) rMore]) false := by
  cases initial
  · refine ⟨?_, ?_⟩
    · intro j x m hj hsa _ s hs
      have hlt : j < 11 := List.getElem?_eq_some_iff.1 hj |>.1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
          j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [passiveTimeWaitTrace, listenTr, List.cons_append, List.nil_append,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
          Entry.sent.injEq] at hj
      all_goals obtain ⟨rfl, rfl⟩ := hj
      · have peer : peerInitialSyn
            (proj ((passiveTimeWaitTrace false ++ [Entry.received (nextPassiveSyn false) rMore]).take 3)) =
            some (lSyn true).seg := by decide +kernel
        rw [peer] at hs
        cases hs
        decide +kernel
      · exact absurd hsa (by decide +kernel)
      · exact absurd hsa (by decide +kernel)
    · intro i x m hi htw
      dsimp only [TimestampOfferOk, TimestampOfferOkWith] at *
      have hlt : i < 11 := List.getElem?_eq_some_iff.1 hi |>.1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
          i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [passiveTimeWaitTrace, listenTr, List.cons_append, List.nil_append,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
          Entry.received.injEq] at hi
      · obtain ⟨rfl, rfl⟩ := hi; exact absurd htw (by decide +kernel)
      · obtain ⟨rfl, rfl⟩ := hi; exact absurd htw (by decide +kernel)
      · obtain ⟨rfl, rfl⟩ := hi; exact absurd htw (by decide +kernel)
      · obtain ⟨rfl, rfl⟩ := hi; decide +kernel
  · refine ⟨?_, ?_⟩
    · intro j x m hj hsa _ s hs
      have hlt : j < 11 := List.getElem?_eq_some_iff.1 hj |>.1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
          j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [passiveTimeWaitTrace, listenTr, List.cons_append, List.nil_append,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
          Entry.sent.injEq] at hj
      all_goals obtain ⟨rfl, rfl⟩ := hj
      · have peer : peerInitialSyn
            (proj ((passiveTimeWaitTrace true ++ [Entry.received (nextPassiveSyn true) rMore]).take 3)) =
            some (lSyn true).seg := by decide +kernel
        rw [peer] at hs
        cases hs
        decide +kernel
      · exact absurd hsa (by decide +kernel)
      · exact absurd hsa (by decide +kernel)
    · intro i x m hi htw
      dsimp only [TimestampOfferOk, TimestampOfferOkWith] at *
      have hlt : i < 11 := List.getElem?_eq_some_iff.1 hi |>.1
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
          i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [passiveTimeWaitTrace, listenTr, List.cons_append, List.nil_append,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
          Entry.received.injEq] at hi
      · obtain ⟨rfl, rfl⟩ := hi; exact absurd htw (by decide +kernel)
      · obtain ⟨rfl, rfl⟩ := hi; exact absurd htw (by decide +kernel)
      · obtain ⟨rfl, rfl⟩ := hi; exact absurd htw (by decide +kernel)
      · obtain ⟨rfl, rfl⟩ := hi; decide +kernel

/-- After offering Timestamps on the first <SYN,ACK>, a subsequent request
disables them for the later TIME-WAIT decision. -/
theorem time_wait_uses_disabled_future_timestamp_offer :
    let a := futureOfferAgreed true
    let tr := passiveTimeWaitTrace true
    timeWait a (proj tr) = true ∧
    TimestampOfferOk a (tr ++ [.received (nextPassiveSyn true) rMore]) false ∧
    ActionOk TcpProtoSpec.exNet cfg6191 a (proj tr) (nextPassiveSyn true) := by
  exact ⟨by decide +kernel, passive_time_wait_reads_future_offer true, by decide +kernel⟩

/-- A handshake without Timestamps can enable the offer for the next
incarnation, so TIME-WAIT can honor a new SYN carrying the option. -/
theorem time_wait_uses_enabled_future_timestamp_offer :
    let a := futureOfferAgreed false
    let tr := passiveTimeWaitTrace false
    timeWait a (proj tr) = true ∧
    TimestampOfferOk a (tr ++ [.received (nextPassiveSyn false) rMore]) false ∧
    ActionOk TcpProtoSpec.exNet cfg6191 a (proj tr) (nextPassiveSyn false) := by
  exact ⟨by decide +kernel, passive_time_wait_reads_future_offer false, by decide +kernel⟩

private def offerChangedBeforeSynAck (initial wireOffer : Bool) : List (Entry Unit) :=
  [.user 1 (.openPassive none), .user 2 (.setTimestampOffer initial),
   .received (lSyn true) rMore, .user 6 (.setTimestampOffer (!initial)),
   .sent { lSynAck wireOffer with t := 7 } sMore]

/-- A request following the peer SYN leaves the first SYN,ACK tied to the
offer in effect at acceptance. -/
theorem passive_syn_acceptance_fixes_timestamp_presence (initial wireOffer : Bool) :
    TimestampOfferOk agreed (offerChangedBeforeSynAck initial wireOffer) false ↔
      wireOffer = initial := by
  constructor
  · intro h
    have observed := h.1 4 _ _ rfl (by cases wireOffer <;> decide +kernel)
      (by cases initial <;> cases wireOffer <;> decide +kernel) (lSyn true).seg
      (by cases initial <;> cases wireOffer <;> decide +kernel)
    revert observed
    cases initial <;> cases wireOffer <;> decide +kernel
  · intro h
    subst wireOffer
    refine ⟨?_, ?_⟩
    · intro j x m hj hsa _ peer hp
      have hjlt : j < 5 := (List.getElem?_eq_some_iff.1 hj).1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;>
        simp only [offerChangedBeforeSynAck, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, reduceCtorEq, Entry.sent.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      have firstPeer : peerInitialSyn (proj ((offerChangedBeforeSynAck initial initial).take 4)) =
          some (lSyn true).seg := by cases initial <;> decide +kernel
      rw [firstPeer] at hp
      cases hp
      cases initial <;> decide +kernel
    · intro j x m hj htw
      have hjlt : j < 5 := (List.getElem?_eq_some_iff.1 hj).1
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;>
        simp only [offerChangedBeforeSynAck, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.some.injEq, reduceCtorEq, Entry.received.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      exact absurd htw (by cases initial <;> decide +kernel)

private def timeWaitOfferOff : List (Entry Unit) :=
  tsTwTr ++ [.user 37 (.setTimestampOffer false)]

private def timeWaitDrop : Rx := { dropSideSyn .dropSilent with t := 38 }

private def timeWaitOfferOn : List (Entry Unit) :=
  timeWaitOfferOff ++ [.received timeWaitDrop rMore, .user 39 (.setTimestampOffer true)]

private def timeWaitReopen : Rx := withTimestampOffer (dropSideSyn .reopen) true

private theorem timeWait_offer_history_ok :
    TimestampOfferOk agreedTs (timeWaitOfferOn ++ [.received timeWaitReopen rMore]) false := by
  refine ⟨?_, ?_⟩
  · intro j x m hj hsa _ _ _
    have hlt : j < 11 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
        j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [timeWaitOfferOn, timeWaitOfferOff, tsTwTr, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
        Entry.sent.injEq] at hj
    all_goals obtain ⟨rfl, rfl⟩ := hj
    all_goals exact absurd hsa (by decide +kernel)
  · intro j x m hj htw
    have hlt : j < 11 := (List.getElem?_eq_some_iff.1 hj).1
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
        j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [timeWaitOfferOn, timeWaitOfferOff, tsTwTr, List.cons_append, List.nil_append,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq, reduceCtorEq,
        Entry.received.injEq] at hj
    all_goals obtain ⟨rfl, rfl⟩ := hj
    all_goals first | exact absurd htw (by decide +kernel) | decide +kernel

/-- The same TIME-WAIT row drops a SYN with the offer off, then honors the
same timestamp and sequence after a user call enables the offer. -/
theorem time_wait_reads_each_arrival_after_setting :
    timeWait agreedTs (proj timeWaitOfferOff) = true ∧
    timeWait agreedTs (proj timeWaitOfferOn) = true ∧
    TimestampOfferOk agreedTs (timeWaitOfferOn ++ [.received timeWaitReopen rMore]) false ∧
    ActionOk TcpProtoSpec.exNet cfg6191 agreedTs (proj timeWaitOfferOff) timeWaitDrop ∧
    ActionOk TcpProtoSpec.exNet cfg6191 agreedTs (proj timeWaitOfferOn) timeWaitReopen ∧
    ReopenTsForNewOk (proj timeWaitOfferOn ++ [.received timeWaitReopen]) agreedTs := by
  refine ⟨by decide +kernel, by decide +kernel, timeWait_offer_history_ok,
    by decide +kernel, by decide +kernel, ?_⟩
  intro x hx
  have he : x = timeWaitReopen := Event.received.inj (Option.some.inj (hx.symm.trans rfl))
  subst x
  decide +kernel

/-- A wire decision cannot supply its own offer when the settings history
says otherwise, in either direction. -/
theorem time_wait_rejects_invented_timestamp_offers :
    ¬ TimestampOfferOk agreedTs
      (timeWaitOfferOff ++ [.received (withTimestampOffer timeWaitReopen true) rMore]) false ∧
    ¬ TimestampOfferOk agreedTs
      (timeWaitOfferOn ++ [.received (withTimestampOffer timeWaitDrop false) rMore]) false := by
  refine ⟨?_, ?_⟩
  · intro h
    have seen := h.2 timeWaitOfferOff.length (withTimestampOffer timeWaitReopen true) rMore
      (by simp) (by decide +kernel)
    revert seen
    decide +kernel
  · intro h
    have seen := h.2 timeWaitOfferOn.length (withTimestampOffer timeWaitDrop false) rMore
      (by simp) (by decide +kernel)
    revert seen
    decide +kernel

private def changedOfferRetry (initial retry : Bool) : List (Entry Unit) :=
  listenTr initial true initial ++
    [.user 7 (.setTimestampOffer (!initial)), .sent { lSynAck retry with t := 8 } sMore]

/-- A retransmitted <SYN,ACK> cannot drop or add the Timestamps option merely
because a new setting was accepted after its first transmission. -/
theorem passive_syn_ack_retry_cannot_change_timestamp_presence (initial : Bool) :
    ¬ TimestampOfferOk agreed (changedOfferRetry initial (!initial)) false := by
  intro h
  have retry := h.1 5 _ _ rfl (by cases initial <;> decide +kernel)
    (by cases initial <;> decide +kernel) (lSyn true).seg
    (by cases initial <;> decide +kernel)
  revert retry
  cases initial <;> decide +kernel

/-! ## TIME-WAIT hand-off (RFC 9293 §3.6.1 MAY-2, RFC 6191 §2, RFC 1122 §4.2.2.13) -/

/-- **Positive.** In TIME-WAIT (`c4ActiveTr`, the peer's FIN at 5001) the
connection may end by the hand-off (`CloseCause.handOff`), for a <SYN> above
the peer's FIN whatever the listener's offer, or for one below it that RFC 6191
§2 honors for a new incarnation with Timestamps (`twSynMayReopen`). -/
theorem handOff_allowed_in_time_wait :
    CloseOk agreed (proj c4ActiveTr) 60 .handOff ∧
    twSynMayReopen false agreed (proj c4ActiveTr) (twSyn 6000 none .process).seg = true ∧
    twSynMayReopen true agreed (proj c4ActiveTr) (twSyn 4000 (some 7) .process).seg = true := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  show timeWait agreed (proj c4ActiveTr) = true
  decide +kernel

/-- **Negative.** A connection not in TIME-WAIT (`c4PassiveTr`, in LAST-ACK)
never ends by the hand-off, and a <SYN> below the peer's FIN that RFC 6191 §2
does not honor (no Timestamps for the new incarnation) is not one that may
reopen TIME-WAIT, so it is never handed off (`HostForm.HandOffsOk`). -/
theorem handOff_refused :
    ¬ CloseOk agreed (proj c4PassiveTr) 60 .handOff ∧
    twSynMayReopen true agreed (proj c4ActiveTr) (twSyn 4000 none .process).seg = false ∧
    twSynMayReopen false agreed (proj c4ActiveTr) (twSyn 4000 (some 7) .process).seg = false := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  show ¬ (timeWait agreed (proj c4PassiveTr) = true)
  decide +kernel

#print axioms handOff_allowed_in_time_wait
#print axioms handOff_refused

end TcpProtoSpec.R1R2TimeWaitWitnesses
