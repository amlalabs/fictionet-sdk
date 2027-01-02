import RfcFormTcpR3TimeWaitSyn

/-! # Witnesses: host-scoped TIME-WAIT hand-off ISN -/

namespace TcpProtoSpec
namespace R3Witnesses

open Lookup
open HostForm

/-! ## Host-scoped TIME-WAIT hand-off ISN witnesses -/

private def wrapTwPreEntries : List (Entry Unit) :=
  let oldSyn := R1R2TimeWaitWitnesses.tsSyn
  let oldSynAck := R1R2TimeWaitWitnesses.tsSynAck
  let oldAck := R1R2TimeWaitWitnesses.tsAck
  let peerFin := R1R2TimeWaitWitnesses.tsPeerFin
  let oldFin := R1R2TimeWaitWitnesses.tsOurFin
  let peerAck := R1R2TimeWaitWitnesses.tsPeerAck
  [ .sent { oldSyn with seg.header.seq := 0xFFFFFFFE } sendMore1
  , .received { oldSynAck with arrival.segment.header.ack := 0xFFFFFFFF } recvMore1
  , .sent { oldAck with seg.header.seq := 0xFFFFFFFF } sendMore1
  , .user 15 .close
  , .received { peerFin with arrival.segment.header.ack := 0xFFFFFFFF } recvMore1
  , .sent { oldFin with seg.header.seq := 0xFFFFFFFF } sendMore1
  , .received { peerAck with arrival.segment.header.ack := 0 } recvMore1 ]

private def wrapTwInc : Inc Unit :=
  ⟨⟨.fresh, TcpAuditR3Witnesses.agreedTs, [],
    (wrapTwPreEntries ++ [Entry.wire (.closed 60 .handOff)]).map Ev.entry⟩, p1⟩

private def hoSynAt (t : Nat) : Rx :=
  { R1R2TimeWaitWitnesses.twSyn 6000 (some 200) .process with t := t, d.timestampOffer := true }

private def hoSynAckAt (t : Nat) (iss : UInt32) : Tx :=
  let base := R1R2TimeWaitWitnesses.twSynAck true
  { base with
    t := t
    seg := { base.seg with
      header := { base.seg.header with seq := iss, ack := 6001, srcPort := 12345, dstPort := 80 } } }

private def hoListenerEvs (rx : Rx) (iss : UInt32) : List (Ev Unit) :=
  [ (evOpenPassiveTag (some addr1) 0).ev
  , .entry (.user 0 (.setTimestampOffer true))
  , .entry (.received rx recvMore1)
  , .entry (.sent (hoSynAckAt rx.t iss) sendMore1) ]

private def hoNewInc (rx : Rx) (iss : UInt32) : Inc Unit :=
  ⟨⟨.fresh, TcpAuditR3Witnesses.agreedTs, [], hoListenerEvs rx iss⟩, p1⟩

private theorem hoNewInc_entries (rx : Rx) (iss : UInt32) :
    entries (hoNewInc rx iss).log =
      [.user 0 (.openPassive (some addr1)), .user 0 (.setTimestampOffer true),
       .received rx recvMore1, .sent (hoSynAckAt rx.t iss) sendMore1] := rfl

private def hoClampLog (rx : Rx) (iss : UInt32) : List (HostEv Unit) :=
  [ HostEv.conn 0 (evOpenPassiveTag (some addr1) 0)
  , HostEv.conn 0 ⟨none, none, .entry (.user 0 (.setTimestampOffer true))⟩ ] ++
  wrapTwInc.own.map (fun e => HostEv.conn 1 ⟨some p1, none, e⟩) ++
  [ HostEv.conn 0 ⟨some p1, none, .entry (.received rx recvMore1)⟩
  , HostEv.conn 0 ⟨some p1, none, .entry (.sent (hoSynAckAt rx.t iss) sendMore1)⟩ ]

private def hoClampCs (rx : Rx) (iss : UInt32) : Nat → List (Inc Unit)
  | 0 => [hoNewInc rx iss]
  | 1 => [wrapTwInc]
  | _ => []

private def cfgWrapClamp : LocalConfig :=
  { exWireConfig with
    isnClock := fun t => t / 4
    isnOffset := fun _ _ _ => 2 ^ 32 - 300 - 60 * 250 }

private theorem hostHandedOff_singleton_iff {M : Type} (log : List (HostEv M))
    (cs : Nat → List (Inc M)) (nm : Nat) (c : Inc M) (hcs : cs nm = [c]) :
    hostHandedOff log cs nm c = true ↔ hostHandedOffAtOffset log cs nm 0 c = true := by
  have hpr : incPriorLens (cs nm) c = [0] := by
    rw [hcs]; exact incPriorLens_singleton_self c
  unfold hostHandedOff
  rw [hpr]
  simp

private theorem hoClamp_recAt_0 (rx : Rx) (iss : UInt32) :
    (recordAt (hoClampCs rx iss) ((hoClampLog rx iss).take 9) 0).listening =
      [⟨some addr1, 12345, none⟩] := by
  have hsub : subLog 0 ((hoClampLog rx iss).take 9) =
      [ ⟨none, some (.passive ⟨some addr1, 12345, none⟩), (evOpenPassiveTag (some addr1) 0).ev⟩
      , ⟨none, none, .entry (.user 0 (.setTimestampOffer true))⟩ ] := by
    simp [hoClampLog, wrapTwInc, wrapTwPreEntries, subLog, evOpenPassiveTag]
  have haw : awaitsAt 0 ((hoClampLog rx iss).take 9) = some ⟨some addr1, 12345, none⟩ := by
    simp [awaitsAt, hsub, evOpenPassiveTag, Ev.isOpen]
  have hlen : (subLog 0 ((hoClampLog rx iss).take 9)).length = 2 := by rw [hsub]; rfl
  have hevs : (hoNewInc rx iss).own.take 2 =
      [(evOpenPassiveTag (some addr1) 0).ev, .entry (.user 0 (.setTimestampOffer true))] := rfl
  have hcar : (hoNewInc rx iss).carried = [] := rfl
  have hag : (hoNewInc rx iss).agreed = TcpAuditR3Witnesses.agreedTs := rfl
  have hproj : proj (entries [(evOpenPassiveTag (some addr1) 0).ev, .entry (.user 0 (.setTimestampOffer true))]) = [] := rfl
  have hlst : listens [(evOpenPassiveTag (some addr1) 0).ev, .entry (.user 0 (.setTimestampOffer true))] = true := by
    simp [listens, evOpenPassiveTag, entries, lastCall]
  simp [recordAt, hoClampCs, hlen, stateOf, current, hevs, hcar, hag, hproj, ended_nil,
    phase_nil, hlst, haw]

private theorem hoClamp_recAt_1 (rx : Rx) (iss : UInt32) :
    (recordAt (hoClampCs rx iss) ((hoClampLog rx iss).take 9) 1).listening = [] := by
  have hsub : (subLog 1 ((hoClampLog rx iss).take 9)).length = 7 := by
    simp [hoClampLog, wrapTwInc, wrapTwPreEntries, subLog]
  have htake : wrapTwInc.own.take 7 = wrapTwPreEntries.map Ev.entry := by
    unfold wrapTwInc
    rw [List.map_append, List.take_append_of_le_length (by simp [wrapTwPreEntries])]
    exact List.take_of_length_le (by simp [wrapTwPreEntries])
  have hent : entries (wrapTwPreEntries.map Ev.entry) = wrapTwPreEntries := entries_map_entry _
  have hend : ended (proj wrapTwPreEntries) = false := by decide +kernel
  have htw : phase TcpAuditR3Witnesses.agreedTs (proj wrapTwPreEntries) ≠ .start := by
    decide +kernel
  have hcar : wrapTwInc.carried = [] := rfl
  have hag : wrapTwInc.agreed = TcpAuditR3Witnesses.agreedTs := rfl
  unfold recordAt stateOf
  rw [hsub]
  simp only [current, hoClampCs, htake, hcar, List.nil_append, hent, hag, hend,
    Bool.false_eq_true, ↓reduceIte]
  rw [ite_eq_right (by simp [htw])]

private theorem wrapTw_handoff_pre_facts :
    (sndState TcpAuditR3Witnesses.agreedTs (proj wrapTwPreEntries)).nxt = (0 : UInt32) ∧
    (sndState TcpAuditR3Witnesses.agreedTs (proj wrapTwPreEntries)).nxt - 1 = (0xFFFFFFFF : UInt32) ∧
    ¬ ReopenIsnOk TcpAuditR3Witnesses.agreedTs (proj wrapTwPreEntries) (0xFFFFFED4 : UInt32) ∧
    ReopenIsnOk TcpAuditR3Witnesses.agreedTs (proj wrapTwPreEntries) (1 : UInt32) ∧
    timeWait TcpAuditR3Witnesses.agreedTs (proj wrapTwPreEntries) = true ∧
    twSynMayReopen true TcpAuditR3Witnesses.agreedTs (proj wrapTwPreEntries) (hoSynAt 60).seg = true := by
  unfold ReopenIsnOk
  decide +kernel

/-- **Witness 1 (Hand-off ISN clamp necessary and allowed, including wraparound).**
An active TIME-WAIT connection (`wrapTwInc`, `nxt = (0 : UInt32)`, `nxt - 1 = (0xFFFFFFFF : UInt32)`)
closes via `.handOff` at `t = 60` and passes a qualifying `<SYN>` to listener
`0`. At `t = 60`, the clock-key formula computes `(0xFFFFFED4 : UInt32)`, which fails
`ReopenIsnOk`, so the native clamp `(prev_max + 1) = (1 : UInt32)` (wrapping past `2^32`)
is both necessary for `ReopenIsnOk` and permitted by `hostHandedOff = true` and
`HandOffsOk`. -/
theorem tw_handoff_isn_clamp_necessary_and_allowed :
    let oldProto := proj (entries (wrapTwPreEntries.map Ev.entry))
    let rx := hoSynAt 60
    let log := hoClampLog rx (1 : UInt32)
    let cs := hoClampCs rx (1 : UInt32)
    let inc := hoNewInc rx (1 : UInt32)
    let formulaIss := UInt32.ofNat (cfgWrapClamp.isnClock (1000 * 60) + cfgWrapClamp.isnOffset net12 12345 80)
    formulaIss = (0xFFFFFED4 : UInt32) ∧
    (sndState TcpAuditR3Witnesses.agreedTs oldProto).nxt = (0 : UInt32) ∧
    (sndState TcpAuditR3Witnesses.agreedTs oldProto).nxt - 1 = (0xFFFFFFFF : UInt32) ∧
    ¬ ReopenIsnOk TcpAuditR3Witnesses.agreedTs oldProto formulaIss ∧
    ReopenIsnOk TcpAuditR3Witnesses.agreedTs oldProto (1 : UInt32) ∧
    ¬ IsnClockDrivenOk net12 cfgWrapClamp TcpAuditR3Witnesses.agreedTs (entries inc.log) false ∧
    HandOffsOk log cs ∧
    hostHandedOff log cs 0 inc = true ∧
    IsnClockDrivenOkWith (hostHandedOff log cs 0 inc) false net12 cfgWrapClamp TcpAuditR3Witnesses.agreedTs (entries inc.log) false := by
  intro oldProto rx log cs inc formulaIss
  have hold_eq : oldProto = proj wrapTwPreEntries := by simp [oldProto, entries_map_entry]
  obtain ⟨hnxt0, hnxt1, hnot_reopen_f, hreopen_1, htw, hmay⟩ := wrapTw_handoff_pre_facts
  have hformula : formulaIss = (0xFFFFFED4 : UInt32) := by decide +kernel
  have hnot_raw : ¬ IsnClockDrivenOk net12 cfgWrapClamp TcpAuditR3Witnesses.agreedTs (entries inc.log) false := by
    intro hraw
    have hpe := hraw rfl (entries inc.log |>.take 3, .sent (hoSynAckAt 60 1) sendMore1) (by
      change _ ∈ prefixes (entries (hoNewInc rx 1).log)
      rw [hoNewInc_entries]
      simp [prefixes, prefixesAux, rx, hoSynAt])
    dsimp only at hpe
    exact absurd (hpe.near (origin := 0) (fun _ => rfl) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have hnames : (names (log.take 9)).eraseDups = [0, 1] := by decide
  have hlistener : (recordAt cs (log.take 9) 0).listening = [⟨some addr1, 12345, none⟩] :=
    hoClamp_recAt_0 rx 1
  have holdRecord : (recordAt cs (log.take 9) 1).listening = [] :=
    hoClamp_recAt_1 rx 1
  have hml : firstMatchingListener cs (log.take 9) p1 = some 0 := by
    unfold firstMatchingListener boundListeners matchingListeners
    rw [hnames]
    simp [hlistener, holdRecord, awaits_listener_takes_p1, pickMin]
  have hcur_tw : current (cs 1) (subLog 1 (log.take 9)).length =
      some (wrapTwInc, wrapTwPreEntries.map Ev.entry) := rfl
  have hpre0 : (hoNewInc rx (1 : UInt32)).own.take 2 =
      [(evOpenPassiveTag (some addr1) 0).ev, .entry (.user 0 (.setTimestampOffer true))] := rfl
  have hcur_new : current (cs 0) 2 =
      some (inc, [(evOpenPassiveTag (some addr1) 0).ev, .entry (.user 0 (.setTimestampOffer true))]) := by
    have hcur2 : current (cs 0) 2 = some (inc, inc.own.take 2) := by
      simp [cs, hoClampCs, current, inc, hoNewInc, hoListenerEvs]
    simpa only [inc, hpre0] using hcur2
  have hho_true : hostHandedOff log cs 0 inc = true := by
    rw [hostHandedOff_singleton_iff log cs 0 inc rfl, hostHandedOffAtOffset_receipt]
    exact ⟨{
      index := 9
      previousName := 1
      close := ⟨some p1, none, .entry (.wire (.closed 60 .handOff))⟩
      time := 60
      previous := wrapTwInc
      previousLog := wrapTwPreEntries.map Ev.entry
      recipient := ⟨some p1, none, .entry (.received rx recvMore1)⟩
      syn := rx
      more := recvMore1
      ownIndex := 2
      different := by decide
      hasRecipient := by simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries]
      atClose := by simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries]
      closes := rfl
      previousCurrent := hcur_tw
      selects := hml
      atRecipient := by simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries]
      receives := rfl
      recipientPair := rfl
      connectionPair := rfl
      sameTime := rfl
      processes := rfl
      eligible := by rw [entries_map_entry]; exact hmay
      offset := by simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries, subLog]
      ownBound := by decide
      ownEvent := rfl
      listenLog := [(evOpenPassiveTag (some addr1) 0).ev, .entry (.user 0 (.setTimestampOffer true))]
      listenerCurrent := hcur_new
      listenerLive := by decide
      listenerStart := by change phase _ [] = .start; exact phase_nil _
      listenerPassivelyOpen := by simp [listens, evOpenPassiveTag, entries, lastCall] }⟩
  have hhandoffs : HandOffsOk log cs := by
    intro j nm x t hj hev
    have hlt : j < 12 := by
      have := (List.getElem?_eq_some_iff.1 hj).1
      simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries] at this; omega
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    case inr.inr.inr.inr.inr.inr.inr.inr.inr.inl =>
      simp only [log, hoClampLog, wrapTwInc, wrapTwPreEntries] at hj hev
      obtain ⟨rfl, rfl⟩ := HostEv.conn.inj (Option.some.inj hj)
      obtain rfl : (60 : Nat) = t := by cases hev; rfl
      refine ⟨wrapTwInc, wrapTwPreEntries.map Ev.entry, hcur_tw, ?_, fun _ => ?_⟩
      · refine ⟨⟨some addr1, 12345, none⟩, ?_, by simp [Awaits.takes, p1, wrapTwInc]⟩
        have allNames : names (log.take 9) = [0, 0, 1, 1, 1, 1, 1, 1, 1] := rfl
        simp [held, allNames, hlistener, holdRecord]
      · refine ⟨0, ⟨some p1, none, .entry (.received rx recvMore1)⟩, rx, recvMore1, by decide, ?_,
          rfl, rfl, rfl, by rw [entries_map_entry]; exact hmay, fun c' hc' iss hiss => ?_⟩
        · simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries]
        · have hsub0 : (subLog 0 (log.take 10)).length = 2 := by
            simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries, subLog]
          rw [hsub0] at hc'
          have hinc_eq : incAt (cs 0) 2 = some inc := rfl
          rw [hinc_eq] at hc'
          obtain rfl := Option.some.inj hc'
          have hiss_eq : (sndState inc.agreed inc.proto).iss = some (1 : UInt32) := by decide +kernel
          rw [hiss_eq] at hiss
          obtain rfl := Option.some.inj hiss
          rw [entries_map_entry]; exact hreopen_1
    all_goals
      simp [log, hoClampLog, wrapTwInc, wrapTwPreEntries] at hj
      obtain ⟨_, rfl⟩ := hj
      cases hev
  have hisn_with : IsnClockDrivenOkWith (hostHandedOff log cs 0 inc) false net12 cfgWrapClamp
      TcpAuditR3Witnesses.agreedTs (entries inc.log) false :=
    fun hf => by rw [hho_true] at hf; cases hf
  refine ⟨hformula, hold_eq ▸ hnxt0, hold_eq ▸ hnxt1, hold_eq ▸ (hformula ▸ hnot_reopen_f),
    hold_eq ▸ hreopen_1, hnot_raw, hhandoffs, hho_true, hisn_with⟩

private def ordLog (rx : Rx) (iss : UInt32) : List (HostEv Unit) :=
  (hoNewInc rx iss).own.map fun e => HostEv.conn 0 ⟨some p1, none, e⟩

private def ordCs (rx : Rx) (iss : UInt32) : Nat → List (Inc Unit)
  | 0 => [hoNewInc rx iss]
  | _ => []

private theorem ord_hostHandedOff_false (rx : Rx) (iss : UInt32) :
    hostHandedOff (ordLog rx iss) (ordCs rx iss) 0 (hoNewInc rx iss) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [hostHandedOff_singleton_iff (ordLog rx iss) (ordCs rx iss) 0 (hoNewInc rx iss) rfl,
    hostHandedOffAtOffset_receipt] at h
  obtain ⟨receipt⟩ := h
  obtain ⟨entry, _, tagged⟩ := List.mem_map.mp (List.mem_of_getElem? receipt.atClose)
  exact receipt.different (HostEv.conn.inj tagged).1.symm

/-- **Witness 2 (Ordinary passive open: clock-key formula still binds).**
Without a hand-off, `hostHandedOff = false`: the clock-formula ISS (`(0xFFFFFED4 : UInt32)`
for `cfgWrapClamp` at `t = 60`) passes `IsnClockDrivenOkWith`,
whereas a number that the clock does not show in that millisecond (`(1 : UInt32)`) violates it. -/
theorem ordinary_passive_open_isn_formula_binds :
    let rx := hoSynAt 60
    let incGood := hoNewInc rx (0xFFFFFED4 : UInt32)
    let incBad := hoNewInc rx (1 : UInt32)
    hostHandedOff (ordLog rx (0xFFFFFED4 : UInt32)) (ordCs rx (0xFFFFFED4 : UInt32)) 0 incGood = false ∧
    IsnClockDrivenOkWith (hostHandedOff (ordLog rx (0xFFFFFED4 : UInt32)) (ordCs rx (0xFFFFFED4 : UInt32)) 0 incGood)
      false net12 cfgWrapClamp TcpAuditR3Witnesses.agreedTs (entries incGood.log) false ∧
    hostHandedOff (ordLog rx (1 : UInt32)) (ordCs rx (1 : UInt32)) 0 incBad = false ∧
    ¬ IsnClockDrivenOkWith (hostHandedOff (ordLog rx (1 : UInt32)) (ordCs rx (1 : UInt32)) 0 incBad)
      false net12 cfgWrapClamp TcpAuditR3Witnesses.agreedTs (entries incBad.log) false := by
  intro rx incGood incBad
  have hfg := ord_hostHandedOff_false rx (0xFFFFFED4 : UInt32)
  have hfb := ord_hostHandedOff_false rx (1 : UInt32)
  refine ⟨hfg, fun _ => ?_, hfb, fun h => ?_⟩
  · intro _ _ pe hpe
    have hpre : entries incGood.log =
        [.user 0 (.openPassive (some addr1)), .user 0 (.setTimestampOffer true),
         .received rx recvMore1, .sent (hoSynAckAt 60 (0xFFFFFED4 : UInt32)) sendMore1] :=
      hoNewInc_entries rx (0xFFFFFED4 : UInt32)
    rw [hpre] at hpe
    simp [prefixes, prefixesAux] at hpe
    rcases hpe with rfl | rfl | rfl | rfl
    all_goals dsimp only
    exact IsnShownAt.shown (chosen := 60000) (by decide +kernel)
  · have hb := (h hfb) rfl rfl (entries incBad.log |>.take 3, .sent (hoSynAckAt 60 (1 : UInt32)) sendMore1) (by
      have hpre : entries incBad.log =
          [.user 0 (.openPassive (some addr1)), .user 0 (.setTimestampOffer true),
           .received rx recvMore1, .sent (hoSynAckAt 60 (1 : UInt32)) sendMore1] :=
        hoNewInc_entries rx 1
      rw [hpre]
      simp [prefixes, prefixesAux])
    dsimp only at hb
    exact absurd (hb.near (origin := 0) (fun _ => rfl) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

private def incompLog : List (HostEv Unit) :=
  [ HostEv.conn 0 (evOpenPassiveTag (some addr1) 0)
  , HostEv.conn 0 ⟨none, none, .entry (.user 0 (.setTimestampOffer true))⟩ ] ++
  wrapTwInc.own.map (fun e => HostEv.conn 1 ⟨some p1, none, e⟩)

private def incompCs : Nat → List (Inc Unit)
  | 0 => [hoNewInc (hoSynAt 60) (1 : UInt32)]
  | 1 => [wrapTwInc]
  | _ => []

private def misPairLog : List (HostEv Unit) :=
  [ HostEv.conn 0 (evOpenPassiveTag (some addr1) 0)
  , HostEv.conn 0 ⟨none, none, .entry (.user 0 (.setTimestampOffer true))⟩ ] ++
  wrapTwInc.own.map (fun e => HostEv.conn 1 ⟨some p1, none, e⟩) ++
  [ HostEv.conn 0 ⟨some p2, none, .entry (.received (hoSynAt 60) recvMore1)⟩
  , HostEv.conn 0 ⟨some p1, none, .entry (.sent (hoSynAckAt 60 (1 : UInt32)) sendMore1)⟩ ]

private def laterInc : Inc Unit :=
  ⟨⟨.fresh, TcpAuditR3Witnesses.agreedTs, [], hoListenerEvs (hoSynAt 70) (1 : UInt32)⟩, p1⟩

private def scopedHandedInc : Inc Unit :=
  ⟨⟨.fresh, TcpAuditR3Witnesses.agreedTs, [],
    hoListenerEvs (hoSynAt 60) (1 : UInt32) ++ [.entry (.wire (.closed 65 .userClose))]⟩, p1⟩

private def scopedLog : List (HostEv Unit) :=
  [ HostEv.conn 0 (evOpenPassiveTag (some addr1) 0)
  , HostEv.conn 0 ⟨none, none, .entry (.user 0 (.setTimestampOffer true))⟩ ] ++
  wrapTwInc.own.map (fun e => HostEv.conn 1 ⟨some p1, none, e⟩) ++
  [ HostEv.conn 0 ⟨some p1, none, .entry (.received (hoSynAt 60) recvMore1)⟩
  , HostEv.conn 0 ⟨some p1, none, .entry (.sent (hoSynAckAt 60 (1 : UInt32)) sendMore1)⟩
  , HostEv.conn 0 ⟨some p1, none, .entry (.wire (.closed 65 .userClose))⟩ ] ++
  laterInc.own.map (fun e => HostEv.conn 0 ⟨some p1, none, e⟩)

private def scopedCs : Nat → List (Inc Unit)
  | 0 => [scopedHandedInc, laterInc]
  | 1 => [wrapTwInc]
  | _ => []

private def nextRecvInc : Inc Unit :=
  ⟨⟨.fresh, TcpAuditR3Witnesses.agreedTs, [],
    hoListenerEvs (hoSynAt 50) (0xFFFFFFFF : UInt32) ++ [.entry (.received (hoSynAt 60) recvMore1)]⟩, p1⟩

private def nextRecvLog : List (HostEv Unit) :=
  [ HostEv.conn 0 (evOpenPassiveTag (some addr1) 0)
  , HostEv.conn 0 ⟨none, none, .entry (.user 0 (.setTimestampOffer true))⟩
  , HostEv.conn 0 ⟨some p1, none, .entry (.received (hoSynAt 50) recvMore1)⟩
  , HostEv.conn 0 ⟨some p1, none, .entry (.sent (hoSynAckAt 50 (0xFFFFFFFF : UInt32)) sendMore1)⟩ ] ++
  wrapTwInc.own.map (fun e => HostEv.conn 1 ⟨some p1, none, e⟩) ++
  [ HostEv.conn 0 ⟨some p1, none, .entry (.received (hoSynAt 60) recvMore1)⟩ ]

private def nextRecvCs : Nat → List (Inc Unit)
  | 0 => [nextRecvInc]
  | 1 => [wrapTwInc]
  | _ => []

/-- **Witness 3 (Mismatched / incomplete hand-off and scoping grant no exemption).**
1. Incomplete hand-off (`.handOff` at log end, no following `.received`): `hostHandedOff = false`.
2. Mismatched pair (`y.pair = some p2 ≠ some p1`): `hostHandedOff = false`.
3. Mismatched time (`r.t = 61 ≠ 60`): `hostHandedOff = false`.
4. Later incarnation on the same record (`scopedCs 0 = [scopedHandedInc, laterInc]`):
   `scopedHandedInc` gets the exemption (`true`), whereas `laterInc` does NOT
   (`false`), and `IsnClockDrivenOkWith` rejects non-formula `(1 : UInt32)` on `laterInc`.
5. Mere next `.received` on an already-started incarnation (even immediately
   after a matching `.handOff` in time and 4-tuple, when `phase ≠ .start`):
   `hostHandedOff = false`. -/
theorem tw_handoff_mismatch_and_scoping_no_exemption :
    hostHandedOff incompLog incompCs 0 (hoNewInc (hoSynAt 60) (1 : UInt32)) = false ∧
    hostHandedOff misPairLog (hoClampCs (hoSynAt 60) (1 : UInt32)) 0 (hoNewInc (hoSynAt 60) (1 : UInt32)) = false ∧
    hostHandedOff (hoClampLog (hoSynAt 61) (1 : UInt32)) (hoClampCs (hoSynAt 61) (1 : UInt32)) 0 (hoNewInc (hoSynAt 61) (1 : UInt32)) = false ∧
    hostHandedOff scopedLog scopedCs 0 laterInc = false ∧
    ¬ IsnClockDrivenOkWith (hostHandedOff scopedLog scopedCs 0 laterInc) false net12 cfgWrapClamp
        TcpAuditR3Witnesses.agreedTs (entries laterInc.log) false ∧
    hostHandedOff nextRecvLog nextRecvCs 0 nextRecvInc = false := by
  have h1 : hostHandedOff incompLog incompCs 0 (hoNewInc (hoSynAt 60) (1 : UInt32)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [hostHandedOff_singleton_iff _ _ 0 _ rfl, hostHandedOffAtOffset_receipt] at h
    obtain ⟨receipt⟩ := h
    have hi := receipt.atClose
    have hx := receipt.closes
    have hilt := receipt.hasRecipient
    generalize receipt.close = x at hi hx
    generalize receipt.index = i at hi hilt
    match i with
    | 0 | 1 =>
      simp [incompLog, wrapTwInc, wrapTwPreEntries, evOpenPassiveTag] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp [incompLog, wrapTwInc, wrapTwPreEntries] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 9 =>
      simp [incompLog, wrapTwInc, wrapTwPreEntries] at hilt
    | i + 10 =>
      simp [incompLog, wrapTwInc, wrapTwPreEntries] at hi
  have h2 : hostHandedOff misPairLog (hoClampCs (hoSynAt 60) (1 : UInt32)) 0 (hoNewInc (hoSynAt 60) (1 : UInt32)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [hostHandedOff_singleton_iff _ _ 0 _ rfl, hostHandedOffAtOffset_receipt] at h
    obtain ⟨receipt⟩ := h
    have hi := receipt.atClose
    have hx := receipt.closes
    have hi1 := receipt.atRecipient
    have hy_p := receipt.recipientPair
    have hc_p := receipt.connectionPair
    generalize receipt.close = x at hi hx
    generalize receipt.recipient = y at hi1 hy_p
    generalize receipt.index = i at hi hi1
    match i with
    | 0 | 1 =>
      simp [misPairLog, wrapTwInc, wrapTwPreEntries, evOpenPassiveTag] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp [misPairLog, wrapTwInc, wrapTwPreEntries] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 9 =>
      simp [misPairLog, wrapTwInc, wrapTwPreEntries] at hi1
      rcases hi1 with ⟨-, rfl⟩
      have pair := Option.some.inj hy_p
      exact p1_ne_p2 (hc_p.trans pair.symm)
    | 10 | 11 | i + 12 =>
      simp [misPairLog, wrapTwInc, wrapTwPreEntries] at hi
      try (rcases hi with ⟨-, rfl⟩; cases hx)
  have h3 : hostHandedOff (hoClampLog (hoSynAt 61) (1 : UInt32)) (hoClampCs (hoSynAt 61) (1 : UInt32)) 0
      (hoNewInc (hoSynAt 61) (1 : UInt32)) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [hostHandedOff_singleton_iff _ _ 0 _ rfl, hostHandedOffAtOffset_receipt] at h
    obtain ⟨receipt⟩ := h
    have hi := receipt.atClose
    have hx := receipt.closes
    have hi1 := receipt.atRecipient
    have hy := receipt.receives
    have hrt := receipt.sameTime
    generalize receipt.close = x at hi hx
    generalize receipt.recipient = y at hi1 hy
    generalize receipt.time = t at hx hrt
    generalize receipt.syn = r at hy hrt
    generalize receipt.index = i at hi hi1
    match i with
    | 0 | 1 =>
      simp [hoClampLog, wrapTwInc, wrapTwPreEntries, evOpenPassiveTag] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp [hoClampLog, wrapTwInc, wrapTwPreEntries] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 9 =>
      simp [hoClampLog, wrapTwInc, wrapTwPreEntries] at hi hx hi1
      rcases hi with ⟨-, rfl⟩
      obtain ⟨rfl⟩ := hx
      rcases hi1 with ⟨-, rfl⟩
      simp at hy
      obtain ⟨rfl, -⟩ := hy
      simp [hoSynAt] at hrt
    | 10 | 11 | i + 12 =>
      simp [hoClampLog, wrapTwInc, wrapTwPreEntries] at hi
      try (rcases hi with ⟨-, rfl⟩; cases hx)
  have hpr_later : incPriorLens (scopedCs 0) laterInc = [5] := by
    have hne : scopedHandedInc ≠ laterInc := by
      intro h
      have := congrArg (fun z => z.own.length) h
      simp [scopedHandedInc, laterInc, hoListenerEvs] at this
    have count : scopedHandedInc.own.length = 5 := rfl
    simp [scopedCs, incPriorLens, incPriorLens.go, Ne.symm hne, count]
  have h4 : hostHandedOff scopedLog scopedCs 0 laterInc = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    unfold hostHandedOff at h
    rw [hpr_later] at h
    simp at h
    rw [hostHandedOffAtOffset_receipt] at h
    obtain ⟨receipt⟩ := h
    have hi := receipt.atClose
    have hx := receipt.closes
    have hlen := receipt.offset
    generalize receipt.close = x at hi hx
    generalize receipt.index = i at hi hlen
    match i with
    | 0 | 1 =>
      simp [scopedLog, wrapTwInc, wrapTwPreEntries, evOpenPassiveTag] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 2 | 3 | 4 | 5 | 6 | 7 | 8 =>
      simp [scopedLog, wrapTwInc, wrapTwPreEntries] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 9 =>
      have hsub9 : (subLog 0 (scopedLog.take 10)).length = 2 := by
        simp [scopedLog, wrapTwInc, wrapTwPreEntries, subLog]
      rw [hsub9] at hlen
      omega
    | 12 =>
      simp [scopedLog, wrapTwInc, wrapTwPreEntries, laterInc, hoListenerEvs, evOpenPassiveTag] at hi
      exact receipt.different hi.1
    | 10 | 11 | 13 | 14 | 15 | 16 | i + 17 =>
      simp [scopedLog, wrapTwInc, wrapTwPreEntries, laterInc, hoListenerEvs, evOpenPassiveTag] at hi
      try (rcases hi with ⟨-, rfl⟩; cases hx)
  have h5 : ¬ IsnClockDrivenOkWith (hostHandedOff scopedLog scopedCs 0 laterInc) false net12 cfgWrapClamp
      TcpAuditR3Witnesses.agreedTs (entries laterInc.log) false := by
    intro hisn
    have hb := (hisn h4) rfl rfl (entries laterInc.log |>.take 3, .sent (hoSynAckAt 70 (1 : UInt32)) sendMore1) (by
      have hpre : entries laterInc.log =
          [.user 0 (.openPassive (some addr1)), .user 0 (.setTimestampOffer true),
           .received (hoSynAt 70) recvMore1, .sent (hoSynAckAt 70 (1 : UInt32)) sendMore1] :=
        hoNewInc_entries (hoSynAt 70) 1
      rw [hpre]
      simp [prefixes, prefixesAux])
    dsimp only at hb
    exact absurd (hb.near (origin := 0) (fun _ => rfl) (by decide +kernel) (by decide +kernel)) (by decide +kernel)
  have h6 : hostHandedOff nextRecvLog nextRecvCs 0 nextRecvInc = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    rw [hostHandedOff_singleton_iff _ _ 0 _ rfl, hostHandedOffAtOffset_receipt] at h
    obtain ⟨receipt⟩ := h
    have hi := receipt.atClose
    have hx := receipt.closes
    have hlen := receipt.offset
    have hcur := receipt.listenerCurrent
    have hph := receipt.listenerStart
    generalize receipt.close = x at hi hx
    generalize receipt.ownIndex = k at hlen hcur
    generalize receipt.listenLog = preEvs at hcur hph
    generalize receipt.index = i at hi hlen
    match i with
    | 0 | 1 | 2 | 3 =>
      simp [nextRecvLog, wrapTwInc, wrapTwPreEntries, evOpenPassiveTag] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 4 | 5 | 6 | 7 | 8 | 9 | 10 =>
      simp [nextRecvLog, wrapTwInc, wrapTwPreEntries] at hi
      rcases hi with ⟨-, rfl⟩; cases hx
    | 11 =>
      have hsub11 : (subLog 0 (nextRecvLog.take 12)).length = 4 := by
        simp [nextRecvLog, wrapTwInc, wrapTwPreEntries, subLog]
      rw [hsub11, Nat.zero_add] at hlen
      subst hlen
      have hcur4 : current (nextRecvCs 0) 4 = some (nextRecvInc, hoListenerEvs (hoSynAt 50) (0xFFFFFFFF : UInt32)) := by
        simp [nextRecvCs, nextRecvInc, current, hoListenerEvs]
      rw [hcur4] at hcur
      have hpre_eq := (Prod.mk.inj (Option.some.inj hcur)).2
      subst hpre_eq
      have hph_synRecv : phase nextRecvInc.agreed (proj (entries (hoListenerEvs (hoSynAt 50) (0xFFFFFFFF : UInt32)))) ≠ .start := by
        decide +kernel
      exact hph_synRecv hph
    | 12 | i + 13 =>
      simp [nextRecvLog, wrapTwInc, wrapTwPreEntries] at hi
      try (rcases hi with ⟨-, rfl⟩; cases hx)
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end R3Witnesses
end TcpProtoSpec
