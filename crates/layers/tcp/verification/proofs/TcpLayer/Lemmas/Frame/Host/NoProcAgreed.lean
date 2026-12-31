import RfcFormTcpHeldReadings
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Frame.ToListen
import TcpLayer.Lemmas.Handshake.SynSent.Agreed
import TcpLayer.Lemmas.Recoverable.Host.Lists

/-! # Host readings when a log with no processed segment is read under another `Agreed`

A record's last log that has processed no segment (`NoProc`) takes no part in a
TIME-WAIT hand-off: it never reached TIME-WAIT, so it holds no hand-off close
(`no_handOff_of_noProc`), and it took no hand-off <SYN>, so the host reads it as
not handed off (`hostHandedOff_false_of_noProc`). Reading that log under another
`Agreed` therefore keeps the three host observations of every record:

* `recReads_other`: every other record reads as before.
* `incOk_swapped`: the logs of the changed record are correct under the new
  readings.
* `handOffsOk_swapped`: every completed hand-off keeps its donor and its floor.

`incOk_snoc_received_of_noProc` gives the host readings of such a log with one
received segment added, from its correctness under the default readings. -/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopHandshakeSynSentAgreedBase (NoProc noProc_append_left sndState_agreed_noProc)
open TcpLayerTopHandshakeHostLog (totalOwn current_append_left incAt_append_left incAt_append_right)

set_option autoImplicit false

namespace TcpLayerTopFrameHostNoProcAgreed

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {Message : Type}

/-- A log that processed no segment holds no hand-off close: the hand-off is
allowed only in TIME-WAIT. -/
theorem no_handOff_of_noProc {net : Network} {cfg : LocalConfig} {a : Agreed} {p : List Event}
    (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) (quiet : NoProc p) (t : Nat) :
    Event.closed t .handOff ∉ p := by
  intro member
  obtain ⟨pre, rest, rfl⟩ := List.append_of_mem member
  have ok := events (pre, .closed t .handOff) (HostCalls.Uniq.mem_withPrefix_split pre _ rest)
  have waits : timeWait a pre = true := ok.2.2.2.2.2.2
  rw [TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false a (noProc_append_left quiet)]
    at waits
  cases waits

private theorem entry_mem_entries {e : Entry Message} :
    ∀ {xs : List (Ev Message)}, Ev.entry e ∈ xs → e ∈ entries xs
  | [], h => by cases h
  | x :: rest, h => by
    rcases List.mem_cons.mp h with same | tail
    · subst same
      simp [entries]
    · have later := entry_mem_entries tail
      cases x <;> simp [entries, later]

/-- The own events of a log that processed no segment hold no hand-off close. -/
theorem own_no_handOff {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {c : Inc Message}
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (ok : c.Ok cfgOf secret tolPpm cfg staleOffer handedOff) (quiet : NoProc c.proto) (t : Nat) :
    Ev.entry (.wire (.closed t .handOff)) ∉ c.own := by
  intro member
  obtain ⟨net, _, _, trace⟩ := ok
  have logged : Entry.wire (.closed t .handOff) ∈ entries c.log :=
    entry_mem_entries (List.mem_append_right c.carried member)
  have closed : Event.closed t .handOff ∈ c.proto :=
    List.mem_filterMap.mpr ⟨_, logged, rfl⟩
  exact no_handOff_of_noProc trace.events_ok quiet t closed

/-- A hand-off close of the record lies in a log before its last one when the
last one holds no hand-off close. -/
theorem handOff_close_before_last {log : List (HostEv Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message}
    (own : (subLog nm log).map Tagged.ev = ((init ++ [last]).map fun c => c.own).flatten)
    (noClose : ∀ t, Ev.entry (.wire (.closed t .handOff)) ∉ last.own)
    {i t : Nat} {x : Tagged Message} (atClose : log[i]? = some (.conn nm x))
    (closes : x.ev = .entry (.wire (.closed t .handOff))) :
    (subLog nm (log.take i)).length < totalOwn init := by
  by_contra outside
  have past : ((init.map fun c => c.own).flatten).length ≤ (subLog nm (log.take i)).length :=
    Nat.le_of_not_lt outside
  have mapped : ((subLog nm log).map Tagged.ev)[(subLog nm (log.take i)).length]? = some x.ev := by
    rw [List.getElem?_map, TcpLayerTopRecoverable.subLog_getElem_of_conn atClose]
    rfl
  have flat : ((init ++ [last]).map fun c => c.own).flatten =
      (init.map fun c => c.own).flatten ++ last.own := by simp
  rw [own, flat, List.getElem?_append_right past] at mapped
  exact noClose t (closes ▸ List.mem_of_getElem? mapped)

/-- A log that processed no segment took no hand-off <SYN>. -/
theorem hostHandedOff_false_of_noProc {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat} {c : Inc Message} (quiet : NoProc c.proto) :
    hostHandedOff log cs nm c = false := by
  cases handed : hostHandedOff log cs nm c
  · rfl
  · exfalso
    obtain ⟨some_, all⟩ := hostHandedOff_eq_true_iff.mp handed
    obtain ⟨prior, listed⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨receipt⟩ := hostHandedOffAtOffset_receipt.mp (all prior listed)
    have inOwn : Ev.entry (.received receipt.syn receipt.more) ∈ c.own := by
      rw [← receipt.receives]
      exact List.mem_of_getElem? receipt.ownEvent
    have logged : Entry.received receipt.syn receipt.more ∈ entries c.log :=
      entry_mem_entries (List.mem_append_right c.carried inOwn)
    have received : Event.received receipt.syn ∈ c.proto :=
      List.mem_filterMap.mpr ⟨_, logged, rfl⟩
    have taken : receipt.syn ∈ rxs c.proto := List.mem_filterMap.mpr ⟨_, received, rfl⟩
    exact quiet _ taken receipt.processes

section Readings

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- A log that processed no segment is correct under another `Agreed` and any
host readings: no arrival found TIME-WAIT, and the log took no hand-off. -/
theorem incOk_agreed_noProc {cfgOf : Secret → LocalConfig} {c : Inc Message} (a' : Agreed)
    {offer offer' : Nat → List (Option Bool)} {handed handed' : Bool}
    (quiet : NoProc c.proto) (notHanded : handed = false)
    (ok : c.Ok cfgOf secret tolPpm cfg offer handed)
    (clock : ∀ net, network c.pair = some net → a'.tsOk = true →
      (txs c.proto).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk (cfgOf secret).clock tolPpm (bytesSent c.proto) mslMs) :
    ({ c with agreed := a' } : Inc Message).Ok cfgOf secret tolPpm cfg offer' handed' := by
  obtain ⟨net, routed, events, trace⟩ := ok
  have quietEntries : NoProc (proj (entries c.log)) := quiet
  have offered := trace.congr_staleOffer (s₂ := offer') (fun i x m _ dropped => by
    exfalso
    have quietPrefix := TcpLayerTopHandshakeSynSentAgreedRttFns.noProc_take quietEntries i
    simp [isTwSynDrop,
      TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false c.agreed quietPrefix] at dropped)
  have issued := offered.replace_isnClockDrivenOk (h₂ := handed')
    (fun _ ck => trace.isnClockDrivenOk notHanded ck)
  exact ⟨net, routed, events,
    TcpLayerTopHandshakeSynSentAgreed.endpointTraceUntimed_agreed_noProc cfgOf secret net tolPpm
      cfg c.agreed a' _ quietEntries issued (clock net routed)⟩

/-- A log that processed no segment, with one received segment added, is
correct under any host readings when it is correct under the default ones. -/
theorem incOk_snoc_received_of_noProc {cfgOf : Secret → LocalConfig} {c : Inc Message} {x : Rx} {m : RecvMore}
    {offer : Nat → List (Option Bool)} {handed : Bool} (quiet : NoProc c.proto)
    (ok : (TcpLayerTopRecoverable.extendLast c (.entry (.received x m))).Ok cfgOf secret tolPpm cfg) :
    (TcpLayerTopRecoverable.extendLast c (.entry (.received x m))).Ok cfgOf secret tolPpm cfg
      offer handed := by
  obtain ⟨net, routed, events, trace⟩ := ok
  have quietEntries : NoProc (proj (entries c.log)) := quiet
  have logged : entries (TcpLayerTopRecoverable.extendLast c (.entry (.received x m))).log =
      entries c.log ++ [.received x m] := by
    change entries (c.carried ++ (c.own ++ [.entry (.received x m)])) = _
    rw [← List.append_assoc, TcpLayerTopDataRfc.entries_snoc_entry]
    rfl
  have offered := trace.congr_staleOffer (s₂ := offer) (fun i y more got dropped => by
    exfalso
    rw [logged] at got dropped
    have bound := (List.getElem?_eq_some_iff.mp got).1
    have within : i ≤ (entries c.log).length := by
      simp only [List.length_append, List.length_singleton] at bound
      omega
    rw [List.take_append_of_le_length within] at dropped
    have quietPrefix := TcpLayerTopHandshakeSynSentAgreedRttFns.noProc_take quietEntries i
    simp [isTwSynDrop,
      TcpLayerTopHandshakeSynSentAgreedEventCommon.timeWait_false _ quietPrefix] at dropped)
  exact ⟨net, routed, events,
    offered.replace_isnClockDrivenOk (fun _ ck => trace.isnClockDrivenOk rfl ck)⟩

variable {log : List (HostEv Message)} {cs cs' : Nat → List (Inc Message)} {nm : Nat}
  {init : List (Inc Message)} {last : Inc Message} {a' : Agreed}

/-- At every hand-off close the donor reads the same log: the changed log
holds no hand-off close. -/
theorem donor_current_swapped
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
    (old : cs nm = init ++ [last]) (new : cs' nm = init ++ [{ last with agreed := a' }])
    (other : ∀ n, n ≠ nm → cs' n = cs n) (quiet : NoProc last.proto)
    {i n t : Nat} {x : Tagged Message} (atClose : log[i]? = some (.conn n x))
    (closes : x.ev = .entry (.wire (.closed t .handOff))) :
    current (cs' n) (subLog n (log.take i)).length =
      current (cs n) (subLog n (log.take i)).length := by
  by_cases changed : n = nm
  · subst changed
    have record := reads.1 n named
    have own := record.ownEvents
    rw [old] at own
    have lastOk := record.incOk last (by rw [old]; simp)
    have before := handOff_close_before_last own (own_no_handOff lastOk quiet) atClose closes
    rw [new, old, current_append_left init _ before, current_append_left init _ before]
  · rw [other n changed]

/-- Every other record reads as before. -/
theorem recReads_other
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
    (old : cs nm = init ++ [last]) (new : cs' nm = init ++ [{ last with agreed := a' }])
    (other : ∀ n, n ≠ nm → cs' n = cs n) (quiet : NoProc last.proto)
    (records : ∀ pre n, recordAt cs' pre n = recordAt cs pre n)
    (offers : ∀ pre n, tsForNewAt cs' pre n = tsForNewAt cs pre n)
    {n : Nat} (differs : n ≠ nm) (listed : n ∈ names log) :
    RecReads (ownConfig cfgOf n) secret tolPpm cfg (subLog n log) (cs' n)
      (hostStaleOffer log cs' n) (hostHandedOff log cs' n) := by
  have appended := TcpLayerTopFrameToListen.recReads_append_same (suffix := []) (cs' := cs')
    (reads.1 n listed) (by rw [List.append_nil]) (other n differs)
    (fun i donor x t _ atClose closes => by
      rw [donor_current_swapped reads named old new other quiet atClose closes])
    (fun i _ m _ => ⟨by rw [records], offers _ m⟩)
  rw [List.append_nil] at appended
  exact appended

/-- The logs of the changed record are correct under the new readings. -/
theorem incOk_swapped
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
    (old : cs nm = init ++ [last]) (new : cs' nm = init ++ [{ last with agreed := a' }])
    (other : ∀ n, n ≠ nm → cs' n = cs n) (quiet : NoProc last.proto)
    (clock : ∀ net, network last.pair = some net → a'.tsOk = true →
      (txs last.proto).any (fun t => t.seg.tsValues.any (fun q => !t.seg.header.flags.rst || q.1 != 0)) = true →
      TsClockOk ((cfgOf secret).of nm).clock tolPpm (bytesSent last.proto) mslMs)
    (records : ∀ pre n, recordAt cs' pre n = recordAt cs pre n)
    (offers : ∀ pre n, tsForNewAt cs' pre n = tsForNewAt cs pre n) :
    ∀ d ∈ cs' nm, d.Ok (ownConfig cfgOf nm) secret tolPpm cfg (hostStaleOffer log cs' nm d)
      (hostHandedOff log cs' nm d) := by
  have record := reads.1 nm named
  have lastOk := record.incOk last (by rw [old]; simp)
  have kept := recReads_extendLast_preserve_init (log := log) (suf := []) (cs := cs) (cs' := cs')
    old new record.ownEvents (fun d member => record.incOk d member)
    (incOk_agreed_noProc a' quiet (hostHandedOff_false_of_noProc quiet) lastOk clock)
    (fun i _ _ _ _ _ _ atRecipient _ => by
      rw [List.append_nil] at atRecipient
      exact (List.getElem?_eq_some_iff.mp atRecipient).1)
    (fun i donor x t _ atClose closes => by
      rw [donor_current_swapped reads named old new other quiet atClose closes])
    (fun i _ m _ => ⟨by rw [records], offers _ m⟩)
  rw [List.append_nil] at kept
  exact kept

/-- Every completed hand-off keeps its donor, its listener and its floor. -/
theorem handOffsOk_swapped
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) (named : nm ∈ names log)
    (old : cs nm = init ++ [last]) (new : cs' nm = init ++ [{ last with agreed := a' }])
    (other : ∀ n, n ≠ nm → cs' n = cs n) (quiet : NoProc last.proto)
    (records : ∀ pre n, recordAt cs' pre n = recordAt cs pre n) :
    HandOffsOk log cs' := by
  have handoffs := reads.2.handOffsOk
  have kept := TcpLayerTopFrameToListen.handOffsOk_append_non_handoff (M := []) (cs' := cs')
    handoffs
    (fun _ _ _ _ _ _ successor => by simpa using successor)
    (fun _ _ _ member => nomatch member)
    (fun i n x t c evs _ atClose closes read =>
      ⟨c, evs, by rw [donor_current_swapped reads named old new other quiet atClose closes]; exact read,
        rfl, rfl, rfl⟩)
    (fun i _ => held_eq_of_recordAt (fun n _ => records _ n))
    (by
      intro i donor x t recipient y r m c evs within atClose closes read atNext _ c' readNew iss issued
      obtain ⟨c0, evs0, read0, _, rest⟩ := handoffs i donor x t atClose closes
      rw [read] at read0
      obtain ⟨rfl, rfl⟩ := Option.some.inj read0
      obtain ⟨recipient0, _, _, _, _, atNext0, _, _, _, _, floor⟩ := rest within
      have sameName := (HostEv.conn.inj (Option.some.inj (atNext0.symm.trans atNext))).1
      subst sameName
      by_cases changed : recipient0 = nm
      · subst changed
        rw [new] at readNew
        by_cases early : (subLog recipient0 (log.take (i + 1))).length < totalOwn init
        · rw [incAt_append_left init _ early] at readNew
          exact floor c' (by rw [old, incAt_append_left init _ early]; exact readNew) iss issued
        · have past := Nat.le_of_not_lt early
          rw [incAt_append_right init _ past] at readNew
          have bound : (subLog recipient0 (log.take (i + 1))).length - totalOwn init <
              last.own.length := by
            by_contra no
            simp [incAt, no] at readNew
          simp only [incAt, bound, ↓reduceIte, Option.some.injEq] at readNew
          subst readNew
          have issuedOld : (sndState last.agreed last.proto).iss = some iss := by
            rw [sndState_agreed_noProc last.agreed a' last.proto quiet]
            exact issued
          exact floor last (by rw [old, incAt_append_right init _ past]; simp [incAt, bound])
            iss issuedOld
      · rw [other recipient0 changed] at readNew
        exact floor c' readNew iss issued)
  rw [List.append_nil] at kept
  exact kept

end Readings

end TcpLayerTopFrameHostNoProcAgreed
