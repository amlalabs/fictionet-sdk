import RfcFormTcpCalls.LastRules
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import RfcFormTcpCalls.SendsCover
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Recoverable.ConnLogs
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Recoverable.Host.Lists
import TcpLayer.Lemmas.Recoverable.Recoverable
import TcpLayer.Lemmas.Timers.AuxRfc.EndpointTraceUntimedAndNoPendingSnocFirstDeferred
import TcpLayer.Lemmas.Timers.Tick.Reads
import TcpLayer.Lemmas.Timers.Tick.Reads.Lists
import TcpLayer.Lemmas.Timers.Tick.Shared.EvTimeLeOfRecReads
import TcpLayer.Lemmas.Cookie.NoRebuilt
import TcpLayer.Lemmas.Cookie.Tag

/-! # The entries of a timer tick keep the host reading

A timer tick logs a list of endpoint entries `E` for one record whose last
connection log is for the pair `p`: each entry `e` becomes the record's event
`tickTag p e`, which names no pair for a report and `p` otherwise (what
`toHostLog` makes of `.host (.conn nm ⟨some p, none, .entry e⟩)`,
`CallsEv.queueReport nm t r` and `CallsEv.negativeAdvice nm p t`).

* `QuietEntry`: the entry is no call of the application, no segment sent or
  received, and no ICMP error.
* `hostReads_append_tick`: appending the tagged entries of `E`, all quiet and
  at a time `t` no earlier than any event of the host log, keeps the host
  reading, given that the final log meets the connection's rules. The TCB
  condition of `hostReads_append_entries` is proved here: quiet entries leave
  the record's phase, its OPEN calls and its pair as they were, so it holds
  no new TCB part way through.
* `incReopens_extendMany`: the reopen rules of `pre ++ [c]` hold of
  `pre ++ [extendMany c es]` when the protocol events of `es` are at `t`,
  send and receive nothing and are no `.closed _ .toListenTimeout`, as
  `incReopens_extendLast` for one entry: a reopened last log keeps its
  opening SYN, its ISN and its ending, and a resumed last log adds events no
  earlier than the log it resumes.
* `hostReads_append_tick_reopens`: `hostReads_append_tick` with the reopen
  rules of the final logs read off the host reading before the step.
-/

open Aeneas.Std Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopRecoverable (total current_last mem_subLog subLog_take_length_le key
  HandoffIssChange incOk_extendOwn_no_receive)
open TcpLayerTopTimersTickShared (sndState_snoc_nonTxRx proj_entries_dropLast_of_getLast_received
  ev_time_le_of_recReads proto_time_le_of_ev_time_le entry_event?_time)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickReads

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {Message : Type}

/-! ## Quiet entries -/

/-- An entry that is no call of the application (`user`, `refused`), no
segment sent or received, and no ICMP error. Timer entries are quiet:
`.timerExpired`, `.wire (.closed ..)`, `.wire (.cwndReduced ..)`, `.report`,
`.negativeAdvice`, `.congestion`, `.rttCleared`, `.lossDetected`. -/
def QuietEntry : Entry Message → Prop
  | .user .. | .refused .. | .sent .. | .received .. | .icmp .. => False
  | .wire (.closed _ (.hardIcmp _)) => False
  | _ => True

/-- The record's event for the entry `e` of a connection log for `p`: a
report names no pair, every other entry names `p`. -/
def tickTag (p : Pair Address) (e : Entry Message) : Tagged Message :=
  ⟨(match e with
    | .report .. => none
    | _ => some p), none, .entry e⟩

theorem tickTag_ev (p : Pair Address) (E : List (Entry Message)) :
    (E.map (tickTag p)).map (·.ev) = E.map Ev.entry := by
  rw [List.map_map]
  rfl

theorem tagOk_tickTag {p : Pair Address} {e : Entry Message} (he : QuietEntry e) : TagOk p (tickTag p e) := by
  cases e <;> simp_all [QuietEntry, TagOk, Fits, tickTag, Ev.addressed, Ev.ends, Ev.openCall, OpensOk]

theorem openCall_tickTag {p : Pair Address} {e : Entry Message} (he : QuietEntry e) :
    (tickTag p e).ev.openCall = none := by
  cases e <;> simp_all [QuietEntry, tickTag, Ev.openCall]

theorem evOk_tickTag {mmsS : TcpProtoSpec.IpVersion → Nat} {p : Pair Address} {e : Entry Message} {dropSynFin : Bool}
    (he : QuietEntry e) (nm : Nat)
    (cs₀ : Nat → List (Inc Message)) (P : List (HostEv Message)) :
    EvOk mmsS cs₀ P (HostEv.conn nm (tickTag p e)) dropSynFin := by
  cases e <;> try simp_all [QuietEntry, EvOk, tickTag]
  case wire ev =>
    cases ev <;> try trivial
    case closed t cause => cases cause <;> simp_all [QuietEntry, EvOk, tickTag]

theorem entry_mem_entries {e : Entry Message} :
    ∀ {l : List (Ev Message)}, Ev.entry e ∈ l → e ∈ entries l
  | [], h => by cases h
  | x :: l, h => by
    rcases List.mem_cons.1 h with rfl | hl
    · simp [entries]
    · cases x with
      | entry y => simp only [entries]; exact List.mem_cons_of_mem _ (entry_mem_entries hl)
      | dropped _ _ _ => simp only [entries]; exact entry_mem_entries hl
      | reset _ _ _ => simp only [entries]; exact List.mem_cons_of_mem _ (entry_mem_entries hl)
      | rebuilt _ => simp only [entries]; exact List.mem_cons_of_mem _ (entry_mem_entries hl)

/-! ## Quiet entries leave the phase, the OPEN calls and the pair -/

theorem phase_append_nonTxRx (a : Agreed) (p : List Event) :
    ∀ (q : List Event), (∀ ev ∈ q, (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r)) →
      phase a (p ++ q) = phase a p := by
  intro q
  induction q using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton l e ih =>
    intro h
    rw [← List.append_assoc,
      TcpLayerTopTimersTickShared.phase_snoc_nonTxRx _ _ e (h e (by simp)),
      ih (fun ev hev => h ev (by simp [hev]))]

/-- Appending events that open nothing and send or receive no segment to the
last log gives the record no TCB it did not hold. -/
theorem tcbs_extendMany_sub (pre : List (Inc Message)) (c : Inc Message)
    (es : List (Ev Message)) (aw : Option (Awaits Address)) (hno : ∀ e ∈ es, e.isOpen = false)
    (hnt : ∀ ev ∈ proj (entries es), (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r))
    (q : Pair Address)
    (hq : q ∈ (stateOf (pre ++ [extendMany c es]) (total pre + c.own.length + es.length) aw).tcbs)
    (hnoR : ∀ e ∈ es, ∀ en, e ≠ .rebuilt en := by no_rebuilt_evs) :
    q ∈ (stateOf (pre ++ [c]) (total pre + c.own.length) aw).tcbs := by
  rw [Nat.add_assoc, ← extendMany_own_length c es] at hq
  unfold stateOf at hq ⊢
  rw [current_last] at hq
  rw [current_last]
  simp only at hq ⊢
  rw [show (extendMany c es).carried ++ (extendMany c es).own = (extendMany c es).log from rfl,
    extendMany_log] at hq
  rw [show c.carried ++ c.own = c.log from rfl]
  have hag : (extendMany c es).agreed = c.agreed := rfl
  have hpair : (extendMany c es).pair = c.pair := rfl
  have hpr : proj (entries (c.log ++ es)) = proj (entries c.log) ++ proj (entries es) := by
    rw [TcpLayerTopRecoverable.entries_append]; exact List.filterMap_append
  rw [hag, hpair, hpr, listens_append_noOpen c.log es hno (NoRebuiltOpen.of_none hnoR),
    activeOpen_append_noOpen c.log es hno (NoRebuiltOpen.of_none hnoR),
    phase_append_nonTxRx c.agreed _ _ hnt] at hq
  cases hend' : ended (proj (entries c.log) ++ proj (entries es))
  · rw [hend'] at hq
    rw [ended_of_ended_append_false hend']
    exact hq
  · rw [hend'] at hq; simp at hq

/-! ## The step -/

section Step

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- A protocol event of the entries `E` is the event of one of them. -/
theorem mem_proj_entries_map {E : List (Entry Message)} {ev : Event}
    (h : ev ∈ proj (entries (E.map Ev.entry))) : ∃ e ∈ E, e.event? = some ev := by
  obtain ⟨a, ha, hav⟩ := List.mem_filterMap.1 h
  rcases mem_entries ha with ha | fromRebuilt | ⟨_, _, _, rfl⟩
  · obtain ⟨e, he, hea⟩ := List.mem_map.1 ha
    simp only [Ev.entry.injEq] at hea
    subst hea
    exact ⟨e, he, hav⟩
  · obtain ⟨_, _, same⟩ := List.mem_map.1 fromRebuilt
    cases same
  · simp [Entry.event?] at hav

/-- The quiet entries of a log that meets the endpoint rules send and
receive no segment: `ShapeOk` keeps `.wire` free of them. -/
theorem nonTxRx_of_quiet {cfgOf : Secret → LocalConfig} {c : Inc Message} {E : List (Entry Message)}
    {offer : Nat → List (Option Bool)} {handed : Bool}
    (hok : (extendMany c (E.map Ev.entry)).Ok cfgOf secret tolPpm cfg offer handed)
    (hEq : ∀ e ∈ E, QuietEntry e) :
    ∀ e ∈ E, ∀ ev, e.event? = some ev → (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r) := by
  have hshape : ShapeOk (entries (extendMany c (E.map Ev.entry)).log) := by
    obtain ⟨_, _, _, htr⟩ := hok
    exact htr.1
  intro e he ev hev
  have hmem : e ∈ entries (extendMany c (E.map Ev.entry)).log := by
    apply entry_mem_entries
    rw [extendMany_log]
    exact List.mem_append_right _ (List.mem_map_of_mem he)
  have hs := hshape e hmem
  have hq := hEq e he
  cases e with
  | wire w =>
    simp only [Entry.event?, Option.some.injEq] at hev
    subst hev
    cases w <;> simp_all
  | sent _ _ => exact (hq : False).elim
  | received _ _ => exact (hq : False).elim
  | user _ _ => exact (hq : False).elim
  | _ => simp [Entry.event?] at hev

theorem sndState_append_nonTxRx (a : Agreed) (p : List Event) :
    ∀ (q : List Event), (∀ ev ∈ q, (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r)) →
      sndState a (p ++ q) = sndState a p := by
  intro q
  induction q using List.reverseRecOn with
  | nil => intro _; simp
  | append_singleton l e ih =>
    intro h
    rw [← List.append_assoc, sndState_snoc_nonTxRx _ _ e (h e (by simp)),
      ih (fun ev hev => h ev (by simp [hev]))]

theorem proto_extendMany (c : Inc Message) (es : List (Ev Message)) :
    (extendMany c es).proto = c.proto ++ proj (entries es) := by
  simp only [Conn.proto_eq]
  rw [show (extendMany c es).toConn.log = c.log ++ es from extendMany_log c es,
    TcpLayerTopRecoverable.entries_append]
  exact List.filterMap_append

/-- A log that grows by events that send nothing but resets keeps `SendsCover`. -/
theorem sendsCover_extendMany {c : Inc Message} {es : List (Ev Message)}
    (covers : TcpProtoSpec.HostCalls.SendsCover c.agreed c.proto)
    (quiet : (proj (entries es)).any TcpProtoSpec.HostCalls.plainSend = false := by rfl) :
    TcpProtoSpec.HostCalls.SendsCover (extendMany c es).agreed (extendMany c es).proto := by
  rw [proto_extendMany]
  exact covers.append_quiet quiet

/-- A log that grows by events with no arrival, and no segment sent but resets, keeps the values of the peer's first SYN. -/
theorem takesFirst_extendMany {c : Inc Message} {es : List (Ev Message)}
    (first : TcpLayerTopInv.TakesFirst c.agreed c.proto)
    (sends : (proj (entries es)).any (fun e => e.rx?.isSome) = false := by rfl) :
    TcpLayerTopInv.TakesFirst (extendMany c es).agreed (extendMany c es).proto := by
  rw [proto_extendMany]
  exact first.sends sends

theorem own_extendMany (c : Inc Message) (es : List (Ev Message)) :
    (extendMany c es).own = c.own ++ es := rfl

/-- An entry batch without a receive or donor close retains its host trace readings. -/
theorem incOk_extendMany_tickTags_no_receive {cfgOf : Secret → LocalConfig}
    {L : List (HostEv Message)} {cs : Nat → List (Inc Message)} {nm : Nat}
    {pre : List (Inc Message)} {c : Inc Message} {E : List (Entry Message)}
    (reads : RecReads cfgOf secret tolPpm cfg (subLog nm L) (cs nm)
      (hostStaleOffer L cs nm) (hostHandedOff L cs nm))
    (records : cs nm = pre ++ [c])
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : ∀ u, Entry.wire (.closed u .handOff) ∉ E)
    (noReceive : ∀ r m, Entry.received r m ∉ entries (E.map Ev.entry))
    (ok : (extendMany c (E.map Ev.entry)).Ok cfgOf secret tolPpm cfg
      (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c)) :
    let after := extendMany c (E.map Ev.entry)
    let cs' := csAppend cs nm pre c (E.map Ev.entry)
    let log := L ++ (E.map (tickTag c.pair)).map (HostEv.conn nm)
    after.Ok cfgOf secret tolPpm cfg (hostStaleOffer log cs' nm after)
      (hostHandedOff log cs' nm after) := by
  intro after cs' log
  have count : (subLog nm L).length = total pre + c.own.length := by
    have length := congrArg List.length reads.ownEvents
    rw [records] at length
    simpa [total] using length
  have updated : cs' nm = pre ++ [after] := by simp [cs', csAppend, after]
  have currentFrame (i n : Nat) :
      (current (cs' n) (subLog n (L.take i)).length).map key =
      (current (cs n) (subLog n (L.take i)).length).map key := by
    by_cases named : n = nm
    · subst n
      rw [updated, records]
      apply current_key_extendMany
      rw [← count]
      exact subLog_take_length_le nm L i
    · rw [show cs' n = cs n by simp [cs', csAppend, named]]
  refine incOk_extendOwn_no_receive records updated reads rfl rfl rfl rfl
    rfl noReceive complete ?_ currentFrame ok
  intro j donor x time _ outside found closes _
  change (L ++ (E.map (tickTag c.pair)).map (HostEv.conn nm))[j]? = _ at found
  rw [List.getElem?_append_right outside] at found
  obtain ⟨tag, present, same⟩ := List.mem_map.mp (List.mem_of_getElem? found)
  obtain rfl := (HostEv.conn.inj same).2
  obtain ⟨e, member, rfl⟩ := List.mem_map.mp present
  exact (ordinary time ((Ev.entry.inj closes) ▸ member)).elim

/-- **The entries of a timer tick.** Record `nm`'s connection logs are
`pre ++ [c]`, `c` for the pair `p`. Appending the record's events for the
quiet entries `E`, all at a time `t` no earlier than any event of `L`,
keeps the host reading with `c` extended by `E`, given that the final log
meets the connection's rules (`hok`, `hre`) and, if it ends, starts the
record afresh (`hnext`). -/
theorem hostReads_append_tick {cookies : Option TcpProtoSpec.Cookie.Tag} {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc Message)} {c : Inc Message} (hcs : cs nm = pre ++ [c])
    {t : Nat} {p : Pair Address} (hp : p = c.pair) (E : List (Entry Message))
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hEt : ∀ e ∈ E, e.time = t)
    (hEq : ∀ e ∈ E, QuietEntry e)
    (hnext : ended (extendMany c (E.map Ev.entry)).toConn.proto = true →
      nextStart (extendMany c (E.map Ev.entry)).toConn = .fresh)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : ∀ u, Entry.wire (.closed u .handOff) ∉ E)
    (hok : (extendMany c (E.map Ev.entry)).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c))
    (hre : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [extendMany c (E.map Ev.entry)])) :
    HostReads cfgOf secret tolPpm cfg (L ++ (E.map (tickTag p)).map (HostEv.conn nm))
      (csAppend cs nm pre c (E.map Ev.entry)) cookies := by
  subst hp
  -- the protocol events of `E` send and receive no segment
  have hEnt := nonTxRx_of_quiet hok hEq
  let after := extendMany c (E.map Ev.entry)
  have ordinaryTag (x : Tagged Message) (mem : x ∈ E.map (tickTag c.pair)) (u : Nat) :
      x.ev ≠ .entry (.wire (.closed u .handOff)) := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp mem
    intro same
    exact ordinary u (by rwa [← Ev.entry.inj same])
  have noReceive : ∀ r m, Entry.received r m ∉ entries (E.map Ev.entry) := by
    intro r m mem
    rcases mem_entries mem with before | fromRebuilt | ⟨_, _, _, impossible⟩
    · obtain ⟨e, member, same⟩ := List.mem_map.mp before
      have eq := Ev.entry.inj same
      subst e
      exact (hEq (.received r m) member : False)
    · obtain ⟨_, _, same⟩ := List.mem_map.mp fromRebuilt
      cases same
    · cases impossible
  have okAfter := incOk_extendMany_tickTags_no_receive
    (hR.1 nm hnm) hcs complete ordinary noReceive hok
  have sameIss : (sndState after.agreed after.proto).iss = (sndState c.agreed c.proto).iss := by
    change (sndState c.agreed (extendMany c (E.map Ev.entry)).proto).iss = _
    rw [proto_extendMany, sndState_append_nonTxRx]
    intro ev member
    obtain ⟨e, he, event⟩ := mem_proj_entries_map member
    exact hEnt e he ev event
  have hevs := hostReads_append_entries (notRebuilt := fun y hy en h => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      simp [tickTag] at h) hR hnm hcs (E.map (tickTag c.pair)) ht
    (fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      simp [tickTag, Ev.time, hEt e he])
    (fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact tagOk_tickTag (hEq e he))
    (fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact openCall_tickTag (hEq e he))
    (fun x hx => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact evOk_tickTag (hEq e he) nm)
    (fun h => by
      rw [tickTag_ev] at h ⊢
      exact hnext h)
    (fun ys hys _ q hq => by
      refine tcbs_extendMany_sub pre c (ys.map (·.ev)) _ ?_ ?_ q (by rwa [List.length_map])
        (fun e he en same => by
          subst same
          obtain ⟨y, hy, hya⟩ := List.mem_map.1 he
          obtain ⟨e', he', rfl⟩ := List.mem_map.1 (hys.subset hy)
          simp [tickTag] at hya)
      · intro e he
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 he
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 (hys.subset hy)
        exact isOpen_eq_false_of_openCall (openCall_tickTag (hEq e' he'))
      · intro ev hev
        obtain ⟨a, ha, hav⟩ := List.mem_filterMap.1 hev
        rcases mem_entries ha with ha | fromRebuilt | ⟨_, _, _, rfl⟩
        · obtain ⟨y, hy, hya⟩ := List.mem_map.1 ha
          obtain ⟨e', he', rfl⟩ := List.mem_map.1 (hys.subset hy)
          simp only [tickTag, Ev.entry.injEq] at hya
          subst hya
          exact hEnt e' he' ev hav
        · obtain ⟨y, hy, hya⟩ := List.mem_map.1 fromRebuilt
          obtain ⟨e', he', rfl⟩ := List.mem_map.1 (hys.subset hy)
          simp [tickTag] at hya
        · simp [Entry.event?] at hav)
    complete ordinaryTag
    (by rw [tickTag_ev]; exact HandoffIssChange.of_eq sameIss)
    (by rw [tickTag_ev]; exact okAfter)
    (by rw [tickTag_ev]; exact hre)
  rw [tickTag_ev] at hevs
  exact hevs

end Step

/-! ## The reopen rules of the extended logs -/

section Step

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig}

/-- **The reopen rules of the extended logs.** -/
theorem incReopens_extendMany {cfgOf : Secret → LocalConfig} {pre : List (Inc Message)} {c : Inc Message} {es : List (Ev Message)}
    (hre : IncReopens cfgOf secret tolPpm (pre ++ [c]))
    (hlinked : Linked none ((pre ++ [c]).map Inc.toConn))
    (hpairs : PairsLinked (pre ++ [c]))
    (noReceive : ∀ ev ∈ proj (entries es), ∀ r, ev ≠ .received r)
    (hntl : ∀ t0, Event.closed t0 .toListenTimeout ∉ proj (entries es))
    (sameIss : (sndState c.agreed (extendMany c es).proto).iss = (sndState c.agreed c.proto).iss)
    (hvalid' : ∀ net, network c.pair = some net →
      ValidTraceUntimed cfgOf secret net tolPpm c.agreed (extendMany c es).proto) :
    IncReopens cfgOf secret tolPpm (pre ++ [extendMany c es]) := by
  have haux : ∀ (prev : Option (Conn Message)) (xs : List (Inc Message)),
      IncReopens cfgOf secret tolPpm (xs ++ [c]) →
      Linked prev ((xs ++ [c]).map Inc.toConn) →
      PairsLinked (xs ++ [c]) →
      IncReopens cfgOf secret tolPpm (xs ++ [extendMany c es]) := by
    intro prev xs
    induction xs generalizing prev with
    | nil => intro _ _ _; trivial
    | cons a rest ih =>
      intro hre_x hlk_x hpl_x
      cases rest with
      | nil =>
        simp only [List.cons_append, List.nil_append, IncReopens] at hre_x ⊢
        simp only [List.cons_append, List.nil_append, PairsLinked] at hpl_x
        refine ⟨fun hst net hnet => ?_, trivial⟩
        have hst' : c.start = .reopened := hst
        have hpair_eq : c.pair = a.pair := by
          rcases hpl_x.1 with h | ⟨h1 | h2, _⟩
          · exact h
          · rw [hst'] at h1; cases h1
          · rw [hst'] at h2; cases h2
        have hro := hre_x.1 hst' net hnet
        obtain ⟨hva, hvc, ⟨x, y, tail, hx, hact, hopen, hyt, hyb, hya⟩, hisn, hret⟩ := hro
        have hvc' : ValidTraceUntimed cfgOf secret net tolPpm c.agreed (extendMany c es).proto :=
          hvalid' net (by rw [hpair_eq]; exact hnet)
        refine ⟨hva, hvc', ?_, ?_, ?_⟩
        · rw [proto_extendMany, hopen]
          exact ⟨x, y, tail ++ proj (entries es), hx, hact, rfl, hyt, hyb, hya⟩
        · intro iss hiss
          apply hisn iss
          change (sndState c.agreed (extendMany c es).proto).iss = some iss at hiss
          rwa [sameIss] at hiss
        · refine ⟨?_, hret.2⟩
          intro hlast
          by_cases hq : proj (entries es) = []
          · have hp : (extendMany c es).proto = c.proto := by rw [proto_extendMany, hq, List.append_nil]
            rw [hp] at hlast ⊢
            exact hret.1 hlast
          · exfalso
            rw [proto_extendMany, List.getLast?_append_of_ne_nil _ hq] at hlast
            rcases hlast with ⟨z, hz, _⟩ | ⟨t0, hz⟩
            · exact noReceive _ (List.mem_of_getLast? hz) z rfl
            · exact hntl t0 (List.mem_of_getLast? hz)
      | cons b rest' =>
        cases rest' with
        | nil =>
          simp only [List.cons_append, List.nil_append, IncReopens] at hre_x ⊢
          simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, Linked] at hlk_x
          simp only [List.cons_append, List.nil_append, PairsLinked] at hpl_x
          refine ⟨fun hst_b net hnet => ?_, ?_⟩
          · have hro := hre_x.1 hst_b net hnet
            cases hres : c.start.isResumed with
            | false =>
              simpa [resumedOwn, extendMany, hres] using hro
            | true =>
              cases hcs : c.start with
              | fresh | listen | reopened => rw [hcs] at hres; cases hres
              | resumed r =>
                have impossible := hlk_x.2.1.2.2
                rw [hcs] at impossible
                exact False.elim impossible
          · exact ih (some a.toConn) hre_x.2 hlk_x.2 hpl_x.2
        | cons d rest'' =>
          simp only [List.cons_append, IncReopens] at hre_x ⊢
          simp only [List.cons_append, List.map_cons, Linked] at hlk_x
          simp only [List.cons_append, PairsLinked] at hpl_x
          exact ⟨hre_x.1, ih (some a.toConn) hre_x.2 hlk_x.2 hpl_x.2⟩
  exact haux none pre hre hlinked hpairs

/-- **The entries of a timer tick, reopen rules proved.** As
`hostReads_append_tick`, with the reopen rules of the final logs read off
the host reading before the step; it asks that no entry return the
connection to LISTEN on a timeout (`hEl`). -/
theorem hostReads_append_tick_reopens {cookies : Option TcpProtoSpec.Cookie.Tag} {L : List (HostEv TcpLayerTopInv.Msg)}
    {cs : Nat → List (Inc TcpLayerTopInv.Msg)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (hnm : nm ∈ names L)
    {pre : List (Inc TcpLayerTopInv.Msg)} {c : Inc TcpLayerTopInv.Msg} (hcs : cs nm = pre ++ [c])
    {t : Nat} {p : Pair Address} (hp : p = c.pair) (E : List (Entry TcpLayerTopInv.Msg))
    (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (hEt : ∀ e ∈ E, e.time = t)
    (hEq : ∀ e ∈ E, QuietEntry e)
    (hEl : ∀ t0, Entry.wire (.closed t0 .toListenTimeout) ∉ E)
    (hnext : ended (extendMany c (E.map Ev.entry)).toConn.proto = true →
      nextStart (extendMany c (E.map Ev.entry)).toConn = .fresh)
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L)
    (ordinary : ∀ u, Entry.wire (.closed u .handOff) ∉ E)
    (hok : (extendMany c (E.map Ev.entry)).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c)) :
    HostReads cfgOf secret tolPpm cfg (L ++ (E.map (tickTag p)).map (HostEv.conn nm))
      (csAppend cs nm pre c (E.map Ev.entry)) cookies := by
  have hrec_nm := hR.1 nm hnm
  have hre_orig : IncReopens (ownConfig cfgOf nm) secret tolPpm (pre ++ [c]) := by
    rw [← hcs]; exact hrec_nm.2.2.2.1
  have hlk_orig : Linked none ((pre ++ [c]).map Inc.toConn) := by
    rw [← hcs]; exact hrec_nm.2.1
  have hpl_orig : PairsLinked (pre ++ [c]) := by
    rw [← hcs]; exact hrec_nm.2.2.1
  have hEnt := nonTxRx_of_quiet hok hEq
  have noSegment : ∀ ev ∈ proj (entries (E.map Ev.entry)),
      (∀ x, ev ≠ .sent x) ∧ (∀ r, ev ≠ .received r) := by
    intro ev hev
    obtain ⟨e, he, hee⟩ := mem_proj_entries_map hev
    exact hEnt e he ev hee
  have hre := incReopens_extendMany hre_orig hlk_orig hpl_orig
    (fun ev member => (noSegment ev member).2)
    (fun t0 hmem => by
      obtain ⟨e, he, hee⟩ := mem_proj_entries_map hmem
      cases e with
      | wire w =>
        simp only [Entry.event?, Option.some.injEq] at hee
        subst hee
        exact hEl t0 he
      | user _ uc => cases uc <;> simp [Entry.event?] at hee
      | _ => simp [Entry.event?] at hee)
    (by rw [proto_extendMany, sndState_append_nonTxRx c.agreed c.proto _ noSegment])
    (fun net hnet => by
      obtain ⟨net', hnet', _, htr'⟩ := hok
      have : net' = net := Option.some.inj (hnet'.symm.trans hnet)
      subst this
      exact htr'.2.2.2.2.1)
  exact hostReads_append_tick hR hnm hcs hp E ht hEt hEq hnext complete ordinary hok hre

/-- What the layer below puts off is recorded in the actual selected
host incarnation. The endpoint projection stays unchanged. -/
theorem hostReads_append_firstDeferred {cookies : Option TcpProtoSpec.Cookie.Tag} {L : List (HostEv TcpLayerTopInv.Msg)}
    {cs : Nat → List (Inc TcpLayerTopInv.Msg)} {nm : Nat} {pre : List (Inc TcpLayerTopInv.Msg)}
    {c : Inc TcpLayerTopInv.Msg} (reads : HostReads cfgOf secret tolPpm cfg L cs cookies)
    (named : nm ∈ names L) (last : cs nm = pre ++ [c])
    (t : Nat) (position : UInt32) (syn : Bool)
    (before : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    (logged : ∀ e ∈ entries c.log, e.time ≤ t)
    (live : ended c.proto = false)
    (done : NoPendingEndpointObligations cfg c.agreed (entries c.log) c.start.isReopened (cookie := c.own.any Ev.isRebuilt))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete L) :
    let entry : Entry TcpLayerTopInv.Msg := .lowerDeferred t position syn
    let after := extendMany c [.entry entry]
    HostReads cfgOf secret tolPpm cfg
      (L ++ [.conn nm ⟨some c.pair, none, .entry entry⟩])
      (csAppend cs nm pre c [.entry entry]) cookies ∧
    NoPendingEndpointObligations cfg after.agreed (entries after.log) after.start.isReopened (cookie := after.own.any Ev.isRebuilt) ∧
    after.proto = c.proto := by
  dsimp only
  have member : c ∈ cs nm := by rw [last]; exact List.mem_append_right _ (by simp)
  obtain ⟨net, network, own, valid⟩ := (reads.1 nm named).incOk c member
  obtain ⟨trace, pending⟩ :=
    TcpLayerTopTimersAuxRfc.endpointTraceUntimed_and_noPending_snoc_firstDeferred
      (ownConfig cfgOf nm) secret net tolPpm cfg c.agreed (entries c.log) c.start.isReopened
      t position syn valid (by exact_flag done) logged
  let entry : Entry TcpLayerTopInv.Msg := .lowerDeferred t position syn
  have history : entries (extendMany c [.entry entry]).log = entries c.log ++ [entry] := by
    rw [extendMany_log, TcpLayerTopDataRfc.entries_snoc_entry]
  have projected : (extendMany c [.entry entry]).proto = c.proto := by
    change proj (entries (extendMany c [.entry entry]).log) = proj (entries c.log)
    rw [history]
    exact proj_snoc_lowerDeferred _ _ _ _
  have validAfter : (extendMany c [.entry entry]).Ok (ownConfig cfgOf nm) secret tolPpm cfg
      (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c) := by
    refine ⟨net, network, ?_, ?_⟩
    · intro e h
      change e ∈ c.own ++ [.entry entry] at h
      rcases List.mem_append.1 h with earlier | new
      · exact own e earlier
      · rw [List.mem_singleton] at new
        subst e
        trivial
    · change EndpointTraceUntimed (ownConfig cfgOf nm) secret net tolPpm cfg c.agreed
        (entries (extendMany c [.entry entry]).log) c.start.isReopened
        (hostStaleOffer L cs nm c) (hostHandedOff L cs nm c)
        ((extendMany c [.entry entry]).own.any Ev.isRebuilt)
      rw [history]
      exact trace.cookie_eq (TcpLayerCookie.any_isRebuilt_snoc_entry _ _).symm
  refine ⟨?_, ?_, projected⟩
  · have neverEnded : ended (extendMany c ([entry].map Ev.entry)).toConn.proto = true →
        nextStart (extendMany c ([entry].map Ev.entry)).toConn = .fresh := by
      intro endedAfter
      change ended (extendMany c [.entry entry]).proto = true at endedAfter
      rw [projected, live] at endedAfter
      cases endedAfter
    exact hostReads_append_tick_reopens reads named last rfl [entry] before
      (by intro e h; rw [List.mem_singleton] at h; subst e; rfl)
      (by intro e h; rw [List.mem_singleton] at h; subst e; trivial)
      (by
        intro old h
        rw [List.mem_singleton] at h
        change Entry.wire (.closed old .toListenTimeout) = Entry.lowerDeferred t position syn at h
        cases h)
      neverEnded complete
      (by
        intro u h
        have same := List.mem_singleton.mp h
        change Entry.wire (.closed u .handOff) = Entry.lowerDeferred t position syn at same
        cases same) validAfter
  · change NoPendingEndpointObligations cfg c.agreed
      (entries (extendMany c [.entry entry]).log) c.start.isReopened
      ((extendMany c [.entry entry]).own.any Ev.isRebuilt)
    rw [history]
    exact_flag pending

/-- A segment put off extends the kept endpoint history without changing the
layer projections or either host queue. -/
theorem kept_append_firstDeferred {receiveBytes : Nat → Usize}
    {key : Array U8 32#usize}
    {l : List (CallsEv TcpLayerTopInv.Msg)} {h : List TcpLayerTopInv.LayerEv}
    {cs : Nat → List (Inc TcpLayerTopInv.Msg)} {nm : Nat} {pre : List (Inc TcpLayerTopInv.Msg)}
    {c : Inc TcpLayerTopInv.Msg}
    (kept : Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading l h)
    (reads : HostReads (tcpNamedConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (named : nm ∈ names (toHostLog l)) (last : cs nm = pre ++ [c])
    (t : Nat) (position : UInt32) (syn : Bool)
    (calls : ∀ e ∈ l, ∀ ta, e.time = some ta → ta ≤ t)
    (before : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t)
    (logged : ∀ e ∈ entries c.log, e.time ≤ t)
    (live : ended c.proto = false)
    (done : NoPendingEndpointObligations tcpEndpointConfig c.agreed (entries c.log) c.start.isReopened (c.own.any Ev.isRebuilt))
    (complete : TcpLayerTopFrameToListen.HandOffsComplete (toHostLog l)) (runs : TimerRunsWhileKept cs l) :
    let entry : Entry TcpLayerTopInv.Msg := .lowerDeferred t position syn
    let after := extendMany c [.entry entry]
    let event : CallsEv TcpLayerTopInv.Msg := .host (.conn nm ⟨some c.pair, none, .entry entry⟩)
    Kept (tcpHostForm receiveBytes deviceMtu key (tcpCookieTags cookieKey)) tcpReading (l ++ [event]) h ∧
    HostReads (tcpNamedConfigOf receiveBytes deviceMtu) key 0 tcpEndpointConfig (toHostLog (l ++ [event]))
      (csAppend cs nm pre c [.entry entry]) (tcpCookieTags cookieKey) ∧
    NoPendingEndpointObligations tcpEndpointConfig after.agreed (entries after.log) after.start.isReopened (after.own.any Ev.isRebuilt) ∧
    after.proto = c.proto := by
  dsimp only
  let entry : Entry TcpLayerTopInv.Msg := .lowerDeferred t position syn
  let event : CallsEv TcpLayerTopInv.Msg := .host (.conn nm ⟨some c.pair, none, .entry entry⟩)
  obtain ⟨records, pending, projected⟩ :=
    hostReads_append_firstDeferred reads named last t position syn before logged live done complete
  have host : toHostLog (l ++ [event]) =
      toHostLog l ++ [.conn nm ⟨some c.pair, none, .entry entry⟩] := by
    rw [toHostLog_append]
    rfl
  rw [← host] at records
  refine ⟨?_, records, (by exact_flag pending), projected⟩
  apply TcpLayerTopTimersTickShared.kept_append_silent_list kept
  · intro ev member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨_, ⟨owed, oldOwed⟩, ⟨reports, oldReports⟩, ordered, icmp, _, pathOk⟩ := kept.allowed
  refine ⟨⟨_, records, (runs.last (inc' := extendMany c [.entry (.lowerDeferred t position syn)])
      (more := [.entry (.lowerDeferred t position syn)]) last
      (by simp [csAppend]) (TcpLayerTopRecoverable.subLog_length_last reads named last) rfl rfl (fun _ _ => rfl)
      fun _ other _ => by simp [csAppend, other]).append⟩, ⟨owed, ?_⟩, ⟨reports, ?_⟩, ?_, ?_,
    TcpLayerTopRecoverable.hostChallengeThrottleOk_without_host_limit rfl,
      lastRulesOk_append pathOk (by intro ev member; obtain rfl := List.mem_singleton.mp member; rfl)⟩
  · unfold owedState at oldOwed ⊢
    rw [owedFrom_append, oldOwed]
    rfl
  · unfold pendingReports at oldReports ⊢
    rw [pendingReportsFrom_append, oldReports]
    rfl
  · exact TcpLayerTopTimersTickShared.nonDecreasing_append_list ordered calls (by
      intro ev member
      obtain rfl := List.mem_singleton.mp member
      rfl)
  · apply unmatchedIcmpOk_append icmp
    intro ev member tick err impossible
    obtain rfl := List.mem_singleton.mp member
    cases impossible

end Step

end TcpLayerTopTimersTickReads
