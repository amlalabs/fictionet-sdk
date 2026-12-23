import RfcFormTcpHeldEveryReading

/-! # The settings of a held connection are the same in every reading

A connection log after the first that starts afresh (`Start.fresh`) carries
nothing, so it has no OPEN, sends no <SYN> and processes none (RFC 9293
§3.10.7.1, CLOSED STATE), and every log after it starts afresh too. So a
record that holds a TCB or awaits a connection has no such log, and each of
its logs carries every setting call of the one before (`listenCarried`,
`reopenCarried`). The settings of its last log are those of all its events,
which no reading changes.
-/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

/-- A connection log with no OPEN that did not start by a TIME-WAIT reopen
never leaves CLOSED: it sends no <SYN> and processes none. -/
theorem start_of_no_open {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {a : Agreed} {tr : List (Entry Message)}
    (shape : ShapeOk tr) (valid : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr))
    (syns : SynRequiresOpenOk a tr false)
    (noOpen : ∀ t c, Entry.user t c ∈ tr → (Ev.entry (.user t c) : Ev Message).isOpen = false) :
    ∀ p rest, tr = p ++ rest → isStartPhase (proj p) = true := by
  have noCall : ∀ p rest, tr = p ++ rest → ∀ f : UserCall → Option Bool,
      (∀ c, f c = some true → ∀ t, (Ev.entry (.user t c) : Ev Message).isOpen = true) →
      lastCall p f ≠ some true := by
    intro p rest split f isOpen latest
    obtain ⟨t, c, member, read⟩ := lastCall_some latest
    have := noOpen t c (by rw [split]; exact List.mem_append_left _ member)
    rw [isOpen c read t] at this
    cases this
  intro p
  induction p using List.reverseRecOn with
  | nil => intro _ _; rfl
  | append_singleton p e ih =>
    intro rest split
    have before := ih (e :: rest) (by rw [split]; simp)
    have rule := syns (p, e) (by rw [split, List.append_assoc]; exact mem_prefixes_split p e rest)
    have shapeE := shape e (by rw [split]; simp)
    have start : ∀ b, phase b (proj p) = .start := fun b => by
      have := phase_eq_start_iff b (proj p)
      rw [before] at this
      exact beq_iff_eq.mp this
    have quiet := before
    unfold isStartPhase at quiet
    rw [Bool.and_eq_true, Option.isNone_iff_eq_none, List.isEmpty_iff] at quiet
    have active : openedActively p ≠ true := fun h =>
      noCall p _ (by rw [split, List.append_assoc]) _
        (fun c read t => by cases c <;> first | rfl | cases read) (beq_iff_eq.mp h)
    have projE : proj (p ++ [e]) = proj p ++ (e.event?).toList := by
      cases h : e.event? <;> simp [proj, List.filterMap_append, h]
    have keep : ∀ ev, e.event? = some ev → (∀ r, ev ≠ .received r) → (∀ x, ev ≠ .sent x) →
        isStartPhase (proj (p ++ [e])) = true := by
      intro ev read notReceived notSent
      rw [projE, read, Option.toList_some]
      unfold isStartPhase
      rw [peerSyn_snoc_of_not_received _ _ notReceived, ourSyns_snoc_of_not_sent _ _ notSent]
      exact before
    cases e with
    | sent x m =>
      rw [projE]
      simp only [Entry.event?, Option.toList_some]
      unfold isStartPhase
      rw [peerSyn_snoc_of_not_received _ _ (fun _ h => by cases h), quiet.1, ourSyns_append, quiet.2]
      cases syn : x.seg.isSyn
      · simp [ourSyns, txs, Event.tx?, syn]
      · have initial := ourSyns_initial_of_peerSyn_none valid (proj (p ++ [.sent x m])) (proj rest)
          (by rw [split]; exact List.filterMap_append)
          (by rw [projE]; simp only [Entry.event?, Option.toList_some]
              rw [peerSyn_snoc_of_not_received _ _ (fun _ h => by cases h)]; exact quiet.1)
          x.seg (by rw [projE]; simp [Entry.event?, ourSyns, txs, Event.tx?, syn])
        exact (active (rule initial)).elim
    | received x m =>
      rw [projE]
      simp only [Entry.event?, Option.toList_some]
      unfold isStartPhase
      rw [ourSyns_snoc_of_not_sent _ _ (fun _ h => by cases h), quiet.2, peerSyn_snoc_received, quiet.1]
      cases taken : x.seg.isSyn && x.d.action == .process
      · simp
      · exfalso
        have process : x.d.action = .process := by simpa using (Bool.and_eq_true _ _).mp taken |>.2
        rcases rule.1 (start a) process with listens | ⟨bad, -⟩ | opening
        · unfold listening at listens
          simp only [Bool.and_eq_true] at listens
          exact noCall p _ (by rw [split, List.append_assoc]) _
            (fun c read t => by cases c <;> first | rfl | cases read) (beq_iff_eq.mp listens.1.1.1)
        · cases bad
        · unfold activeOpening at opening
          simp only [Bool.and_eq_true] at opening
          exact active opening.1.1.1
    | wire ev => exact keep ev rfl (fun r h => by subst h; exact shapeE) (fun x h => by subst h; exact shapeE)
    | user t c =>
      cases c
      case close => exact keep _ rfl (fun _ h => by cases h) (fun _ h => by cases h)
      all_goals (rw [projE]; simpa [Entry.event?] using before)
    | _ => rw [projE]; simpa [Entry.event?] using before

/-- A log that ended in CLOSED is followed by one that starts afresh: only a
connection past CLOSED returns to LISTEN or is reopened. -/
theorem nextStart_of_start {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {c : Conn Message}
    (valid : ValidTraceUntimed cfgOf secret net tolPpm c.agreed c.proto)
    (start : isStartPhase c.proto = true) (before : Option (Conn Message)) :
    nextStart c before = .fresh := by
  have startOf : ∀ q r, c.proto = q ++ r → phase c.agreed q = .start := fun q r split => by
    have := phase_eq_start_iff c.agreed q
    rw [split] at start
    rw [isStartPhase_prefix start] at this
    exact beq_iff_eq.mp this
  unfold nextStart
  cases last : c.proto.getLast? with
  | none => rfl
  | some e =>
    obtain ⟨q, split⟩ := List.getLast?_eq_some_iff.mp last
    have phaseQ := startOf q [e] split
    have rule := valid.2.2.2.2.2.2.2.2.2.2 (q, e) (by rw [split]; exact mem_withPrefix_split q e [])
    cases e with
    | received x =>
      have listen : x.d.action ≠ .toListen := by
        intro back
        have fields : RecvOk net (cfgOf secret) c.agreed q x := rule.2.2.2.2.2.2
        have act := fields.2.2.2.2.2.2.2.1
        have ok : ActionOk net (cfgOf secret) c.agreed q x := by
          split at act
          · rw [back] at act; cases act
          · exact act
        have := (actionOk_toListen _ _ _ _ ok back).1
        rw [phaseQ] at this
        cases this
      have reopen : x.d.action ≠ .reopen := by
        intro again
        have peer := (reopen_prefix (by rw [← split]; exact valid) again).1
        have quiet := phase_eq_start_iff c.agreed q
        rw [phaseQ] at quiet
        simp [isStartPhase, Option.isNone_iff_eq_none.not.mpr (Option.isSome_iff_ne_none.mp peer)] at quiet
      simp [listen, reopen]
    | closed t cause =>
      have close : CloseOk c.agreed q t cause := rule.2.2.2.2.2.2
      cases cause with
      | toListenTimeout =>
        have := (relistens_phase_passive close).1
        rw [phaseQ] at this
        cases this
      | hardIcmp passive =>
        rcases close with h | h <;> (rw [phaseQ] at h; cases h)
      | _ => rfl
    | _ => rfl

/-- A later log that starts afresh stays in CLOSED, and so does every log
after it. -/
theorem fresh_after_fresh {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {k : Nat} {z : Inc Message} (atZ : zs[k + 1]? = some z) (fresh : z.start = .fresh) :
    isStartPhase z.proto = true ∧ ∀ z', zs[k + 2]? = some z' → z'.start = .fresh := by
  obtain ⟨net, -, -, ok⟩ := reads.2.2.2.2.2.2.2.2 z (List.mem_of_getElem? atZ)
  rw [fresh] at ok
  have valid := ok.2.2.2.2.1
  have syns : SynRequiresOpenOk z.agreed (entries z.log) false := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, syns, -⟩ := ok
    exact syns
  have start : isStartPhase z.proto = true :=
    start_of_no_open ok.1 valid syns
      (fun _ _ => fresh_no_open reads openFirst passiveFirst atZ fresh) _ [] (by simp)
  refine ⟨start, fun z' atZ' => ?_⟩
  obtain ⟨b, ⟨-, how, -⟩, -, -⟩ := follows_at none zs (k + 1) z z' reads.2.1 atZ atZ'
  rw [nextStart_of_start valid start b] at how
  rcases how with how | ⟨how, -⟩
  · exact how
  · cases how

/-- No log after the first starts afresh in a reading whose last log holds a
TCB or is in LISTEN. -/
theorem no_fresh_of_held {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {d : Inc Message} (last : zs.getLast? = some d) (holds : tcbsOf d ≠ [] ∨ inListen d = true)
    {k : Nat} {z : Inc Message} (atZ : zs[k + 1]? = some z) : z.start ≠ .fresh := by
  intro fresh
  have later : ∀ n z', zs[k + 1 + n]? = some z' → z'.start = .fresh := by
    intro n
    induction n with
    | zero => intro z' atZ'; rw [Nat.add_zero, atZ] at atZ'; cases atZ'; exact fresh
    | succ n ih =>
      intro z' atZ'
      have inside := (List.getElem?_eq_some_iff.mp atZ').1
      have atN : zs[k + n + 1]? = some zs[k + n + 1] := List.getElem?_eq_getElem (by omega)
      exact (fresh_after_fresh reads openFirst passiveFirst atN
        (ih _ (by rw [show k + 1 + n = k + n + 1 by omega]; exact atN))).2 z'
        (by rw [show k + n + 2 = k + 1 + (n + 1) by omega]; exact atZ')
  have inside := (List.getElem?_eq_some_iff.mp atZ).1
  rw [List.getLast?_eq_getElem?] at last
  have atD : zs[(zs.length - 2) + 1]? = some d := by
    rw [show zs.length - 2 + 1 = zs.length - 1 by omega]; exact last
  have freshD := later (zs.length - 2 - k) d (by
    rw [show k + 1 + (zs.length - 2 - k) = zs.length - 2 + 1 by omega]; exact atD)
  have start := (fresh_after_fresh reads openFirst passiveFirst atD freshD).1
  have phaseD : (phase d.agreed d.proto == .start) = true := by rw [phase_eq_start_iff]; exact start
  have noOpen : ∀ f : UserCall → Option Bool,
      (∀ c, f c = some true → ∀ t, (Ev.entry (.user t c) : Ev Message).isOpen = true) →
      (lastCall (entries d.log) f == some true) = false := by
    intro f isOpen
    rw [beq_eq_false_iff_ne]
    intro latest
    obtain ⟨t, c, member, read⟩ := lastCall_some latest
    have := fresh_no_open reads openFirst passiveFirst atD freshD member
    rw [isOpen c read t] at this
    cases this
  have listensD : listens d.log = false :=
    noOpen _ (fun c read t => by cases c <;> first | rfl | cases read)
  have activeD : activeOpen d.log = false :=
    noOpen _ (fun c read t => by cases c <;> first | rfl | cases read)
  rcases holds with tcb | listen
  · apply tcb
    unfold tcbsOf
    rw [phaseD, listensD, activeD]
    simp
  · unfold inListen at listen
    rw [listensD, Bool.and_false] at listen
    cases listen

/-! ## The setting calls -/

theorem settings_listenCarried {Message : Type} (a : Agreed) (l : List (Ev Message)) :
    (listenCarried a l).filter Ev.setting = l.filter Ev.setting := by
  have same : ∀ (p : Ev Message → Bool) (l : List (Ev Message)), (∀ e, e.setting = true → p e = true) →
      (l.filter p).filter Ev.setting = l.filter Ev.setting := by
    intro p l keeps
    rw [List.filter_filter]
    refine List.filter_congr fun e _ => ?_
    cases h : e.setting
    · rfl
    · rw [keeps e h]; rfl
  unfold listenCarried
  rw [List.filter_append, same _ _ (fun e set => by
    rcases e with en | _ | _ | en <;> first | cases set | (cases en <;> exact set)),
    ← List.filter_append]
  refine congrArg _ ?_
  unfold startPrefix
  generalize (((List.range (l.length + 1)).filter _).getLast?.getD 0) = n
  rw [List.length_take]
  by_cases h : n ≤ l.length
  · rw [Nat.min_eq_left h, List.take_append_drop]
  · rw [Nat.min_eq_right (by omega), List.take_of_length_le (by omega), List.drop_length, List.append_nil]

/-- The last log of a record that holds a TCB or is in LISTEN has exactly the
setting calls of the record, in order, in every reading. -/
theorem settings_of_held {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {tl : List (Tagged Message)} {zs : List (Inc Message)}
    {s : Inc Message → Nat → List (Option Bool)} {h₀ : Inc Message → Bool}
    (reads : RecReads cfgOf secret tolPpm cfg tl zs s h₀)
    (openFirst : OpenFirst tl) (passiveFirst : PassiveFirst tl)
    {d : Inc Message} (last : zs.getLast? = some d) (holds : tcbsOf d ≠ [] ∨ inListen d = true) :
    d.log.filter Ev.setting = (tl.map Tagged.ev).filter Ev.setting := by
  have upTo : ∀ k z, zs[k]? = some z →
      z.log.filter Ev.setting = (((zs.take (k + 1)).map fun z => z.own).flatten).filter Ev.setting := by
    intro k
    induction k with
    | zero =>
      intro z atZ
      have carried := (first_of_recReads reads atZ).2
      rw [List.take_add_one, atZ]
      simp [Conn.log, carried]
    | succ k ih =>
      intro z atZ
      have inside := (List.getElem?_eq_some_iff.mp atZ).1
      have atK : zs[k]? = some zs[k] := List.getElem?_eq_getElem (by omega)
      have notFresh := no_fresh_of_held reads openFirst passiveFirst last holds atZ
      obtain ⟨b, ⟨-, -, carried⟩, -, -⟩ := follows_at none zs k zs[k] z reads.2.1 atK atZ
      have kept : z.carried.filter Ev.setting = zs[k].log.filter Ev.setting := by
        change (match z.start with
          | .fresh => z.carried = []
          | .listen => z.carried = listenCarried zs[k].agreed zs[k].toConn.log
          | .reopened => ∃ x y m', zs[k].toConn.log.getLast? = some (.entry (.received x m')) ∧
              y.d.action = .process ∧ z.carried = reopenCarried zs[k].toConn.log y m'
          | .resumed _ => False) at carried
        cases hs : z.start with
        | fresh => exact (notFresh hs).elim
        | resumed _ => rw [hs] at carried; cases carried
        | listen => rw [hs] at carried; rw [carried, settings_listenCarried]
        | reopened =>
          rw [hs] at carried
          obtain ⟨-, y, m', -, -, eq⟩ := carried
          rw [eq, reopenCarried, settingsCarried, List.filter_append, List.filter_filter]
          simp only [Bool.and_self]
          exact List.append_nil _
      rw [List.take_add_one, atZ, List.map_append, List.flatten_append, List.filter_append, ← ih _ atK, ← kept]
      simp [Conn.log]
  rw [List.getLast?_eq_getElem?] at last
  have inside := (List.getElem?_eq_some_iff.mp last).1
  rw [upTo _ d last, List.take_of_length_le (by omega), ← reads.2.2.2.2.2.1]

/-- The settings of a log are read off its setting calls. -/
theorem read_settings {Message : Type} (defaults : Settings) (l : List (Ev Message)) :
    Settings.read defaults (entries (l.filter Ev.setting)) = Settings.read defaults (entries l) := by
  induction l generalizing defaults with
  | nil => rfl
  | cons e l ih =>
    have split : ∀ (e : Ev Message) l, entries (e :: l) = entries [e] ++ entries l := by
      intro e l; cases e <;> rfl
    rw [split e l, Settings.read_append, List.filter_cons]
    cases set : e.setting
    · have none : Settings.read defaults (entries [e]) = defaults := by
        refine Settings.read_of_noSettings _ _ fun x member => ?_
        cases e <;> simp_all [entries, Ev.setting, Entry.setting]
      rw [none]
      exact ih defaults
    · rw [ite_eq_left rfl, split, Settings.read_append]
      exact ih _

/-- What a record that holds a TCB or awaits a connection has set is the same
in every reading: the settings its events ask for. -/
theorem settingsNow_of_held {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {cookies : Option Cookie.Tag}
    {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (reads : HostReads cfgOf secret tolPpm cfg L cs cookies) {nm : Nat} (named : nm ∈ names L)
    (openFirst : OpenFirst (subLog nm L))
    {d : Inc Message} (last : (cs nm).getLast? = some d)
    (holds : (recordAt cs L nm).tcbs ≠ [] ∨ (recordAt cs L nm).listening ≠ []) :
    settingsNow cfg (entries d.log) = settingsNow cfg (entries ((subLog nm L).map Tagged.ev)) := by
  have readsNm := reads.1 nm named
  rw [settingsNow, ← read_settings _ d.log, settings_of_held readsNm openFirst
    (passiveFirst_of_hostRules reads.2 nm) last ?_, read_settings]
  refine holds.imp (fun tcb => ?_) fun listen => ?_
  · rwa [recordAt_tcbs readsNm last] at tcb
  · rw [recordAt_listening readsNm last] at listen
    by_contra no
    simp [no] at listen

end Uniq
end HostCalls
end TcpProtoSpec
