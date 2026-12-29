import TcpLayer.Lemmas.Handshake.Cookie.Host.Open
import TcpLayer.Top.Join.RecordOpened
import RfcFormTcpUniqOwnExt
import RfcFormTcpHeldCalls

/-! A reset, timeout or hard ICMP refusal can return a passive handshake to
LISTEN. The old TCB is absent at the cut after that event, even if the log
continues with a new handshake on the same record. -/

open Machines TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup

set_option autoImplicit false

namespace TcpLayerTopJoin

/-- The events which end a passive handshake by returning to LISTEN. -/
inductive ReturnsToListenEv {Message : Type} : Ev Message → Prop where
  | reset {x : Rx} {m : RecvMore} (back : x.d.action = .toListen) :
      ReturnsToListenEv (.entry (.received x m))
  | timeout (t : Nat) : ReturnsToListenEv (.entry (.wire (.closed t .toListenTimeout)))
  | refused (t : Nat) : ReturnsToListenEv (.entry (.wire (.closed t (.hardIcmp true))))

private theorem ReturnsToListenEv.ended {Message : Type} {e : Ev Message}
    (back : ReturnsToListenEv e) (pre : List (Ev Message)) :
    ended (proj (entries (pre ++ [e]))) = true := by
  rw [entries_append, SendStream.proj_append]
  cases back with
  | reset back =>
    rw [show proj (entries [_]) = [Event.received _] from rfl, Uniq.ended_snoc]
    simp [back]
  | timeout | refused =>
    rw [show proj (entries [_]) = [Event.closed _ _] from rfl, Uniq.ended_snoc]
    simp

private theorem ReturnsToListenEv.next {Message : Type} {e : Ev Message}
    (back : ReturnsToListenEv e) {c : Conn Message} {pre : List (Ev Message)}
    (last : c.log = pre ++ [e]) :
    nextStart c = .listen := by
  unfold nextStart Conn.proto
  rw [last, entries_append, SendStream.proj_append]
  cases back with
  | reset back => simp [entries, proj, Entry.event?, back]
  | timeout | refused => simp [entries, proj, Entry.event?]

private theorem stateOf_after_return {Message : Type} {e : Ev Message} (back : ReturnsToListenEv e)
    (cs : List (Inc Message)) (prior : Option (Conn Message))
    (linked : Linked prior (cs.map Inc.toConn))
    (clean : Uniq.AllListenStartClean cs)
    (inactive : ∀ c ∈ cs, c.start = .listen → activeOpen c.carried = false)
    (k : Nat) (at_ : ((cs.map (·.own)).flatten)[k]? = some e)
    (aw : Option (Awaits Address)) :
    (stateOf cs (k + 1) aw).tcbs = [] := by
  induction cs generalizing prior k with
  | nil => simp at at_
  | cons c rest ih =>
    simp only [List.map_cons, List.flatten_cons] at at_
    by_cases inside : k < c.own.length
    · rw [List.getElem?_append_left inside] at at_
      have through := List.take_add_one (l := c.own) (i := k)
      rw [at_] at through
      change c.own.take (k + 1) = c.own.take k ++ [e] at through
      have over : ended (proj (entries (c.carried ++ c.own.take (k + 1)))) = true := by
        rw [through, ← List.append_assoc]
        exact back.ended _
      cases rest with
      | nil => simp [stateOf, current, over]
      | cons d rest =>
        by_cases short : k + 1 < c.own.length
        · simp [stateOf, current, short, over]
        have boundary : k + 1 = c.own.length := by omega
        have last : c.toConn.log = (c.carried ++ c.own.take k) ++ [e] := by
          rw [boundary, List.take_length] at through
          exact congrArg (c.carried ++ ·) through |>.trans (List.append_assoc _ _ _).symm
        have next := back.next last
        obtain ⟨follows, tail⟩ := linked
        obtain ⟨_, how, carried⟩ := follows
        change (d.start = nextStart c.toConn prior ∨
            (nextStart c.toConn prior = .listen ∧ d.start = .fresh)) at how
        change (match d.start with
          | .fresh => d.carried = []
          | .listen => d.carried = listenCarried c.agreed c.toConn.log
          | .reopened => _
          | .resumed _ => False) at carried
        have shape : proj (entries d.carried) = [] ∧ activeOpen d.carried = false := by
          change nextStart c.toConn prior = .listen at next
          rcases how with starts | ⟨_, starts⟩
          · have listen := starts.trans next
            rw [listen] at carried
            refine ⟨?_, inactive d (by simp) listen⟩
            rw [carried, Uniq.proj_listenCarried]
            exact clean c (by simp) (back.next last)
          · rw [starts] at carried
            rw [carried]
            exact ⟨rfl, rfl⟩
        have atStart : current (d :: rest) 0 = some (d, d.carried) := by
          cases rest with
          | nil => simp [current]
          | cons f rest =>
            have owns : 0 < d.own.length := by
              by_contra empty
              have nil : d.own = [] := List.length_eq_zero_iff.mp (by omega)
              have over := tail.1.1
              change ended (proj (entries (d.carried ++ d.own))) = true at over
              rw [nil, List.append_nil, shape.1] at over
              cases over
            simp [current, owns]
        unfold stateOf
        rw [current, ite_eq_right short, boundary, Nat.sub_self, atStart]
        dsimp only
        rw [shape.1, show phase d.agreed [] = .start from rfl, shape.2]
        simp only [show ended [] = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
        cases listens d.carried <;> cases aw <;> rfl
    · have outside : c.own.length ≤ k := by omega
      rw [List.getElem?_append_right outside] at at_
      cases rest with
      | nil => simp at at_
      | cons d rest =>
        have n : ¬ k + 1 < c.own.length := by omega
        have sub : k + 1 - c.own.length = (k - c.own.length) + 1 := by omega
        have next := ih (some c.toConn) linked.2
          (fun z hz => clean z (List.mem_cons_of_mem _ hz))
          (fun z hz => inactive z (List.mem_cons_of_mem _ hz)) _ at_
        simpa only [stateOf, current, ite_eq_right n, sub] using next

/-- The record returned to LISTEN during a host step. -/
def ReturnedToListen {Message : Type} (nm : Nat) (es : List (CallsEv Message)) : Prop :=
  ∃ tag, CallsEv.host (.conn nm tag) ∈ es ∧ ReturnsToListenEv tag.ev

theorem ReturnedToListen.of_right {Message : Type} {nm : Nat} {pre es : List (CallsEv Message)}
    (back : ReturnedToListen nm es) : ReturnedToListen nm (pre ++ es) := by
  obtain ⟨tag, member, returns⟩ := back
  exact ⟨tag, List.mem_append_right _ member, returns⟩

theorem ReturnedToListen.of_left {Message : Type} {nm : Nat} {pre es : List (CallsEv Message)}
    (back : ReturnedToListen nm pre) : ReturnedToListen nm (pre ++ es) := by
  obtain ⟨tag, member, returns⟩ := back
  exact ⟨tag, List.mem_append_left _ member, returns⟩

/-- Returning to LISTEN removes the old TCB at that prefix in the
reading of the whole log. -/
theorem ReturnsToListenEv.recordAt_after {Secret Message : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag}
    {cs : Nat → List (Inc Message)} {nm : Nat} {pre rest : List (HostEv Message)} {tag : Tagged Message}
    (back : ReturnsToListenEv tag.ev)
    (reads : HostReads cfgOf secret tolPpm cfg (pre ++ .conn nm tag :: rest) cs cookies)
    (openFirst : Uniq.OpenFirst (subLog nm (pre ++ .conn nm tag :: rest)))
    (clean : Uniq.AllListenStartClean (cs nm)) :
    (recordAt cs (pre ++ [.conn nm tag]) nm).tcbs = [] := by
  have named : nm ∈ names (pre ++ .conn nm tag :: rest) := by simp [Uniq.names_append, names]
  have record := reads.1 nm named
  have inactive : ∀ c ∈ cs nm, c.start = .listen → activeOpen c.carried = false := by
    intro c member listen
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
    cases k with
    | zero =>
      rw [(Uniq.first_of_recReads record at_).1] at listen
      cases listen
    | succ k =>
      cases active : activeOpen c.carried with
      | false => rfl
      | true =>
        exfalso
        unfold activeOpen at active
        obtain ⟨t, q, mem, found⟩ := Uniq.lastCall_some (beq_iff_eq.mp active)
        cases q <;> simp at found
        case openActive la b r =>
          exact (Uniq.later_no_openActive record openFirst (Uniq.passiveFirst_of_hostRules reads.2 nm)
            (Uniq.activeNoPassiveIcmp_of_hostReads reads named openFirst) at_)
            (by rw [Conn.log, entries_append]; exact List.mem_append_left _ mem)
  have index : ((subLog nm (pre ++ .conn nm tag :: rest)).map Tagged.ev)[(subLog nm pre).length]? =
      some tag.ev := by
    simp [Uniq.subLog_append, subLog]
  rw [record.2.2.2.2.2.1] at index
  unfold recordAt
  rw [show (subLog nm (pre ++ [.conn nm tag])).length = (subLog nm pre).length + 1 by
    simp [Uniq.subLog_append, subLog]]
  exact stateOf_after_return back _ none record.2.1 clean inactive _ index _

/-- A step that returns to LISTEN has a call-log prefix with no TCB for
that record. -/
theorem ReturnedToListen.cut {Secret Message : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag}
    {cs : Nat → List (Inc Message)} {nm : Nat} {pre es : List (CallsEv Message)}
    (back : ReturnedToListen nm es)
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog (pre ++ es)) cs cookies)
    (openFirst : Uniq.OpenFirst (subLog nm (toHostLog (pre ++ es))))
    (clean : Uniq.AllListenStartClean (cs nm)) :
    ∃ mid rest, es = mid ++ rest ∧ (recordAt cs (toHostLog (pre ++ mid)) nm).tcbs = [] := by
  obtain ⟨tag, member, returns⟩ := back
  obtain ⟨mid, rest, rfl⟩ := List.append_of_mem member
  refine ⟨mid ++ [.host (.conn nm tag)], rest, by simp [List.append_assoc], ?_⟩
  rw [← List.append_assoc, toHostLog_append, toHostLog] at reads openFirst
  rw [← List.append_assoc, toHostLog_append, toHostLog]
  exact returns.recordAt_after reads openFirst clean

/-- The record answered an arriving segment while it was a listener. -/
def ListenerReply {Message : Type} (nm : Nat) (es : List (CallsEv Message)) : Prop :=
  ∃ t a reply bytes, CallsEv.listenOwe t nm a reply bytes ∈ es

theorem ListenerReply.of_right {Message : Type} {nm : Nat} {pre es : List (CallsEv Message)}
    (listened : ListenerReply nm es) : ListenerReply nm (pre ++ es) := by
  obtain ⟨t, a, reply, bytes, member⟩ := listened
  exact ⟨t, a, reply, bytes, List.mem_append_right _ member⟩

theorem ListenerReply.of_left {Message : Type} {nm : Nat} {pre es : List (CallsEv Message)}
    (listened : ListenerReply nm pre) : ListenerReply nm (pre ++ es) := by
  obtain ⟨t, a, reply, bytes, member⟩ := listened
  exact ⟨t, a, reply, bytes, List.mem_append_left _ member⟩

/-- A listener reply has no TCB at the cut before its arrival. -/
theorem ListenerReply.cut {Secret Message : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag}
    {cs : Nat → List (Inc Message)} {nm : Nat} {pre es : List (CallsEv Message)}
    (listened : ListenerReply nm es)
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog (pre ++ es)) cs cookies) :
    ∃ mid rest, es = mid ++ rest ∧ (recordAt cs (toHostLog (pre ++ mid)) nm).tcbs = [] := by
  obtain ⟨t, a, reply, bytes, member⟩ := listened
  obtain ⟨mid, rest, rfl⟩ := List.append_of_mem member
  refine ⟨mid, _ :: rest, rfl, ?_⟩
  let prior := toHostLog (pre ++ mid)
  let event : HostEv Message := .listen t nm a (some (reply, bytes))
  have shape : toHostLog (pre ++ (mid ++ .listenOwe t nm a reply bytes :: rest)) =
      prior ++ event :: toHostLog rest := by
    rw [← List.append_assoc, toHostLog_append]
    rfl
  rw [shape] at reads
  have index : (prior ++ event :: toHostLog rest)[prior.length]? = some event := by simp
  have good := reads.2.1 _ _ index
  rw [List.take_left] at good
  obtain ⟨_, _, _, listener, _, holds, _⟩ := good
  exact TcpLayerCookieHost.tcbs_nil_of_listening
    (cs := cs nm) (k := (subLog nm prior).length) (aw := awaitsAt nm prior)
    (w := listener) holds

/-- A cookie confirmation's rebuilt SYN belongs to a record in LISTEN. -/
def ListenerCookie {Message : Type} (nm : Nat) (es : List (CallsEv Message)) : Prop :=
  ∃ tag rx more, CallsEv.host (.conn nm tag) ∈ es ∧ tag.ev = .rebuilt (.received rx more)

theorem ListenerCookie.of_right {Message : Type} {nm : Nat} {pre es : List (CallsEv Message)}
    (opened : ListenerCookie nm es) : ListenerCookie nm (pre ++ es) := by
  obtain ⟨tag, rx, more, member, rebuilt⟩ := opened
  exact ⟨tag, rx, more, List.mem_append_right _ member, rebuilt⟩

theorem ListenerCookie.of_left {Message : Type} {nm : Nat} {pre es : List (CallsEv Message)}
    (opened : ListenerCookie nm pre) : ListenerCookie nm (pre ++ es) := by
  obtain ⟨tag, rx, more, member, rebuilt⟩ := opened
  exact ⟨tag, rx, more, List.mem_append_left _ member, rebuilt⟩

theorem ListenerCookie.cut {Secret Message : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag}
    {cs : Nat → List (Inc Message)} {nm : Nat} {pre es : List (CallsEv Message)}
    (opened : ListenerCookie nm es)
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog (pre ++ es)) cs cookies) :
    ∃ mid rest, es = mid ++ rest ∧ (recordAt cs (toHostLog (pre ++ mid)) nm).tcbs = [] := by
  obtain ⟨tag, rx, more, member, rebuilt⟩ := opened
  obtain ⟨mid, rest, rfl⟩ := List.append_of_mem member
  refine ⟨mid, _ :: rest, rfl, ?_⟩
  let prior := toHostLog (pre ++ mid)
  have shape : toHostLog (pre ++ (mid ++ .host (.conn nm tag) :: rest)) =
      prior ++ .conn nm tag :: toHostLog rest := by
    rw [← List.append_assoc, toHostLog_append]
    rfl
  rw [shape] at reads
  have index : (prior ++ .conn nm tag :: toHostLog rest)[prior.length]? = some (.conn nm tag) := by simp
  obtain ⟨_, _, _, _, _, _, _, cookiesOpen⟩ := reads.2
  have good := cookiesOpen.1 _ _ _ _ _ index rebuilt
  simp only [List.take_left] at good
  obtain ⟨_, _, _, _, _, _, _, _, _, _, listener, _, _, _, _, _, _, _, _, _, holds, _⟩ := good
  exact TcpLayerCookieHost.tcbs_nil_of_listening
    (cs := cs nm) (k := (subLog nm prior).length) (aw := awaitsAt nm prior)
    (w := listener) holds

/-- A real return or an arrival served in LISTEN ends an earlier connection's wait. -/
def WaitRetired {Message : Type} (nm : Nat) (es : List (CallsEv Message)) : Prop :=
  ReturnedToListen nm es ∨ ListenerReply nm es ∨ ListenerCookie nm es

theorem WaitRetired.of_right {Message : Type} {nm : Nat} {pre es : List (CallsEv Message)}
    (retired : WaitRetired nm es) : WaitRetired nm (pre ++ es) :=
  retired.imp ReturnedToListen.of_right (Or.imp ListenerReply.of_right ListenerCookie.of_right)

theorem WaitRetired.of_left {Message : Type} {nm : Nat} {pre es : List (CallsEv Message)}
    (retired : WaitRetired nm pre) : WaitRetired nm (pre ++ es) :=
  retired.imp ReturnedToListen.of_left (Or.imp ListenerReply.of_left ListenerCookie.of_left)

/-- Events after a wait that leave its next-hop lookup pending. -/
structure WaitTail {Message : Type} (es : List (CallsEv Message)) (nm token : Nat) : Prop where
  unwaited : ∀ other, .resolution (.waiting other (some nm)) ∉ es
  unfailed : ∀ told, .resolution (.failed token told) ∉ es
  unsent : ∀ x tx more, HostEv.conn nm x ∈ toHostLog es → x.ev ≠ .entry (.sent tx more)

/-- The last lookup of a record that did not go back to LISTEN while waiting. -/
def LiveWait {Message : Type} (log : List (CallsEv Message)) (nm token : Nat) : Prop :=
  ∃ before after, log = before ++ .resolution (.waiting token (some nm)) :: after ∧
    WaitTail after nm token ∧ ¬ WaitRetired nm after

/-- An ordinary step preserves a live wait only if it keeps the old
incarnation waiting throughout. -/
theorem LiveWait.of_append {Message : Type} {log es : List (CallsEv Message)} {nm token : Nat}
    (waits : LiveWait (log ++ es) nm token)
    (quiet : ∀ other, .resolution (.waiting other (some nm)) ∉ es) :
    LiveWait log nm token ∧ WaitTail es nm token ∧ ¬ WaitRetired nm es := by
  obtain ⟨before, after, split, tail, stayed⟩ := waits
  obtain ⟨more, _, right⟩ | ⟨more, left, right⟩ := List.append_eq_append_iff.mp split
  · exact (quiet token (right ▸ List.mem_append_right _ List.mem_cons_self)).elim
  · cases more with
    | nil => exact (quiet token (by rw [← List.nil_append es, ← right]; exact List.mem_cons_self)).elim
    | cons first rest =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj right
      exact ⟨⟨before, rest, left, ⟨fun other member => tail.unwaited other (List.mem_append_left _ member),
          fun told member => tail.unfailed told (List.mem_append_left _ member),
          fun x tx more member => tail.unsent x tx more (by
            change HostEv.conn nm x ∈ toHostLog (rest ++ es)
            rw [toHostLog_append]; exact List.mem_append_left _ member)⟩,
          fun back => stayed back.of_left⟩,
        ⟨quiet, fun told member => tail.unfailed told (List.mem_append_right _ member),
          fun x tx more member => tail.unsent x tx more (by
            change HostEv.conn nm x ∈ toHostLog (rest ++ es)
            rw [toHostLog_append]; exact List.mem_append_right _ member)⟩,
        fun back => stayed back.of_right⟩

/-- If all prefixes since the last wait have a TCB, its record has not
returned to LISTEN since the wait. -/
theorem LiveWait.of_continuous {Secret Message : Type} {cfgOf : Secret → LocalConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig} {cookies : Option Cookie.Tag}
    {cs : Nat → List (Inc Message)} {nm token : Nat} {before after : List (CallsEv Message)}
    (tail : WaitTail after nm token)
    (reads : HostReads cfgOf secret tolPpm cfg
      (toHostLog ((before ++ [.resolution (.waiting token (some nm))]) ++ after)) cs cookies)
    (openFirst : Uniq.OpenFirst (subLog nm
      (toHostLog ((before ++ [.resolution (.waiting token (some nm))]) ++ after))))
    (clean : Uniq.AllListenStartClean (cs nm))
    (continuous : ∀ mid rest, after = mid ++ rest →
      (recordAt cs (toHostLog (before ++ .resolution (.waiting token (some nm)) :: mid)) nm).tcbs ≠ []) :
    LiveWait (before ++ .resolution (.waiting token (some nm)) :: after) nm token := by
  refine ⟨before, after, rfl, tail, fun back => ?_⟩
  obtain ⟨mid, rest, split, empty⟩ := back.elim
    (fun returned => returned.cut reads openFirst clean)
    (fun listener => listener.elim (fun listened => listened.cut reads) (fun opened => opened.cut reads))
  apply continuous mid rest split
  simpa only [List.append_assoc, List.singleton_append] using empty

end TcpLayerTopJoin
