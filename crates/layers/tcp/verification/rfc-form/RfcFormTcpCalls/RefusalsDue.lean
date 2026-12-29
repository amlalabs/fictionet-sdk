import RfcFormTcpCalls.ArrivalEvents
import RfcFormTcpCalls.OwedResets
import RfcFormTcpCalls.RefusalReadings

/-! # When the answers to all segments PAWS refused are due

`RefusalsDue log T`: in every reading of a host's log, every segment PAWS refused was answered in
time, or an answer at `T` is. A log that can be finished with all of them answered has it
(`refusalsDue_of_longer`), a call at `T` keeps it (`RefusalsDue.append`), and a log whose connections
have ended has all of them answered (`refusalsAnswered_of_ended`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpProtoSpec.HostCalls

/-- Every segment PAWS refused and TCP does not drop was answered in time, in every reading. -/
def RefusalsAnswered {Secret Message : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (log : List (CallsEv Message)) (cookies : Option Cookie.Tag) :
    Prop :=
  ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies →
    ∀ nm ∈ names (toHostLog log), ∀ c ∈ cs nm, ∀ i x, c.proto[i]? = some (.received x) →
      x.d.verdict = .rejectSendAck → x.d.action ≠ .dropSilent → AnsweredInTime log nm c.proto i x

/-- `RefusalDue` in every reading. -/
def RefusalsDue {Secret Message : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (tolPpm : Nat) (cfg : EndpointConfig) (log : List (CallsEv Message)) (cookies : Option Cookie.Tag)
    (T : Nat) : Prop :=
  ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies →
    ∀ nm ∈ names (toHostLog log), ∀ c ∈ cs nm, RefusalDue log nm c.proto T

/-- The reading `cs` starts its connection logs as the host does. -/
def CleanStarts {Message : Type} (log : List (CallsEv Message)) (cs : Nat → List (Inc Message)) : Prop :=
  ∀ nm ∈ names (toHostLog log), AllReopenClean (cs nm) ∧ AllListenStartClean (cs nm)

variable {Secret Message : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {cookies : Option Cookie.Tag} {log es : List (CallsEv Message)}
  {cs : Nat → List (Inc Message)} {T : Nat}

theorem RefusalsDue.earlier {T' : Nat} (due : RefusalsDue cfgOf secret tolPpm cfg log cookies T')
    (le : T ≤ T') : RefusalsDue cfgOf secret tolPpm cfg log cookies T :=
  fun cs reads nm named c member => (due cs reads nm named c member).earlier le

theorem refusalsDue_of_reading (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies)
    (clean : CleanStarts log cs)
    (due : ∀ nm ∈ names (toHostLog log), ∀ c ∈ cs nm, RefusalDue log nm c.proto T) :
    RefusalsDue cfgOf secret tolPpm cfg log cookies T :=
  fun _ other nm named => due_every_reading (reads.1 nm named) (other.1 nm named)
    (clean nm named).1 (clean nm named).2 (due nm named)

theorem refusalsAnswered_of_reading
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies) (clean : CleanStarts log cs)
    (all : ∀ nm ∈ names (toHostLog log), ∀ c ∈ cs nm, ∀ i x, c.proto[i]? = some (.received x) →
      x.d.verdict = .rejectSendAck → x.d.action ≠ .dropSilent → AnsweredInTime log nm c.proto i x) :
    RefusalsAnswered cfgOf secret tolPpm cfg log cookies :=
  fun _ other nm named => answered_every_reading (reads.1 nm named) (other.1 nm named)
    (clean nm named).1 (clean nm named).2 (all nm named)

/-- Where every connection has ended, no answer is due any more. -/
theorem refusalsAnswered_of_ended
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies) (clean : CleanStarts log cs)
    (due : RefusalsDue cfgOf secret tolPpm cfg log cookies T)
    (times : ∀ e ∈ toHostLog log, ∀ ta, e.time = some ta → ta ≤ T)
    (over : ∀ nm ∈ names (toHostLog log), ∀ c ∈ cs nm, ended c.proto = true) :
    RefusalsAnswered cfgOf secret tolPpm cfg log cookies :=
  refusalsAnswered_of_reading reads clean fun nm named c member _ _ found refused kept =>
    (due cs reads nm named c member).answered_of_ended
      (fun _ inside => proto_event_time_le reads times named member inside)
      (over nm named c member) found refused kept

/-! ## Events of a record in the host's log -/

/-- An event that a connection of the host has is of one event of its calls. -/
theorem event_of_host {l : List (CallsEv Message)} {nm : Nat} {x : Tagged Message}
    (member : .conn nm x ∈ toHostLog l) : ∃ c ∈ l, .conn nm x ∈ toHostLog [c] := by
  induction l with
  | nil => cases member
  | cons c l ih =>
    rw [← List.singleton_append, toHostLog_append] at member
    rcases List.mem_append.mp member with here | later
    · exact ⟨c, List.mem_cons_self, here⟩
    · obtain ⟨c', inside, there⟩ := ih later
      exact ⟨c', List.mem_cons_of_mem _ inside, there⟩

/-- An event of the added logs has the time of an event the host added. -/
theorem added_time (c : Inc Message) {nm : Nat} {more : List (HostEv Message)} {e : Event}
    (member : e ∈ proj (entries ((subLog nm more).map Tagged.ev))) :
    ∃ h ∈ more, h.time = some e.time := by
  obtain ⟨x, inside, time⟩ := mem_subLog_time_of_pevs (tl := subLog nm more)
    (xs := [{ c with own := (subLog nm more).map Tagged.ev }]) (by simp) List.mem_cons_self member
  exact ⟨_, mem_of_mem_subLog inside, time⟩

/-- Every segment that arrives in `es` arrives at `T` or later. -/
def ArrivalsFrom (T : Nat) (es : List (CallsEv Message)) : Prop :=
  ∀ nm y x, .conn nm y ∈ toHostLog es → Arrives y.ev x → T ≤ x.t

/-- An arrival has the time of its event. -/
theorem Arrives.time {e : Ev Message} {x : Rx} (arrives : Arrives e x) : e.time = some x.t := by
  obtain ⟨entry, rfl | rfl, is⟩ := arrives <;> cases entry <;>
    first
    | (cases is; rfl)
    | (rename_i call; cases call <;> cases is)

/-- Events at `T` or later take segments at `T` or later. -/
theorem ArrivalsFrom.of_dated (dated : ∀ t nm pair x m tx more, .connRstOwe t nm pair x m tx more ∈ es → x.t = t)
    (times : ∀ e ∈ es, ∀ ta, e.time = some ta → T ≤ ta) : ArrivalsFrom T es := by
  induction es with
  | nil => exact fun _ _ _ inside => nomatch inside
  | cons e rest ih =>
    have later := ih (fun _ _ _ _ _ _ _ inside => dated _ _ _ _ _ _ _ (List.mem_cons_of_mem _ inside)) fun e inside =>
      times e (List.mem_cons_of_mem _ inside)
    intro nm y x inside arrives
    have here := times e List.mem_cons_self
    have skip {n : Nat} {p o} {entry : Entry Message} (is : HostEv.conn nm y = .conn n ⟨p, o, .entry entry⟩)
        (other : entry.event? ≠ some (.received x)) : T ≤ x.t := by
      cases is
      obtain ⟨_, is | is, event⟩ := arrives <;> cases is
      exact absurd event other
    cases e with
    | host g =>
      rcases List.mem_cons.mp inside with rfl | inside
      · exact here x.t arrives.time
      · exact later nm y x inside arrives
    | connRstOwe t n pair r m tx more =>
      have same := dated _ _ _ _ _ _ _ List.mem_cons_self
      rcases List.mem_cons.mp inside with is | inside
      · cases is
        obtain ⟨entry, is | is, event⟩ := arrives <;> cases is
        cases event
        rw [same]; exact here t rfl
      rcases List.mem_cons.mp inside with is | inside
      · exact skip is nofun
      · exact later nm y x inside arrives
    | closedOwe _ _ _ _ | listenOwe _ _ _ _ _ | cookieOwe _ _ _ _ =>
      rcases List.mem_cons.mp inside with is | inside
      · cases is
      · exact later nm y x inside arrives
    | unsentSeg _ _ _ _ _ lost =>
      rcases List.mem_append.mp inside with is | inside
      · cases lost with
        | false => cases is
        | true => exact skip (List.mem_singleton.mp is) nofun
      · exact later nm y x inside arrives
    | queueReport _ _ _ | negativeAdvice _ _ _ =>
      rcases List.mem_cons.mp inside with is | inside
      · exact skip is nofun
      · exact later nm y x inside arrives
    | abortOwe _ _ _ _ _ | keepAliveAbortOwe _ _ _ _ _ =>
      simp only [toHostLog, List.mem_cons] at inside
      rcases inside with is | is | is | inside
      · exact skip is nofun
      · exact skip is nofun
      · exact skip is nofun
      · exact later nm y x inside arrives
    | pathLimited _ _ _ _ _ _ lost =>
      simp only [toHostLog, List.mem_cons, List.mem_append] at inside
      rcases inside with is | is | is | inside
      · exact skip is nofun
      · exact skip is nofun
      · cases lost with
        | false => cases is
        | true => exact skip (List.mem_singleton.mp is) nofun
      · exact later nm y x inside arrives
    | release _ _ starts =>
      simp only [toHostLog, List.mem_cons, List.mem_append] at inside
      rcases inside with is | is | inside
      · exact skip is nofun
      · cases starts with
        | false => cases is
        | true => exact skip (List.mem_singleton.mp is) nofun
      · exact later nm y x inside arrives
    | _ => exact later nm y x inside arrives

theorem not_named {nm : Nat} : ∀ {l : List (HostEv Message)}, nm ∉ names l → subLog nm l = []
  | [], _ => rfl
  | e :: rest, none_ => by
    cases e with
    | conn n y =>
      simp only [names, List.mem_cons, not_or] at none_
      simp only [subLog, Ne.symm none_.1, ↓reduceIte]
      exact not_named none_.2
    | _ => exact not_named (l := rest) none_

/-! ## A longer log -/

/-- A call at `T` keeps what is due at `T`: what arrives in it comes at `T`. -/
theorem RefusalsDue.append (due : RefusalsDue cfgOf secret tolPpm cfg log cookies T)
    (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies) (clean : CleanStarts log cs)
    (later : ArrivalsFrom T es) :
    RefusalsDue cfgOf secret tolPpm cfg (log ++ es) cookies T := by
  intro cs' reads' nm named c member
  have two := reads'.1 nm named
  rw [toHostLog_append, subLog_append] at two
  have late {x : Rx} (added : .received x ∈ proj (entries ((subLog nm (toHostLog es)).map Tagged.ev))) :
      T ≤ x.t := by
    obtain ⟨e, listed, arrives⟩ := arrival_event added
    obtain ⟨y, inside, rfl⟩ := List.mem_map.mp listed
    exact later nm y x (mem_of_mem_subLog inside) arrives
  by_cases old : nm ∈ names (toHostLog log)
  · exact due_longer (reads.1 nm old) two (clean nm old).1 (clean nm old).2
      (fun x added => late added)
      (fun _ ⟨t, at_, bounds⟩ => ⟨t, List.mem_append_left _ at_, bounds⟩) (due cs reads nm old) c member
  · intro i x found refused _
    obtain ⟨_, own⟩ := refused_is_own two member found refused
    rw [not_named old, List.nil_append] at two
    have : T ≤ x.t := late (by
      rw [two.2.2.2.2.2.1, proj_entries_flatten]
      refine List.mem_flatten.mpr ⟨pevs c, List.mem_map.mpr ⟨c, member, rfl⟩, ?_⟩
      rw [proto_eq_carried_append_pevs, List.getElem?_append_right own] at found
      exact List.mem_of_getElem? found)
    exact .inr (.inl (by unfold ackDelayMs; omega))

/-- What events at `T` or later answer in time was due at `T`. -/
theorem refusalsDue_of_longer (reads : HostReads cfgOf secret tolPpm cfg (toHostLog log) cs cookies)
    (clean : CleanStarts log cs) (later : ∀ e ∈ es, ∀ ta, e.time = some ta → T ≤ ta)
    (laterHost : ∀ h ∈ toHostLog es, ∀ ta, h.time = some ta → T ≤ ta)
    {cs' : Nat → List (Inc Message)}
    (reads' : HostReads cfgOf secret tolPpm cfg (toHostLog (log ++ es)) cs' cookies)
    (all : RefusalsAnswered cfgOf secret tolPpm cfg (log ++ es) cookies) :
    RefusalsDue cfgOf secret tolPpm cfg log cookies T := by
  refine refusalsDue_of_reading reads clean fun nm named c member => ?_
  have named' : nm ∈ names (toHostLog (log ++ es)) := by
    rw [toHostLog_append, names_append]; exact List.mem_append_left _ named
  have two := reads'.1 nm named'
  rw [toHostLog_append, subLog_append] at two
  refine due_of_longer (reads.1 nm named) two (clean nm named).1 (clean nm named).2 (fun e added => ?_)
    (fun x deferred => ?_) (all cs' reads' nm named') c member
  · obtain ⟨h, inside, time⟩ := added_time c added
    exact laterHost h inside _ time
  · obtain ⟨t, at_, after, before⟩ := deferred
    rcases List.mem_append.mp at_ with old | new
    · exact .inr ⟨t, old, after, before⟩
    · exact .inl (Nat.lt_of_le_of_lt (later _ new t rfl) before)

end TcpProtoSpec.HostCalls
