import TcpLayer.Top.Calls.SentEntry
import TcpLayer.Top.Calls.SetRefused
import TcpLayer.Top.Calls.UnheardOver

/-! # The record of a connection that heard nothing, or only the answer to its SYN, and is over

TCP ended it by a timeout. The end is on the record, and so are the segment before it that no answer came to, the first
end alone, and the time limit that the user had set by then (`timed_out`). -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopJoin
open Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpTop

section Log

variable {Message : Type}

/-- An entry of a log is that of one event of it. -/
theorem entries_split {l : List (TcpProtoSpec.Ev Message)} {pre post : List (Entry Message)} {e : Entry Message}
    (split : entries l = pre ++ e :: post) :
    ∃ a v b, l = a ++ v :: b ∧ entries a = pre ∧ e ∈ entries [v] := by
  induction l generalizing pre with
  | nil => cases pre <;> cases split
  | cons v l ih =>
    rw [← List.singleton_append, Uniq.entries_append] at split
    rcases List.append_eq_append_iff.mp split with ⟨more, rfl, rest⟩ | ⟨more, one, rest⟩
    · obtain ⟨a, w, b, rfl, rfl, inside⟩ := ih rest
      exact ⟨v :: a, w, b, rfl, by rw [← List.singleton_append, Uniq.entries_append], inside⟩
    · cases more with
      | nil =>
        obtain ⟨a, w, b, rfl, none_, inside⟩ := ih (pre := []) rest.symm
        rw [List.append_nil] at one
        exact ⟨v :: a, w, b, rfl, by rw [← List.singleton_append, Uniq.entries_append, none_, one, List.append_nil],
          inside⟩
      | cons x more =>
        obtain ⟨rfl, -⟩ := List.cons.inj rest
        have : pre = [] := by cases v <;> cases pre <;> simp_all [entries]
        exact ⟨[], v, l, rfl, this.symm, by rw [one]; simp⟩

/-- What begins the entries of a log is the entries of what begins the log. -/
theorem entries_take (l : List (TcpProtoSpec.Ev Message)) (j : Nat) : ∃ a, a <+: l ∧ entries a = (entries l).take j := by
  induction l generalizing j with
  | nil => exact ⟨[], List.nil_prefix, by simp [entries]⟩
  | cons v l ih =>
    cases j with
    | zero => exact ⟨[], List.nil_prefix, rfl⟩
    | succ j =>
      obtain ⟨a, begins, is⟩ := ih j
      obtain ⟨b, begins', is'⟩ := ih (j + 1)
      cases v with
      | dropped => exact ⟨_ :: b, List.cons_prefix_cons.mpr ⟨rfl, begins'⟩, is'⟩
      | _ => exact ⟨_ :: a, List.cons_prefix_cons.mpr ⟨rfl, begins⟩, by simp [entries, is]⟩

/-- The last call of one kind is the last such thing that the record was given. -/
private theorem lastCall_record {A : Type} {pick : TcpProtoSpec.UserCall → Option A} {read : Given → Option A}
    (same : ∀ call, pick call = (givenOf call.toAsk).bind read) {record : List (Tagged Message)}
    (called : ∀ x ∈ record, ∀ t call, x.ev ≠ .rebuilt (.user t call)) :
    lastCall (entries (record.map Tagged.ev)) pick = ((givenOn record).filterMap read).getLast? := by
  rw [lastCall, List.filterMap_reverse, List.head?_reverse]
  congr 1
  induction record with
  | nil => rfl
  | cons x rest ih =>
    rw [← List.singleton_append, List.map_append, Uniq.entries_append, List.filterMap_append, givenOn_append,
      List.filterMap_append, ih fun y there => called y (List.mem_cons_of_mem _ there)]
    congr 1
    obtain ⟨_, _, ev⟩ := x
    cases ev with
    | rebuilt e =>
      cases e with
      | user => exact (called _ List.mem_cons_self _ _ rfl).elim
      | _ => rfl
    | entry e =>
      cases e with
      | user _ call =>
        simp only [List.map_cons, List.map_nil, entries, givenOn, same, List.filterMap_cons, List.filterMap_nil]
        cases givenOf call.toAsk <;> simp [List.filterMap_cons]
      | _ => rfl
    | _ => rfl

/-- The time limit in force is the last one on the record. -/
theorem userTimeoutNow_record {record : List (Tagged Message)} (whole : ∀ x ∈ record, ∀ e, x.ev ≠ .rebuilt e) :
    userTimeoutNow (entries (record.map Tagged.ev)) = (limitsOf record).getLast?.getD none :=
  congrArg (Option.getD · none) (lastCall_record (fun call => by cases call <;> rfl) fun x there _ _ => whole x there _)

/-- The Differentiated Services field in force is the last one on the record. -/
theorem diffservNow_record {record : List (Tagged Message)}
    (called : ∀ x ∈ record, ∀ t call, x.ev ≠ .rebuilt (.user t call)) :
    diffservNow tcpEndpointConfig (entries (record.map Tagged.ev)) = (servicesOf record).getLast?.getD 0 :=
  congrArg (Option.getD · 0) (lastCall_record (fun call => by cases call <;> rfl) called)

/-- Keep-alives go when the record says so last. -/
theorem keepAliveNow_record {record : List (Tagged Message)} (whole : ∀ x ∈ record, ∀ e, x.ev ≠ .rebuilt e) :
    (keepAliveNow tcpEndpointConfig (entries (record.map Tagged.ev))).1 = (probesOf record).getLast?.getD false := by
  rw [probesOf, ← lastCall_record (pick := fun | .setKeepAlive on _ => some on | _ => none)
    (fun call => by cases call <;> rfl) fun x there _ _ => whole x there _]
  simp only [keepAliveNow, lastCall]
  induction (entries (record.map Tagged.ev)).reverse with
  | nil => rfl
  | cons e rest ih =>
    cases e with
    | user _ call => cases call <;> first | rfl | exact ih
    | _ => exact ih

theorem Closes.closed {ev : TcpProtoSpec.Ev Message} (closes : Closes ev) :
    ∃ t cause, ev = .entry (.wire (.closed t cause)) := by
  unfold Closes at closes
  split at closes
  · exact ⟨_, _, rfl⟩
  · exact closes.elim

theorem ended_of_closed {l : List (TcpProtoSpec.Ev Message)} {t : Nat} {cause : CloseCause}
    (there : .entry (.wire (.closed t cause)) ∈ l) : ended (proj (entries l)) = true := by
  obtain ⟨before, after, split⟩ := List.append_of_mem
    (List.mem_filterMap.mpr ⟨_, mem_entries (.inl rfl) there, rfl⟩ : Event.closed t cause ∈ proj (entries l))
  rw [show proj (entries l) = _ from split]
  exact List.any_eq_true.mpr ⟨(before, .closed t cause), Uniq.mem_withPrefix_split _ _ _, rfl⟩

end Log

variable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- Keep-alives are off on a record from the first that it heard. -/
def KeepsOff (record : List (Tagged Message)) : Prop :=
  ∀ a, a <+: record → (∃ x ∈ a, Heard x.ev) → (keepAliveNow tcpEndpointConfig (entries (a.map Tagged.ev))).1 = false

/-- **A connection that heard no more than the answer to its SYN and is over has timed out**, a millisecond over three
minutes after one of its segments, or when the time that the program set for it has passed since one. -/
theorem timed_out (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (named : nm ∈ names log)
    (answers : AnswersHeard (subLog nm log)) (finless : Finless (subLog nm log)) (stays : ∀ x ∈ subLog nm log, ¬ UserLeft x.ev)
    (off : KeepsOff (subLog nm log)) {c : Inc Message} (last : (cs nm).getLast? = some c)
    (over : ended c.proto = true) :
    ∃ before x after t, subLog nm log = before ++ x :: after ∧ x.ev = .entry (.wire (.closed t .timeout)) ∧
      (∀ y ∈ before, ¬ Closes y.ev) ∧ ∃ y ∈ before, ∃ e, y.ev = .entry e ∧ StartsWait e ∧
        (e.time + 180001 ≤ t ∨ ∃ ms, (limitsOf before).getLast?.getD none = some ms ∧ e.time + ms ≤ t) := by
  have record := reads.1 nm named
  obtain ⟨⟨first, rest, logs, -, carried⟩, linked, -⟩ := record
  have at_ : (cs nm)[0]? = some first := by rw [logs]; rfl
  have over : ended first.proto = true := by
    rw [logs] at last linked
    cases rest with
    | nil => cases last; exact over
    | cons => exact linked.1.1
  have plain := AnswersHeard.plain reads answers
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 first (List.mem_of_getElem? at_)
  have still (j : Nat) (on : (keepAliveNow tcpEndpointConfig ((entries first.log).take j)).1 = true) :
      rxs (proj ((entries first.log).take j)) = [] := by
    obtain ⟨a, begins, is⟩ := entries_take first.log j
    obtain ⟨n, rfl⟩ : ∃ n, a = ((subLog nm log).take n).map Tagged.ev :=
      ⟨a.length, by rw [List.map_take]; exact List.prefix_iff_eq_take.mp (begins.trans (first_begins reads named at_))⟩
    have shape := fun e there => trace.1 e (List.mem_of_mem_take (is ▸ there : e ∈ (entries first.log).take j))
    rw [← is] at on ⊢
    refine List.filterMap_eq_nil_iff.mpr fun ev there => ?_
    cases ev with
    | received r =>
      obtain ⟨e, inside, read⟩ := List.mem_filterMap.mp there
      obtain ⟨x, there, ev⟩ := List.mem_map.mp (Plain.entry (fun ev there => plain ev (by
        rw [List.map_take] at there; exact List.mem_of_mem_take there)) inside)
      refine absurd (off _ (List.take_prefix ..) ⟨x, there, ?_⟩) (by rw [on]; decide)
      have shape := shape e inside
      cases e with
      | received => rw [ev]; trivial
      | wire w => obtain rfl := Option.some.inj read; exact shape.elim
      | user _ call => cases call <;> cases read
      | _ => cases read
    | _ => rfl
  obtain ⟨pre, t, post, split, e, inside, starts, late⟩ := over_answered reads named stays answers finless at_ still over
  obtain ⟨a, v, b, own, rfl, closes⟩ := entries_split split
  have whole := (reads.1 nm named).2.2.2.2.2.1
  rw [logs, List.map_cons, List.flatten_cons, show first.own = first.log by rw [Conn.log, carried, List.nil_append],
    own, List.append_assoc] at whole
  obtain ⟨before, more, is, rfl, tail⟩ := List.map_eq_append_iff.mp whole
  obtain ⟨x, after, rfl, rfl, -⟩ := List.map_eq_cons_iff.mp tail
  have among {y} (there : y ∈ before) : y ∈ subLog nm log := by rw [is]; exact List.mem_append_left _ there
  have here : x ∈ subLog nm log := by rw [is]; simp
  have recorded {e} (there : e ∈ entries (before.map Tagged.ev)) : ∃ y ∈ before, y.ev = .entry e :=
    List.mem_map.mp (Plain.entry (fun ev there => plain ev (by
      rw [is, List.map_append]; exact List.mem_append_left _ there)) there)
  refine ⟨before, x, after, t, is, ?_, fun y there closes => ?_, ?_⟩
  · have := no_rebuilt reads answers x here
    revert closes this
    cases x.ev <;> simp [entries]
    grind
  · have event : (proj (entries (before.map Tagged.ev)), Event.closed t .timeout) ∈ withPrefix first.proto := by
      rw [Conn.proto, split, show proj (entries (before.map Tagged.ev) ++ .wire (.closed t .timeout) :: post) =
        proj (entries (before.map Tagged.ev)) ++ Event.closed t .timeout :: proj post by simp [proj, Entry.event?]]
      exact Uniq.mem_withPrefix_split _ _ _
    obtain ⟨t, cause, is⟩ := closes.closed
    exact Bool.false_ne_true ((trace.valid_trace.event_ok event).2.1.symm.trans
      (ended_of_closed (t := t) (cause := cause) (by rw [← is]; exact List.mem_map_of_mem there)))
  · obtain ⟨y, there, is⟩ := recorded inside
    rw [userTimeoutNow_record fun y there => no_rebuilt reads answers y (among there)] at late
    exact ⟨y, there, e, is, starts, late⟩

/-- Nothing on a record is later than the clock of the host. -/
theorem TcpRel.record_time_le {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {id : Nat} {x : Tagged Msg}
    (inside : x ∈ subLog id (toHostLog (project l))) {e : Entry Msg} (is : x.ev = .entry e) : e.time ≤ s.clock.val := by
  obtain ⟨-, _, inv, -⟩ := rel
  exact inv.toRel.clock_inv.host_time_le _ (Uniq.mem_subLog inside) _ (congrArg Ev.time is)

end TcpTop
