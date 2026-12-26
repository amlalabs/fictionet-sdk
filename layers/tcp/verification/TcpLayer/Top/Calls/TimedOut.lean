import TcpLayer.Top.Calls.SentEntry
import TcpLayer.Top.Calls.SetRefused
import TcpLayer.Top.Calls.UnheardOver

/-! # The record of a connection that heard nothing and is over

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

/-- The time limit in force is the last one on the record. -/
theorem userTimeoutNow_record {record : List (Tagged Message)} (whole : ∀ x ∈ record, ∀ e, x.ev ≠ .rebuilt e) :
    userTimeoutNow (entries (record.map Tagged.ev)) = (limitsOf record).getLast?.getD none := by
  suffices (entries (record.map Tagged.ev)).filterMap (fun
      | .user _ (.setUserTimeout ms) => some ms
      | _ => none) = limitsOf record by
    rw [← this]
    simp only [userTimeoutNow, lastCall, ← List.head?_reverse, List.filterMap_reverse]
    congr 3
    refine List.filterMap_congr fun e _ => ?_
    cases e with
    | user _ call => cases call <;> rfl
    | _ => rfl
  induction record with
  | nil => rfl
  | cons x rest ih =>
    rw [← List.singleton_append, List.map_append, Uniq.entries_append, List.filterMap_append, limitsOf_append,
      ih fun y there => whole y (List.mem_cons_of_mem _ there)]
    congr 1
    obtain ⟨_, _, ev⟩ := x
    cases ev with
    | rebuilt e => exact (whole _ List.mem_cons_self e rfl).elim
    | entry e =>
      cases e with
      | user _ call => cases call <;> rfl
      | _ => rfl
    | _ => rfl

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

variable {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- **A connection that heard nothing and is over has timed out**, a millisecond over three minutes after one of its
segments, or when the time that the program set for it has passed since one. -/
theorem timed_out (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) (named : nm ∈ names log)
    (unheard : ∀ x ∈ subLog nm log, ¬ Heard x.ev) (stays : ∀ x ∈ subLog nm log, ¬ UserLeft x.ev)
    (off : TcpLayerTopInv.HeardFirst (subLog nm log)) {c : Inc Message} (last : (cs nm).getLast? = some c)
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
  obtain ⟨pre, t, post, split, e, inside, starts, late⟩ := over_unheard reads named unheard stays off at_ over
  obtain ⟨_, -, -, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 first (List.mem_of_getElem? at_)
  obtain ⟨a, v, b, own, rfl, closes⟩ := entries_split split
  have whole := (reads.1 nm named).2.2.2.2.2.1
  rw [logs, List.map_cons, List.flatten_cons, show first.own = first.log by rw [Conn.log, carried, List.nil_append],
    own, List.append_assoc] at whole
  obtain ⟨before, more, is, rfl, tail⟩ := List.map_eq_append_iff.mp whole
  obtain ⟨x, after, rfl, rfl, -⟩ := List.map_eq_cons_iff.mp tail
  have among {y} (there : y ∈ before) : y ∈ subLog nm log := by rw [is]; exact List.mem_append_left _ there
  have here : x ∈ subLog nm log := by rw [is]; simp
  have recorded {e} (there : e ∈ entries (before.map Tagged.ev)) : ∃ y ∈ before, y.ev = .entry e :=
    List.mem_map.mp (entry_mem_of_unheard (fun ev mem => by
      obtain ⟨y, there, rfl⟩ := List.mem_map.mp mem
      exact unheard y (among there)) (fun e again => by
      obtain ⟨y, there, is⟩ := List.mem_map.mp again
      exact no_rebuilt reads unheard y (among there) _ is) there)
  refine ⟨before, x, after, t, is, ?_, fun y there closes => ?_, ?_⟩
  · have := no_rebuilt reads unheard x here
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
    rw [userTimeoutNow_record fun y there => no_rebuilt reads unheard y (among there)] at late
    exact ⟨y, there, e, is, starts, late⟩

/-- Nothing on a record is later than the clock of the host. -/
theorem TcpRel.record_time_le {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}
    (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {id : Nat} {x : Tagged Msg}
    (inside : x ∈ subLog id (toHostLog (project l))) {e : Entry Msg} (is : x.ev = .entry e) : e.time ≤ s.clock.val := by
  obtain ⟨-, _, inv, -⟩ := rel
  exact inv.toRel.clock_inv.host_time_le _ (Uniq.mem_subLog inside) _ (congrArg Ev.time is)

#print axioms timed_out

end TcpTop
