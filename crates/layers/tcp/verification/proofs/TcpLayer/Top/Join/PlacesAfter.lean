import RfcFormTcpSettle.Events
import RfcFormTcpCalls.AtEach
import RfcFormTcpUniqOwnExt
import TcpLayer.Lemmas.Settle.Resized
import TcpLayer.Lemmas.Start.RowPlaces

/-! # How the size of a connection's memory changes along the log

`placesAfter`: a name in the log keeps its size, an entry that gives no place memory changes none, and a place without a
connection has what the last entry gave it. -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {places : Nat → RowPlaces} {l : List TcpSettleEv}

/-- A name of the log is a name of one of its entries. -/
theorem mem_names_project {nm : Nat} :
    nm ∈ names (toHostLog (project l)) ↔ ∃ e ∈ l, nm ∈ names (toHostLog e.toBase) := by
  induction l with
  | nil => simp [project, toHostLog, names]
  | cons e rest ih =>
    rw [show project (e :: rest) = e.toBase ++ project rest from rfl, toHostLog_append, Uniq.names_append, List.mem_append, ih]
    simp

/-- A name of the log stays in it. -/
theorem named_append {nm : Nat} {es : List TcpSettleEv} (named : nm ∈ names (toHostLog (project l))) :
    nm ∈ names (toHostLog (project (l ++ es))) :=
  have ⟨e, member, is⟩ := mem_names_project.mp named
  mem_names_project.mpr ⟨e, List.mem_append_left _ member, is⟩

/-- After more entries a connection has the memory it had, or what one of them gave its place. -/
theorem placesAfter_append_cases (places : Nat → RowPlaces) (l m : List TcpSettleEv) (nm : Nat) :
    placesAfter places (l ++ m) nm = placesAfter places l nm ∨
      ∃ e ∈ m, e.fitted (nameRow nm) = some (placesAfter places (l ++ m) nm) := by
  simp only [placesAfter, List.takeWhile_append]
  split
  · next all =>
    rw [List.filterMap_append, List.getLast?_append, (List.takeWhile_prefix _).eq_of_length all]
    cases last : ((m.takeWhile fun e => nm ∉ names (toHostLog e.toBase)).filterMap
        (TcpSettleEv.fitted (nameRow nm))).getLast? with
    | none => exact .inl rfl
    | some _ =>
      obtain ⟨e, member, fitted⟩ := List.mem_filterMap.mp (List.mem_of_getLast? last)
      exact .inr ⟨e, (List.takeWhile_sublist _).subset member, fitted⟩
  · exact .inl rfl

/-- The same of a name: the place is its row. -/
theorem placesAfter_name_cases (places : Nat → RowPlaces) (l m : List TcpSettleEv)
    (given : fictionet_interface_streams.tcp.TcpName) :
    placesAfter places (l ++ m) (tcpNameId given) = placesAfter places l (tcpNameId given) ∨
      ∃ e ∈ m, e.fitted given.row.val = some (placesAfter places (l ++ m) (tcpNameId given)) := by
  simpa only [tcpNameId_row] using placesAfter_append_cases places l m (tcpNameId given)

/-- Entries that give a connection's place no memory do not change the connection's. -/
theorem placesAfter_append_quiet {m : List TcpSettleEv} {nm : Nat} (quiet : ∀ e ∈ m, e.fitted (nameRow nm) = none) :
    placesAfter places (l ++ m) nm = placesAfter places l nm :=
  (placesAfter_append_cases places l m nm).resolve_right fun ⟨e, member, fitted⟩ => nomatch (quiet e member).symm.trans fitted

/-- The connections of the log keep their memory. -/
theorem placesAfter_named {nm : Nat} (named : nm ∈ names (toHostLog (project l))) (m : List TcpSettleEv) :
    placesAfter places (l ++ m) nm = placesAfter places l nm := by
  obtain ⟨e, member, names_⟩ := mem_names_project.mp named
  simp only [placesAfter, List.takeWhile_append]
  rw [ite_eq_right fun all => ?_]
  have every : e ∈ l.takeWhile fun e => nm ∉ names (toHostLog e.toBase) := by
    rw [(List.takeWhile_prefix _).eq_of_length all]; exact member
  exact (by simpa using List.all_eq_true.mp List.all_takeWhile e every : nm ∉ names (toHostLog e.toBase)) names_

/-- A connection not in the log yet has the last memory that an entry gave its place, or what it had at the start. -/
theorem placesAfter_unnamed {nm : Nat} (unnamed : nm ∉ names (toHostLog (project l))) :
    placesAfter places l nm = ((l.filterMap (TcpSettleEv.fitted (nameRow nm))).getLast?).getD (places nm) := by
  have whole := List.takeWhile_append_of_pos (l₂ := []) (p := fun e => nm ∉ names (toHostLog e.toBase)) (l₁ := l)
    (by simpa using fun e member names_ => unnamed (mem_names_project.mpr ⟨e, member, names_⟩))
  simp only [placesAfter]
  rw [show l.takeWhile _ = l by simpa using whole]

/-- A connection not in the log yet has what the last entry gave its place, or what it had. -/
theorem placesAfter_snoc {nm : Nat} (unnamed : nm ∉ names (toHostLog (project l))) {e : TcpSettleEv}
    (hostless : toHostLog e.toBase = []) :
    placesAfter places (l ++ [e]) nm = (e.fitted (nameRow nm)).getD (placesAfter places l nm) := by
  have still : nm ∉ names (toHostLog (project (l ++ [e]))) := fun named => by
    obtain ⟨x, member, names_⟩ := mem_names_project.mp named
    rcases List.mem_append.mp member with old | new
    · exact unnamed (mem_names_project.mpr ⟨x, old, names_⟩)
    · rw [List.mem_singleton.mp new, hostless] at names_; cases names_
  rw [placesAfter_unnamed still, placesAfter_unnamed unnamed, List.filterMap_append, List.getLast?_append]
  cases fitted : e.fitted (nameRow nm) <;> simp [fitted]

/-- A place that no connection of the log is on has the memory that the last entries gave it. -/
theorem placesAfter_given {nm : Nat} {memory : RowPlaces} {m : List TcpSettleEv}
    (unnamed : nm ∉ names (toHostLog (project (l ++ m)))) (gives : ∃ e ∈ m, e.fitted (nameRow nm) = some memory)
    (same : ∀ e ∈ m, ∀ other, e.fitted (nameRow nm) = some other → other = memory) :
    placesAfter places (l ++ m) nm = memory := by
  rw [placesAfter_unnamed unnamed, List.filterMap_append, List.getLast?_append]
  obtain ⟨e, member, fitted⟩ := gives
  cases last : (m.filterMap (TcpSettleEv.fitted (nameRow nm))).getLast? with
  | none => cases (List.filterMap_eq_nil_iff.mp (List.getLast?_eq_none_iff.mp last) e member).symm.trans fitted
  | some other =>
    obtain ⟨_, there, is⟩ := List.mem_filterMap.mp (List.mem_of_getLast? last)
    exact same _ there other is

theorem after_append_quiet (config : TcpHostConfig) {m : List TcpSettleEv}
    (quiet : ∀ e ∈ m, ∀ slot, e.fitted slot = none) : config.after (l ++ m) = config.after l :=
  congrArg (fun places => { config with places }) (funext fun _ => placesAfter_append_quiet fun e member => quiet e member _)

theorem after_append_base (config : TcpHostConfig) (l : List TcpSettleEv) (es : List (CallsEv Msg)) :
    config.after (l ++ es.map .base) = config.after l :=
  after_append_quiet config fun e member slot => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp member; rfl

/-- After an entry that adds nothing to the host's log, the place it names has the memory it gave. -/
theorem resized_after (config : TcpHostConfig) (l : List TcpSettleEv) {e : TcpSettleEv} {at_ : Nat}
    {sizes : Option RowPlaces} (hostless : toHostLog e.toBase = [])
    (fitted : ∀ slot, e.fitted slot = if at_ = slot then sizes else none) :
    TcpLayerSettle.Resized (config.after l) (config.after (l ++ [e])) (names (toHostLog (project l))) at_ sizes where
  limits := rfl
  kept := fun _ member => placesAfter_named member _
  fresh := fun nm unnamed => (placesAfter_snoc unnamed hostless).trans (by rw [fitted]; rfl)

/-- The connections of the log keep their buffers. -/
theorem sameFor_after (config : TcpHostConfig) (l m : List TcpSettleEv) (deviceMtu : U32) :
    SameFor (names (toHostLog (project l))) (tcpNamedConfigOf (config.after l).receive_bytes deviceMtu)
      (tcpNamedConfigOf (config.after (l ++ m)).receive_bytes deviceMtu) :=
  ⟨fun _ => rfl, fun nm member _ => by
    simp only [tcpNamedConfigOf, TcpHostConfig.receive_bytes, TcpHostConfig.after, placesAfter_named member m]⟩

@[simp] theorem after_nil (config : TcpHostConfig) : config.after [] = config := rfl

end TcpLayerTopJoin
