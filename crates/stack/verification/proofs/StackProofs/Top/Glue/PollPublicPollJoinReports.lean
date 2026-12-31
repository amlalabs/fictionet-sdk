import StackProofs.Top.Glue.PollNetTraceModel
import StackProofs.Top.Glue.PollTcpEntryTold

/-! # What a poll writes in the entries of the sockets

The reports that TCP and UDP hand up in a poll are kept in the entry of their row, in order. A program reads them there
later (`take_icmp_error`, `take_abandoned`, `take_error`). Both facts say what a step wrote for what it logged, so two
steps that follow each other join (`trans`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- A settlement among `events` brought the row `slot` memory of the size `memory`. -/
def BringsMemory (events : List TcpLayerTopJoin.LayerEvSettle) (slot : Usize)
    (memory : TcpProtoSpec.HostCalls.RowPlaces) : Prop :=
  .above (.call (.inr (.inl (slot, some memory)))) ∈ events

/-- Each TCP entry holds the reports of `events` for it. Else only its use and its room may change: the row of a socket
that left is free once it owes nothing, and a poll ends the rooms. Only a row that a socket left gets other memory, where
rows take theirs at an open, and that memory has no place. No entry comes or goes. -/
def TcpReportsKept (before after : p.TcpTable) (events : List TcpLayerTopJoin.LayerEvSettle) : Prop :=
  ∀ old, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries = ok old →
    ∃ new, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok new ∧
      (∀ (slot : Usize) (e : sockets.TcpEntry), old.val[slot.val]? = some e →
        ∃ state room, new.val[slot.val]? = some { tcpEntryTold slot events e with state, room } ∧
          (state = e.state ∨ e.state = .Leaving ∧ state = .Free)) ∧
      (∀ slot memory, BringsMemory events slot memory → p.tcp.AT_OPEN = ok true ∧ ¬ memory.HasMemory ∧
        ∃ e, old.val[slot.val]? = some e ∧ e.state = .Leaving) ∧
      new.length = old.length

/-- Each UDP entry that a handle names holds the last error of `items` for its row, on a device with packets of `mtu`
octets, or the one it held. -/
def UdpErrorsKept (mtu : Nat) (before after : p.UdpTable) (items : List PublicUdpHistoryItem) : Prop :=
  ∀ old, p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok old →
    ∃ new, p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok new ∧
      ∀ (slot : Usize) (e : sockets.UdpEntry), old.val[slot.val]? = some e → e.state = .Named →
        new.val[slot.val]? =
          some { e with error := (StackAccept.errorsOn mtu slot items).getLast?.orElse fun _ => e.error }

theorem entryReported_with (entry : sockets.TcpEntry) (state : sockets.Use) (room : Usize) (socket report) :
    StackEffect.entryReported { entry with state, room } socket report =
      { StackEffect.entryReported entry socket report with state, room } := by
  unfold StackEffect.entryReported
  split
  · cases report <;> rfl
  · rfl

theorem tcpEntryTold_with (slot : Usize) (events : List TcpLayerTopJoin.LayerEvSettle) (entry : sockets.TcpEntry)
    (state : sockets.Use) (room : Usize) :
    tcpEntryTold slot events { entry with state, room } = { tcpEntryTold slot events entry with state, room } := by
  induction events generalizing entry with
  | nil => rfl
  | cons event rest ih =>
    refine Eq.trans (congrArg (tcpEntryTold slot rest) ?_) (ih _)
    dsimp only
    split <;> first | rfl | (split <;> first | exact entryReported_with .. | rfl)

theorem errorsOn_append (mtu : Nat) (slot : Usize) (one two : List PublicUdpHistoryItem) :
    StackAccept.errorsOn mtu slot (one ++ two) = StackAccept.errorsOn mtu slot one ++ StackAccept.errorsOn mtu slot two :=
  List.filterMap_append ..

theorem TcpReportsKept.of_entries {before after : p.TcpTable} {events : List TcpLayerTopJoin.LayerEvSettle}
    (same : after.entries = before.entries) (none_ : events = [] := by rfl) : TcpReportsKept before after events := by
  subst none_
  exact fun old read => ⟨old, by rw [same]; exact read, fun _ e here => ⟨e.state, e.room, here, .inl rfl⟩, nofun, rfl⟩

theorem UdpErrorsKept.of_entries {mtu : Nat} {before after : p.UdpTable} {items : List PublicUdpHistoryItem}
    (same : after.entries = before.entries) (silent : ∀ slot, StackAccept.errorsOn mtu slot items = []) :
    UdpErrorsKept mtu before after items :=
  fun old read => ⟨old, by rw [same]; exact read, fun slot e here _ => by rw [silent]; exact here⟩

/-- Events without a report and without memory for a row say nothing of an entry. -/
theorem TcpReportsKept.silent {before after : p.TcpTable} {events : List TcpLayerTopJoin.LayerEvSettle}
    (kept : TcpReportsKept before after [])
    (none_ : ∀ slot e, tcpEntryTold slot events e = e) (calm : ∀ slot memory, ¬ BringsMemory events slot memory) :
    TcpReportsKept before after events := fun old read =>
  let ⟨new, readNew, each, _, length⟩ := kept old read
  ⟨new, readNew, fun slot e here => by rw [none_]; exact each slot e here,
    fun slot memory brings => (calm slot memory brings).elim, length⟩

theorem TcpReportsKept.trans {a b c : p.TcpTable} {one two : List TcpLayerTopJoin.LayerEvSettle}
    (first : TcpReportsKept a b one) (second : TcpReportsKept b c two) : TcpReportsKept a c (one ++ two) := by
  intro old read
  obtain ⟨mid, readMid, each, gives, length⟩ := first old read
  obtain ⟨new, readNew, next, gives', length'⟩ := second mid readMid
  refine ⟨new, readNew, fun slot e here => ?_, fun slot memory brings => ?_, length'.trans length⟩
  · obtain ⟨_, _, here, same⟩ := each slot e here
    obtain ⟨last, room, here, same'⟩ := next slot _ here
    refine ⟨last, room, by simp only [here, tcpEntryTold_with, tcpEntryTold_append], ?_⟩
    rcases same' with rfl | ⟨left, rfl⟩
    · exact same
    · exact .inr ⟨same.elim (fun is => is.symm.trans left) And.left, rfl⟩
  · rcases List.mem_append.mp brings with brings | brings
    · exact gives slot memory brings
    · obtain ⟨atOpen, empty, _, at_, left⟩ := gives' slot memory brings
      have here := List.getElem?_eq_getElem (l := old.val) (Nat.lt_of_lt_of_eq (List.getElem?_eq_some_iff.mp at_).1 length)
      obtain ⟨_, _, there, same⟩ := each slot _ here
      have left := (congrArg (·.state) (Option.some.inj (there.symm.trans at_))).trans left
      exact ⟨atOpen, empty, _, here, same.elim (fun is => is.symm.trans left) And.left⟩

theorem UdpErrorsKept.trans {mtu : Nat} {a b c : p.UdpTable} {one two : List PublicUdpHistoryItem}
    (first : UdpErrorsKept mtu a b one) (second : UdpErrorsKept mtu b c two) :
    UdpErrorsKept mtu a c (one ++ two) := by
  intro old read
  obtain ⟨mid, readMid, each⟩ := first old read
  obtain ⟨new, readNew, next⟩ := second mid readMid
  refine ⟨new, readNew, fun slot e here named => (next slot _ (each slot e here named) named).trans ?_⟩
  rw [errorsOn_append, List.getLast?_append]
  cases (StackAccept.errorsOn mtu slot two).getLast? <;> rfl

end StackGlue.Poll
