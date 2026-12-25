import StackProofs.Acceptance.Program
import StackProofs.Effect.Sockets.TcpPullReports
import StackProofs.Top.Glue.PollNetTraceModel

/-! # What a poll writes in the entries of the sockets

The reports that TCP and UDP hand up in a poll are kept in the entry of their row, in order. A program reads them there
later (`take_icmp_error`, `take_abandoned`, `take_error`). Both facts say what a step wrote for what it logged, so two
steps that follow each other join (`trans`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

/-- The entry of the row `slot` after TCP handed up `events`: each report on the connection it opened is kept in it. -/
def tcpEntryTold (slot : Usize) (events : List TcpLayerTopJoin.LayerEvSettle) (entry : sockets.TcpEntry) :
    sockets.TcpEntry :=
  events.foldl (fun e event => match event with
    | .up (.record (.Report told)) | .up (.answer (.inr (.inr (.Up (.Report told))))) =>
      if told.name.row = slot then StackEffect.entryReported e told.name told.report else e
    | _ => e) entry

/-- Each TCP entry holds the reports of `events` for it. Else only its use may change: the row of a socket that left is
free once it owes nothing. -/
def TcpReportsKept (before after : p.TcpTable) (events : List TcpLayerTopJoin.LayerEvSettle) : Prop :=
  ∀ old, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref before.entries = ok old →
    ∃ new, p.tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst.as_ref after.entries = ok new ∧
      ∀ (slot : Usize) (e : sockets.TcpEntry), old.val[slot.val]? = some e →
        ∃ state, new.val[slot.val]? = some { tcpEntryTold slot events e with state }

/-- Each UDP entry that a handle names holds the last error of `items` for its row, on a device with packets of `mtu`
octets, or the one it held. -/
def UdpErrorsKept (mtu : Nat) (before after : p.UdpTable) (items : List PublicUdpHistoryItem) : Prop :=
  ∀ old, p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref before.entries = ok old →
    ∃ new, p.udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref after.entries = ok new ∧
      ∀ (slot : Usize) (e : sockets.UdpEntry), old.val[slot.val]? = some e → e.state = .Named →
        new.val[slot.val]? =
          some { e with error := (StackAccept.errorsOn mtu slot items).getLast?.orElse fun _ => e.error }

theorem entryReported_withState (entry : sockets.TcpEntry) (state : sockets.Use) (socket report) :
    StackEffect.entryReported { entry with state } socket report =
      { StackEffect.entryReported entry socket report with state } := by
  unfold StackEffect.entryReported
  split
  · cases report <;> rfl
  · rfl

theorem tcpEntryTold_state (slot : Usize) (events : List TcpLayerTopJoin.LayerEvSettle) (entry : sockets.TcpEntry)
    (state : sockets.Use) :
    tcpEntryTold slot events { entry with state } = { tcpEntryTold slot events entry with state } := by
  induction events generalizing entry with
  | nil => rfl
  | cons event rest ih =>
    refine Eq.trans (congrArg (tcpEntryTold slot rest) ?_) (ih _)
    dsimp only
    split <;> first | rfl | (split <;> first | exact entryReported_withState .. | rfl)

theorem tcpEntryTold_append (slot : Usize) (one two : List TcpLayerTopJoin.LayerEvSettle) (entry : sockets.TcpEntry) :
    tcpEntryTold slot (one ++ two) entry = tcpEntryTold slot two (tcpEntryTold slot one entry) :=
  List.foldl_append ..

theorem errorsOn_append (mtu : Nat) (slot : Usize) (one two : List PublicUdpHistoryItem) :
    StackAccept.errorsOn mtu slot (one ++ two) = StackAccept.errorsOn mtu slot one ++ StackAccept.errorsOn mtu slot two :=
  List.filterMap_append ..

theorem TcpReportsKept.of_entries {before after : p.TcpTable} {events : List TcpLayerTopJoin.LayerEvSettle}
    (same : after.entries = before.entries) (none_ : events = [] := by rfl) : TcpReportsKept before after events := by
  subst none_
  exact fun old read => ⟨old, by rw [same]; exact read, fun _ e here => ⟨e.state, here⟩⟩

theorem UdpErrorsKept.of_entries {mtu : Nat} {before after : p.UdpTable} {items : List PublicUdpHistoryItem}
    (same : after.entries = before.entries) (silent : ∀ slot, StackAccept.errorsOn mtu slot items = []) :
    UdpErrorsKept mtu before after items :=
  fun old read => ⟨old, by rw [same]; exact read, fun slot e here _ => by rw [silent]; exact here⟩

/-- Events without a report say nothing of an entry. -/
theorem TcpReportsKept.silent {before after : p.TcpTable} {events : List TcpLayerTopJoin.LayerEvSettle}
    (kept : TcpReportsKept before after [])
    (none_ : ∀ slot e, tcpEntryTold slot events e = e) : TcpReportsKept before after events := fun old read =>
  let ⟨new, readNew, each⟩ := kept old read
  ⟨new, readNew, fun slot e here => by rw [none_]; exact each slot e here⟩

theorem TcpReportsKept.trans {a b c : p.TcpTable} {one two : List TcpLayerTopJoin.LayerEvSettle}
    (first : TcpReportsKept a b one) (second : TcpReportsKept b c two) : TcpReportsKept a c (one ++ two) := by
  intro old read
  obtain ⟨mid, readMid, each⟩ := first old read
  obtain ⟨new, readNew, next⟩ := second mid readMid
  refine ⟨new, readNew, fun slot e here => ?_⟩
  obtain ⟨_, here⟩ := each slot e here
  obtain ⟨last, here⟩ := next slot _ here
  exact ⟨last, by simp only [here, tcpEntryTold_state, tcpEntryTold_append]⟩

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
