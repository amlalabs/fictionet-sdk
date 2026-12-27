import StackProofs.Acceptance.Program
import StackProofs.Effect.Sockets.TcpPullReports

/-! # What the entry of a TCP socket holds after TCP's reports

The reports TCP hands up are kept in the entry of their row, in order: the last ICMP message on the connection of the
socket, and the octets abandoned on it. A program reads them there later (`take_icmp_error`, `take_abandoned`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect (entryReported)

set_option autoImplicit false

namespace StackGlue.Poll

/-- The entry of the row `slot` after TCP handed up `events`: each report on the connection it opened is kept in it. -/
def tcpEntryTold (slot : Usize) (events : List TcpLayerTopJoin.LayerEvSettle) (entry : sockets.TcpEntry) :
    sockets.TcpEntry :=
  events.foldl (fun e event => match event with
    | .up (.record (.Report told)) | .up (.answer (.inr (.inr (.Up (.Report told))))) =>
      if told.name.row = slot then entryReported e told.name told.report else e
    | _ => e) entry

theorem tcpEntryTold_append (slot : Usize) (one two : List TcpLayerTopJoin.LayerEvSettle) (entry : sockets.TcpEntry) :
    tcpEntryTold slot (one ++ two) entry = tcpEntryTold slot two (tcpEntryTold slot one entry) :=
  List.foldl_append ..

theorem entryReported_keeps (e : sockets.TcpEntry) (socketName : fictionet_interface_streams.tcp.TcpName)
    (report : fictionet_interface_streams.tcp.TcpReport) :
    ∃ icmp abandoned, entryReported e socketName report = { e with icmp, abandoned } := by
  unfold entryReported
  split
  · cases report <;> exact ⟨_, _, rfl⟩
  · exact ⟨_, _, rfl⟩

/-- Reports change the ICMP message and the octets abandoned, and nothing else of an entry. -/
theorem tcpEntryTold_keeps (slot : Usize) (events : List TcpLayerTopJoin.LayerEvSettle) (entry : sockets.TcpEntry) :
    ∃ icmp abandoned, tcpEntryTold slot events entry = { entry with icmp, abandoned } := by
  induction events generalizing entry with
  | nil => exact ⟨_, _, rfl⟩
  | cons event rest ih =>
    obtain ⟨_, _, first⟩ : ∃ icmp abandoned, tcpEntryTold slot [event] entry = { entry with icmp, abandoned } := by
      simp only [tcpEntryTold, List.foldl_cons, List.foldl_nil]
      split <;> first | exact ⟨_, _, rfl⟩ | (split <;> first | exact entryReported_keeps .. | exact ⟨_, _, rfl⟩)
    obtain ⟨_, _, last⟩ := ih (tcpEntryTold slot [event] entry)
    exact ⟨_, _, last.trans (by rw [first])⟩

/-- An entry without a connection takes no report. -/
theorem tcpEntryTold_unopened {slot : Usize} {e : sockets.TcpEntry} (unopened : e.opened = none)
    (events : List TcpLayerTopJoin.LayerEvSettle) : tcpEntryTold slot events e = e := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    refine Eq.trans (congrArg (tcpEntryTold slot rest) ?_) ih
    dsimp only
    split <;> simp [entryReported, unopened]

open Classical in
/-- What one report adds to an entry. -/
private theorem entryReported_adds {slot : Usize} {generation : U64} {e : sockets.TcpEntry}
    (opened : e.opened = some generation) (told : fictionet_interface_streams.tcp.TcpRowReport) :
    let e' := if told.name.row = slot then entryReported e told.name told.report else e
    let reports := if told.name = ⟨slot, generation⟩ then [told.report] else []
    e'.icmp = ((reports.filterMap StackAccept.icmpOf).getLast?).orElse (fun _ => e.icmp) ∧
      e'.abandoned.val = min (e.abandoned.val + (reports.map StackAccept.abandonedOf).sum) U64.max := by
  have small : e.abandoned.val ≤ U64.max := by scalar_tac
  obtain ⟨⟨row, number⟩, report⟩ := told
  have turned : generation = number ↔ number = generation := eq_comm
  by_cases at_ : row = slot <;> by_cases same_ : number = generation <;>
    simp only [at_, same_, turned, entryReported, opened, Option.some.injEq, fictionet_interface_streams.tcp.TcpName.mk.injEq,
      and_true, and_false, and_self, ↓reduceIte] <;>
    first
    | exact ⟨rfl, by simp [small]⟩
    | cases report <;>
        simp [StackAccept.icmpOf, StackAccept.abandonedOf, core.num.U64.saturating_add_val_eq, small, Nat.min_comm]

/-- An entry takes the reports on its connection: the last ICMP message, and the sum of the octets abandoned. -/
theorem tcpEntryTold_reports {slot : Usize} {generation : U64} {e : sockets.TcpEntry}
    (opened : e.opened = some generation) (events : List TcpLayerTopJoin.LayerEvSettle) :
    let reports := StackAccept.reportsOn ⟨slot, generation⟩ events
    (tcpEntryTold slot events e).icmp = ((reports.filterMap StackAccept.icmpOf).getLast?).orElse (fun _ => e.icmp) ∧
    (tcpEntryTold slot events e).abandoned.val =
      min (e.abandoned.val + (reports.map StackAccept.abandonedOf).sum) U64.max := by
  induction events generalizing e with
  | nil => exact ⟨rfl, (Nat.min_eq_left (show e.abandoned.val ≤ U64.max by scalar_tac)).symm⟩
  | cons event rest ih =>
    obtain ⟨icmp, abandoned⟩ : let reports := StackAccept.reportsOn ⟨slot, generation⟩ [event]
        (tcpEntryTold slot [event] e).icmp =
            ((reports.filterMap StackAccept.icmpOf).getLast?).orElse (fun _ => e.icmp) ∧
          (tcpEntryTold slot [event] e).abandoned.val =
            min (e.abandoned.val + (reports.map StackAccept.abandonedOf).sum) U64.max := by
      have none_ : e.abandoned.val = min (e.abandoned.val + 0) U64.max :=
        (Nat.min_eq_left (show e.abandoned.val ≤ U64.max by scalar_tac)).symm
      simp only [tcpEntryTold, StackAccept.reportsOn, List.foldl_cons, List.foldl_nil, List.filterMap_cons,
        List.filterMap_nil]
      split <;> first
        | (rename fictionet_interface_streams.tcp.TcpRowReport => told
           have adds := entryReported_adds (slot := slot) opened told
           by_cases own : told.name = ⟨slot, generation⟩ <;> simpa only [own, ↓reduceIte] using adds)
        | (split <;> simp_all)
    obtain ⟨_, _, kept⟩ := tcpEntryTold_keeps slot [event] e
    have last := ih (e := tcpEntryTold slot [event] e) (by rw [kept]; exact opened)
    rw [← List.singleton_append, tcpEntryTold_append, last.1, last.2, icmp, abandoned]
    have both : StackAccept.reportsOn ⟨slot, generation⟩ ([event] ++ rest) =
        StackAccept.reportsOn ⟨slot, generation⟩ [event] ++ StackAccept.reportsOn ⟨slot, generation⟩ rest :=
      List.filterMap_append ..
    simp only [both, List.filterMap_append, List.map_append, List.sum_append, List.getLast?_append]
    refine ⟨?_, by omega⟩
    cases ((StackAccept.reportsOn ⟨slot, generation⟩ rest).filterMap StackAccept.icmpOf).getLast? <;> rfl

#print axioms tcpEntryTold_keeps
#print axioms tcpEntryTold_unopened
#print axioms tcpEntryTold_reports

end StackGlue.Poll
