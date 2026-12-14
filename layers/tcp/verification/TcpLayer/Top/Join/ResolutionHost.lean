import TcpLayer.Top.Join.ResolutionHost.Calls
import TcpLayer.Top.Join.ResolutionHost.HostOpenActive
import TcpLayer.Effect.Tcp.HostCall
import RfcFormTcpInPlace

/-! # The public host call and the resolution waiters

`TcpProtoSpec.HostCalls.inPlaceCall` (the stack's `tcpHostApiOn … .call`)
keeps `WaitersAccounted` across every call that does not name a new
connection: SEND (with the caller's write into the send room), RECEIVE (the
read of the ready octets changes nothing), CLOSE, release, ABORT, SET,
STATUS, and every refused OPEN. Each row these calls write back keeps its
generation and resolution marker.

A taken OPEN is different (`in_place_call_opened`): native
`Conn::open_active_with_mtu` and `Conn::open_passive`
(`layers/tcp/src/user.rs`) move the row to the new generation and do not clear
`incarnation.wait_v6`, so a CLOSED row that still holds the marker of its last
connection carries it into the new one under a record the resolution log never
named (`in_place_call_opened_unaccounted`). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- `OpenedAt` read through a step that kept every row. -/
theorem OpenedAt.of_rows {s s1 s' : Tcp M Bf Rn Rw Ow} {nm : fictionet_interface_streams.tcp.TcpName}
    (same : s1.rows = s.rows) (opened : OpenedAt mem s1 s' nm) : OpenedAt mem s s' nm := by
  intro old present
  apply opened old
  simpa only [SlotSome, same] using present

private theorem step_clock_rows {s s1 : Tcp M Bf Rn Rw Ow} {now t : U64}
    (run : Tcp.step_clock mem s now = ok (t, s1)) : s1.rows = s.rows := by
  rw [TcpLayerStepClock.step_clock_ite] at run
  split at run <;> (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; rfl)

/-- A host call that is no OPEN, or answers no new name, keeps the waiters. -/
theorem host_call_waiter_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {c : fictionet_interface_streams.tcp.TcpHostCall}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now c = ok (x, s'))
    (quiet : (∀ nm, x ≠ .Named nm) ∨ ((∀ row la lp ra rp, c ≠ .OpenActive row la lp ra rp) ∧
      (∀ row port bound, c ≠ .OpenPassive row port bound))) :
    WaiterKept mem s s' := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have first : WaiterKept mem s s1 := .of_rows (step_clock_rows clock)
  cases c <;> dsimp only at run
  case OpenActive =>
    rcases quiet with other | ⟨notOpen, _⟩
    · exact first.trans ((waiter_host_open_active laws run).1 other)
    · exact (notOpen _ _ _ _ _ rfl).elim
  case OpenPassive =>
    rcases quiet with other | ⟨_, notOpen⟩
    · exact first.trans ((waiter_host_open_passive laws run).1 other)
    · exact (notOpen _ _ _ rfl).elim
  case SendWritten => exact first.trans (waiterKept_host_send laws run)
  case ReceiveRead => exact first.trans (waiterKept_host_receive laws run)
  case Close => exact first.trans (waiterKept_host_close laws run)
  case Release => exact first.trans (waiterKept_host_release laws run)
  case Abort => exact first.trans (waiterKept_host_abort laws run)
  case Status =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj run
    exact first
  case Set => exact first.trans (waiterKept_host_set laws run)

/-- A taken OPEN names its row in a new generation with the marker it had. -/
theorem host_call_opened (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {c : fictionet_interface_streams.tcp.TcpHostCall}
    {nm : fictionet_interface_streams.tcp.TcpName}
    (run : Tcp.host_call mem s now c = ok (.Named nm, s'))
    (opening : (∃ row la lp ra rp, c = .OpenActive row la lp ra rp) ∨
      (∃ row port bound, c = .OpenPassive row port bound)) :
    OpenedAt mem s s' nm := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have rows := step_clock_rows clock
  rcases opening with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> dsimp only at run
  · exact ((waiter_host_open_active laws run).2 nm rfl).of_rows rows
  · exact ((waiter_host_open_passive laws run).2 nm rfl).of_rows rows

/-- The public host call with an answer that names no new connection, or
that is no OPEN, keeps the waiters: SEND writes its octets into the send
room first, RECEIVE reads the ready octets, then the host call. -/
theorem in_place_call_waiter_kept (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
    (call : TcpProtoSpec.HostCalls.inPlaceCall mem before now q = ok (answer, after))
    (quiet : (∀ nm, answer.1 ≠ .Named nm) ∨ ((∀ row la lp ra rp, q.1 ≠ .OpenActive row la lp ra rp) ∧
      (∀ row port bound, q.1 ≠ .OpenPassive row port bound))) :
    WaiterKept mem before after := by
  obtain ⟨c, data⟩ := q
  unfold TcpProtoSpec.HostCalls.inPlaceCall at call
  cases c <;> dsimp only at call quiet
  case SendWritten =>
    obtain ⟨⟨room, back⟩, roomRun, call⟩ := Library.bind_ok_inv call
    simp only [uncurry_apply_pair] at call
    obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj call
    have written := waiterKept_send_room laws roomRun
    refine WaiterKept.trans (b := match room with
      | none => back none
      | some (a, b) => back (some (TcpProtoSpec.HostCalls.writtenOver a data.val,
          TcpProtoSpec.HostCalls.writtenOver b (data.val.drop a.length)))) ?_ ?_
    · split <;> exact written _
    · exact host_call_waiter_kept laws hostRun
        (Or.inr ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩)
  case ReceiveRead =>
    obtain ⟨_, _, call⟩ := Library.bind_ok_inv call
    obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj call
    exact host_call_waiter_kept laws hostRun
      (Or.inr ⟨(fun _ _ _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩)
  all_goals
    obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj call
    exact host_call_waiter_kept laws hostRun quiet

/-- **The public host call keeps the resolution log's account of the
waiters** whenever it is no OPEN, or answers no new name. -/
theorem in_place_call_waiters_accounted (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer × List U8} {waits : Nat → Option Nat}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (call : TcpProtoSpec.HostCalls.inPlaceCall mem before now q = ok (answer, after))
    (quiet : (∀ nm, answer.1 ≠ .Named nm) ∨ ((∀ row la lp ra rp, q.1 ≠ .OpenActive row la lp ra rp) ∧
      (∀ row port bound, q.1 ≠ .OpenPassive row port bound))) :
    WaitersAccounted (mem := mem) after waits :=
  accounted.of_waiterKept (in_place_call_waiter_kept laws call quiet)

/-- A taken OPEN through the public host call names its row in the new
generation with the resolution marker the row had. -/
theorem in_place_call_opened (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
    {nm : fictionet_interface_streams.tcp.TcpName} {octets : List U8}
    (call : TcpProtoSpec.HostCalls.inPlaceCall mem before now q = ok ((.Named nm, octets), after))
    (opening : (∃ row la lp ra rp, q.1 = .OpenActive row la lp ra rp) ∨
      (∃ row port bound, q.1 = .OpenPassive row port bound)) :
    OpenedAt mem before after nm := by
  obtain ⟨c, data⟩ := q
  dsimp only at opening
  unfold TcpProtoSpec.HostCalls.inPlaceCall at call
  rcases opening with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> dsimp only at call <;>
  · obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨answered, rfl⟩ := Library.ok_pair_inj call
    obtain ⟨rfl, -⟩ := Prod.mk.inj answered
    exact host_call_opened laws hostRun (by simp)

/-- **A taken OPEN of a row that holds a resolution marker leaves it
unaccounted**: the row now holds the marker under the record the OPEN named,
and a resolution log that never named that record has no wait for it. -/
theorem in_place_call_opened_unaccounted (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
    {nm : fictionet_interface_streams.tcp.TcpName} {octets : List U8} {waits : Nat → Option Nat}
    {old : conn.Conn Bf Rn}
    (call : TcpProtoSpec.HostCalls.inPlaceCall mem before now q = ok ((.Named nm, octets), after))
    (opening : (∃ row la lp ra rp, q.1 = .OpenActive row la lp ra rp) ∨
      (∃ row port bound, q.1 = .OpenPassive row port bound))
    (present : SlotSome mem before nm.row old) (marked : old.incarnation.wait_v6 ≠ 0#u64)
    (unnamed : waits (TcpProtoSpec.HostCalls.tcpNameId nm) = none) :
    ¬ WaitersAccounted (mem := mem) after waits := by
  intro accounted
  obtain ⟨new, inAfter, token, gen⟩ := in_place_call_opened laws call opening old present
  have recorded := accounted nm.row new inAfter (token ▸ marked)
  have recordName : slotRecordId nm.row new = TcpProtoSpec.HostCalls.tcpNameId nm := by
    unfold slotRecordId
    rw [gen]
  rw [recordName, unnamed] at recorded
  cases recorded

#print axioms in_place_call_waiters_accounted
#print axioms in_place_call_opened_unaccounted

end TcpLayerTopJoin
