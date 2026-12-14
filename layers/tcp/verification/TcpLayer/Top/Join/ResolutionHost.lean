import TcpLayer.Top.Join.ResolutionHost.Calls
import TcpLayer.Top.Join.ResolutionHost.HostOpenActive
import TcpLayer.Effect.Tcp.HostCall
import RfcFormTcpInPlace

/-! # The public host call keeps the resolution waiters

A taken OPEN clears the reused row's token. SEND carries the waiters
through the caller's write into the send room and the native call. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

private theorem step_clock_rows {s s1 : Tcp M Bf Rn Rw Ow} {now t : U64}
    (run : Tcp.step_clock mem s now = ok (t, s1)) : s1.rows = s.rows := by
  rw [TcpLayerStepClock.step_clock_ite] at run
  split at run <;> (obtain ⟨-, rfl⟩ := Library.ok_pair_inj run; rfl)

theorem host_call_waiter_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
    {c : fictionet_interface_streams.tcp.TcpHostCall}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_call mem s now c = ok (x, s')) :
    WaiterKept mem s s' := by
  rw [TcpEffect.Tcp.host_call_eq] at run
  obtain ⟨⟨now1, s1⟩, clock, run⟩ := Library.bind_ok_inv run
  simp only [uncurry_apply_pair] at run
  have first : WaiterKept mem s s1 := .of_rows (step_clock_rows clock)
  cases c <;> dsimp only at run
  case OpenActive => exact first.trans (waiter_host_open_active laws run)
  case OpenPassive => exact first.trans (waiter_host_open_passive laws run)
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

theorem in_place_call_waiter_kept (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer × List U8}
    (call : TcpProtoSpec.HostCalls.inPlaceCall mem before now q = ok (answer, after)) :
    WaiterKept mem before after := by
  obtain ⟨c, data⟩ := q
  unfold TcpProtoSpec.HostCalls.inPlaceCall at call
  cases c <;> dsimp only at call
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
  case ReceiveRead =>
    obtain ⟨_, _, call⟩ := Library.bind_ok_inv call
    obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj call
    exact host_call_waiter_kept laws hostRun
  all_goals
    obtain ⟨⟨_, s2⟩, hostRun, call⟩ := Library.bind_ok_inv call
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj call
    exact host_call_waiter_kept laws hostRun

theorem in_place_call_waiters_accounted (laws : TcpStorageLaws mem) {before after : Tcp M Bf Rn Rw Ow}
    {now : U64} {q : fictionet_interface_streams.tcp.TcpHostCall × Slice U8}
    {answer : fictionet_interface_streams.tcp.TcpHostAnswer × List U8} {waits : Nat → Option Nat}
    (accounted : WaitersAccounted (mem := mem) before waits)
    (call : TcpProtoSpec.HostCalls.inPlaceCall mem before now q = ok (answer, after)) :
    WaitersAccounted (mem := mem) after waits :=
  accounted.of_waiterKept (in_place_call_waiter_kept laws call)

#print axioms in_place_call_waiters_accounted

end TcpLayerTopJoin
