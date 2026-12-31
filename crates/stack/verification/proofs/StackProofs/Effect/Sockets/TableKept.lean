import FictionetStack.Groups.sockets_ListenEndpoint
import StackProofs.Acceptance.TcpTableMemory
import TcpLayer.Top.Wake.IdleCalls

/-! # What a call that is not a poll leaves of the TCP table

`MarksKept s t`: the table `t` has the clock of `s`, and the marks `touched` and `pending` where `s` has them.

`TableKept tcp s t`: the table `t` a call left of `s` keeps these (`MarksKept`). Either TCP is asked at the next poll
(`due_at` is 0), or it is asked when it was going to be, and its host is idle until every wake it was idle until
(`TcpTop.IdleUntil`).

`OpenKept tcp s`: what an OPEN inside a call leaves. A refused one keeps the table. After one that names a
connection only the clock and the marks are known: the caller marks the table then (`finish_open`). -/

open Aeneas Aeneas.Std fictionet_core fictionet_stack
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackEffect.Kept

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {s t u : sockets.tcp.TcpSockets TM TE B G C O}

local notation "mem(" tcp ")" => sockets.TcpMemory.fictionet_layer_tcpmemoryMemoryInst tcp

/-- The clock is the same, and no mark is taken back. -/
def MarksKept (s t : sockets.tcp.TcpSockets TM TE B G C O) : Prop :=
  t.now = s.now ∧ (t.touched = false → s.touched = false) ∧ (t.pending = false → s.pending = false)

theorem MarksKept.refl (s : sockets.tcp.TcpSockets TM TE B G C O) : MarksKept s s := ⟨rfl, id, id⟩

theorem MarksKept.trans (first : MarksKept s t) (second : MarksKept t u) : MarksKept s u :=
  ⟨second.1.trans first.1, first.2.1 ∘ second.2.1, first.2.2 ∘ second.2.2⟩

/-- A step that sets `touched`. -/
theorem MarksKept.of_touched {was : Bool} (kept : MarksKept s { t with touched := was }) (set : t.touched = true) :
    MarksKept s t := ⟨kept.1, fun off => (by rw [set] at off; cases off), kept.2.2⟩

/-- A step that sets `pending`. -/
theorem MarksKept.of_pending {was : Bool} (kept : MarksKept s { t with pending := was }) (set : t.pending = true) :
    MarksKept s t := ⟨kept.1, kept.2.1, fun off => (by rw [set] at off; cases off)⟩

/-- The table keeps its clock and its marks, and is due at once or as it was with a host as idle as it was. -/
def TableKept (tcp : sockets.TcpMemory TM TE B G C O) (s t : sockets.tcp.TcpSockets TM TE B G C O) : Prop :=
  MarksKept s t ∧ (t.due_at = 0#u64 ∨ t.due_at = s.due_at ∧
    (TcpLayerTopInv.TcpStorageLaws mem(tcp) → TcpMemoryLaws tcp → ∀ wake,
      TcpTop.IdleUntil mem(tcp) s.host wake →
      TcpTop.IdleUntil mem(tcp) t.host wake))

theorem TableKept.marks (kept : TableKept tcp s t) : MarksKept s t := kept.1

theorem TableKept.clock (kept : TableKept tcp s t) : t.now = s.now := kept.1.1

/-- A table TCP is asked of at the next poll. -/
theorem TableKept.due (marks : MarksKept s t) (marked : t.due_at = 0#u64) : TableKept tcp s t := ⟨marks, .inl marked⟩

theorem TableKept.refl (s : sockets.tcp.TcpSockets TM TE B G C O) : TableKept tcp s s :=
  ⟨.refl s, .inr ⟨rfl, fun _ _ _ => id⟩⟩

/-- One more step of the host that keeps it idle. -/
theorem TableKept.host (kept : TableKept tcp s t) {host : fictionet_layer_tcp.Tcp TM B G C O}
    (step : TcpLayerTopInv.TcpStorageLaws mem(tcp) → TcpMemoryLaws tcp → ∀ {wake},
      TcpTop.IdleUntil mem(tcp) t.host wake → TcpTop.IdleUntil mem(tcp) host wake) :
    TableKept tcp s { t with host } :=
  ⟨kept.1, kept.2.imp_right fun ⟨due, idle⟩ => ⟨due, fun laws memory _ was => step laws memory (idle laws memory _ was)⟩⟩

/-- An OPEN: a host that is idle and refuses it stays idle. -/
def QuietRefusal (tcp : sockets.TcpMemory TM TE B G C O) (call : fictionet_interface_streams.tcp.TcpHostCall) : Prop :=
  ∀ {host next answer now wake}, TcpLayerTopInv.TcpStorageLaws mem(tcp) →
    TcpTop.IdleUntil mem(tcp) host wake →
    fictionet_layer_tcp.Tcp.host_call mem(tcp) host now call = Result.ok (answer, next) →
    (∀ who, answer ≠ .Named who) → TcpTop.IdleUntil mem(tcp) next wake

/-- What an OPEN inside a call leaves of the table. -/
def OpenKept {Why : Type} (tcp : sockets.TcpMemory TM TE B G C O) (s : sockets.tcp.TcpSockets TM TE B G C O) :
    core.result.Result fictionet_interface_streams.tcp.TcpName Why × sockets.tcp.TcpSockets TM TE B G C O → Prop
  | (.Ok _, t) => MarksKept s t
  | (.Err _, t) => TableKept tcp s t

end StackEffect.Kept
