import TcpLayer.Effect.Tcp.SetDeviceMtu
import TcpLayer.Lemmas.DeviceMtu.Calls
import TcpLayer.Top.Calls.RefitAnyMtu
import TcpLayer.Top.Join.SettleWith

/-! # TCP's calls at any device MTU

Only an active open reads the device MTU. Every other call here answers the same after `Tcp::set_device_mtu`, whatever
MTU that sets, and leaves that MTU. Nothing is said of an active open at another MTU. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open fictionet_interface_streams.tcp (TcpHostAnswer TcpHostCall)
open TcpLayerMtu TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M B R W O α : Type} {mem : memory.Memory M B R W O} {host next : Tcp M B R W O} {mtu : U32}

variable (mem) in
/-- Setting the device MTU and then making the call is making the call and then setting it. -/
def AnyMtu (call : Tcp M B R W O → Result (α × Tcp M B R W O)) : Prop :=
  ∀ (host : Tcp M B R W O) (mtu : U32),
    (do let host' ← Tcp.set_device_mtu mem host mtu; call host' : Result (α × Tcp M B R W O)) =
      (do let (answer, next) ← call host
          let next' ← Tcp.set_device_mtu mem next mtu
          ok (answer, next'))

/-- The call answers the same where the MTU was set. -/
theorem AnyMtu.ran {call : Tcp M B R W O → Result (α × Tcp M B R W O)} (any : AnyMtu mem call) {there : Tcp M B R W O}
    (set : Tcp.set_device_mtu mem host mtu = ok there) {answer : α} (run : call host = ok (answer, next)) :
    ∃ last, call there = ok (answer, last) := by
  have same := any host mtu
  rw [set, run, bind_ok, bind_ok, uncurry_apply_pair, TcpEffect.Tcp.set_device_mtu_eq, bind_ok] at same
  exact ⟨_, same⟩

/-- A host that has the MTU has it after the call. -/
theorem AnyMtu.keeps {call : Tcp M B R W O → Result (α × Tcp M B R W O)} {answer : α} (any : AnyMtu mem call)
    (has : Tcp.set_device_mtu mem host mtu = ok host) (ran : call host = ok (answer, next)) :
    Tcp.set_device_mtu mem next mtu = ok next := by
  have same := any host mtu
  rw [has, bind_ok, ran, bind_ok, uncurry_apply_pair] at same
  obtain ⟨_, set, same⟩ := Library.bind_ok_inv same.symm
  rwa [(Library.ok_pair_inj same).2] at set

private theorem any_of_ignores {call : Tcp M B R W O → Result (α × Tcp M B R W O)} (ignores : IgnoresMtu call) :
    AnyMtu mem call := by
  intro host mtu
  simp only [TcpEffect.Tcp.set_device_mtu_eq, bind_ok]
  exact ignores host mtu

/-- Every host call but an active open. -/
theorem host_call_any_mtu (now : U64) (call : TcpHostCall)
    (passive : ∀ row here port there remote, call ≠ .OpenActive row here port there remote) :
    AnyMtu mem fun host => Tcp.host_call mem host now call :=
  any_of_ignores (host_call_ignores_mtu now call passive)

theorem close_at_any_mtu (now : U64) (at_ : Usize) : AnyMtu mem fun host => stream.Tcp.close_at mem host now at_ :=
  any_of_ignores (close_at_ignores_mtu now at_)

theorem abort_at_any_mtu (now : U64) (at_ : Usize) : AnyMtu mem fun host => stream.Tcp.abort_at mem host now at_ :=
  any_of_ignores (abort_at_ignores_mtu now at_)

theorem pull_any_mtu (now : U64) : AnyMtu mem fun host =>
    Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32LeadingSendRefusalTuple.pull
      mem host now :=
  any_of_ignores (pull_ignores_mtu now)

/-- Settling a row, with the memory brought for it. -/
theorem settleWith_any_mtu {memoryOf : TcpProtoSpec.HostCalls.RowPlaces → Option (memory.RowMemory B R)}
    (at_ : Usize) (sizes : Option TcpProtoSpec.HostCalls.RowPlaces) :
    AnyMtu mem fun host => settleWith mem memoryOf host at_ sizes := by
  have settle := settle_ignores_mtu (mem := mem) at_
  refine any_of_ignores ?_
  cases sizes with
  | none => exact settle
  | some sizes =>
    cases brought : memoryOf sizes with
    | none => simpa only [settleWith, brought] using settle
    | some replacement =>
      simp only [settleWith, brought]
      intro host mtu
      exact refit_any_mtu (settle · mtu)

/-- The layers below may take what waits again. TCP gives no answer to that. -/
theorem unblocked_any_mtu (host : Tcp M B R W O) (mtu : U32) :
    (do let host' ← Tcp.set_device_mtu mem host mtu
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem host' : Result (Tcp M B R W O)) =
      (do let next ← Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.unblocked mem host
          Tcp.set_device_mtu mem next mtu : Result (Tcp M B R W O)) := by
  simp only [TcpEffect.Tcp.set_device_mtu_eq, bind_ok]
  exact unblocked_at host mtu

/-- A host call leaves the device MTU that the host has. An active open reads it and leaves it too. -/
theorem host_call_keeps_mtu {now : U64} {call : TcpHostCall} {answer : TcpHostAnswer}
    (has : Tcp.set_device_mtu mem host mtu = ok host) (ran : Tcp.host_call mem host now call = ok (answer, next)) :
    Tcp.set_device_mtu mem next mtu = ok next := by
  have is : mtu = host.device_mtu :=
    congrArg (·.device_mtu) (Library.ok_inj ((TcpEffect.Tcp.set_device_mtu_eq mem host mtu).symm.trans has))
  rw [TcpEffect.Tcp.set_device_mtu_eq, is, ← TcpLayerMtu.host_call_keeps_mtu ran]

end TcpTop
