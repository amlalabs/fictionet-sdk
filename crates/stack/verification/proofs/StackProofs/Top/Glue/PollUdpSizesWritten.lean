import StackProofs.Top.Glue.PollPublicUdpRoomLifetimeState
import StackProofs.Top.Glue.PollStackSizesCopied
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupState
import StackProofs.Top.Glue.SocketUdpNotes

/-! # UDP's payload sizes are the last ones its run wrote

Two events of the run write them, and every other one leaves them. So the sizes UDP holds change only where the
run writes others. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines

set_option autoImplicit false

namespace StackGlue.Poll

/-- A call of the program leaves UDP's report slot and its payload sizes. -/
abbrev UdpCallKept {UM UE U P Rows Addr : Type} (before after : sockets.udp.UdpSockets UM UE U P Rows Addr) : Prop :=
  after.udp.send_error = before.udp.send_error ∧ after.udp.send_error_at = before.udp.send_error_at ∧
    udpSizes after.udp = udpSizes before.udp

/-- The payload sizes an event of UDP's run writes. -/
def writtenSizes : RetainedUdpEvent → Option (Usize × Usize)
  | .refresh live | .configured (.configure live) => some (live.z4, live.z6)
  | _ => none

/-- Where `events` write payload sizes, the last ones are those of `mtu`. -/
def SizesWritten (mtu : Nat) (events : List RetainedUdpEvent) : Prop :=
  ∀ sizes ∈ (events.filterMap writtenSizes).getLast?, PayloadsAt mtu sizes

theorem SizesWritten.none {mtu : Nat} {events : List RetainedUdpEvent}
    (unset : events.filterMap writtenSizes = []) : SizesWritten mtu events := by
  intro _ here
  rw [unset] at here
  cases here

theorem SizesWritten.append {mtu : Nat} {first next : List RetainedUdpEvent} (before : SizesWritten mtu first)
    (after : SizesWritten mtu next) : SizesWritten mtu (first ++ next) := by
  intro sizes here
  rw [List.filterMap_append, List.getLast?_append] at here
  cases last : (next.filterMap writtenSizes).getLast? with
  | none => rw [last, Option.none_or] at here; exact before sizes here
  | some _ => rw [last, Option.some_or] at here; exact after sizes (last.trans here)

/-- The report of a datagram whose lookup failed writes no sizes. -/
theorem PublicSourceLost.events_unset (lost : PublicSourceLost) : lost.events.filterMap writtenSizes = [] := by
  cases lost <;> rfl

theorem sizes_of_runs {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {log : List RetainedUdpEvent} {q : RunWithConfig}
    (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) log q) :
    ((cfgWithLive c₀ q.live).z4, (cfgWithLive c₀ q.live).z6) =
      (log.filterMap writtenSizes).getLast?.getD (c₀.z4, c₀.z6) := by
  induction run with
  | nil start => rw [start.2]; rfl
  | @snoc _ q q' e _ step ih =>
    cases e with
    | refresh live => rw [show q' = _ from step]; simp [writtenSizes, cfgWithLive]
    | configured e =>
      cases e with
      | configure live => rw [show q' = _ from step]; simp [writtenSizes, cfgWithLive]
      | grow => rw [show q' = _ from step]; exact ih.trans (by simp [writtenSizes])
      | refit =>
        obtain ⟨_, _, rfl⟩ := step
        exact ih.trans (by simp [writtenSizes])
      | pull e =>
        cases e with
        | base e => rw [step.1]; simpa [writtenSizes] using ih
        | reportPull _ => rw [show q' = q from step]; simpa [writtenSizes] using ih
    | retainedSend | retainedRefuse => rw [step.1]; simpa [writtenSizes] using ih

section Sizes

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
  {n : Usize} {u u' : Udp UM U P Rows Addr} {log events : List RetainedUdpEvent}
  {h h' : List PublicUdpHistoryItem} {q q' : RunWithConfig} {tagged tagged' : List (Usize × Udp.Host.PendingSend)}
  {entries entries' : List PublicSourceEntry}
  {refusal refusal' : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}

theorem PublicSourceState.sizes (st : PublicSourceState mem c₀ facts₀ n u log h q tagged entries refusal) :
    udpSizes u = (log.filterMap writtenSizes).getLast?.getD (c₀.z4, c₀.z6) := by
  rw [← sizes_of_runs st.run]
  exact Prod.ext st.body.config.size4_max st.body.config.size6_max

/-- UDP keeps the sizes of `mtu` over events that write no others. -/
theorem PublicSourceState.sizes_kept (st : PublicSourceState mem c₀ facts₀ n u log h q tagged entries refusal)
    (after : PublicSourceState mem c₀ facts₀ n u' (log ++ events) h' q' tagged' entries' refusal')
    {mtu : Nat} (written : SizesWritten mtu events) (was : PayloadsAt mtu (udpSizes u)) :
    PayloadsAt mtu (udpSizes u') := by
  rw [after.sizes, List.filterMap_append, List.getLast?_append]
  cases last : (events.filterMap writtenSizes).getLast? with
  | none => rw [Option.none_or, ← st.sizes]; exact was
  | some sizes => rw [Option.some_or]; exact written sizes last

end Sizes

#print axioms PublicSourceState.sizes
#print axioms PublicSourceState.sizes_kept

end StackGlue.Poll
