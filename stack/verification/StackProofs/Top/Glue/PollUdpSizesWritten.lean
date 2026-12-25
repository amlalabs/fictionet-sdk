import StackProofs.Top.Glue.PollStackSizesCopied
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupState
import StackProofs.Top.Glue.SocketUdpNotes

/-! # UDP's payload sizes are the last ones its run wrote

Two events of the run write settings, and every other one leaves them. So the sizes UDP holds change only where the
run writes others. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp
open UdpLayerSim UdpLayerTop Machines

set_option autoImplicit false

namespace StackGlue.Poll

/-- A call of the program leaves UDP's report slot and its payload sizes. -/
abbrev UdpCallKept {UM U P Rows Addr : Type} (before after : Udp UM U P Rows Addr) : Prop :=
  after.send_error = before.send_error ∧ after.send_error_at = before.send_error_at ∧ udpSizes after = udpSizes before

/-- The settings an event of UDP's run writes. -/
def writtenSettings : RetainedUdpEvent → Option UdpLiveCfg
  | .refresh live | .configured (.configure live) => some live
  | _ => none

/-- Where `events` write settings, the last ones have the payload sizes of `mtu`. -/
def SizesWritten (mtu : Nat) (events : List RetainedUdpEvent) : Prop :=
  ∀ live ∈ (events.filterMap writtenSettings).getLast?, PayloadsAt mtu (live.z4, live.z6)

theorem SizesWritten.none {mtu : Nat} {events : List RetainedUdpEvent}
    (unset : events.filterMap writtenSettings = []) : SizesWritten mtu events := by
  intro _ here
  rw [unset] at here
  cases here

theorem SizesWritten.append {mtu : Nat} {first next : List RetainedUdpEvent} (before : SizesWritten mtu first)
    (after : SizesWritten mtu next) : SizesWritten mtu (first ++ next) := by
  intro live here
  rw [List.filterMap_append, List.getLast?_append] at here
  cases last : (next.filterMap writtenSettings).getLast? with
  | none => rw [last, Option.none_or] at here; exact before live here
  | some _ => rw [last, Option.some_or] at here; exact after live (last.trans here)

/-- The reports a pull refills the slot with write no settings. -/
theorem publicSourceRefillEvents_unset (drops : List PublicSourceDrop) :
    (publicSourceRefillEvents drops).filterMap writtenSettings = [] := by
  unfold publicSourceRefillEvents
  induction drops with
  | nil => rfl
  | cons _ _ ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih]
    split <;> rfl

theorem live_of_runs {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {log : List RetainedUdpEvent} {q : RunWithConfig}
    (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) log q) :
    q.live = (log.filterMap writtenSettings).getLast? := by
  induction run with
  | nil start => rw [start.2]; rfl
  | @snoc _ q q' e _ step ih =>
    cases e with
    | refresh live => rw [show q' = _ from step]; simp [writtenSettings]
    | configured e =>
      cases e with
      | configure live => rw [show q' = _ from step]; simp [writtenSettings]
      | pull e =>
        cases e with
        | base e => simpa [writtenSettings] using step.1.trans ih
        | reportPull _ => rw [show q' = q from step]; simpa [writtenSettings] using ih
    | retainedSend | retainedRefuse => simpa [writtenSettings] using step.1.trans ih

section Sizes

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
  {n : Usize} {u u' : Udp UM U P Rows Addr} {log events : List RetainedUdpEvent}
  {h h' : List PublicUdpHistoryItem} {q q' : RunWithConfig} {tagged tagged' : List (Usize × Udp.Host.PendingSend)}
  {entries entries' : List PublicSourceEntry} {lookups lookups' : ColdWildcardLookups}
  {refusal refusal' : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}

theorem PublicSourceState.sizes (st : PublicSourceState mem c₀ facts₀ n u log h q tagged entries lookups refusal) :
    let c := cfgWithLive c₀ (log.filterMap writtenSettings).getLast?
    udpSizes u = (c.z4, c.z6) := by
  rw [← live_of_runs st.run]
  exact Prod.ext st.body.config.size4_max st.body.config.size6_max

/-- UDP keeps the sizes of `mtu` over events that write no others. -/
theorem PublicSourceState.sizes_kept (st : PublicSourceState mem c₀ facts₀ n u log h q tagged entries lookups refusal)
    (after : PublicSourceState mem c₀ facts₀ n u' (log ++ events) h' q' tagged' entries' lookups' refusal')
    {mtu : Nat} (written : SizesWritten mtu events) (was : PayloadsAt mtu (udpSizes u)) :
    PayloadsAt mtu (udpSizes u') := by
  rw [after.sizes, List.filterMap_append, List.getLast?_append]
  cases last : (events.filterMap writtenSettings).getLast? with
  | none => rw [Option.none_or, ← st.sizes]; exact was
  | some live => rw [Option.some_or]; exact written live last

end Sizes

#print axioms PublicSourceState.sizes
#print axioms PublicSourceState.sizes_kept

end StackGlue.Poll
