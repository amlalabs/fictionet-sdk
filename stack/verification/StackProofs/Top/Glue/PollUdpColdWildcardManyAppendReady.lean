import StackProofs.Top.Glue.PollUdpColdWildcardManyAppendReadyBody
import StackProofs.Top.Glue.PollPublicRoutedUdpReadySend

/-! # A successful public ordinary ready send next to any number of queued cold wildcards

`coldWildcardMany_append_ready_from_send_slice`: from the many-wildcard relation,
a successful public `UdpSockets.send_slice` of an ordinary ready packet gives the
relation on the returned sockets. The tracked wildcards, the pending local
refusal, and the wildcard log are the same; the ordinary run gains the one
enqueue event `nativeReadyTake`, whose step `nativeReadyTake_step` proves.

The event's part of the boundary history is the caller's (`OrdinaryReadyHistory`):
the public send is not a call of the UDP layer, and none is made up here. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The history items `hs` are exactly the boundary crossings of the enqueue
event, read after `h`. -/
structure OrdinaryReadyHistory (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (q : RunWithConfig)
    (packet : Udp.Host.PendingSend) (h hs : List UdpPullHistoryItem) : Prop where
  below : (retainedUdpForm facts₀ c₀).below (nativeReadyTake facts₀ c₀ q packet) =
    tookBelow udpPullReading h hs
  above : (retainedUdpForm facts₀ c₀).above (nativeReadyTake facts₀ c₀ q packet) =
    tookAbove udpPullReading h hs
  up : List.Forall₂ udpPullReading.up (ups hs)
    ((retainedUdpForm facts₀ c₀).up (nativeReadyTake facts₀ c₀ q packet))
  down : List.Forall₂ udpPullReading.down (downs hs)
    ((retainedUdpForm facts₀ c₀).down (nativeReadyTake facts₀ c₀ q packet))

/-- A history item that hands nothing up has no projected one either. -/
private theorem ups_project_one_nil (e : UdpPullHistoryItem) (none : ups [e] = []) :
    ups (projectUdpHistory [e]) = [] := by
  cases e with
  | up _ => simp at none
  | above asked => rcases asked with _ | _ | (_ | _) | _ <;> rfl
  | lost told => rcases told with _ | (_ | (_ | _ | _)) | _ <;> rfl
  | _ => rfl

private theorem ups_project_nil (hs : List UdpPullHistoryItem) (none : ups hs = []) :
    ups (projectUdpHistory hs) = [] := by
  induction hs with
  | nil => rfl
  | cons e rest ih =>
    rw [show e :: rest = [e] ++ rest from rfl, ups_append, List.append_eq_nil_iff] at none
    rw [show e :: rest = [e] ++ rest from rfl, projectUdpHistory_append, ups_append,
      ups_project_one_nil e none.1, ih none.2]
    rfl

/-- What stands for a taken send names no bound or closed handle. -/
private theorem handlePort_append_taken {old : List Up'} {hs : List UdpPullHistoryItem}
    {req : Udp.Host.SendRequest} {source : Option Udp.Host.Address}
    (up : List.Forall₂ udpPullReading.up (ups hs) [.inl (.taken req source)]) (i : Usize) :
    handlePort (old ++ ups (projectUdpHistory hs)) i = handlePort old i := by
  induction hs with
  | nil => cases up
  | cons e rest ih =>
    rw [show e :: rest = [e] ++ rest from rfl] at up ⊢
    rw [ups_append] at up
    rw [projectUdpHistory_append, ups_append]
    by_cases none : ups [e] = []
    · rw [none] at up
      rw [ups_project_one_nil e none]
      exact ih up
    · cases e with
      | up told =>
        obtain ⟨one, rest'⟩ := List.forall₂_cons.mp up
        rw [ups_project_nil rest (List.forall₂_nil_right_iff.mp rest'), List.append_nil]
        -- Only a bound or closed answer changes a port, and neither stands for a taken send.
        rcases told with _ | (⟨_ | (⟨_ | _, _⟩ | _ | _ | _ | _ | _ | _), _⟩ | (_ | _ | _)) | _
        all_goals first
          | exact handlePort_append _ _ _
          | exact congrArg (handlePort · i) (List.append_nil old)
          | cases one
      | _ => exact (none rfl).elim

/-- The enqueue event's result names no bound or closed handle, so every handle
keeps its port. -/
theorem OrdinaryReadyHistory.handles {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {q : RunWithConfig}
    {packet : Udp.Host.PendingSend} {h hs : List UdpPullHistoryItem}
    (history : OrdinaryReadyHistory facts₀ c₀ q packet h hs) (i : Usize) :
    handlePort (ups (projectUdpHistory (h ++ hs))) i = handlePort (ups (projectUdpHistory h)) i := by
  rw [projectUdpHistory_append, ups_append]
  exact handlePort_append_taken history.up i

/-- The enqueue event and its history items extend the kept history. -/
theorem OrdinaryReadyHistory.kept {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {q q' : RunWithConfig}
    {packet : Udp.Host.PendingSend} {l : List RetainedUdpEvent} {h hs : List UdpPullHistoryItem}
    (history : OrdinaryReadyHistory facts₀ c₀ q packet h hs)
    (before : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (runs : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l ++ [nativeReadyTake facts₀ c₀ q packet]) q') :
    Kept (retainedUdpForm facts₀ c₀) udpPullReading
      (l ++ [nativeReadyTake facts₀ c₀ q packet]) (h ++ hs) :=
  kept_append_retained_events before ⟨q', runs⟩
    (by rw [List.flatMap_singleton]; exact history.below)
    (by rw [List.flatMap_singleton]; exact history.above)
    (by rw [Rfc.madeUp, List.flatMap_singleton]; exact history.up)
    (by rw [Rfc.madeDown, List.flatMap_singleton]; exact history.down)

#print axioms OrdinaryReadyHistory.handles
end StackGlue.Poll
