import TcpLayer.Top.Assembly.Discharges.TcpMeetsRfcDischarged
import FictionetStack.Groups.Stack_clamped_now
import StackProofs.Effect.Stack.ClampedNow
import FictionetStack.Groups.Stack_advance_clock

/-! # Retry receipts from the TCP refinement

The chosen segment's prepare receipt supplies the exact native
continuations and their RFC log changes. A quiet TCP step has a
well-founded continuation at its next finite wake. -/

open Aeneas Aeneas.Std Result
open Machines Machines.Calls
open fictionet_layer_tcp fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace StackGlue

variable {M B E R O : Type} {mem : memory.Memory M B E R O}
variable {laws : TcpStorageLaws mem} {config : memory.Config}
variable {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}

private noncomputable abbrev tcpRfc (config : memory.Config) (deviceMtu : U32)
    (key : Std.Array U8 32#usize) (cookieKey : Option TcpCookieKey) :=
  tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)

/-- A returning TCP prepare supplies both retry continuations, with their
exact state, log, and event timing. -/
theorem tcp_prepared_retry_receipts {s offered : Tcp M B E R O}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {header : _}
    (related : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (prepared : (tcpTakes mem).LayerInst.prepare s now = ok (some header, offered)) :
    let form := tcpRfc config deviceMtu key cookieKey
    ∃ es, TcpTopInvPlus mem laws config key cookieKey deviceMtu offered (l ++ es) h ∧
      (∀ why, ∃ after events, (tcpTakes mem).LayerInst.unsent offered now why = ok after ∧
        TcpTopInvPlus mem laws config key cookieKey deviceMtu after (l ++ es ++ events)
          (h ++ [.down (.request header.requested), .unsent why]) ∧
        form.At (form.clock (l ++ es) now) events ∧
        OnTime form (l ++ es) events (form.clock (l ++ es) now) (form.clock (l ++ es) now)) ∧
      (∃ after events, (tcpTakes mem).LayerInst.deferred offered now = ok after ∧
        DeferredThen form tcpReading (TcpTopInvPlus mem laws config key cookieKey deviceMtu)
          after (l ++ es) events h header.requested now ∧
        form.At (form.clock (l ++ es) now) events ∧
        OnTime form (l ++ es) events (form.clock (l ++ es) now) (form.clock (l ++ es) now)) := by
  have meets := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus (cookieKey := cookieKey)
    (deviceMtu := deviceMtu) mem laws.buf laws.runs laws.rows laws.owed config key
  obtain ⟨answer, selected, es, run, kept, _, chosen, _⟩ := meets.prepare now related
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.symm.trans prepared)
  obtain ⟨_, _, _, _, unsent, deferred⟩ := chosen header rfl
  exact ⟨es, kept, unsent, deferred⟩

/-- At a finite TCP wake, the same time is accepted by the fused clock if
the stack has not advanced past it. TCP's next prepare either supplies
output, reaches quiescence, or decreases the progress rank. -/
theorem tcp_retry_timer_reentry :
    let form := tcpRfc config deviceMtu key cookieKey
    ∃ rank : Tcp M B E R O → Nat,
      ∀ {RA MB : Usize} (stack : Stack RA MB) {s before after : Tcp M B E R O}
        {l : List (CallsEv Msg)} {h : List LayerEv} {wake : U64},
        TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
        (tcpTakes mem).LayerInst.prepare s stack.last_now = ok (none, before) →
        (tcpTakes mem).pull before stack.last_now = ok (.Nothing, after) →
        (tcpTakes mem).LayerInst.wake before = ok wake →
        wake.val ≠ U64.max →
        form.clock l stack.last_now < U64.max / 2 →
        stack.last_now ≤ wake →
        Stack.advance_clock stack wake = ok (wake, { stack with last_now := wake }) ∧
        form.clock l stack.last_now < wake.val ∧
        ∃ offer next, (tcpTakes mem).LayerInst.prepare before wake = ok (offer, next) ∧
          (offer.isSome = true ∨ (∃ notice s', (tcpTakes mem).pull next wake = ok (.Up notice, s')) ∨
            (∃ idle s', (tcpTakes mem).LayerInst.wake next = ok idle ∧ idle.val = U64.max ∧
              (tcpTakes mem).pull next wake = ok (.Nothing, s')) ∨ rank next < rank before) := by
  have meets := TcpLayerTopAssemblyDischarges.tcp_meets_rfc_plus (cookieKey := cookieKey)
    (deviceMtu := deviceMtu) mem laws.buf laws.runs laws.rows laws.owed config key
  obtain ⟨rank, _, _, _, _, timed, _, _⟩ := meets.progress
  refine ⟨rank, ?_⟩
  intro _ _ stack s before after l h wake related prepared pulled wakes finite time clock
  refine ⟨?_, timed stack.last_now before after wake related prepared pulled wakes finite time⟩
  simp only [StackEffect.advance_clock_eq, StackEffect.clampedNow, not_lt.mpr clock, ↓reduceIte]

#print axioms tcp_prepared_retry_receipts
#print axioms tcp_retry_timer_reentry

end StackGlue
