import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Effect.Conn.TimersNone

/-! # Phase 3 (close): full `call_close` (`HostQ.Close` in all states)

Combines `TcpLayerTopCloseStale.call_close_stale_records` (stale name or `Closed` row)
with live-row `CLOSE` (RFC 9293 §3.10.4):
* Refusals (`r.send.fin ≠ .None` or `ClosingState r.state`): refused with
  `ConnectionClosing` via `TcpLayerTopCloseStale.callObl_refused`.
* `Listen` (`r.send.fin = .None`): closes the row (`queued = 0` via
  `queued_zero_of_listen`), logs `[.user t .close, .wire (.closed t .userClose)]`.
* `SynSent` (`r.send.fin = .None`, `r.send_buffer.len = 0`): closes the row
  (`queued = 0` via `RowMatchesInc.written_eq`), logs
  `[.user t .close, .wire (.closed t .userClose)]`.
* `SynSent` (`r.send.fin = .None`, `0 < r.send_buffer.len`): closes the row,
  flushes send buffer, queues `CloseReport::Closing` (`0 < queued` via
  `written_eq` + `send.max ≤ send.iss + 1`), logs
  `[.user t .close, .wire (.closed t .userClose), .queueReport nm t .closing]`.
* `SynReceived`, `Established` (with `arm_idle` on `Established → FinWait1`),
  and `CloseWait` (`r.send.fin = .None`): queues `Fin::Queued`, logs
  `[.user t .close]`, keeping the row live and preserving `TcpTopRel`.

Works for ALL valid configs, arenas, memory, and keys.
-/

/-! The parts, each its own module:

- `TcpLayerTopCloseCallLists`: prefix and head list facts, peer SYNs, listening and the timer wake
- `TcpLayerTopCloseCallObservers`: the Entry observers a .user t .close entry keeps
- `TcpLayerTopCloseCallRowRecords`: the row records over a live CLOSE
- `TcpLayerTopCloseCallSync`: call_close on a synchronized row
- `TcpLayerTopCloseCallRecords`: call_close with the records, in every state
-/

/-! # TcpLayerTopCloseCall: prefix and head list facts, peer SYNs, listening and the timer wake -/

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls





open TcpLayerTopHandshakeReclaim

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseCall

private theorem prefixesAux_mem_of_getElem? {α : Type} :
    ∀ (acc xs : List α) (k : Nat) (x : α),
      xs[k]? = some x → (acc ++ xs.take k, x) ∈ prefixesAux acc xs
  | acc, [], k, x, hk => by cases hk
  | acc, a :: rest, 0, x, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; simp [prefixesAux]
  | acc, a :: rest, k' + 1, x, hk => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [prefixesAux, List.mem_cons]
    right
    have h := prefixesAux_mem_of_getElem? (acc ++ [a]) rest k' x hk
    simpa [List.append_assoc] using h

theorem mem_prefixes_of_getElem? {α : Type} {xs : List α} {k : Nat} {x : α}
    (hk : xs[k]? = some x) : (xs.take k, x) ∈ prefixes xs :=
  prefixesAux_mem_of_getElem? [] xs k x hk

private theorem withPrefixAux_mem_of_getElem? :
    ∀ (acc xs : List Event) (k : Nat) (x : Event),
      xs[k]? = some x → (acc ++ xs.take k, x) ∈ withPrefixAux acc xs
  | _, [], _, _, hk => by cases hk
  | acc, a :: rest, 0, x, hk => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
    subst hk; simp [withPrefixAux]
  | acc, a :: rest, k' + 1, x, hk => by
    simp only [List.getElem?_cons_succ] at hk
    simp only [withPrefixAux, List.mem_cons]
    right
    have h := withPrefixAux_mem_of_getElem? (acc ++ [a]) rest k' x hk
    simpa [List.append_assoc] using h

theorem mem_withPrefix_of_getElem? {xs : List Event} {k : Nat} {x : Event}
    (hk : xs[k]? = some x) : (xs.take k, x) ∈ withPrefix xs :=
  withPrefixAux_mem_of_getElem? [] xs k x hk

theorem peerSyns_snoc_nonrx (p : List Event) (e : Event) (h : ∀ r, e ≠ .received r) :
    peerSyns (p ++ [e]) = peerSyns p := by
  unfold peerSyns
  have hrxs : rxs (p ++ [e]) = rxs p := by
    unfold rxs; rw [List.filterMap_append]
    cases e with
    | received r => exact absurd rfl (h r)
    | _ => simp [Event.rx?]
  dsimp only
  rw [hrxs, withPrefix_snoc, List.findSome?_append]
  cases e with
  | received r => exact absurd rfl (h r)
  | _ => simp [List.findSome?]

private theorem mem_of_head?_eq_some {α : Type} {xs : List α} {a : α}
    (h : xs.head? = some a) : a ∈ xs := by
  cases xs with
  | nil => cases h
  | cons x _ => simp at h; subst h; exact List.mem_cons_self ..

theorem connectionLive_of_listening {M : Type} (a : Agreed) (tr : List (Entry M)) (reopened : Bool)
    (hls : listening tr = true) : connectionLive a tr reopened = true := by
  unfold listening at hls
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hls
  have hopen : tr.any Entry.openCall = true := by
    have hlc := hls.1.1.1
    unfold lastCall at hlc
    have hmem := mem_of_head?_eq_some hlc
    obtain ⟨e, he, hmap⟩ := List.mem_filterMap.mp hmem
    apply List.any_eq_true.mpr
    refine ⟨e, List.mem_reverse.mp he, ?_⟩
    cases e with
    | user _ c => cases c <;> simp [Entry.openCall] at hmap ⊢
    | _ => simp at hmap
  unfold connectionLive
  rw [hopen, hls.1.1.2]; rfl

theorem timers_none_wake_eq :
    conn.Timers.NONE.wake.val =
      min conn.Timers.NONE.retransmit.val
        (min conn.Timers.NONE.ack.val
          (min conn.Timers.NONE.time_wait.val
            (min conn.Timers.NONE.persist.val conn.Timers.NONE.idle.val))) := by
  simp [conn.Timers.NONE_eq]

end TcpLayerTopCloseCall
