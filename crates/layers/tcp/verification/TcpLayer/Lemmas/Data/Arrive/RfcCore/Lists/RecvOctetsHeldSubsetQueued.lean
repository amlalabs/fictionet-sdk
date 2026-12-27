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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

open Aeneas Aeneas.Std Result

open fictionet_layer_tcp

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup

open TcpLayerTopDataRfc TcpLayerTopDataRfcRx

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRfcCore

open TcpLayerAcceptable (lifted dist)

open TcpLayerArrive (ofNat32 ok_inj le32_nat lt32_nat)

/-! # Phase 2 arrival RFC-to-row core (`TcpLayerTopDataArriveRfcCore`)

Provides the invariant-preserving RFC bridge for synchronized non-FIN arrivals:
* `ack_mitigation_ext`, `ack_acceptable_ext`, `ackAction_sync_ext`: extends
  `TcpLayerArrive.ackAction_sync` from `N ≤ U + 2^30` to `N ≤ U + 2^30 + 2`
  (matching `RowsInv.slot_wf`).
* Pure `TcpProtoSpec` state-invariance lemmas for non-`.process` arrivals
  (`IsNonProcessReply`: `.replyAck` or `.dropSilent`), including
  `receiveState_fin_contained`, `recvOctets_held_subset_queued`,
  `agreedOk_snoc_nonProcess`, `noPendingEndpointObligations_snoc_nonProcessReply`,
  and `validTraceUntimed_snoc_nonProcess_open`.
* `rowMatchesInc_snoc_nonProcess_open`: preserves all 28 fields of
  `RowMatchesInc` for any non-`.process` arrival on an open data row
  (PAWS/out-of-window, out-of-order RST challenge, SYN challenge, non-ACK drop,
  bad-ACK reply).
* `arrive_nonProcess_step_rel`: full `TcpTopRel` + `At` + `OnTime` step for all
  non-`.process` open-row arrivals.
-/

/-! The parts, each its own module:

- `TcpLayerTopDataArriveRfcCoreLists`: list and serial helpers, the extended ACK check, receiveState and recvOctets invariants
- `TcpLayerTopDataArriveRfcCoreNonProcess`: observers unchanged by a non-process arrival (IsNonProcessReply)
- `TcpLayerTopDataArriveRfcCoreEndpoint`: endpoint-level observers of Entry.received and pending endpoint obligations
- `TcpLayerTopDataArriveRfcCoreTraces`: ValidTraceUntimed and EndpointTraceUntimed for a non-process open arrival
- `TcpLayerTopDataArriveRfcCoreRowMatch`: RowMatchesInc kept by a non-process open-row arrival
- `TcpLayerTopDataArriveRfcCoreStep`: the TcpTopRel, At and OnTime step for a non-process open-row arrival
-/

/-! # TcpLayerTopDataArriveRfcCore: list and serial helpers, the extended ACK check, receiveState and recvOctets invariants -/

/-! ## Local list/serial helpers -/

theorem lt32_self_false (x : UInt32) : lt32 x x = false := by
  rw [lt32_nat]; simp

theorem prefixes_snoc {α : Type} (xs : List α) (e : α) :
    prefixes (xs ++ [e]) = prefixes xs ++ [(xs, e)] := by
  unfold prefixes
  have h : ∀ (acc l : List α),
      prefixesAux acc (l ++ [e]) = prefixesAux acc l ++ [(acc ++ l, e)] := by
    intro acc l
    induction l generalizing acc with
    | nil => simp [prefixesAux]
    | cons a t ih =>
      simp only [List.cons_append, prefixesAux]
      rw [ih (acc ++ [a])]
      simp [List.append_assoc]
  simpa using h [] xs

theorem lastCall_snoc_rx {Message α : Type} (tr : List (Entry Message))
    (x : Rx) (m : RecvMore) (f : UserCall → Option α) :
    lastCall (tr ++ [.received x m]) f = lastCall tr f := by
  unfold lastCall; simp

/-! ## Pure `TcpProtoSpec` invariants for `receiveState` and `recvOctets` -/

theorem receiveState_fin_contained (a : Agreed) (p : List Event) :
    ∀ rs, receiveState a p = some rs →
      ∀ f, rs.fin = some f → rs.finDone = true ∨ rs.queued.contains f = true := by
  induction p using List.reverseRecOn with
  | nil =>
    intro rs hrs; simp [receiveState, withPrefix, withPrefixAux] at hrs
  | append_singleton xs e ih =>
    intro rs hrs f hf
    unfold receiveState at hrs
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrs
    change receiveStep a (receiveState a xs) (xs, e) = some rs at hrs
    cases e with
    | received r =>
      simp only [receiveStep, Option.map_eq_some_iff] at hrs
      obtain ⟨q, -, rfl⟩ := hrs
      simp only [Option.filter_eq_some_iff, Bool.or_eq_true] at hf
      exact hf.2
    | sent t =>
      simp only [receiveStep, Option.map_eq_some_iff] at hrs
      obtain ⟨q, hq, rfl⟩ := hrs
      rcases ih q hq f hf with hd | hcon
      · exact Or.inl hd
      · right
        simp only [List.contains_iff_mem, List.mem_filter, Bool.or_eq_true, beq_iff_eq] at hcon ⊢
        exact ⟨hcon, Or.inr hf⟩
    | closed _ _ => exact ih rs hrs f hf
    | cwndReduced _ => exact ih rs hrs f hf
    | pathMtuReduced _ _ => exact ih rs hrs f hf
    | pathMtuConfirmed _ _ => exact ih rs hrs f hf
    | pathProbeRequested _ _ _ => exact ih rs hrs f hf
    | closeRequested _ => exact ih rs hrs f hf

theorem recvOctets_held_subset_queued (a : Agreed) (p : List Event) :
    ∀ rs, receiveState a p = some rs →
      ∀ h ∈ (recvOctets a p).held, rs.queued.contains h.1 = true := by
  induction p using List.reverseRecOn with
  | nil =>
    intro rs hrs; simp [receiveState, withPrefix, withPrefixAux] at hrs
  | append_singleton xs e ih =>
    intro rs hrs h hh
    unfold recvOctets at hh
    rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hh
    change h ∈ (recvOctetStep a (recvOctets a xs) (xs, e)).held at hh
    cases e with
    | received r =>
      simp only [recvOctetStep, hrs] at hh
      exact (List.mem_filter.mp hh).2
    | sent t =>
      simp only [recvOctetStep, hrs] at hh
      exact (List.mem_filter.mp hh).2
    | closed _ _ =>
      have hrs' : receiveState a xs = some rs := by
        unfold receiveState at hrs
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrs
        exact hrs
      exact ih rs hrs' h hh
    | cwndReduced _ =>
      have hrs' : receiveState a xs = some rs := by
        unfold receiveState at hrs
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrs
        exact hrs
      exact ih rs hrs' h hh
    | pathMtuReduced _ _ =>
      have hrs' : receiveState a xs = some rs := by
        unfold receiveState at hrs
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrs
        exact hrs
      exact ih rs hrs' h hh
    | pathMtuConfirmed _ _ =>
      have hrs' : receiveState a xs = some rs := by
        unfold receiveState at hrs
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrs
        exact hrs
      exact ih rs hrs' h hh
    | pathProbeRequested _ _ _ =>
      have hrs' : receiveState a xs = some rs := by
        unfold receiveState at hrs
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrs
        exact hrs
      exact ih rs hrs' h hh
    | closeRequested _ =>
      have hrs' : receiveState a xs = some rs := by
        unfold receiveState at hrs
        rw [withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil] at hrs
        exact hrs
      exact ih rs hrs' h hh

#print axioms receiveState_fin_contained

#print axioms recvOctets_held_subset_queued

end TcpLayerTopDataArriveRfcCore
