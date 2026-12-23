import StackProofs.Top.Glue.PollPublicUdpLifecycleHandlesCore
import StackProofs.Top.Glue.PollUdpRetainedReachabilityAudit
import StackProofs.Top.Glue.PollUdpRetainedReachability

/-! # What public UDP calls keep of the sources of the sending queue

1. Proves that `UdpSocketTableInv` with `count = 0` forces an empty UDP
   sending queue in `UdpConfiguredStable`.
2. Proves inductive preservation of empty-sending queues, explicit-source-only
   queues, and host-address subset invariants across `Udp.Host.RunStep` and
   survivor-monotone `sync_sockets_slow` drains.
3. Explicitly proves the remaining implicit-source address-change boundary:
   an implicit-source ordinary send crossing default drift or host-address loss
   falsifies both `QueueSourcesCompatible` and `NoDriftOrLostOnReceipt`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section QueueDisciplineInvariants

/-- Queue-level discipline: the UDP layer has no queued outbound datagrams. -/
def UdpEmptySending (q : Udp.Host.Run) : Prop :=
  q.sending = []

/-- Queue-level discipline: every queued outbound datagram carries an explicit
source address (`req.source ≠ none`). -/
def UdpExplicitSourceOnly (q : Udp.Host.Run) : Prop :=
  ∀ p ∈ q.sending, p.req.source ≠ none

/-- Queue-level discipline: every queued nonzero ordinary source lies in `S`. -/
def UdpSourcesHeldIn (S : Udp.Host.Address → Prop) (q : Udp.Host.Run) : Prop :=
  ∀ p ∈ q.sending, ∀ a, p.source = some a → a.zero = false → S a

/-- Any empty sending queue trivially satisfies both `UdpExplicitSourceOnly` and
`UdpSourcesHeldIn S` for every address predicate `S`. -/
theorem udpEmptySending_implies_disciplines {q : Udp.Host.Run} (h : UdpEmptySending q)
    (S : Udp.Host.Address → Prop) :
    UdpExplicitSourceOnly q ∧ UdpSourcesHeldIn S q :=
  ⟨(fun _ hp => by rw [h] at hp; cases hp),
   (fun _ hp => by rw [h] at hp; cases hp)⟩

/-- When `UdpSocketTableInv udp us` holds and `us.count = 0#usize`, every row
has an empty TX queue, forcing `q.res.udp.sending = []` in any
`UdpConfiguredStable` state. -/
theorem udpConfiguredStable_empty_sending_of_tableInv_zero
    {UM UE U P Rows Addr : Type}
    {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {us : sockets.udp.UdpSockets UM UE U P Rows Addr}
    {log : List UdpConfiguredEvent} {history : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (inv : UdpSocketTableInv udp us) (hZero : us.count = 0#usize)
    (st : UdpConfiguredStable udp.fictionet_layer_udpmemoryMemoryInst c facts n
      us.udp log history q tagged) :
    UdpEmptySending q.res.udp := by
  have hNoNamed := inv.toUdpNoNamedEmpty
  cases hs : q.res.udp.sending with
  | nil => exact hs
  | cons taken rest =>
    have hMem : taken ∈ q.res.udp.sending := by rw [hs]; exact List.mem_cons_self
    rw [← st.body.agrees, ← st.body.queueMap, List.map_map] at hMem
    obtain ⟨entry, hEntMem, _⟩ := List.mem_map.mp hMem
    obtain ⟨hLt, sock, hRow⟩ := st.body.tagPresent entry hEntMem
    have hTxZero : sock.tx.len = 0#usize := hNoNamed n st.body.sim.count hZero entry.1 sock hLt hRow
    have hRowFifo := st.body.fifo entry.1 sock hLt hRow
    obtain ⟨_, _, _, tx⟩ := hRowFifo.tx
    have hLenEq : sock.tx.len.val = ((pendingAtRow entry.1 tagged).map Udp.Host.PendingSend.taken).length :=
      tx.view.len.trans tx.sends.length_eq
    have hInPend : entry.2 ∈ pendingAtRow entry.1 tagged := by
      unfold pendingAtRow
      exact List.mem_filterMap.mpr ⟨entry, hEntMem, by simp⟩
    have hPos : 0 < (pendingAtRow entry.1 tagged).length := List.length_pos_of_mem hInPend
    rw [List.length_map, hTxZero] at hLenEq
    change 0 = (pendingAtRow entry.1 tagged).length at hLenEq
    omega

/-- `permitTaken` preserves both `p.req` and `p.source` on every queued send,
so `PermitBootstrap` preserves `UdpEmptySending`, `UdpExplicitSourceOnly`, and
`UdpSourcesHeldIn S`. -/
theorem permitTaken_preserves_queue_disciplines
    {q : Udp.Host.Run} {port : Udp.Host.ReceivePort} {reply : Udp.Host.BootstrapResult}
    {S : Udp.Host.Address → Prop} :
    let q' : Udp.Host.Run := { q with sending := q.sending.map (permitTaken q port reply) }
    (UdpEmptySending q → UdpEmptySending q') ∧
    (UdpExplicitSourceOnly q → UdpExplicitSourceOnly q') ∧
    (UdpSourcesHeldIn S q → UdpSourcesHeldIn S q') := by
  dsimp only
  refine ⟨fun hE => by unfold UdpEmptySending at hE ⊢; simp [hE], ?_, ?_⟩
  · intro hExp p' hp'
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    exact hExp p hp
  · intro hS p' hp' a ha hNz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hp'
    exact hS p hp a ha hNz

/-- Appending an explicit-source send (`req.source = some a`) preserves
`UdpExplicitSourceOnly`, and preserves `UdpSourcesHeldIn S` whenever `a` is
either zero (bootstrap `0.0.0.0`) or held in `S`. -/
theorem append_explicit_send_preserves_disciplines
    {q : Udp.Host.Run} {p : Udp.Host.Taken} {S : Udp.Host.Address → Prop}
    (hExp : p.req.source ≠ none)
    (hSrc : ∀ a, p.source = some a → a.zero = false → S a) :
    let q' : Udp.Host.Run := { q with sending := q.sending ++ [p] }
    (UdpExplicitSourceOnly q → UdpExplicitSourceOnly q') ∧
    (UdpSourcesHeldIn S q → UdpSourcesHeldIn S q') := by
  refine ⟨fun hQ x hx => ?_, fun hQ x hx a ha hNz => ?_⟩
  · rcases List.mem_append.mp hx with hOld | hNew
    · exact hQ x hOld
    · rw [List.mem_singleton.mp hNew]; exact hExp
  · rcases List.mem_append.mp hx with hOld | hNew
    · exact hQ x hOld a ha hNz
    · rw [List.mem_singleton.mp hNew] at ha; exact hSrc a ha hNz

/-- Any survivor-monotone transition (including every drained `sync_sockets_slow`
prefix) preserves `UdpEmptySending`, `UdpExplicitSourceOnly`, and
`UdpSourcesHeldIn S`. -/
theorem survivor_monotone_preserves_disciplines
    {q q' : Udp.Host.Run} (hSub : ∀ p ∈ q'.sending, p ∈ q.sending)
    (S : Udp.Host.Address → Prop) :
    (UdpEmptySending q → UdpEmptySending q') ∧
    (UdpExplicitSourceOnly q → UdpExplicitSourceOnly q') ∧
    (UdpSourcesHeldIn S q → UdpSourcesHeldIn S q') := by
  have h := survivor_monotone_preserves_queue_invariants hSub
  exact ⟨h.1, h.2.1, h.2.2 S⟩

end QueueDisciplineInvariants

section AddressChangeBoundary

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}

/-- Explicit remaining implicit-source address-change boundary: if a retained
`RetainedCheckSourcesReceipt` contains an implicit-source ordinary send whose
historical address is either dropped (`IsOrdinaryLost`) or superseded by a
different default under `cNew` (`IsOrdinaryHeldImplicitDrift`), then BOTH
`QueueSourcesCompatible cNew q.udp` and `NoDriftOrLostOnReceipt rec` fail. -/
theorem implicit_source_address_change_boundary
    {mem : memory.Memory UM U P Rows Addr} {cOld cNew : Cfg} {s s' : Udp UM U P Rows Addr}
    {q : Udp.Host.RunWithResolution} {ups : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew s s' q ups n tagged)
    {j : Usize} {es es' : List Meta} {pay : Slice U8}
    {k : Nat}
    (hL1 : k < es.length) (hL2 : k < es'.length) (hkp : k < (pendingAtRow j tagged).length)
    (ent : RetainedSendEntry cOld cNew pay.val (es[k]'hL1) (es'[k]'hL2) ((pendingAtRow j tagged)[k]'hkp))
    (hBound : ent.status.IsOrdinaryHeldImplicitDrift ∨ ent.status.IsOrdinaryLost) :
    ¬ QueueSourcesCompatible cNew q.udp ∧ ¬ NoDriftOrLostOnReceipt rec := by
  have hNotCompat : ¬ ent.IsTargetCompatible := by
    intro hC
    have ⟨hNoD, hNoL⟩ := (ent.compat_iff_no_drift_or_lost).mp hC
    rcases hBound with hD | hL
    · exact hNoD hD
    · exact hNoL hL
  have hMem : ((pendingAtRow j tagged)[k]'hkp).taken ∈ q.udp.sending := by
    rw [← rec.agrees, ← rec.queueMap, List.map_map]
    have hMemRow : (pendingAtRow j tagged)[k]'hkp ∈ pendingAtRow j tagged := List.getElem_mem hkp
    obtain ⟨e, heMem, heEq⟩ := List.mem_filterMap.mp hMemRow
    split at heEq
    · have hEq2 : e.2 = (pendingAtRow j tagged)[k]'hkp := Option.some.inj heEq
      rw [← hEq2]; exact List.mem_map.mpr ⟨e, heMem, rfl⟩
    · cases heEq
  have hNotAll : ¬ QueueSourcesCompatible cNew q.udp := fun hAll =>
    hNotCompat (hAll _ hMem)
  exact ⟨hNotAll, fun hNo => hNotAll ((rec.queueSourcesCompatible_iff_no_drift_or_lost).mpr hNo)⟩

end AddressChangeBoundary

#print axioms udpEmptySending_implies_disciplines
#print axioms udpConfiguredStable_empty_sending_of_tableInv_zero
#print axioms permitTaken_preserves_queue_disciplines
#print axioms append_explicit_send_preserves_disciplines
#print axioms survivor_monotone_preserves_disciplines
#print axioms implicit_source_address_change_boundary

end StackGlue.Poll
