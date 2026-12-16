import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressPrepare
import StackProofs.Top.Glue.PollUdpFullOperations

/-! # Indexed UDP preservation after the native device denies its buffer -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open fictionet_interface_datagrams (IpSend SendRefusal)
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr

/-- A native device-denied UDP step still ran the actual prepare. Its
returned socket set contains the same prepared UDP state and no frame was sent. -/
theorem udp_full_prepared_of_run
    (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {ss next : Socks}
    (run : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev ss = ok (.Full, s', dev', next)) :
    ∃ (header : layer.Header (IpSend U32 Unit)) (prepared : UdpState),
      udpPrepare udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp s.stack.last_now =
        ok (some header, prepared) ∧
      next = { ss with udp := { ss.udp with udp := prepared } } ∧
      TxDeviceTrace driver ts dev [] dev' := by
  cases udp_step_full_operations isIp driver tcp udp run with
  | bareIp _ unit _ _ prepared _ _ _ offered _ _ _ _ _ _ _ _ _ _ _ _ _ _ trace _ _ sockets =>
    exact ⟨unit, prepared, offered, sockets, trace⟩
  | ethernet _ unit _ _ _ _ _ prepared _ _ _ _ _ offered _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ trace _ _ sockets =>
    exact ⟨unit, prepared, offered, sockets, trace⟩

/-- Device output denial leaves every indexed occurrence in its original FIFO
position, with the exact prepare observation on the reached wildcard head. -/
theorem coldWildcardMany_udp_step_full_of_run
    (isIp : Bool) (driver : device.Device D)
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} {n : Usize} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {before after : List ColdWildcardTracked} {occ : ColdWildcardOccurrence} {phase : ColdWildcardPhase}
    {refusal : Option (ColdWildcardOccurrence × SendRefusal)} {log : List ColdWildcardEvent}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D} {ss next : Socks}
    (rel : ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst cfg facts n ss.udp.udp l h
      (before ++ ⟨occ, 0, phase⟩ :: after) refusal log)
    (ready : phase.queuedCheck = some .Held ∨ phase = .unchecked)
    (run : iface.egress.InterfaceOf.udp_step isIp driver tcp udp s ts dev ss = ok (.Full, s', dev', next))
    (selected : next.udp.udp.chosen = occ.slot) :
    let addr := coldWildcardResolvedAddr occ.family ss.udp.udp.source4 ss.udp.udp.source6
    refusal = none ∧ TxDeviceTrace driver ts dev [] dev' ∧
    (∀ t ∈ before ++ ⟨occ, 0, phase⟩ :: after,
      t.Kept udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp.rows next.udp.udp.rows) ∧
    ∃ phase',
      ((phase = .unchecked ∧ phase' = .unchecked) ∨
        (phase.queuedCheck = some .Held ∧ phase' = .prepared addr)) ∧
      ColdWildcardManyRel udp.fictionet_layer_udpmemoryMemoryInst cfg facts n next.udp.udp l h
        (before.map (·.settled) ++ ⟨occ, 0, phase'⟩ :: after.map (·.settled))
        none (log ++ [.prepareSelectSource occ addr]) := by
  obtain ⟨header, prepared, offer, written, trace⟩ := udp_full_prepared_of_run isIp driver tcp udp run
  have put : next.udp.udp = prepared := by rw [written]
  rw [put] at selected ⊢
  rcases ready with held | rfl
  · obtain ⟨clear, _, _, kept, _, afterPrepare⟩ :=
      coldWildcardMany_prepare_selected_of_run storage rel held offer selected
    exact ⟨clear, trace, kept, _, .inr ⟨held, rfl⟩, afterPrepare⟩
  · obtain ⟨clear, _, _, _, kept, _, afterPrepare⟩ :=
      coldWildcardMany_prepare_unchecked_of_run storage rel offer selected
    exact ⟨clear, trace, kept, _, .inl ⟨rfl, rfl⟩, afterPrepare⟩

#print axioms udp_full_prepared_of_run
#print axioms coldWildcardMany_udp_step_full_of_run

end StackGlue.Poll
