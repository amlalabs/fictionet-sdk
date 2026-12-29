import StackProofs.Top.Glue.PollPublicPollJoinTurnLimit
import StackProofs.Top.Glue.PollPublicPollJoinRun
import StackProofs.Top.Glue.PollPublicMixedLifecycleTableInv
import StackProofs.Top.Glue.PollPublicRouteLifecyclePollEgressSteps
import StackProofs.Top.Glue.PollUdpSourceCacheTransportEgress
import StackProofs.Top.Glue.PollEgressLowerReadinessLeaves
import StackProofs.Top.Glue.PollUdpFullOperations
import StackProofs.Top.Glue.PollUdpRetryOperations
import StackProofs.Top.Glue.PollUdpSentOperationLeaves
import StackProofs.Top.Glue.PollTcpFallbackPrep

/-! # What a transport step leaves of the interface and the socket tables -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open Machines Machines.Calls Machines.Storage
open StackDriven.Prepare (ipLayer)
open UdpLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

section Rows

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "RowsInst" => udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The last of a list of facts. -/
local macro "last_fact" h:ident : tactic => `(tactic| repeat replace $h:ident := And.right $h)

private theorem emit_udp_ip_rows (law : RowsLawful RowsInst) {s s' : stackOn! lm im}
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {plan : tx.IpPlan} {room out : Slice U8}
    (run : tx.Stack.emit_udp_ip lm.mem im.mem Udp s u plan room = ok (s', u', out)) : UdpRowsTxEmptyMonotone Udp u u' := by
  unfold tx.Stack.emit_udp_ip at run
  dsimp only at run
  split at run
  · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, emit, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact (emit_aged law emit).rows.txMonotone law
  · cases Library.ok_inj run; exact .refl _

private theorem emit_udp_eth_rows (law : RowsLawful RowsInst) {s s' : stackOn! lm im}
    {u u' : fictionet_layer_udp.Udp UM U P Rows Addr} {plan : tx.EthPlan} {room out : Slice U8}
    (run : tx.Stack.emit_udp_eth lm.mem im.mem Udp s u plan room = ok (s', u', out)) : UdpRowsTxEmptyMonotone Udp u u' := by
  unfold tx.Stack.emit_udp_eth at run
  dsimp only at run
  split at run
  · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, emit, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run; simp only [uncurry_apply_pair] at run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      exact (emit_aged law emit).rows.txMonotone law
    · cases Library.ok_inj run
      exact (emit_aged law emit).rows.txMonotone law
  · cases Library.ok_inj run; exact .refl _

/-- A UDP step writes the UDP layer alone, keeps the count of its rows, and leaves an
empty send queue empty. -/
theorem udp_step_rows {isIp : Bool} {went : iface.Went} {s s' : ifaceOn! lm im} {now : time.Instant}
    {dev dev' : D} {set set' : Sockets} (law : RowsLawful RowsInst)
    (headerBound : isIp = false → ∀ request (header : layer.Header (fictionet_interface_packets.Frame U32)),
      (ipLayer im).header s.stack.ip request = ok (.Now header, s.stack.ip) → header.len.val ≤ U32.max)
    (step : iface.egress.InterfaceOf.udp_step isIp lm.mem im.mem driver tcp udp s now dev set = ok (went, s', dev', set')) :
    set' = { set with udp := { set.udp with udp := set'.udp.udp } } ∧
      UdpRowsTxEmptyMonotone Udp set.udp.udp set'.udp.udp := by
  cases went with
  | Nothing =>
    obtain ⟨_, _, idle, prepared, rfl⟩ := udp_step_nothing_inv step
    exact ⟨rfl, (prepare_aged law prepared).1.rows.txMonotone law⟩
  | Full =>
    cases isIp with
    | true =>
      obtain ⟨_, _, _, _, _, _, _, offered, rest⟩ := udp_ip_step_full_operations driver tcp udp step
      last_fact rest
      subst rest
      exact ⟨rfl, (prepare_aged law offered).1.rows.txMonotone law⟩
    | false =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, offered, rest⟩ := udp_eth_step_full_operations driver tcp udp step
      last_fact rest
      subst rest
      exact ⟨rfl, (prepare_aged law offered).1.rows.txMonotone law⟩
  | Sent =>
    cases isIp with
    | true =>
      obtain ⟨_, _, _, _, _, _, _, offered, _, _, _, emitted, _, _, write⟩ :=
        udp_ip_step_sent_operations driver tcp udp step
      exact ⟨write, ((prepare_aged law offered).1.rows.txMonotone law).trans (emit_udp_ip_rows law emitted)⟩
    | false =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, offered, _, _, _, _, _, emitted, _, _, write⟩ :=
        udp_eth_step_sent_operations driver tcp udp step
      exact ⟨write, ((prepare_aged law offered).1.rows.txMonotone law).trans (emit_udp_eth_rows law emitted)⟩
  | Retry =>
    cases udp_retry_network_operations (udp_step_retry_operations isIp driver tcp udp step) .Nothing headerBound with
    | @deferred _ _ _ _ token prepared _ _ _ recorded deferred _ write
    | @putOff _ _ _ _ token prepared _ _ recorded deferred _ _ _ _ write =>
      subst write
      have first := (prepare_aged law prepared).1.rows.txMonotone law
      refine ⟨rfl, first.trans (.trans ?_ ((deferred_aged law deferred).rows.txMonotone law))⟩
      cases token with
      | none => cases Library.ok_inj recorded; exact .refl _
      | some _ => exact (waiting_for_v6_aged law recorded).rows.txMonotone law
    | refused prepared _ unsent _ _ _ write =>
      subst write
      exact ⟨rfl, ((prepare_aged law prepared).1.rows.txMonotone law).trans ((unsent_rows_aged (now := s.stack.last_now) law unsent).txMonotone law)⟩

/-- A table whose layer alone was written, each empty send queue still empty. -/
theorem UdpSocketOccupiedTable.drained {us us' : sockets.udp.UdpSockets UM UE U P Rows Addr} {capacity : Usize}
    (table : UdpSocketOccupiedTable udp us capacity) (facade : us' = { us with udp := us'.udp })
    (rows : UdpRowsTxEmptyMonotone Udp us.udp us'.udp) : UdpSocketOccupiedTable udp us' capacity := by
  obtain ⟨entries, read, length, count, all⟩ := table.backing
  refine ⟨rows.1.trans table.rowCount, entries, by rw [facade]; exact read, length, by rw [facade]; exact count,
    fun i entry inside here => ?_⟩
  have old := all i entry inside here
  have tag : us'.set = us.set := by rw [facade]
  revert old
  cases entry.state with
  | Named => rw [tag]; exact id
  | Leaving => exact id
  | Free => exact fun ⟨zero, empty⟩ => ⟨zero, fun sock now => rows.2 i sock now empty⟩

end Rows

#print axioms udp_step_rows
#print axioms UdpSocketOccupiedTable.drained

end StackGlue.Poll
