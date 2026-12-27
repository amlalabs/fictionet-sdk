import StackProofs.Top.Glue.PollTcpRoomsEnded
import StackProofs.Top.Glue.PollClosingSweepRows
import StackProofs.Top.Glue.PollReach
import StackProofs.Top.Glue.TransportReportPull

/-! What `sockets.upper.SocketSet.finish_egress_poll` leaves in the bookkeeping fields, and the closing wake. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackDriven.Prepare (transportsTakes transportsLearns networkTakes networkTold)

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "rowOps" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- Bookkeeping and post-sweep closing wake facts guaranteed by
`sockets.upper.SocketSet.finish_egress_poll`. -/
structure ClosingSweepBookkeeping
    (tcp : sockets.TcpMemory TM TE B G C O)
    (before : Sockets) (swept : Bool) (after : Sockets) : Prop where
  udpKept : after.udp = before.udp
  countKept : after.tcp.count = before.tcp.count
  nowKept : after.tcp.now = before.tcp.now
  touchedFalse : after.tcp.touched = false
  calledCleared : before.tcp.touched = true → after.tcp.called = false
  reportedCleared : before.tcp.touched = true → after.tcp.reported = false
  /-- A report the closing sweep itself takes from the layer counts too. -/
  sweptEq : ∃ told,
    swept = (before.arrived_changed || before.tcp.touched && (before.tcp.called || before.tcp.reported || told)) ∧
    (told = true ↔ before.tcp.touched = true ∧ before.tcp.pending = true ∧
      StackEffect.SweepHasReport tcp before.tcp)
  arrivedCleared : after.arrived_changed = false
  pendingWake :
    before.tcp.touched = true → before.tcp.pending = true →
    after.tcp.host.reports_owed = false ∧
    (after.tcp.pending = false →
      sockets.tcp.TcpSockets.any_leaving tcp after.tcp = ok false ∧
      (after.tcp.count = 0#usize →
        fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
          tcp.fictionet_layer_tcpmemoryMemoryInst after.tcp.host = ok core.num.U64.MAX))

/-- Unconditional bookkeeping and closing wake receipt for
`sockets.upper.SocketSet.finish_egress_poll`. -/
theorem finish_egress_poll_bookkeeping
    (rowsLaw : Machines.Storage.RowsLawful rowOps)
    {before after : Sockets} {swept : Bool}
    (sweep : sockets.upper.SocketSet.finish_egress_poll tcp udp before = ok (swept, after)) :
    ClosingSweepBookkeeping tcp before swept after := by
  unfold sockets.upper.SocketSet.finish_egress_poll at sweep
  cases ht : before.tcp.touched with
  | false =>
    rw [ht, ite_eq_right Bool.false_ne_true] at sweep
    cases Library.ok_inj sweep
    exact ⟨rfl, rfl, rfl, ht,
      (fun hc => by rw [ht] at hc; cases hc),
      (fun hc => by rw [ht] at hc; cases hc),
      ⟨false, by simp [ht], by simp [ht]⟩, rfl,
      (fun hc => by rw [ht] at hc; cases hc)⟩
  | true =>
    rw [ht, ite_eq_left rfl] at sweep
    obtain ⟨⟨entries, ep, rg⟩, _, sweep⟩ := Library.bind_ok_inv sweep
    simp only [Std.uncurry_apply_pair] at sweep
    cases hp : before.tcp.pending with
    | false =>
      rw [hp, ite_eq_right Bool.false_ne_true] at sweep
      cases Library.ok_inj sweep
      exact ⟨rfl, rfl, rfl, rfl, (fun _ => rfl), (fun _ => rfl), ⟨false, by simp [ht], by simp [hp]⟩, rfl,
        (fun _ hc => by rw [hp] at hc; cases hc)⟩
    | true =>
      rw [hp, ite_eq_left rfl] at sweep
      obtain ⟨⟨told, ts⟩, hsettle, sweep⟩ := Library.bind_ok_inv sweep
      cases Library.ok_inj sweep
      obtain ⟨_, _, _, _, _, _, _, _, _, hq2, hC, hN, hT, hCa, hR, hwake⟩ :=
        tcp_settle_pending_rows rowsLaw (Machines.Storage.RowsAgree.refl rowOps _) hsettle
      refine ⟨rfl, hC, hN, hT, (fun _ => hCa), (fun _ => hR),
        ⟨told, by simp [ht, Bool.or_assoc], by
          simpa [ht, hp, StackEffect.SweepHasReport] using StackEffect.tcpSockets_settle_pending_reported hsettle⟩, rfl, (fun _ _ => ⟨hq2, ?_⟩)⟩
      intro hpf
      obtain ⟨hany, h0⟩ := hwake hpf
      exact ⟨hany, fun hc0 => (h0 hc0).1⟩

#print axioms finish_egress_poll_bookkeeping

end StackGlue.Poll
