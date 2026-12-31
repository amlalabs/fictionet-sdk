import UdpLayer.Top.QueueFailedV6
import UdpLayer.Lemmas.Sim.RowSends
import UdpLayer.Inv.Sim.Frame

/-! # The report slot

`deliver_pending_ip_refusal_sim`: `pull` hands up the IP error waiting there.

`queue_failed_v6_sim`: `Udp::queue_failed_v6` keeps `Sim`. It takes one send
whose neighbour lookup failed out of its queue and owes its error (`Refilled`),
unless the slot is taken or no lookup failed. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines.Calls

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What `queue_failed_v6` leaves of the state `s` and the run `q` it stands
for; `g` are the sends of each row before it. -/
inductive Refilled (c : Cfg) (s : Udp X M P R AD) (q : Udp.Host.Run) (ups : List Up') (n : Usize)
    (g : Nat → List Udp.Host.Taken) : Udp X M P R AD → Udp.Host.Run → Prop
  /-- A report waits in the slot. -/
  | full (owed : s.send_error ≠ none) : Refilled c s q ups n g s q
  /-- No datagram's lookup failed. -/
  | clean (none_failed : ∀ i sock packets, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) → SocketWaits mem sock.tx packets →
      ∀ packet ∈ packets, packet.resolution.isFailed = false) : Refilled c s q ups n g s q
  /-- One send is taken out, its error owed. -/
  | taken {s' : Udp X M P R AD} {sending : List Udp.Host.Taken} {taken : Udp.Host.Taken} {at_ : Usize} {place : Nat}
      {old new : Socket M P} (free : s.send_error = none) (owed : s'.send_error = some .AddressUnreachable6)
      (consumed : ConsumedSend mem c s s' q { q with host := { q.host with sent := q.host.sent + 1 }
                                                     sending, errors := [.addressUnreachable6] } ups n g taken at_ place old new)
      (failed : ∀ packets, SocketWaits mem old.tx packets →
        ∃ packet token, packets[place]? = some packet ∧ packet.resolution = .failed token) :
      Refilled c s q ups n g s' { q with host := { q.host with sent := q.host.sent + 1 }
                                         sending, errors := [.addressUnreachable6] }

/-- Delivering the occupied report slot advances the RFC report counter and
keeps the socket queues. This is the state from which a refill runs. -/
theorem deliver_pending_ip_refusal_sim {c : Cfg} {s : Udp X M P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    {reason : Nr}
    (sim : Sim mem c s q ups n)
    (pending : s.send_error = some reason) :
    let report : Ab := .IpResult (some s.send_error_at) (.Refused reason)
    let cleared : Udp.Host.Run :=
      { q with host := { q.host with sent := q.host.sent - 1 }, errors := [] }
    Udp.Host.RunStep (Message := Msg) q (.deliverError (ipSendRefusalOf reason)) cleared ∧
    Sim mem c { s with send_error := none } cleared (ups ++ [.record report]) n := by
  intro report cleared
  have errors : q.errors = [ipSendRefusalOf reason] := by rw [sim.errs, pending]
  have sent : 0 < q.host.sent := by
    have bound := sim.sentBound
    rw [errors, List.length_singleton] at bound
    omega
  have delivered : Udp.Host.RunStep (Message := Msg) q
      (.deliverError (ipSendRefusalOf reason)) cleared :=
    Udp.Host.runStep_deliverError_iff.mpr
      { held := ⟨[], [], errors, rfl⟩, step := ⟨sent, rfl, rfl⟩, sending := rfl, ephemeral_binds := rfl
        sockets := rfl }
  have after : Sim mem c { s with send_error := none } cleared (ups ++ [.record report]) n := by
    obtain ⟨queues, someRow, emptyRow, perm⟩ := sim.rows
    refine sim_frame sim [.sendError] [.sent, .errors, .handles] (by sim_same) (by sim_kept) ?_
    sim_rest
    case sentBound => exact Nat.zero_le _
    case rows =>
      refine ⟨queues, ?_, ?_, perm⟩
      · intro i sock within row
        exact row_congr (someRow i sock within row) rfl (by rw [handlePort_append])
      · intro i within row
        rw [handlePort_append]
        exact emptyRow i within row
    case far =>
      intro i outside
      rw [handlePort_append]
      exact sim.far i outside
  exact ⟨delivered, after⟩

/-- `queue_failed_v6` returns, does what `Refilled` says, and keeps `Sim`. -/
theorem queue_failed_v6_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hP : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (sim : Sim mem c s q ups n) {g : Nat → List Udp.Host.Taken}
    (view : RowsWithSends mem c s q ups n g) :
    ∃ s' q', Udp.queue_failed_v6 mem s = ok s' ∧ Refilled mem c s q ups n g s' q' ∧ Sim mem c s' q' ups n := by
  have queues (i : Usize) (sock : Socket M P) (inside : i.val < n.val)
      (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock)) :
      ∃ es met pay, View mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst sock.tx es met pay := by
    obtain ⟨es, met, pay, held⟩ := (view.1 i sock inside read).tx
    exact ⟨es, met, pay, held.view⟩
  obtain ⟨s', run, report⟩ := queue_failed_v6_spec mem hM hP rows sim.count queues
  cases report with
  | full owed => exact ⟨s, q, run, .full owed, sim⟩
  | none clean =>
    refine ⟨s, q, run, .clean fun i sock packets inside read waits => ?_, sim⟩
    obtain ⟨es, met, pay, queue⟩ := queues i sock inside read
    exact waits.clean queue (clean i sock es met pay inside read queue)
  | @dropped at_ before waiting sock back es es' met met' pay pay' tx free within read write queue failed out fewer =>
    obtain ⟨m, here, wait⟩ := Option.map_eq_some_iff.1 failed
    obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.1 here
    obtain ⟨taken, sending, _, consumed, after⟩ := sim_remove rows sim view within read write queue inside out
      (fun quiet => UScalar.eq_of_val_eq (by rw [fewer, quiet]; simp)) s.turn s.chosen (some .AddressUnreachable6) at_
      (q.host.sent + 1) [.addressUnreachable6] rfl (by simp)
    refine ⟨_, _, run, .taken free rfl consumed fun packets waits => ?_, after⟩
    obtain ⟨packet, there, matched⟩ := waits.packet queue inside
    rw [wait] at matched
    obtain ⟨token, is⟩ := matched.failed_token
    exact ⟨packet, token, there, is⟩

end UdpLayerSim
