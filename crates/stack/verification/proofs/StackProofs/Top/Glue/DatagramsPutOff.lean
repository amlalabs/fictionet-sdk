import StackProofs.Acceptance.PublicProfile
import StackProofs.Effect.Sockets.UdpTableReused
import StackProofs.Top.Glue.PollPublicReachedSettingsRows
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressGuardedPullAllTransports
import StackProofs.Top.Glue.PollReceiveLoopFrame
import StackProofs.Top.Glue.SocketDispatch
import StackProofs.Top.Glue.SocketSync
import StackProofs.Top.Glue.SocketUdpHandoff
import StackProofs.Top.Glue.SocketUdpDrains
import UdpLayer.Top.PutOffPulled
import UdpLayer.Top.PutOffTimed

/-! # What the socket set's calls do to the datagrams UDP has put off

A sync with the interface and a change below end with UDP told to go on. After that nothing is put off. What arrives, a
lesson and a pull keep what was put off, and a pull of all leaves nothing that was put off at another time. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_core.addresses fictionet_stack
open UdpLayerSim UdpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {t : Nat} {Q Q' : Address → Address → U8 → Prop}

local notation "udpMem" => p.udp.fictionet_layer_udpmemoryMemoryInst

/-- `Q` holds of every datagram UDP put off at `t`, and then the set has a socket. -/
def DatagramsPutOff (p : PublicProfile) (t : Nat) (Q : Address → Address → U8 → Prop) (us : p.UdpTable) : Prop :=
  PutOffOnly p.udp.fictionet_layer_udpmemoryMemoryInst t
    (fun source destination tos => us.count ≠ 0#usize ∧ Q source destination tos) us.udp

namespace DatagramsPutOff

private theorem rowsOk (p : PublicProfile) :
    RowsOk p.udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst :=
  udpRowsOkOfLawful p.storage.udpLayer.rows

private theorem metasOk (p : PublicProfile) : UdpLayerRfc.Lawful p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_MetaSliceMetaInst
    p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_MetaSliceMetaInst := .of_chain p.storage.udpLayer.metas

private theorem payloadsOk (p : PublicProfile) : UdpLayerRfc.Lawful p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsRefSelf_PayloadSliceU8Inst
    p.udp.fictionet_layer_udpmemoryMemoryInst.coreconvertAsMutSelf_PayloadSliceU8Inst := .of_chain p.storage.udpLayer.payload

variable {us next : p.UdpTable}

theorem weaker (put : DatagramsPutOff p t Q us)
    (weaker : ∀ source destination tos, Q source destination tos → Q' source destination tos) :
    DatagramsPutOff p t Q' us := PutOffOnly.weaker put fun _ _ _ => .imp_right (weaker _ _ _)

/-- A row with a datagram put off is in use, so the set counts it. -/
theorem of_table {n : Usize} (table : UdpSocketOccupiedTable p.udp us n) (put : PutOffOnly udpMem t Q us.udp) :
    DatagramsPutOff p t Q us where
  timed := put.timed
  rows read on := by
    obtain ⟨off, are, holds⟩ := put.rows read on
    refine ⟨off, are, fun now_ m here => ⟨fun zero => ?_, holds now_ m here⟩⟩
    have few := put.within read
    rw [table.physically_empty_of_zero_count zero _ _ (udp_row_inside p.storage.udpLayer.rows table.rowCount read) read] at few
    exact on (by scalar_tac)

/-- A call that puts off nothing. -/
theorem kept (put : DatagramsPutOff p t Q us) (count : next.count = us.count) (kept : SendsKept udpMem us.udp next.udp) :
    DatagramsPutOff p t Q next := by
  unfold DatagramsPutOff
  rw [count]
  exact PutOffOnly.kept put kept.putsOffNone

/-- UDP is told to go on. -/
private theorem told (timed : Timed udpMem us.udp) (run : sockets.udp.UdpSockets.unblock p.udp us = ok next) :
    DatagramsPutOff p t Q next := by
  rw [socket_udp_unblock_eq] at run
  obtain ⟨_, told, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact PutOffOnly.unblocked (rowsOk p) timed told

variable {ss after : p.Sockets}

/-- The end of a change below. -/
theorem unblocked (put : DatagramsPutOff p t Q ss.udp) {t' : Nat} (run : (socketUpper p.tcp p.udp).unblocked ss = ok after) :
    DatagramsPutOff p t' Q' after.udp := by
  obtain ⟨_, _, -, tells, rfl⟩ := StackEffect.socket_unblocked_ran run
  exact told put.timed tells

/-- A lookup failed, and then UDP is told to go on. -/
theorem failed_v6 (put : DatagramsPutOff p t Q ss.udp) {t' : Nat} {now : U64} {hop : U128} {mid : p.Sockets}
    (run : (socketUpper p.tcp p.udp).failed_v6 ss now hop = ok mid)
    (goes : (socketUpper p.tcp p.udp).unblocked mid = ok after) : DatagramsPutOff p t' Q' after.udp := by
  obtain ⟨_, _, _, -, failed, drained, -⟩ := socket_failed_v6_eq run
  obtain ⟨_, _, -, tells, rfl⟩ := StackEffect.socket_unblocked_ran goes
  refine told (drained.toPulls.keeps (Q := Timed udpMem) (fun pull timed => timed.kept (pull_kept (metasOk p) (payloadsOk p) (rowsOk p) pull).putsOffNone) ?_) tells
  exact failed_v6_timed (rowsOk p) (metasOk p) (payloadsOk p) put.timed failed

/-- The sockets take the interface's latest configuration. -/
theorem sync (put : DatagramsPutOff p t Q ss.udp) {t' : Nat} {s : p.Iface}
    (run : iface.InterfaceOf.sync_sockets_slow p.link.mem p.ip.mem p.tcp p.udp s ss = ok after) : DatagramsPutOff p t' Q' after.udp := by
  obtain ⟨_, _, _, _, sync⟩ := sync_sockets_slow_iff.1 run
  obtain ⟨_, _, -, tells, rfl⟩ := StackEffect.socket_unblocked_ran sync.unblocked
  refine told (us := { ss.udp with udp := _ }) (check_sources_timed (rowsOk p) ?_ sync.checks) tells
  exact put.timed.kept (SendsKept.of_rows rfl rfl).putsOffNone

/-- A report of a size changes no socket. -/
theorem learned (put : DatagramsPutOff p t Q ss.udp) {lesson}
    (run : (socketUpper p.tcp p.udp).too_big_taken ss = ok (lesson, after)) : DatagramsPutOff p t Q after.udp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken p.tcp p.udp ss = ok (lesson, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken at run
  obtain ⟨⟨lesson, _⟩, -, run⟩ := Library.bind_ok_inv run
  cases lesson with
  | some => cases (Library.ok_pair_inj run).2; exact put
  | none =>
    obtain ⟨⟨_, _⟩, learned, run⟩ := Library.bind_ok_inv run
    cases (Library.ok_pair_inj run).2
    cases (Library.ok_pair_inj learned).2
    exact put.kept rfl (.of_rows rfl rfl)

/-- UDP takes what is handed to the sockets, or it is not for UDP. -/
theorem arrive (put : DatagramsPutOff p t Q ss.udp) {now : U64} {record answer}
    (run : (socketUpper p.tcp p.udp).arrive ss now record = ok (answer, after)) : DatagramsPutOff p t Q after.udp := by
  rcases socket_arrive_udp_ran run with same | ⟨count, _, took⟩
  · rwa [same]
  · exact put.kept count (arrive_kept (now := now) (rowsOk p) took)

theorem pull_all (put : DatagramsPutOff p t Q us) {now : U64} {handed : Bool}
    (run : sockets.udp.UdpSockets.pull_all p.udp us now = ok (handed, next)) :
    DatagramsPutOff p t (fun source destination tos => now.val = t ∧ Q source destination tos) next := by
  obtain ⟨_, -, taken⟩ := StackEffect.udpSockets_pull_all_taken run
  clear run
  generalize false = had at taken
  induction taken with
  | last once _ =>
    obtain ⟨answer, pull, none_, after⟩ := pull_once_inv once
    cases answer <;> cases none_
    exact ((PutOffOnly.pulled (metasOk p) (payloadsOk p) (rowsOk p) put pull).weaker fun _ _ _ ⟨now_, some_, holds⟩ =>
      ⟨after.count_eq ▸ some_, now_, holds⟩)
  | up once _ ih | passed once _ _ _ ih =>
    obtain ⟨_, pull, -, after⟩ := pull_once_inv once
    exact ih (put.kept after.count_eq (pull_kept (metasOk p) (payloadsOk p) (rowsOk p) pull))

/-- The transports hand up their reports. What is put off after that was put off at the time of the pull. -/
theorem pull {now : U64} {Q : U64 → Address → Address → U8 → Prop} (put : ∀ t : U64, DatagramsPutOff p t.val (Q t) ss.udp)
    (run : sockets.upper.SocketSet.pull_transports p.tcp p.udp ss now = ok after) (t : U64) :
    DatagramsPutOff p t.val (fun source destination tos => now = t ∧ Q t source destination tos) after.udp := by
  obtain ⟨_, _, -, -, -, calls⟩ := socket_pull_transports_calls run
  generalize after.udp_quiet = quiet at calls
  cases calls with
  | drained pulled _ => exact ((put t).pull_all pulled).weaker fun _ _ _ => .imp_left UScalar.eq_of_val_eq
  | quiet _ empty =>
    refine PutOffOnly.none_ fun {i sock} read => by_contra fun on => ?_
    obtain ⟨_, ⟨es, _, _, view, most, rfl⟩, holds⟩ := (put ss.udp.udp.deferred_at).rows read on
    have waits : 0 < sock.waiting.val := Nat.pos_of_ne_zero fun none_ => on (UScalar.eq_of_val_eq none_)
    have some_ := (holds rfl (es[0]'(by omega)) (List.mem_take_iff_getElem.2 ⟨0, by omega, rfl⟩)).1
    have counted := empty
    unfold sockets.udp.UdpSockets.waiting at counted
    rw [ite_eq_right some_] at counted
    obtain ⟨n, count, -⟩ := Library.bind_ok_inv counted
    have inside : i.val < n.val := by
      by_contra past
      exact nomatch Library.ok_inj (((rowsOk p).past _ _ _ count (Nat.le_of_not_lt past)).symm.trans read)
    have none_ := (udp_waiting_false_iff p.udp p.storage.udpLayer.rows ss.udp count (absurd · some_)).2.mp empty _ _ inside read
    have none_ : es.length = 0 := view.len.symm.trans (congrArg _ none_)
    omega

theorem finish (put : DatagramsPutOff p t Q ss.udp) {n : Usize} (table : UdpSocketOccupiedTable p.udp after.udp n) {swept : Bool}
    (run : sockets.upper.SocketSet.finish_egress_poll p.tcp p.udp ss = ok (swept, after)) : DatagramsPutOff p t Q after.udp := by
  obtain ⟨_, _, -, -, swept, rfl⟩ := StackEffect.socketSet_finish_egress_poll_ran run
  have reused := StackEffect.UdpSwept.reused p.storage.udpLayer p.storage.udpEntries p.storage.udpMemory swept
  refine .of_table table (PutOffOnly.kept (PutOffOnly.weaker put fun _ _ _ => And.right) fun i new read on => ?_)
  obtain ⟨old, was, one⟩ := (reused.back p.storage.udpLayer.rows read).resolve_right fun ⟨_, _, _, bare⟩ =>
    on (congrArg (·.waiting) bare.unbound)
  refine ⟨old, was, by rw [reused.layer], ?_⟩
  cases one with
  | same => exact .same on rfl rfl
  | settled => exact absurd rfl on
  | refit _ _ refit => exact absurd (congrArg (·.waiting) refit.is) on

end DatagramsPutOff

#print axioms DatagramsPutOff.sync
#print axioms DatagramsPutOff.pull
#print axioms DatagramsPutOff.arrive

end StackGlue.Poll
