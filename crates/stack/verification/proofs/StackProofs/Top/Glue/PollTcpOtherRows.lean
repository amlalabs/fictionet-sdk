import FictionetStack.Groups.sockets_listener_SocketSet_nothing_to_hand_over
import FictionetStack.Groups.sockets_tcp_TcpSockets_status
import FictionetStack.Groups.sockets_tcp_TcpSockets_syn_acknowledged
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_next_of
import StackProofs.Top.Glue.PollPublicListenerSteps
import StackProofs.Top.Glue.PollPublicNetListenerHandlesCore
import StackProofs.Top.Glue.PollPublicReachedSettingsCalls
import StackProofs.Top.Glue.PollTcpRowSame

/-! # A call on one socket leaves every other socket as it is

`TcpSocketSame`: the socket of a handle has the row it had, with its memory, and every read of it answers as before. The steps of
the calls on a listener leave it so when they name another row, and `add_tcp` when the row is in use. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage
open TcpLayerTopInv (TcpStorageLaws)
open TcpProtoSpec.HostCalls (rowPlaces)
open StackEffect.StorageSliceVec (TcpMemoryLaws)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {k h : sockets.TcpHandle} {slot : Usize}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "EntriesRef" => tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst
local notation "EntriesMut" => tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst
local notation "Mem" => tcp.fictionet_layer_tcpmemoryMemoryInst

/-- The socket of `k` has the row it had, with the memory it had, and each read of it answers as before. Which socket comes
next in a listener is not said. -/
structure TcpSocketStill (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (k : sockets.TcpHandle) (before after : Socks) : Prop where
  row_of : sockets.tcp.TcpSockets.row_of tcp after.tcp k = sockets.tcp.TcpSockets.row_of tcp before.tcp k
  state_at : ∀ {slot}, sockets.tcp.TcpSockets.row_of tcp before.tcp k = ok (.Ok slot) →
    sockets.tcp.TcpSockets.state_at tcp after.tcp slot = sockets.tcp.TcpSockets.state_at tcp before.tcp slot
  status : sockets.tcp.TcpSockets.status tcp after.tcp k = sockets.tcp.TcpSockets.status tcp before.tcp k
  syn_acknowledged : sockets.tcp.TcpSockets.syn_acknowledged tcp after.tcp k =
    sockets.tcp.TcpSockets.syn_acknowledged tcp before.tcp k
  nothing_to_hand_over : sockets.listener.SocketSet.nothing_to_hand_over tcp udp after k =
    sockets.listener.SocketSet.nothing_to_hand_over tcp udp before k
  options : sockets.tcp.TcpSockets.options tcp after.tcp k = sockets.tcp.TcpSockets.options tcp before.tcp k
  places : ∀ {slot}, sockets.tcp.TcpSockets.row_of tcp before.tcp k = ok (.Ok slot) →
    rowPlaces tcp.fictionet_layer_tcpmemoryMemoryInst after.tcp.host.rows slot.val =
      rowPlaces tcp.fictionet_layer_tcpmemoryMemoryInst before.tcp.host.rows slot.val

/-- And the same socket comes next. -/
structure TcpSocketSame (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (k : sockets.TcpHandle) (before after : Socks) : Prop extends TcpSocketStill tcp udp k before after where
  next_of : sockets.tcp_calls.TcpSockets.next_of tcp after.tcp k = sockets.tcp_calls.TcpSockets.next_of tcp before.tcp k

variable {before after last : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}

namespace TcpSocketStill

theorem refl (set : Socks) : TcpSocketStill tcp udp k set set :=
  ⟨rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem trans (first : TcpSocketStill tcp udp k before after) (second : TcpSocketStill tcp udp k after last) :
    TcpSocketStill tcp udp k before last where
  row_of := second.row_of.trans first.row_of
  state_at row := (second.state_at (first.row_of.trans row)).trans (first.state_at row)
  status := second.status.trans first.status
  syn_acknowledged := second.syn_acknowledged.trans first.syn_acknowledged
  nothing_to_hand_over := second.nothing_to_hand_over.trans first.nothing_to_hand_over
  options := second.options.trans first.options
  places row := (second.places (first.row_of.trans row)).trans (first.places row)

/-- TCP's row stayed but for its reports, and the entry but for those and for the socket that comes next. -/
private theorem of_entry (laws : TcpStorageLaws Mem) (sized : StackEffect.TcpTableSized tcp before.tcp)
    (row : sockets.tcp.TcpSockets.row_of tcp before.tcp k = ok (.Ok slot))
    (same : TcpTop.SameButReports Mem slot before.tcp.host after.tcp.host)
    (entry : ∀ {es e}, (EntriesRef).as_ref before.tcp.entries = ok es → es[slot]? = some e →
      ∃ es' icmp abandoned next, (EntriesRef).as_ref after.tcp.entries = ok es' ∧
        es'[slot]? = some { e with icmp, abandoned, next }) :
    TcpSocketStill tcp udp k before after := by
  obtain ⟨_, _, counted, -⟩ := sized
  obtain ⟨es, e, read, place, here, tag⟩ := tcpSockets_row_of_ok_iff.mp row
  obtain ⟨es', icmp, abandoned, next, read', here'⟩ := entry read here
  have row' : sockets.tcp.TcpSockets.row_of tcp after.tcp k = ok (.Ok slot) :=
    tcpSockets_row_of_ok_iff.mpr ⟨es', _, read', place, here', tag⟩
  have state : sockets.tcp.TcpSockets.state_at tcp after.tcp slot = sockets.tcp.TcpSockets.state_at tcp before.tcp slot := by
    simp only [sockets.tcp.TcpSockets.state_at, same.row_state counted]
  have name_ : sockets.tcp.TcpSockets.name_at tcp before.tcp slot = ok (e.opened.map (⟨slot, ·⟩)) := by
    simp only [sockets.tcp.TcpSockets.name_at, read, Std.bind_ok, core.slice.Slice.get, here]
    cases e.opened <;> rfl
  have name' : sockets.tcp.TcpSockets.name_at tcp after.tcp slot = ok (e.opened.map (⟨slot, ·⟩)) := by
    simp only [sockets.tcp.TcpSockets.name_at, read', Std.bind_ok, core.slice.Slice.get, here']
    cases e.opened <;> rfl
  have listened (state) : sockets.tcp.TcpSockets.listened_at tcp after.tcp slot state =
      sockets.tcp.TcpSockets.listened_at tcp before.tcp slot state := by
    simp only [sockets.tcp.TcpSockets.listened_at, read, read', Std.bind_ok, core.slice.Slice.get, here, here']
  refine ⟨row'.trans row.symm, fun row_ => ?_, ?_, ?_, ?_, ?_, fun row_ => ?_⟩
  · cases Library.ok_inj (row.symm.trans row_)
    exact state
  · have status : sockets.tcp.TcpSockets.status_at tcp after.tcp slot =
        sockets.tcp.TcpSockets.status_at tcp before.tcp slot := by
      have told (generation) := TcpTop.SameButReports.status (who := ⟨slot, generation⟩) counted same
      simp only [sockets.tcp.TcpSockets.status_at, state, name_, name', Std.bind_ok]
      congr 1; funext state
      rcases e.opened with _ | generation <;>
        simp only [Option.map_none, Option.map_some, told, Std.bind_ok, Std.bind_assoc, uncurry_apply_pair]
      on_goal 2 => congr 1; funext found; cases found <;> cases state
      all_goals simp only [Std.bind_assoc, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte,
        sockets.tcp.TcpSockets.buffer_sizes, same.buffer_sizes counted, same.row_unread counted,
        same.row_may_send counted,
        same.row_may_recv counted, same.row_can_send counted, same.row_ready counted, listened]
    simp only [sockets.tcp.TcpSockets.status, row, row', Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch, status]
  · simp only [sockets.tcp.TcpSockets.syn_acknowledged, row, row', Std.bind_ok, same.row_syn_acknowledged counted]
  · simp only [sockets.listener.SocketSet.nothing_to_hand_over, sockets.tcp_data.TcpSockets.peek, row, row', Std.bind_ok,
      sockets.tcp_data.TcpSockets.recv_name, name_, name']
    rcases e.opened with _ | generation
    · simp only [Option.map_none, Std.bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    · simp only [Option.map_some, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
        TcpTop.SameButReports.readable (who := ⟨slot, generation⟩) counted same, sockets.tcp_data.TcpSockets.recv_empty,
        sockets.tcp_data.TcpSockets.listens, same.row_state counted,
        TcpTop.SameButReports.read_refusal (who := ⟨slot, generation⟩) counted same]
  · simp only [sockets.tcp.TcpSockets.options, sockets.tcp.TcpSockets.settings_at, row, row', read, read', Std.bind_ok,
      core.result.Result.Insts.CoreOpsTry.branch, core.slice.Slice.get, here, here']
  · cases Library.ok_inj (row.symm.trans row_)
    exact same.places counted laws

end TcpSocketStill

namespace TcpSocketSame

theorem refl (set : Socks) : TcpSocketSame tcp udp k set set := ⟨.refl set, rfl⟩

theorem trans (first : TcpSocketSame tcp udp k before after) (second : TcpSocketSame tcp udp k after last) :
    TcpSocketSame tcp udp k before last :=
  ⟨first.toTcpSocketStill.trans second.toTcpSocketStill, second.next_of.trans first.next_of⟩

/-- A row that stayed as it was reads as before. -/
theorem of_row (laws : TcpStorageLaws Mem) (sized : StackEffect.TcpTableSized tcp before.tcp)
    (row : sockets.tcp.TcpSockets.row_of tcp before.tcp k = ok (.Ok slot))
    (same : TcpRowSame tcp slot before.tcp after.tcp) :
    TcpSocketSame tcp udp k before after := by
  have still : TcpSocketStill tcp udp k before after := .of_entry laws sized row same.row fun {_ e} read here =>
    have ⟨es, icmp, abandoned, now⟩ := same.entry read here
    ⟨es, icmp, abandoned, e.next, now⟩
  obtain ⟨_, _, read, _, here, _⟩ := tcpSockets_row_of_ok_iff.mp row
  obtain ⟨_, _, _, read', here'⟩ := same.entry read here
  exact ⟨still, by simp only [sockets.tcp_calls.TcpSockets.next_of, row, still.row_of, read, read', Std.bind_ok,
    core.slice.Slice.get, here, here']⟩

end TcpSocketSame

/-! ## The calls -/

section

variable {before after : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} {table : sockets.tcp.TcpSockets TM TE B G C O}
  (laws : TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst) (memory : TcpMemoryLaws tcp)
  (law : SliceLawful tcp.coreconvertAsRefSelf_EntriesSliceTcpEntryInst tcp.coreconvertAsMutSelf_EntriesSliceTcpEntryInst)
  (sized : StackEffect.TcpTableSized tcp before.tcp)
  (row : sockets.tcp.TcpSockets.row_of tcp before.tcp k = ok (.Ok slot))
include laws memory law sized row

theorem socketSet_add_tcp_others (used : TcpEntryInUse tcp before.tcp slot) {buffers answer}
    (run : sockets.SocketSet.add_tcp tcp udp before buffers = ok (answer, after)) : TcpSocketSame tcp udp k before after :=
  .of_row laws sized row (socketSet_add_tcp_same laws memory law sized used run)

omit memory in
/-- To write which socket comes next, of this one or another, changes nothing else of it. -/
theorem tcpSockets_set_next_still {next} (run : sockets.tcp_calls.TcpSockets.set_next tcp before.tcp h next = ok table) :
    TcpSocketStill tcp udp k before { before with tcp := table } := by
  have alone := set_next_only run
  refine .of_entry laws sized row ?_ fun {es e} read here => ?_
  · rw [alone]; exact .of_row laws (fun counted => ⟨_, counted⟩) rfl
  rcases tcpSockets_set_next_written run with same | ⟨was, back, at_, lent, wrote, -⟩
  · exact ⟨es, e.icmp, e.abandoned, e.next, by rw [same]; exact read, here⟩
  · have ⟨again, now⟩ := tcp_entry_lent_written law lent wrote
    cases Library.ok_inj (again.symm.trans read)
    by_cases own : slot = at_
    · subst own
      refine ⟨_, e.icmp, e.abandoned, next, now, ?_⟩
      rw [here, Option.map_some]
      exact slice_set_opt_some_getElem?_self _ _ _
        (List.getElem?_eq_some_iff.mp ((slice_getElem?_eq_val ..).symm.trans here)).1
    · obtain ⟨_, _, now, same⟩ := tcp_entry_elsewhere law lent wrote own
      exact ⟨_, e.icmp, e.abandoned, e.next, now, same.trans here⟩

variable (other : ∀ at_, sockets.tcp.TcpSockets.row_of tcp before.tcp h = ok (.Ok at_) → slot ≠ at_)
include other

theorem tcpSockets_listen_others {endpoint answer}
    (run : sockets.tcp_calls.TcpSockets.listen tcp before.tcp h endpoint = ok (answer, table)) :
    TcpSocketSame tcp udp k before { before with tcp := table } :=
  .of_row laws sized row (tcpSockets_listen_keeps (.refl laws _)
    (fun at_ row => tcpRowSame_steps laws memory law (other at_ row)) laws run)

theorem tcpSockets_set_options_others {options answer}
    (run : sockets.tcp.TcpSockets.set_options tcp before.tcp h options = ok (answer, table)) :
    TcpSocketSame tcp udp k before { before with tcp := table } :=
  .of_row laws sized row (tcpSockets_set_options_keeps (.refl laws _)
    (fun at_ row => tcpRowSame_steps laws memory law (other at_ row)) run)

theorem tcpSockets_set_next_others {next}
    (run : sockets.tcp_calls.TcpSockets.set_next tcp before.tcp h next = ok table) :
    TcpSocketSame tcp udp k before { before with tcp := table } := by
  have alone := set_next_only run
  refine .of_row laws sized row ?_
  rcases tcpSockets_set_next_written run with same | ⟨_, _, _, lent, wrote, named⟩
  · rw [alone, same]; exact .refl laws _
  · rw [alone]; exact (tcpRowSame_steps laws memory law (other _ named)).wrote lent wrote rfl ⟨rfl, rfl, id⟩

theorem socketSet_remove_tcp_others {answer}
    (run : sockets.SocketSet.remove_tcp tcp udp before h = ok (answer, after)) : TcpSocketSame tcp udp k before after := by
  rcases StackEffect.socketSet_remove_tcp_iff.mp run with ⟨_, _, rfl⟩ | ⟨at_, _, named, removed, _, rfl⟩
  · exact .refl _
  · exact .of_row laws sized row ((tcpRowSame_steps laws memory law (other at_ named)).remove removed)

theorem socketSet_release_tcp_others {answer}
    (run : sockets.SocketSet.release_tcp tcp udp before h = ok (answer, after)) : TcpSocketSame tcp udp k before after := by
  rcases StackEffect.socketSet_release_tcp_iff.mp run with ⟨_, _, rfl⟩ | ⟨at_, _, named, released, _, rfl⟩
  · exact .refl _
  · exact .of_row laws sized row ((tcpRowSame_steps laws memory law (other at_ named)).release released)

end

end StackGlue.Poll
