import StackProofs.Top.Glue.PollTcpTableRanPull
import StackProofs.Top.Glue.PollTcpTableRanSettings
import FictionetStack.Groups.sockets_tag_of
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_abort_before_open
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_open_refused
import FictionetStack.Groups.sockets_TcpEntry_EMPTY
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_listen_after_time_wait
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_open_passive
import FictionetStack.Groups.sockets_SocketSet_add_tcp
import FictionetStack.Groups.sockets_tcp_TcpSockets_add_loop
import FictionetStack.Groups.sockets_tcp_TcpSockets_finish_open
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_listen

/-! # `add_tcp` and `listen` as host calls, and the pieces of every open -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage
open TcpLayerTopJoin (openedRow)

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {udp : sockets.UdpMemory UM UE U P Rows Addr}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "OpenAnswer" => core.result.Result fictionet_interface_streams.tcp.TcpName
  fictionet_interface_streams.tcp.TcpError

theorem tcp_finish_open_ran {ts ts' : TcpSocks} {at_ : Usize} {nm : fictionet_interface_streams.tcp.TcpName}
    {listen : sockets.ListenEndpoint}
    (run : sockets.tcp.TcpSockets.finish_open tcp ts at_ nm listen = ok ts') : TcpTableRan tcp laws mtu opens ts ts' := by
  unfold sockets.tcp.TcpSockets.finish_open at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨ts1, mark, run⟩ := Library.bind_ok_inv run
  exact (TcpTableRan.of_host (two := ts1) (by simpa using tcp_mark_input_host mark)).trans (tcp_give_changed_ran run)

theorem tcp_abort_before_open_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    (run : sockets.tcp_calls.TcpSockets.abort_before_open tcp ts at_ = ok ts') : TcpTableRan tcp laws mtu opens ts ts' := by
  unfold sockets.tcp_calls.TcpSockets.abort_before_open at run
  obtain ⟨⟨aborted, host⟩, abort, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨⟨host1, _⟩, answer, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have same : host1 = host := by cases aborted <;> exact (Library.ok_pair_inj answer).1.symm
  subst host1
  have ran : TcpTableRan tcp laws mtu opens ts { ts with host } := .of_abort_at law abort
  split at run
  · exact ran.then_host (tcp_mark_input_host run)
  · cases Library.ok_inj run; exact ran

/-- What an open does once the host refused it: one more try after the reports. `again`
is that try. -/
theorem tcp_open_refused_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks}
    {call : fictionet_interface_streams.tcp.TcpHostCall} {error : fictionet_interface_streams.tcp.TcpError}
    {result : OpenAnswer}
    (again : ∀ {one : TcpSocks} {host answer}, TcpTableRan tcp laws mtu opens ts one →
      one.host.device_mtu = ts.host.device_mtu → Tcp.host_call TcpMem one.host one.now call = ok (answer, host) →
      TcpTableRan tcp laws mtu opens one { one with host })
    (run : sockets.tcp_calls.TcpSockets.open_refused tcp ts call error = ok (result, ts')) :
    TcpTableRan tcp laws mtu opens ts ts' := by
  unfold sockets.tcp_calls.TcpSockets.open_refused at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨⟨_, ts1⟩, pulled, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    have ran : TcpTableRan tcp laws mtu opens ts ts1 := tcp_pull_reports_ran law pulled
    split at run
    · obtain ⟨⟨answer, host⟩, called, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have last : ts' = { ts1 with host } := by cases answer <;> exact (Library.ok_pair_inj run).2.symm
      subst last
      exact ran.trans (again ran (tcp_pull_reports_keeps_mtu law pulled) called)
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ran
  · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _

theorem tcp_open_passive_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize} {port : U16}
    {bound : fictionet_interface_streams.tcp.TcpBound} {result : OpenAnswer} (asked : opens at_)
    (run : sockets.tcp_calls.TcpSockets.open_passive tcp ts at_ port bound = ok (result, ts')) :
    TcpTableRan tcp laws mtu opens ts ts' := by
  unfold sockets.tcp_calls.TcpSockets.open_passive at run
  obtain ⟨⟨answer, host⟩, called, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have within : ∀ row, openedRow (.OpenPassive at_ port bound) = some row → opens row :=
    fun _ same => by cases same; exact asked
  have ran : TcpTableRan tcp laws mtu opens ts { ts with host } :=
    .of_host_call (call := .OpenPassive at_ port bound) ⟨nofun, nofun⟩ nofun within called
  cases answer with
  | Refused _ =>
    exact ran.trans (tcp_open_refused_ran law (call := .OpenPassive at_ port bound)
      (fun _ _ called => .of_host_call (call := .OpenPassive at_ port bound) ⟨nofun, nofun⟩ nofun within called) run)
  | Named _ | Taken | Received _ | Status _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ran

/-- `add_tcp` makes no host call. -/
theorem public_tcp_add_ran {ss ss' : Socks} {result : core.result.Result sockets.TcpHandle sockets.Full}
    (run : sockets.SocketSet.add_tcp tcp udp ss = ok (result, ss')) : TcpTableRan tcp laws mtu opens ss.tcp ss'.tcp := by
  unfold sockets.SocketSet.add_tcp sockets.tcp.TcpSockets.add at run
  obtain ⟨⟨_, _⟩, added, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  obtain ⟨_, _, added⟩ := Library.bind_ok_inv added
  obtain ⟨⟨_, _, _⟩, _, added⟩ := Library.bind_ok_inv added
  simp only [Std.uncurry_apply_pair] at added
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj added
  exact .of_host rfl

/-- `listen` makes a passive OPEN of the handle's row, an ABORT and a second one after a TIME-WAIT, and
then one call for each setting. -/
theorem public_tcp_listen_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {h : sockets.TcpHandle}
    {endpoint : sockets.ListenEndpoint} {result : core.result.Result Unit sockets.tcp.ListenError}
    (asked : ∀ at_, sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_) → opens at_)
    (run : sockets.tcp_calls.TcpSockets.listen tcp ts h endpoint = ok (result, ts')) :
    TcpTableRan tcp laws mtu opens ts ts' := by
  unfold sockets.tcp_calls.TcpSockets.listen at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => dsimp only at run; obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
  | Ok at_ =>
    have asked := asked at_ row
    dsimp only at run
    split at run
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨⟨opened, ts1⟩, open_, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have ran : TcpTableRan tcp laws mtu opens ts ts1 := tcp_open_passive_ran law asked open_
      cases opened with
      | Ok _ =>
        obtain ⟨_, finished, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        exact ran.trans (tcp_finish_open_ran finished)
      | Err _ =>
        obtain ⟨⟨_, ts2⟩, waited, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have ran2 : TcpTableRan tcp laws mtu opens ts ts2 := by
          unfold sockets.tcp_calls.TcpSockets.listen_after_time_wait at waited
          obtain ⟨_, _, waited⟩ := Library.bind_ok_inv waited
          obtain ⟨_, _, waited⟩ := Library.bind_ok_inv waited
          split at waited
          · obtain ⟨_, aborted, waited⟩ := Library.bind_ok_inv waited
            obtain ⟨⟨again, _⟩, open2, waited⟩ := Library.bind_ok_inv waited
            simp only [Std.uncurry_apply_pair] at waited
            have ran1 := ran.trans ((tcp_abort_before_open_ran law aborted).trans (tcp_open_passive_ran law asked open2))
            cases again <;> (obtain ⟨_, rfl⟩ := Library.ok_pair_inj waited; exact ran1)
          · obtain ⟨_, rfl⟩ := Library.ok_pair_inj waited; exact ran
        obtain ⟨named, _, run⟩ := Library.bind_ok_inv run
        cases named with
        | Continue _ =>
          obtain ⟨_, finished, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact ran2.trans (tcp_finish_open_ran finished)
        | Break _ =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
          exact ran2

/-- `add_tcp` changes the TCP table alone. -/
theorem tcp_add_only {ss ss' : Socks} {result : core.result.Result sockets.TcpHandle sockets.Full}
    (run : sockets.SocketSet.add_tcp tcp udp ss = ok (result, ss')) : ss' = { ss with tcp := ss'.tcp } := by
  unfold sockets.SocketSet.add_tcp at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  rfl

#print axioms public_tcp_add_ran
#print axioms public_tcp_listen_ran

end StackGlue.Poll
