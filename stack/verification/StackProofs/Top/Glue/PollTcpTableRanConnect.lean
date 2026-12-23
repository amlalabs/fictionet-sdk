import StackProofs.Top.Glue.PollTcpTableRanOpen
import FictionetStack.Groups.sockets_tcp_calls_bad_remote
import FictionetStack.Groups.sockets_tcp_calls_TcpSockets_connect
import FictionetStack.Groups.sockets_tcp_calls_active_ends

/-! # `connect` as host calls

The interface's device MTU goes to the host first, and the open reads it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM TE B G C O : Type} {tcp : sockets.TcpMemory TM TE B G C O}
  {laws : TcpLayerTopInv.TcpStorageLaws tcp.fictionet_layer_tcpmemoryMemoryInst} {mtu : U32} {opens : Usize → Prop}

local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "OpenAnswer" => core.result.Result fictionet_interface_streams.tcp.TcpName
  fictionet_interface_streams.tcp.TcpError

private theorem open_active_once_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    {ends : sockets.tcp_calls.Active} {result : OpenAnswer} (asked : opens at_) (set : ts.host.device_mtu = mtu)
    (v6 : ∀ a, ends.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device mtu)
    (run : sockets.tcp_calls.TcpSockets.open_active_once tcp ts at_ ends = ok (result, ts')) :
    TcpTableRan tcp laws mtu opens ts ts' := by
  unfold sockets.tcp_calls.TcpSockets.open_active_once at run
  obtain ⟨⟨answer, host⟩, called, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have ran : TcpTableRan tcp laws mtu opens ts { ts with host } := .of_open_active set v6 asked called
  cases answer with
  | Refused _ =>
    exact ran.trans (tcp_open_refused_ran law
      (fun _ kept called => .of_open_active (kept.trans (ran.mtu_set set)) v6 asked called) run)
  | Named _ | Taken | Received _ | Status _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ran

private theorem retry_ephemeral_ran (law : RowsLawful TcpRows) {at_ : Usize} {count : U32} (asked : opens at_)
    (counted : sockets.tcp.EPHEMERAL_COUNT = ok count) :
    ∀ (left : Nat) {ts ts' : TcpSocks} {ends : sockets.tcp_calls.Active} {tries : U32} {result : OpenAnswer},
      count.val - tries.val ≤ left → ts.host.device_mtu = mtu →
      (∀ a, ends.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device mtu) →
      sockets.tcp_calls.TcpSockets.retry_ephemeral_loop tcp ts at_ ends tries = ok (result, ts') →
      TcpTableRan tcp laws mtu opens ts ts' := by
  intro left
  induction left with
  | zero =>
    intro ts ts' ends tries result bound _ _ run
    rw [sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.eq_def, counted, Std.bind_ok,
      ite_eq_right (by intro less; change tries.val < count.val at less; omega)] at run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact .refl _
  | succ left ih =>
    intro ts ts' ends tries result bound set v6 run
    rw [sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.eq_def, counted, Std.bind_ok] at run
    split at run
    · rename_i less
      obtain ⟨port, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, add, run⟩ := Library.bind_ok_inv run
      have nextVal : next.val = tries.val + 1 := by
        have sum := UScalar.add_equiv tries 1#u32
        rw [add] at sum
        simpa using sum.2.1
      obtain ⟨⟨opened, ts1⟩, open_, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have ran : TcpTableRan tcp laws mtu opens ts ts1 :=
        open_active_once_ran law asked (ends := { ends with «local» := { ends.local with port } }) set v6 open_
      obtain ⟨⟨ts2, _, _⟩, again, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have same : ts2 = ts1 := by
        cases opened with
        | Ok _ => exact (Library.ok_pair_inj again).1.symm
        | Err _ =>
          obtain ⟨_, _, again⟩ := Library.bind_ok_inv again
          exact (Library.ok_pair_inj again).1.symm
      subst ts2
      split at run
      · exact ran.trans (ih (ends := { ends with «local» := { ends.local with port } })
          (by change tries.val < count.val at less; omega) (ran.mtu_set set) v6 run)
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ran
    · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact .refl _

private theorem open_active_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    {ends : sockets.tcp_calls.Active} {drawn : Bool} {result : OpenAnswer} (asked : opens at_) (set : ts.host.device_mtu = mtu)
    (v6 : ∀ a, ends.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device mtu)
    (run : sockets.tcp_calls.TcpSockets.open_active tcp ts at_ ends drawn = ok (result, ts')) :
    TcpTableRan tcp laws mtu opens ts ts' := by
  unfold sockets.tcp_calls.TcpSockets.open_active at run
  obtain ⟨⟨opened, ts1⟩, open_, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have ran : TcpTableRan tcp laws mtu opens ts ts1 := open_active_once_ran law asked set v6 open_
  cases opened with
  | Ok _ => dsimp only at run; obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ran
  | Err error =>
    cases error <;> dsimp only at run
    case ConnectionAlreadyExists =>
      split at run
      · unfold sockets.tcp_calls.TcpSockets.retry_ephemeral at run
        obtain ⟨count, counted⟩ : ∃ count, sockets.tcp.EPHEMERAL_COUNT = ok count := by
          have again := run
          rw [sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.eq_def] at again
          obtain ⟨count, counted, _⟩ := Library.bind_ok_inv again
          exact ⟨count, counted⟩
        exact ran.trans (retry_ephemeral_ran law asked counted _ (Nat.le_refl _) (ran.mtu_set set) v6 run)
      · obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ran
    all_goals obtain ⟨_, rfl⟩ := Library.ok_pair_inj run; exact ran

private theorem draw_port_keeps {cx cx' : iface.context.Context} {port : U16}
    (run : iface.context.Context.draw_port cx = ok (port, cx')) : cx'.device_ip_mtu = cx.device_ip_mtu := by
  unfold iface.context.Context.draw_port at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
  rfl

/-- The ends of an open to an IPv6 peer are chosen only on a device that carries IPv6. -/
theorem tcp_active_ends_v6 {cx : iface.context.Context} {remote : sockets.Endpoint}
    {endpoint : sockets.ListenEndpoint} {chosen : fictionet_core.addresses.Address × Bool}
    (run : sockets.tcp_calls.active_ends cx remote endpoint = ok (.Ok chosen))
    (a : Std.Array U8 16#usize) (v6 : remote.address = .V6 a) : 1280 ≤ cx.device_ip_mtu.val := by
  unfold sockets.tcp_calls.active_ends iface.context.Context.impl.device_ip_mtu at run
  rw [v6] at run
  simp only [Std.bind_ok] at run
  split at run
  · cases Library.ok_inj run
  · rename_i enough
    have least : fictionet_layer_link.nd.MIN_LINK_MTU.val = 1280 := by
      unfold fictionet_layer_link.nd.MIN_LINK_MTU; rfl
    have : ¬ cx.device_ip_mtu.val < fictionet_layer_link.nd.MIN_LINK_MTU.val := enough
    omega

/-- `connect` makes an ABORT if the socket listens or is in TIME-WAIT, an active OPEN of the
handle's row, more of them while a drawn port is taken, and one call for each setting. -/
theorem public_tcp_connect_ran (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {cx cx' : iface.context.Context}
    {h : sockets.TcpHandle} {remote : sockets.Endpoint} {endpoint : sockets.ListenEndpoint}
    {result : core.result.Result Unit sockets.tcp.ConnectError} (device : cx.device_ip_mtu = mtu)
    (asked : ∀ at_, sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_) → opens at_)
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts h cx remote endpoint = ok (result, ts', cx')) :
    TcpTableRan tcp laws mtu opens ts ts' := by
  have quiet : ∀ {answer : core.result.Result Unit sockets.tcp.ConnectError} {one : TcpSocks} {context},
      ok (answer, one, context) = ok (result, ts', cx') → ts' = one :=
    fun same => (Prod.mk.inj (Library.ok_pair_inj same).2).1.symm
  unfold sockets.tcp_calls.TcpSockets.connect at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => cases quiet run; exact .refl _
  | Ok _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨ends, picked, run⟩ := Library.bind_ok_inv run
      obtain ⟨chosen, branch, run⟩ := Library.bind_ok_inv run
      have v6 : ∀ {val}, chosen = .Continue val → ∀ a, remote.address = .V6 a →
          TcpProtoSpec.HostCalls.tcpV6Device mtu := by
        intro val went a there
        cases ends with
        | Err _ =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch] at branch
          rw [went] at branch; cases Library.ok_inj branch
        | Ok _ => exact .inr (device ▸ tcp_active_ends_v6 picked a there)
      cases chosen with
      | Break _ =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        cases quiet run; exact .refl _
      | Continue val =>
        obtain ⟨_, drawn⟩ := val
        obtain ⟨⟨cx1, _⟩, draw, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have kept : cx1.device_ip_mtu = cx.device_ip_mtu := by
          split at draw
          · obtain ⟨⟨_, _⟩, drew, draw⟩ := Library.bind_ok_inv draw
            simp only [Std.uncurry_apply_pair] at draw
            obtain ⟨rfl, _⟩ := Library.ok_pair_inj draw
            exact draw_port_keeps drew
          · obtain ⟨rfl, _⟩ := Library.ok_pair_inj draw; rfl
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨ts1, aborted, run⟩ := Library.bind_ok_inv run
        have first : TcpTableRan tcp laws mtu opens ts ts1 := by
          split at aborted
          · exact tcp_abort_before_open_ran law aborted
          · cases Library.ok_inj aborted; exact .refl _
        obtain ⟨read, reads, run⟩ := Library.bind_ok_inv run
        obtain ⟨host, sets, run⟩ := Library.bind_ok_inv run
        unfold iface.context.Context.impl.device_ip_mtu at reads
        cases Library.ok_inj reads
        unfold Tcp.set_device_mtu at sets
        cases Library.ok_inj sets
        have set : cx1.device_ip_mtu = mtu := kept.trans device
        have second : TcpTableRan tcp laws mtu opens ts
            { ts1 with host := { ts1.host with device_mtu := cx1.device_ip_mtu } } :=
          first.trans ⟨⟨[], .nil _⟩, .inr set⟩
        obtain ⟨⟨opened, ts2⟩, open_, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have ran := second.trans (open_active_ran law (ends := _) (asked _ row) set (v6 rfl) open_)
        cases opened with
        | Ok _ =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, finished, run⟩ := Library.bind_ok_inv run
          cases quiet run
          exact ran.trans (tcp_finish_open_ran finished)
        | Err error =>
          have last : ts' = ts2 := by cases error <;> exact quiet run
          rw [last]; exact ran
    · cases quiet run; exact .refl _

/-- `connect` leaves the interface's context, or draws one port from it. -/
theorem tcp_connect_context {ts ts' : TcpSocks} {cx cx' : iface.context.Context}
    {h : sockets.TcpHandle} {remote : sockets.Endpoint} {endpoint : sockets.ListenEndpoint}
    {result : core.result.Result Unit sockets.tcp.ConnectError}
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts h cx remote endpoint = ok (result, ts', cx')) :
    cx' = cx ∨ ∃ port, iface.context.Context.draw_port cx = ok (port, cx') := by
  have quiet : ∀ {answer : core.result.Result Unit sockets.tcp.ConnectError} {one : TcpSocks} {context},
      ok (answer, one, context) = ok (result, ts', cx') → cx' = context :=
    fun same => (Prod.mk.inj (Library.ok_pair_inj same).2).2.symm
  unfold sockets.tcp_calls.TcpSockets.connect at run
  obtain ⟨found, _, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ => exact .inl (quiet run)
  | Ok _ =>
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      obtain ⟨chosen, _, run⟩ := Library.bind_ok_inv run
      cases chosen with
      | Break _ =>
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        exact .inl (quiet run)
      | Continue val =>
        obtain ⟨_, drawn⟩ := val
        obtain ⟨⟨cx1, _⟩, draw, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have kept : cx1 = cx ∨ ∃ port, iface.context.Context.draw_port cx = ok (port, cx1) := by
          split at draw
          · obtain ⟨⟨_, _⟩, drew, draw⟩ := Library.bind_ok_inv draw
            simp only [Std.uncurry_apply_pair] at draw
            obtain ⟨rfl, _⟩ := Library.ok_pair_inj draw
            exact .inr ⟨_, drew⟩
          · obtain ⟨rfl, _⟩ := Library.ok_pair_inj draw; exact .inl rfl
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨opened, _⟩, _, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        cases opened with
        | Ok _ =>
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
          rw [quiet run]; exact kept
        | Err error => cases error <;> (rw [quiet run]; exact kept)
    · exact .inl (quiet run)

/-- A drawn port changes nothing else of the context. -/
theorem tcp_connect_keeps_device_mtu {ts ts' : TcpSocks} {cx cx' : iface.context.Context}
    {h : sockets.TcpHandle} {remote : sockets.Endpoint} {endpoint : sockets.ListenEndpoint}
    {result : core.result.Result Unit sockets.tcp.ConnectError}
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts h cx remote endpoint = ok (result, ts', cx')) :
    cx'.device_ip_mtu = cx.device_ip_mtu := by
  rcases tcp_connect_context run with same | ⟨_, drew⟩
  · rw [same]
  · exact draw_port_keeps drew

#print axioms public_tcp_connect_ran
#print axioms tcp_connect_context
#print axioms tcp_connect_keeps_device_mtu

end StackGlue.Poll
