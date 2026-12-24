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
    {timed : Bool}

local notation "TcpMem" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "TcpSocks" => sockets.tcp.TcpSockets TM TE B G C O
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "OpenAnswer" => core.result.Result fictionet_interface_streams.tcp.TcpName
  fictionet_interface_streams.tcp.TcpError

local notation "HostCalls" => List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)

variable (tcp) in
/-- The host calls of `open_active_once`: the active OPEN of the ends at the clock of the table, and,
when the host refused it, those of `open_refused` after it. -/
def tcpOpenActiveOnceCalls (ts : TcpSocks) (at_ : Usize) (ends : sockets.tcp_calls.Active) : Result HostCalls := do
  let said ← Tcp.host_call tcp.fictionet_layer_tcpmemoryMemoryInst ts.host ts.now
    (.OpenActive at_ ends.local.address ends.local.port ends.remote.address ends.remote.port)
  match said.1 with
  | .Refused e => do
    let rest ← tcpOpenRefusedCalls tcp { ts with host := said.2 }
      (.OpenActive at_ ends.local.address ends.local.port ends.remote.address ends.remote.port) e
    ok ((.inl (.OpenActive at_ ends.local.address ends.local.port ends.remote.address ends.remote.port, tcpNoOctets),
      .inl (said.1, [])) :: rest)
  | _ => ok [(.inl (.OpenActive at_ ends.local.address ends.local.port ends.remote.address ends.remote.port,
      tcpNoOctets), .inl (said.1, []))]

/-- `open_active_once` makes the host calls `tcpOpenActiveOnceCalls` names. -/
theorem tcp_open_active_once_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    {ends : sockets.tcp_calls.Active} {result : OpenAnswer} (asked : opens at_)
    (set : ts.host.device_mtu = mtu)
    (v6 : ∀ a, ends.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device mtu)
    (run : sockets.tcp_calls.TcpSockets.open_active_once tcp ts at_ ends = ok (result, ts')) :
    ∃ calls, tcpOpenActiveOnceCalls tcp ts at_ ends = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
  unfold sockets.tcp_calls.TcpSockets.open_active_once at run
  obtain ⟨⟨said, host⟩, called, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  have opened : TcpTableRanCalls tcp laws mtu opens timed ts
      [(.inl (.OpenActive at_ ends.local.address ends.local.port ends.remote.address ends.remote.port, tcpNoOctets),
        .inl (said, []))] { ts with host } := .of_open_active set v6 asked called
  cases said with
  | Refused e =>
    obtain ⟨rest, named, ran⟩ := tcp_open_refused_calls (laws := laws) (mtu := mtu) law
      (call := .OpenActive at_ ends.local.address ends.local.port ends.remote.address ends.remote.port)
      (fun _ kept called => .of_open_active (kept.trans (opened.ran.mtu_set set)) v6 asked called) run
    refine ⟨_ :: rest, ?_, opened.trans ran⟩
    simp only [tcpOpenActiveOnceCalls, called, Std.bind_ok, named]
  | Named _ | Taken | Received _ | Status _ =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    exact ⟨_, by simp only [tcpOpenActiveOnceCalls, called, Std.bind_ok], opened⟩

/-- Whether an open was refused because the four ends are taken: the one answer `retry_ephemeral`
goes on after. -/
def tcpEndsTaken : OpenAnswer → Bool
  | .Err .ConnectionAlreadyExists => true
  | _ => false

variable (tcp) in
/-- The host calls of the loop of `retry_ephemeral`, read off its own end test: while tries are left,
those of `open_active_once` from the next port, and again while the host says the ends are taken. -/
def tcpRetryEphemeralCalls (ts : TcpSocks) (at_ : Usize) (ends : sockets.tcp_calls.Active) (tries : U32) :
    Result HostCalls := do
  let count ← sockets.tcp.EPHEMERAL_COUNT
  if tries < count then do
    let port ← sockets.tcp.next_ephemeral ends.local.port
    let next ← tries + 1#u32
    let first ← tcpOpenActiveOnceCalls tcp ts at_ { ends with «local» := { ends.local with port := port } }
    let opened ← sockets.tcp_calls.TcpSockets.open_active_once tcp ts at_
      { ends with «local» := { ends.local with port := port } }
    if tcpEndsTaken opened.1 then do
      let rest ← tcpRetryEphemeralCalls opened.2 at_ { ends with «local» := { ends.local with port := port } } next
      ok (first ++ rest)
    else ok first
  else ok []
partial_fixpoint

/-- The loop of `retry_ephemeral` makes the host calls `tcpRetryEphemeralCalls` names. -/
theorem tcp_retry_ephemeral_calls (law : RowsLawful TcpRows) {at_ : Usize} {count : U32} (asked : opens at_)
    (counted : sockets.tcp.EPHEMERAL_COUNT = ok count) :
    ∀ (left : Nat) {ts ts' : TcpSocks} {ends : sockets.tcp_calls.Active} {tries : U32} {result : OpenAnswer},
      count.val - tries.val ≤ left → ts.host.device_mtu = mtu →
      (∀ a, ends.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device mtu) →
      sockets.tcp_calls.TcpSockets.retry_ephemeral_loop tcp ts at_ ends tries = ok (result, ts') →
      ∃ calls, tcpRetryEphemeralCalls tcp ts at_ ends tries = ok calls ∧
        TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
  intro left
  induction left with
  | zero =>
    intro ts ts' ends tries result bound _ _ run
    have done : ¬ tries < count := by intro less; change tries.val < count.val at less; omega
    rw [sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.eq_def, counted, Std.bind_ok, ite_eq_right done] at run
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
    refine ⟨[], ?_, .refl _⟩
    unfold tcpRetryEphemeralCalls
    simp only [counted, Std.bind_ok, eq_false done, ↓reduceIte]
  | succ left ih =>
    intro ts ts' ends tries result bound set v6 run
    rw [sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.eq_def, counted, Std.bind_ok] at run
    split at run
    next less =>
      obtain ⟨port, ported, run⟩ := Library.bind_ok_inv run
      obtain ⟨next, add, run⟩ := Library.bind_ok_inv run
      have nextVal : next.val = tries.val + 1 := by
        have sum := UScalar.add_equiv tries 1#u32
        rw [add] at sum
        simpa using sum.2.1
      obtain ⟨⟨opened, ts1⟩, open_, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      obtain ⟨first, firstNamed, ran⟩ := tcp_open_active_once_calls (laws := laws) (mtu := mtu) law asked
        (ends := { ends with «local» := { ends.local with port } }) set v6 open_
      obtain ⟨⟨ts2, r1, b⟩, again, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      have shape : ts2 = ts1 ∧ b = tcpEndsTaken opened := by
        cases opened with
        | Ok _ =>
          obtain ⟨rfl, pair⟩ := Library.ok_pair_inj again
          obtain ⟨_, rfl⟩ := Prod.mk.inj pair
          exact ⟨rfl, rfl⟩
        | Err te =>
          obtain ⟨_, flag, again⟩ := Library.bind_ok_inv again
          obtain ⟨rfl, pair⟩ := Library.ok_pair_inj again
          obtain ⟨_, rfl⟩ := Prod.mk.inj pair
          cases te <;> cases Library.ok_inj flag <;> exact ⟨rfl, rfl⟩
      obtain ⟨same, flag⟩ := shape
      subst ts2
      subst b
      split at run
      next yes =>
        obtain ⟨rest, restNamed, ran2⟩ := ih (ends := { ends with «local» := { ends.local with port } })
          (by change tries.val < count.val at less; omega) (ran.ran.mtu_set set) v6 run
        refine ⟨first ++ rest, ?_, ran.trans ran2⟩
        unfold tcpRetryEphemeralCalls
        simp only [counted, Std.bind_ok, eq_true less, ↓reduceIte, ported, add, firstNamed, open_, eq_true yes,
          restNamed]
      next no =>
        obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
        refine ⟨first, ?_, ran⟩
        unfold tcpRetryEphemeralCalls
        simp only [counted, Std.bind_ok, eq_true less, ↓reduceIte, ported, add, firstNamed, open_, eq_false no]
    next done =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj run
      refine ⟨[], ?_, .refl _⟩
      unfold tcpRetryEphemeralCalls
      simp only [counted, Std.bind_ok, eq_false done, ↓reduceIte]

variable (tcp) in
/-- The host calls of `open_active`: those of `open_active_once`, and, when the port was drawn and the
host says the ends are taken, those of `retry_ephemeral` on the table that left. -/
def tcpOpenActiveCalls (ts : TcpSocks) (at_ : Usize) (ends : sockets.tcp_calls.Active) (drawn : Bool) :
    Result HostCalls := do
  let first ← tcpOpenActiveOnceCalls tcp ts at_ ends
  let opened ← sockets.tcp_calls.TcpSockets.open_active_once tcp ts at_ ends
  if drawn && tcpEndsTaken opened.1 then do
    let rest ← tcpRetryEphemeralCalls tcp opened.2 at_ ends 0#u32
    ok (first ++ rest)
  else ok first

/-- `open_active` makes the host calls `tcpOpenActiveCalls` names. -/
theorem tcp_open_active_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {at_ : Usize}
    {ends : sockets.tcp_calls.Active} {drawn : Bool} {result : OpenAnswer} (asked : opens at_)
    (set : ts.host.device_mtu = mtu)
    (v6 : ∀ a, ends.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device mtu)
    (run : sockets.tcp_calls.TcpSockets.open_active tcp ts at_ ends drawn = ok (result, ts')) :
    ∃ calls, tcpOpenActiveCalls tcp ts at_ ends drawn = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
  unfold sockets.tcp_calls.TcpSockets.open_active at run
  obtain ⟨⟨opened, ts1⟩, open_, run⟩ := Library.bind_ok_inv run
  simp only [Std.uncurry_apply_pair] at run
  obtain ⟨first, firstNamed, ran⟩ := tcp_open_active_once_calls (laws := laws) (mtu := mtu) law asked set v6 open_
  have once : (drawn && tcpEndsTaken opened) = false → ok (opened, ts1) = ok (result, ts') →
      ∃ calls, tcpOpenActiveCalls tcp ts at_ ends drawn = ok calls ∧
        TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
    intro no same
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj same
    exact ⟨first, by simp only [tcpOpenActiveCalls, firstNamed, open_, Std.bind_ok, no, Bool.false_eq_true,
      ↓reduceIte], ran⟩
  cases opened with
  | Ok _ => dsimp only at run; exact once (Bool.and_false _) run
  | Err error =>
    cases error <;> dsimp only at run
    case ConnectionAlreadyExists =>
      cases drawn with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        exact once rfl run
      | true =>
        simp only [↓reduceIte] at run
        unfold sockets.tcp_calls.TcpSockets.retry_ephemeral at run
        obtain ⟨count, counted⟩ : ∃ count, sockets.tcp.EPHEMERAL_COUNT = ok count := by
          have again := run
          rw [sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.eq_def] at again
          obtain ⟨count, counted, _⟩ := Library.bind_ok_inv again
          exact ⟨count, counted⟩
        obtain ⟨rest, restNamed, ran2⟩ := tcp_retry_ephemeral_calls (laws := laws) (mtu := mtu) law asked counted _
          (Nat.le_refl _) (ran.ran.mtu_set set) v6 run
        have yes : (true && tcpEndsTaken (.Err .ConnectionAlreadyExists : OpenAnswer)) = true := rfl
        exact ⟨first ++ rest, by simp only [tcpOpenActiveCalls, firstNamed, open_, Std.bind_ok, yes, ↓reduceIte,
          restNamed], ran.trans ran2⟩
    all_goals exact once (Bool.and_false _) run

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

/-- The states `connect` opens from: CLOSED, LISTEN and TIME-WAIT. -/
def tcpConnectFrom : sockets.tcp.State → Bool
  | .Closed | .Listen | .TimeWait => true
  | _ => false

/-- The states `connect` aborts before it opens: LISTEN and TIME-WAIT. -/
def tcpConnectAborts : sockets.tcp.State → Bool
  | .Listen | .TimeWait => true
  | _ => false

/-- The context and the local port `connect` opens with: a drawn port and the context after the draw,
or the port asked and the context as it was. -/
def tcpConnectPort (cx : iface.context.Context) (endpoint : sockets.ListenEndpoint) (drawn : Bool) :
    Result (iface.context.Context × U16) :=
  if drawn then do
    let drew ← iface.context.Context.draw_port cx
    ok (drew.2, drew.1)
  else ok (cx, endpoint.port)

variable (tcp) in
/-- The host calls of `connect`, read off its own path: none for a handle the table does not hold, a
state it does not open from, or ends it cannot choose; else the ABORT of `abort_before_open` in LISTEN
and TIME-WAIT, those of `open_active` on the host with the interface's device MTU, and, when a
connection was named, those of `finish_open`. Setting the device MTU is no host call. -/
def tcpConnectCalls (ts : TcpSocks) (h : sockets.TcpHandle) (cx : iface.context.Context) (remote : sockets.Endpoint)
    (endpoint : sockets.ListenEndpoint) : Result HostCalls := do
  let found ← sockets.tcp.TcpSockets.row_of tcp ts h
  match found with
  | .Err _ => ok []
  | .Ok at_ => do
    let state ← sockets.tcp.TcpSockets.state_at tcp ts at_
    if tcpConnectFrom state then do
      let ends ← sockets.tcp_calls.active_ends cx remote endpoint
      let chosen ← core.result.Result.Insts.CoreOpsTry.branch ends
      match chosen with
      | .Break _ => ok []
      | .Continue val => do
        let port ← tcpConnectPort cx endpoint val.2
        let first ← if tcpConnectAborts state then tcpAbortBeforeOpenCalls tcp ts at_ else ok []
        let aborted ← if tcpConnectAborts state then sockets.tcp_calls.TcpSockets.abort_before_open tcp ts at_
          else ok ts
        let width ← iface.context.Context.impl.device_ip_mtu port.1
        let host ← Tcp.set_device_mtu tcp.fictionet_layer_tcpmemoryMemoryInst aborted.host width
        let second ← tcpOpenActiveCalls tcp { aborted with host := host } at_
          { «local» := { address := val.1, port := port.2 }, remote := remote } val.2
        let opened ← sockets.tcp_calls.TcpSockets.open_active tcp { aborted with host := host } at_
          { «local» := { address := val.1, port := port.2 }, remote := remote } val.2
        match opened.1 with
        | .Ok nm => do
          let listen ← sockets.ListenEndpoint.Insts.CoreDefaultDefault.default
          let rest ← tcpFinishOpenCalls tcp opened.2 at_ nm listen
          ok (first ++ second ++ rest)
        | .Err _ => ok (first ++ second)
    else ok []

/-- `connect` makes the host calls `tcpConnectCalls` names. -/
theorem public_tcp_connect_calls (law : RowsLawful TcpRows) {ts ts' : TcpSocks} {cx cx' : iface.context.Context}
    {h : sockets.TcpHandle} {remote : sockets.Endpoint} {endpoint : sockets.ListenEndpoint}
    {result : core.result.Result Unit sockets.tcp.ConnectError} (device : cx.device_ip_mtu = mtu)
    (asked : ∀ at_, sockets.tcp.TcpSockets.row_of tcp ts h = ok (.Ok at_) → opens at_)
    (run : sockets.tcp_calls.TcpSockets.connect tcp ts h cx remote endpoint = ok (result, ts', cx')) :
    ∃ calls, tcpConnectCalls tcp ts h cx remote endpoint = ok calls ∧
      TcpTableRanCalls tcp laws mtu opens timed ts calls ts' := by
  have quiet : ∀ {answer : core.result.Result Unit sockets.tcp.ConnectError} {one : TcpSocks} {context},
      ok (answer, one, context) = ok (result, ts', cx') → ts' = one :=
    fun same => (Prod.mk.inj (Library.ok_pair_inj same).2).1.symm
  unfold sockets.tcp_calls.TcpSockets.connect at run
  obtain ⟨found, row, run⟩ := Library.bind_ok_inv run
  cases found with
  | Err _ =>
    cases quiet run
    exact ⟨[], by simp only [tcpConnectCalls, row, Std.bind_ok], .refl _⟩
  | Ok at_ =>
    obtain ⟨state, stateRead, run⟩ := Library.bind_ok_inv run
    obtain ⟨b, flag, run⟩ := Library.bind_ok_inv run
    have from_ : b = tcpConnectFrom state := by cases state <;> exact (Library.ok_inj flag).symm
    subst b
    split at run
    next yes =>
      obtain ⟨ends, picked, run⟩ := Library.bind_ok_inv run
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
        cases quiet run
        exact ⟨[], by simp only [tcpConnectCalls, row, Std.bind_ok, stateRead, eq_true yes, ↓reduceIte, picked, branch],
          .refl _⟩
      | Continue val =>
        obtain ⟨source, drawn⟩ := val
        obtain ⟨⟨cx1, i⟩, draw, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        have kept : cx1.device_ip_mtu = cx.device_ip_mtu := by
          split at draw
          · obtain ⟨⟨_, _⟩, drew, draw⟩ := Library.bind_ok_inv draw
            simp only [Std.uncurry_apply_pair] at draw
            obtain ⟨rfl, _⟩ := Library.ok_pair_inj draw
            exact draw_port_keeps drew
          · obtain ⟨rfl, _⟩ := Library.ok_pair_inj draw; rfl
        have port_ : tcpConnectPort cx endpoint drawn = ok (cx1, i) := by
          unfold tcpConnectPort
          split at draw
          next yes =>
            obtain ⟨⟨_, _⟩, drew, draw⟩ := Library.bind_ok_inv draw
            simp only [Std.uncurry_apply_pair] at draw
            rw [ite_eq_left yes, drew, Std.bind_ok]
            exact draw
          next no =>
            rw [ite_eq_right no]
            exact draw
        obtain ⟨b1, flag1, run⟩ := Library.bind_ok_inv run
        have aborts : b1 = tcpConnectAborts state := by cases state <;> exact (Library.ok_inj flag1).symm
        subst b1
        obtain ⟨ts1, aborted, run⟩ := Library.bind_ok_inv run
        obtain ⟨first, firstNamed, ran1⟩ : ∃ first,
            (if tcpConnectAborts state then tcpAbortBeforeOpenCalls tcp ts at_ else ok []) = ok first ∧
              TcpTableRanCalls tcp laws mtu opens timed ts first ts1 := by
          have aborted' := aborted
          split at aborted'
          next yes =>
            obtain ⟨calls, named, ran⟩ := tcp_abort_before_open_calls (laws := laws) (mtu := mtu) law aborted'
            exact ⟨calls, by rw [ite_eq_left yes]; exact named, ran⟩
          next no =>
            cases Library.ok_inj aborted'
            exact ⟨[], by rw [ite_eq_right no], .refl _⟩
        obtain ⟨read, reads, run⟩ := Library.bind_ok_inv run
        obtain ⟨host, sets, run⟩ := Library.bind_ok_inv run
        have reads' := reads
        have sets' := sets
        unfold iface.context.Context.impl.device_ip_mtu at reads
        cases Library.ok_inj reads
        unfold Tcp.set_device_mtu at sets
        cases Library.ok_inj sets
        have set : cx1.device_ip_mtu = mtu := kept.trans device
        have ran12 : TcpTableRanCalls tcp laws mtu opens timed ts first
            { ts1 with host := { ts1.host with device_mtu := cx1.device_ip_mtu } } := by
          have all := ran1.trans (⟨.nil _, .inr set, rfl⟩ : TcpTableRanCalls tcp laws mtu opens timed ts1 []
            { ts1 with host := { ts1.host with device_mtu := cx1.device_ip_mtu } })
          rwa [List.append_nil] at all
        obtain ⟨⟨opened, ts2⟩, open_, run⟩ := Library.bind_ok_inv run
        simp only [Std.uncurry_apply_pair] at run
        obtain ⟨second, secondNamed, ran2⟩ := tcp_open_active_calls (laws := laws) (mtu := mtu) law (ends := _)
          (asked at_ row) set
          (v6 rfl) open_
        cases opened with
        | Ok nm =>
          obtain ⟨listen, default_, run⟩ := Library.bind_ok_inv run
          obtain ⟨ts3, finished, run⟩ := Library.bind_ok_inv run
          cases quiet run
          obtain ⟨rest, restNamed, ran3⟩ := tcp_finish_open_calls (laws := laws) (mtu := mtu) finished
          exact ⟨first ++ second ++ rest, by simp only [tcpConnectCalls, row, Std.bind_ok, stateRead, eq_true yes,
            ↓reduceIte, picked, branch, port_, firstNamed, aborted, reads', sets', secondNamed, open_, default_,
            restNamed], (ran12.trans ran2).trans ran3⟩
        | Err error =>
          have last : ts' = ts2 := by cases error <;> exact quiet run
          rw [last]
          exact ⟨first ++ second, by simp only [tcpConnectCalls, row, Std.bind_ok, stateRead, eq_true yes, ↓reduceIte,
            picked, branch, port_, firstNamed, aborted, reads', sets', secondNamed, open_], ran12.trans ran2⟩
    next no =>
      cases quiet run
      exact ⟨[], by simp only [tcpConnectCalls, row, Std.bind_ok, stateRead, eq_false no, ↓reduceIte],
        .refl _⟩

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

#print axioms public_tcp_connect_calls
#print axioms tcp_connect_context
#print axioms tcp_connect_keeps_device_mtu

end StackGlue.Poll
