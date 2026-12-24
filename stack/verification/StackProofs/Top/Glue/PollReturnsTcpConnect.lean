import StackProofs.Top.Glue.PollReturnsTcpOpen
import StackProofs.Top.Glue.PollReturnsInterface
import StackProofs.Top.Glue.PollReturnsDrawPort
import StackProofs.Top.Glue.PollTcpTableRanConnect

/-! # `connect` returns

It draws a local port when the caller names none, and then needs `PortsLeft`. A drawn port that
is in use is passed over at most once for each port there is, so the search ends. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_tcp

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {one : p.TcpTable}

private theorem TcpTableLive.open_active_once (live : TcpTableLive p m one) (set : one.host.device_mtu = m.base.mtu)
    (at_ : Usize) (ends : sockets.tcp_calls.Active)
    (v6 : ∀ a, ends.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device m.base.mtu) :
    ∃ answer next, sockets.tcp_calls.TcpSockets.open_active_once p.tcp one at_ ends = ok (answer, next) ∧
      TcpTableLive p m next ∧ next.host.device_mtu = m.base.mtu := by
  suffices returns : ∃ answer next, sockets.tcp_calls.TcpSockets.open_active_once p.tcp one at_ ends =
      ok (answer, next) ∧ TcpTableRan p.tcp p.storage.tcpLayer m.base.mtu (fun _ => True) false one next by
    obtain ⟨answer, next, run, ran⟩ := returns
    exact ⟨answer, next, run, live.ran ran, ran.mtu_set set⟩
  unfold sockets.tcp_calls.TcpSockets.open_active_once
  obtain ⟨answer, host, ran⟩ := live.open_active set one.now at_ ends.local.address ends.remote.address
    ends.local.port ends.remote.port v6
  have step : TcpTableRan p.tcp p.storage.tcpLayer m.base.mtu (fun _ => True) false one { one with host } :=
    .of_open_active set v6 trivial ran
  simp only [ran, Std.bind_ok, uncurry_apply_pair]
  cases answer with
  | Refused error =>
    obtain ⟨answer, next, run⟩ := (live.ran step).open_refused (.OpenActive at_ ends.local.address ends.local.port
      ends.remote.address ends.remote.port) (fun two live kept =>
        live.open_active (kept.trans (step.mtu_set set)) _ _ _ _ _ _ v6) error
    exact ⟨answer, next, run, step.trans (tcp_open_refused_ran p.storage.tcpLayer.rows
      (fun _ kept called => .of_open_active (kept.trans (step.mtu_set set)) v6 trivial called) run)⟩
  | Named _ | Taken | Received _ | Status _ => exact ⟨_, _, rfl, step⟩

private theorem next_ephemeral_returns (port : U16) : ∃ next, sockets.tcp.next_ephemeral port = ok next := by
  unfold sockets.tcp.next_ephemeral
  split
  · exact ⟨_, rfl⟩
  · rename_i more
    have : port.val ≠ 65535 := by
      intro last
      exact more (by simp [show port = core.num.U16.MAX from UScalar.eq_of_val_eq (by simp [last, core.num.U16.MAX, U16.rMax])])
    obtain ⟨next, adds, _⟩ := Library.ok_of_spec (U16.add_spec (x := port) (y := 1#u16) (by scalar_tac))
    exact ⟨next, adds⟩

private theorem ephemeral_count : ∃ count, sockets.tcp.EPHEMERAL_COUNT = ok count ∧ count.val = 16384 := by
  unfold sockets.tcp.EPHEMERAL_COUNT fictionet_layer_tcp.user.EPHEMERAL_FIRST
  obtain ⟨count, subtracts, value, _⟩ := Library.ok_of_spec (U32.sub_spec (x := 65536#u32)
    (y := UScalar.cast .U32 49152#u16) (by simp))
  exact ⟨count, by simpa only [lift, Std.bind_ok] using subtracts, by simpa using value⟩

private theorem retry_ephemeral_returns (at_ : Usize) : ∀ (left : Nat) {one : p.TcpTable} (_ : TcpTableLive p m one)
    (_ : one.host.device_mtu = m.base.mtu) (ends : sockets.tcp_calls.Active)
    (_ : ∀ a, ends.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device m.base.mtu) (tries : U32),
    16384 - tries.val ≤ left →
    ∃ answer next, sockets.tcp_calls.TcpSockets.retry_ephemeral_loop p.tcp one at_ ends tries = ok (answer, next) ∧
      TcpTableLive p m next := by
  obtain ⟨count, counted, value⟩ := ephemeral_count
  intro left
  induction left with
  | zero =>
    intro one live set ends v6 tries bound
    rw [sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.eq_def, counted, Std.bind_ok,
      ite_eq_right (by intro less; change tries.val < count.val at less; omega)]
    exact ⟨_, _, rfl, live⟩
  | succ left ih =>
    intro one live set ends v6 tries bound
    rw [sockets.tcp_calls.TcpSockets.retry_ephemeral_loop.eq_def, counted, Std.bind_ok]
    split
    · rename_i less
      have less : tries.val < count.val := less
      obtain ⟨port, ports⟩ := next_ephemeral_returns ends.local.port
      obtain ⟨tries', adds, sum⟩ := Library.ok_of_spec (U32.add_spec (x := tries) (y := 1#u32) (by scalar_tac))
      obtain ⟨answer, next, opens, live', set'⟩ := live.open_active_once set at_
        { ends with «local» := { ends.local with port } } v6
      have rest := ih live' set' { ends with «local» := { ends.local with port } } v6 tries' (by
        rw [sum]; change 16384 - (tries.val + 1) ≤ left; omega)
      simp only [ports, adds, opens, Std.bind_ok, uncurry_apply_pair]
      rcases answer with _ | error
      · exact ⟨_, _, by simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]; rfl, live'⟩
      · cases error
        case ConnectionAlreadyExists => simpa using rest
        all_goals exact ⟨_, _, by simp only [Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]; rfl, live'⟩
    · exact ⟨_, _, rfl, live⟩

private theorem TcpTableLive.open_active_any (live : TcpTableLive p m one) (set : one.host.device_mtu = m.base.mtu)
    (at_ : Usize) (ends : sockets.tcp_calls.Active) (drawn : Bool)
    (v6 : ∀ a, ends.remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device m.base.mtu) :
    ∃ answer next, sockets.tcp_calls.TcpSockets.open_active p.tcp one at_ ends drawn = ok (answer, next) ∧
      TcpTableLive p m next := by
  unfold sockets.tcp_calls.TcpSockets.open_active
  obtain ⟨answer, next, opens, live, set⟩ := live.open_active_once set at_ ends v6
  simp only [opens, Std.bind_ok, uncurry_apply_pair]
  rcases answer with _ | error
  · exact ⟨_, _, rfl, live⟩
  · cases error
    case ConnectionAlreadyExists =>
      cases drawn
      · exact ⟨_, _, rfl, live⟩
      · exact retry_ephemeral_returns at_ _ live set ends v6 0#u32 (Nat.le_refl _)
    all_goals exact ⟨_, _, rfl, live⟩

private theorem bad_remote_returns (remote : addresses.Address) : ∃ b, sockets.tcp_calls.bad_remote remote = ok b := by
  unfold sockets.tcp_calls.bad_remote
  cases remote <;> simp [lift]

private theorem unspecified_returns (address : addresses.Address) :
    ∃ b, sockets.udp_calls.unspecified address = ok b := by
  unfold sockets.udp_calls.unspecified
  cases address <;> simp [lift]

private theorem active_ends_returns (state : p.State) (remote : sockets.Endpoint) (endpoint : sockets.ListenEndpoint) :
    ∃ r, sockets.tcp_calls.active_ends state.ifaceState.cx remote endpoint = ok r ∧
      ∀ chosen, r = .Ok chosen → chosen.2 = decide (endpoint.port = 0#u16) := by
  have refused : ∀ chosen, (core.result.Result.Err sockets.tcp.ConnectError.Unaddressable :
      core.result.Result (addresses.Address × Bool) sockets.tcp.ConnectError) = .Ok chosen →
      chosen.2 = decide (endpoint.port = 0#u16) := nofun
  unfold sockets.tcp_calls.active_ends iface.context.Context.impl.device_ip_mtu
  obtain ⟨source, sources⟩ := PublicAsk.sourceFor_returns (p := p) (before := state) remote.address
  obtain ⟨bad, bads⟩ := bad_remote_returns remote.address
  have tail : ∀ address : addresses.Address, ∃ b, sockets.udp_calls.unspecified address = ok b := unspecified_returns
  cases peer : remote.address with
  | V4 octets =>
    obtain ⟨broadcast, broadcasts⟩ := PublicAsk.directedBroadcast_returns (p := p) (before := state)
      (core.num.U32.from_be_bytes octets)
    rw [peer] at sources bads
    simp only [lift, broadcasts, sources, bads, Std.bind_ok]
    cases broadcast
    · cases named : endpoint.address with
      | none =>
        rcases source with _ | ⟨_ | _⟩
        all_goals simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        all_goals first
          | exact ⟨_, rfl, refused⟩
          | (split <;> first | exact ⟨_, rfl, refused⟩ | exact ⟨_, rfl, by rintro _ ⟨⟩; rfl⟩)
      | some address =>
        obtain ⟨b, reads⟩ := tail address
        simp only [reads, Std.bind_ok]
        cases b <;> cases address
        all_goals simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        all_goals first
          | exact ⟨_, rfl, refused⟩
          | (split <;> first | exact ⟨_, rfl, refused⟩ | exact ⟨_, rfl, by rintro _ ⟨⟩; rfl⟩)
    · exact ⟨_, by simp only [↓reduceIte], refused⟩
  | V6 octets =>
    rw [peer] at sources bads
    simp only [sources, bads, Std.bind_ok]
    split
    · exact ⟨_, rfl, refused⟩
    · cases named : endpoint.address with
      | none =>
        rcases source with _ | ⟨_ | _⟩
        all_goals simp only [Std.bind_ok, Bool.false_eq_true]
        all_goals first
          | exact ⟨_, rfl, refused⟩
          | (split <;> first | exact ⟨_, rfl, refused⟩ | exact ⟨_, rfl, by rintro _ ⟨⟩; rfl⟩)
      | some address =>
        obtain ⟨b, reads⟩ := tail address
        simp only [reads, Std.bind_ok]
        cases b <;> cases address
        all_goals simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
        all_goals first
          | exact ⟨_, rfl, refused⟩
          | (split <;> first | exact ⟨_, rfl, refused⟩ | exact ⟨_, rfl, by rintro _ ⟨⟩; rfl⟩)

theorem PublicReached.connect_returns (reached : PublicReached p before m) (handle : sockets.TcpHandle)
    (minted : handle.tag ≠ 0#u64) (remote : sockets.Endpoint) (endpoint : sockets.ListenEndpoint)
    (ports : endpoint.port = 0#u16 → PortsLeft before.ifaceState.cx) :
    (PublicAsk.connect handle minted remote endpoint : PublicAsk p).Returns before := by
  suffices returns : ∃ r, sockets.tcp_calls.TcpSockets.connect p.tcp before.sockets.tcp handle before.ifaceState.cx
      remote endpoint = ok r by
    obtain ⟨⟨answer, next, context⟩, run⟩ := returns
    exact ⟨answer, next, context, run⟩
  unfold sockets.tcp_calls.TcpSockets.connect
  obtain ⟨found, read⟩ := tcp_row_of_returns before.sockets.tcp handle
  simp only [read, Std.bind_ok]
  cases found with
  | Err _ => exact ⟨_, rfl⟩
  | Ok slot =>
    obtain ⟨state, states⟩ := tcp_state_at_returns before.sockets.tcp slot
    obtain ⟨ends, chosen, drawnOnly⟩ := active_ends_returns before remote endpoint
    obtain ⟨aborted, aborts, live1⟩ := reached.tcpLive.abort_before_open slot
    -- What `connect` does once the ends, the port and the table are chosen.
    have rest : ∀ (table : p.TcpTable) (cx : iface.context.Context) (source : addresses.Address) (port : U16)
        (drawn : Bool), TcpTableLive p m table → cx.device_ip_mtu = m.base.mtu →
        (∀ a, remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device m.base.mtu) →
        ∃ opened, sockets.tcp_calls.TcpSockets.open_active p.tcp
          { table with host := { table.host with device_mtu := cx.device_ip_mtu } } slot
          { «local» := { address := source, port }, remote } drawn = ok opened ∧
          ∀ nm listen, ∃ next, sockets.tcp.TcpSockets.finish_open p.tcp opened.2 slot nm listen = ok next := by
      intro table cx source port drawn live set v6
      have told : TcpTableLive p m { table with host := { table.host with device_mtu := cx.device_ip_mtu } } :=
        live.ran ⟨⟨[], .nil _⟩, .inr set, rfl⟩
      obtain ⟨answer, next, run, after⟩ := told.open_active_any set slot
        { «local» := { address := source, port }, remote } drawn v6
      exact ⟨(answer, next), run, fun nm listen => after.finish_open slot nm listen⟩
    simp only [states, Std.bind_ok]
    cases ends with
    | Err error =>
      cases state
      all_goals simp [chosen, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    | Ok pair =>
      obtain ⟨source, drawn⟩ := pair
      have v6 : ∀ a, remote.address = .V6 a → TcpProtoSpec.HostCalls.tcpV6Device m.base.mtu :=
        fun a there => .inr (reached.lower.deviceMtu ▸ tcp_active_ends_v6 chosen a there)
      obtain ⟨cx1, port, picks, mtu⟩ : ∃ cx1 port, (if drawn = true then do
            let (i1, cx2) ← iface.context.Context.draw_port before.ifaceState.cx
            ok (cx2, i1)
          else ok (before.ifaceState.cx, endpoint.port)) = ok (cx1, port) ∧ cx1.device_ip_mtu = m.base.mtu := by
        cases drawn
        · exact ⟨_, _, rfl, reached.lower.deviceMtu⟩
        · obtain ⟨port, cx1, draws⟩ := draw_port_returns (ports (by simpa using (drawnOnly _ rfl).symm))
          refine ⟨cx1, port, by simp only [↓reduceIte, draws, Std.bind_ok, uncurry_apply_pair], ?_⟩
          unfold iface.context.Context.draw_port at draws
          obtain ⟨⟨_, _⟩, _, draws⟩ := Library.bind_ok_inv draws
          obtain ⟨_, rfl⟩ := Library.ok_pair_inj draws
          exact reached.lower.deviceMtu
      obtain ⟨⟨answer1, next1⟩, opens1, finishes1⟩ := rest _ cx1 source port drawn reached.tcpLive mtu v6
      obtain ⟨⟨answer2, next2⟩, opens2, finishes2⟩ := rest _ cx1 source port drawn live1 mtu v6
      cases state
      all_goals simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, chosen, aborts, picks, uncurry_apply_pair,
        core.result.Result.Insts.CoreOpsTry.branch, iface.context.Context.impl.device_ip_mtu, Tcp.set_device_mtu]
      case Closed =>
        simp only [opens1, Std.bind_ok, uncurry_apply_pair]
        cases answer1 with
        | Ok nm =>
          obtain ⟨_, finishes⟩ := finishes1 nm ⟨none, 0#u16⟩
          simp [sockets.ListenEndpoint.Insts.CoreDefaultDefault.default, finishes]
        | Err error => cases error <;> exact ⟨_, rfl⟩
      case Listen | TimeWait =>
        simp only [opens2, Std.bind_ok, uncurry_apply_pair]
        cases answer2 with
        | Ok nm =>
          obtain ⟨_, finishes⟩ := finishes2 nm ⟨none, 0#u16⟩
          simp [sockets.ListenEndpoint.Insts.CoreDefaultDefault.default, finishes]
        | Err error => cases error <;> exact ⟨_, rfl⟩
      all_goals exact ⟨_, rfl⟩

#print axioms PublicReached.connect_returns

end StackGlue.Poll
