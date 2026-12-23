import IpLayer.Top.Wake
import NetProofs.Acceptance.WakeTime
import LinkLayer.Top.WakeClock
import StackProofs.Effect.Stack.SetReceiveLimit
import StackProofs.Top.Glue.PollNetTraceOwnedLoopbackExchange
import StackProofs.Top.Glue.PollPublicUdpCheckedBindOwnedRows
import TcpLayer.Top.Wake.Far
import UdpLayer.Top.Wake

/-! # Wrong wake times do not meet the statement

* `never`: both calls always answer `None`.
* `late`: `poll_at` answers a second after the time asked, and `poll_delay` a second.
* `always`: both answer "at once", so that a program never sleeps.

`waiting` is a real use: a network with two bound UDP sockets, one of which sent a datagram
no poll has taken yet. `resting` is one with an address and nothing to do. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

def never : Wakes where
  pollAt _ n _ := ok (none, n)
  pollDelay _ n _ := ok (none, n)

def late : Wakes where
  pollAt _ n now := do
    let at_ ← now.micros + 1000000#i64
    ok (some ⟨at_⟩, n)
  pollDelay _ n _ := ok (some ⟨1000000#u64⟩, n)

def always : Wakes where
  pollAt _ n now := ok (some now, n)
  pollDelay _ n _ := ok (some ⟨0#u64⟩, n)

/-! ## Two real uses -/

private def keys : fictionet_layer_link.Sources := ⟨⟨Array.repeat 32#usize 0#u8⟩, ⟨Array.repeat 32#usize 0#u8⟩⟩
private def ports : entropy.PortSource := ⟨Array.repeat 32#usize 0#u8⟩
private def zeros : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8

private abbrev Lo := OwnedLoopbackNet

/-- The state the constructors made at time 0. -/
private theorem startOf {fresh : Lo.Iface} {ss : Lo.Sockets}
    (make : iface.InterfaceOf.new Lo.R Lo.MB Lo.driver none keys ports ⟨[], none⟩ ⟨0#i64⟩ = ok (some fresh, ⟨[], none⟩))
    (set : StandardOwnedSocketStart 0#u32 zeros zeros 0#u32 ss) :
    Nonempty (PublicNetStart Lo ⟨fresh, ⟨[], none⟩, ss⟩) := by
  obtain ⟨_, tcp, udp, makeTcp, makeUdp, made, _⟩ := set.before_sync
  exact ⟨{ address := none, linkSources := keys, ports, device := ⟨[], none⟩, now := ⟨0#i64⟩, fresh
           receiveLimit := fresh.stack.link.receive_limit, id := 0#u32, tcpCfg := _, tcpArenas := _, tcpKey := zeros
           cookieKey := none, tcpFresh := tcp, tcpHost := tcp, tcpEntries := _, udpCfg := _, udpHost := _, udpArenas := _
           udp, udpEntries := _, caps := _, ifaceNew := make
           limited := StackEffect.set_receive_limit_kept _
           iface := rfl, tcpNew := makeTcp, installed := rfl, udpNew := makeUdp, socketsNew := made }⟩

/-- The stack's clock at time 0. -/
private theorem clock_zero {s : Lo.Iface} (now : s.now = ⟨0#i64⟩)
    (read : clock.micros_to_ms s.now.micros = ok s.stack.last_now) : s.stack.last_now.val = 0 := by
  rw [now] at read
  obtain ⟨ms, run, value, _⟩ := micros_to_ms_spec 0#i64
  rw [Library.ok_inj (read.symm.trans run)]
  exact value

private theorem minted {id : U32} {tcpKey udpKey : Std.Array U8 32#usize} {mtu : U32} {ss s₁ s₂ : AppVecSockets}
    {a b : sockets.UdpHandle} (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss)
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b) : a.tag ≠ 0#u64 ∧ b.tag ≠ 0#u64 := by
  obtain ⟨_, _, _, _, table⟩ := standard_owned_udp_pair_occupied start pair
  obtain ⟨entries, read, _, _, rows⟩ := table.backing
  have same_ : entries = s₂.udp.entries.slice := (Library.ok_inj read).symm
  subst same_
  have first := rows 0#usize { sockets.UdpEntry.EMPTY with tag := a.tag, generation := 1#u32, state := .Named } (by decide)
    (by rw [slice_getElem?_eq_val, pair.entries]; rfl)
  have second := rows 1#usize { sockets.UdpEntry.EMPTY with tag := b.tag, generation := 1#u32, state := .Named } (by decide)
    (by rw [slice_getElem?_eq_val, pair.entries]; rfl)
  exact ⟨first.2.2, second.2.2⟩

private def one_ : Slice U8 := Slice.from [7#u8] (by scalar_tac)

/-- A network with an address whose UDP holds a datagram no poll has taken yet, at time 0. -/
theorem waiting : ∃ (initial : Lo.State) (n : NetOf Lo) (dev : Lo.D) (_ : PublicNetStart Lo initial)
    (_ : PublicTrace Lo initial (stateOf n dev)) (rowA rowB : _), n.iface.core.now = ⟨0#i64⟩ ∧
      n.sockets.udp.udp.deferred_at = core.num.U64.MAX ∧
      n.sockets.udp.udp.rows.slice.val = [rowA, rowB] ∧ rowA.tx.len ≠ 0#usize := by
  obtain ⟨fresh, next, make, configured, _, _, source, _, _, _, _, _, now, _⟩ :=
    bare_ip_loopback_interface_configure keys ports ⟨0#i64⟩
  obtain ⟨ss, set⟩ := standard_owned_socket_constructor_at_mtu 0#u32 zeros zeros 0#u32
  obtain ⟨start⟩ := startOf make set
  obtain ⟨a, b, s₁, s₂, pair⟩ := standard_owned_add_udp_pair set
  obtain ⟨mintedA, mintedB⟩ := minted set pair
  obtain ⟨_, _, _, rowA, rowB, m, met, pay, _, bindA, bindB, send, rows, _, _, view, rest⟩ :=
    standard_owned_udp_pair_send set pair 1#u16 2#u16 (by decide) (by decide) (by decide) (Array.repeat 4#usize 1#u8)
      (by decide) one_ (by decide) (by decide)
  have idle : OwnedSocketIdle _ := rest.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have addA : sockets.SocketSet.add_udp Lo.tcp Lo.udp (ss : Lo.Sockets) = ok (.Ok a, (s₁ : Lo.Sockets)) := pair.first
  have addB : sockets.SocketSet.add_udp Lo.tcp Lo.udp (s₁ : Lo.Sockets) = ok (.Ok b, (s₂ : Lo.Sockets)) := pair.second
  obtain ⟨boundA, ranA, rfl⟩ := ownedUdpBind_run bindA
  obtain ⟨boundB, ranB, rfl⟩ := ownedUdpBind_run bindB
  obtain ⟨u, ranSend, rfl⟩ := ownedUdpSend_run (send _ _ next.stack (by rw [source]; decide))
  refine ⟨_, { iface := { core := next }, sockets := { s₂ with udp := u } }, ⟨[], none⟩, start,
    .cons (.setIpAddrs bareIpLoopbackCidrs true next (by exact configured)) <|
    .cons (.addUdp (.Ok a) s₁ (by exact addA)) <| .cons (.addUdp (.Ok b) s₂ (by exact addB)) <|
    .cons (.bindUdp a mintedA ⟨none, 1#u16⟩ (.Ok ()) boundA (by exact ranA)) <|
    .cons (.bindUdp b mintedB ⟨none, 2#u16⟩ (.Ok ()) boundB (by exact ranB)) <|
    .cons (.udpSendSlice a mintedA _ _ (.Ok ()) u (by exact ranSend)) <| .nil _, rowA, rowB, now, idle.udpDeferred,
    rows, UdpLayerTop.queue_busy view⟩

/-- A network with an address, no socket and nothing to do. -/
theorem resting : ∃ (initial : Lo.State) (n : NetOf Lo) (dev : Lo.D) (_ : PublicNetStart Lo initial)
    (_ : PublicTrace Lo initial (stateOf n dev)),
      BareIpLoopbackLowerIdle n.iface.core.stack ∧ n.iface.core.stack.link.owed_up_len = 0#usize ∧
      OwnedTcpIdle n.sockets.tcp.host ∧ n.sockets.udp.count = 0#usize ∧
      Stack.sync_link_due n.iface.core.stack = ok n.iface.core.stack := by
  obtain ⟨fresh, next, make, configured, _, _, _, _, _, _, _, _, _, _, _, up, _, _, _, _, lower, _, sync⟩ :=
    bare_ip_loopback_interface_configure keys ports ⟨0#i64⟩
  obtain ⟨ss, set⟩ := standard_owned_socket_constructor_at_mtu 0#u32 zeros zeros 0#u32
  obtain ⟨start⟩ := startOf make set
  have idle := set.before_sync
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, count, idle⟩ := idle
  refine ⟨_, { iface := { core := next }, sockets := ss }, ⟨[], none⟩, start,
    (show PublicTrace Lo ⟨fresh, ⟨[], none⟩, ss⟩ ⟨next, ⟨[], none⟩, ss⟩ from
      .cons (.setIpAddrs bareIpLoopbackCidrs true next (by exact configured)) (.nil _)), lower, up, idle.tcpIdle, count, sync⟩

/-- What the statement says at `waiting`: at once. -/
private theorem at_once {wakes : Wakes} (meets : WakesMeet wakes) :
    ∃ n : NetOf Lo, wakes.pollAt Lo n ⟨0#i64⟩ = ok (some ⟨0#i64⟩, n) := by
  obtain ⟨initial, n, dev, start, calls, rowA, rowB, now, deferred, rows, busy⟩ := waiting
  obtain ⟨_, m, _, _, _, _, _, _, reached, _⟩ := public_net_trace_correspondence Lo start calls
  obtain ⟨due, delay, run, _, right⟩ := meets Lo n dev start calls m reached ⟨0#i64⟩
  have count := reached.udp.carrier.table.rowCount
  have two : m.base.udpRows.val = 2 := by
    change (vecUdpMemory .Off).fictionet_corelayerRowsSelf_RowsSocketInst.count n.sockets.udp.udp.rows = _ at count
    simp only [vecUdpMemory, layer.Rows.Blanket, layer.Rows.Blanket.count,
      alloc.vec.Vec.Insts.CoreConvertAsRefSlice, alloc.vec.Vec.Insts.CoreConvertAsRefSlice.as_ref, Std.bind_ok] at count
    rw [← Library.ok_inj count]
    change n.sockets.udp.udp.rows.slice.val.length = 2
    rw [rows]; rfl
  obtain ⟨at_, rfl, value⟩ := right.udp 0#usize rowA
    ⟨by rw [two]; decide, owned_udp_read_row n.sockets.udp 0#usize rowA (by rw [rows]; rfl), busy⟩ (.inl deferred)
  have zero : at_ = ⟨0#i64⟩ := by
    have none_ : readMicros n.iface.core.stack.last_now ⟨0#i64⟩ = 0 := by
      simp [readMicros, clock_zero now reached.lower.timeRead]
    have value : at_.micros.val = 0 := value.trans none_
    cases at_
    exact congrArg time.Instant.mk (IScalar.eq_of_val_eq value)
  exact ⟨n, zero ▸ run⟩

theorem never_refuted : ¬ WakesMeet never := by
  intro meets
  obtain ⟨n, run⟩ := at_once meets
  cases (Prod.mk.inj (Library.ok_inj run)).1

theorem late_refuted : ¬ WakesMeet late := by
  intro meets
  obtain ⟨n, run⟩ := at_once meets
  obtain ⟨at_, add, done⟩ := Library.bind_ok_inv run
  obtain ⟨sum, ran, value⟩ := Library.ok_of_spec
    (I64.add_spec (x := 0#i64) (y := 1000000#i64) (by scalar_tac) (by scalar_tac))
  have same_ : at_ = 0#i64 :=
    congrArg time.Instant.micros (Option.some.inj (Prod.mk.inj (Library.ok_inj done)).1)
  rw [Library.ok_inj (ran.symm.trans add), same_] at value
  exact absurd value (by decide)

/-- "At once" is right only when a layer's own wake time is 0. -/
private theorem now_only {clock wake : U64}
    (answer : PublicWakeAnswer clock ⟨0#i64⟩ wake (some ⟨0#i64⟩) (some ⟨0#u64⟩)) : wake.val = 0 := by
  have top := max_instant_micros_val
  have start : (0 : Int) ≤ readMicros clock ⟨0#i64⟩ := by
    unfold readMicros instantMicros
    rw [top]
    split
    · omega
    · exact le_refl _
  cases answer with
  | dueNow _ due at_eq _ =>
    have at_eq : (0 : Int) = readMicros clock ⟨0#i64⟩ := at_eq
    rw [← at_eq] at due
    unfold instantMicros at due
    omega
  | future _ later at_eq _ =>
    have at_eq : (0 : Int) = instantMicros wake := at_eq
    omega

theorem always_refuted : ¬ WakesMeet always := by
  intro meets
  obtain ⟨initial, n, dev, start, calls, lower, up, tcp, udp, sync⟩ := resting
  obtain ⟨_, m, _, _, _, _, _, _, reached, _⟩ := public_net_trace_correspondence Lo start calls
  obtain ⟨due, delay, run, delayRun, right⟩ := meets Lo n dev start calls m reached ⟨0#i64⟩
  obtain ⟨wake, ⟨lowerWake, tcpWake, udpWake, _, lowerRun, tcpRun, udpRun, _, _, least⟩, answer⟩ := right.notEarly
  obtain rfl := (Prod.mk.inj (Library.ok_inj run)).1
  obtain rfl := (Prod.mk.inj (Library.ok_inj delayRun)).1
  have zero := now_only answer
  -- TCP and UDP never need a poll.
  have far : tcpWake.val ≠ 0 := by
    rw [Library.ok_inj (tcpRun.symm.trans tcp.wake), TcpLayerTop.far_eq]
    decide
  have idle : udpWake.val ≠ 0 := by
    have run := udp_idle_wake_of_no_named_empty Lo.udp Lo.storage.udpLayer.rows reached.udp.carrier.table.rowCount
      reached.udp.carrier.table.toUdpNoNamedEmpty udp
    rw [Library.ok_inj (udpRun.symm.trans run)]
    decide
  -- Nor do Link and IP now.
  have below : lowerWake.val ≠ 0 := by
    change Stack.lower_wake n.iface.core.stack = ok lowerWake at lowerRun
    have cached : n.iface.core.stack.link_due.val =
        min n.iface.core.stack.link.due.val n.iface.core.stack.link.arp_due.val := by
      rw [StackEffect.sync_link_due_eq] at sync
      split at sync
      · rename_i first
        have first : n.iface.core.stack.link.due.val < n.iface.core.stack.link.arp_due.val := first
        have := congrArg (fun st => st.link_due.val) (Library.ok_inj sync)
        simp only at this
        omega
      · rename_i first
        have first : ¬ n.iface.core.stack.link.due.val < n.iface.core.stack.link.arp_due.val := first
        have := congrArg (fun st => st.link_due.val) (Library.ok_inj sync)
        simp only at this
        omega
    have later : n.iface.core.stack.last_now.val < n.iface.core.stack.link_due.val := lower.linkLater
    obtain ⟨link, linkRun, linkVal⟩ := LinkLayerTop.wake_later StackEffect.Tx.linkMem lower.linkOwed up
      (by omega) (by omega)
    have reasm : n.iface.core.stack.last_now.val < n.iface.core.stack.ip.reasm.earliest.val := lower.reassemblyLater
    have want : n.iface.core.stack.last_now.val < n.iface.core.stack.ip.host.want_wake.val := lower.resolutionLater
    obtain ⟨ip, ipRun, ipVal⟩ := IpLayerTop.wake_later (StackEffect.Tx.ipMem _ _) lower.icmpEmpty
      lower.noIdentificationRetry (by omega) (by omega)
    rw [StackEffect.lower_wake_eq, linkRun, Std.bind_ok, ipRun, Std.bind_ok] at lowerRun
    split at lowerRun
    · exact Library.ok_inj lowerRun ▸ (by omega)
    · exact Library.ok_inj lowerRun ▸ (by omega)
  omega

end NetAccept
