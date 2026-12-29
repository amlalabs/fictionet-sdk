import IpLayer.Top.Wake
import NetProofs.Acceptance.WakeTime
import NetProofs.Acceptance.WakeTimeStart
import LinkLayer.Top.WakeClock
import StackProofs.Effect.Iface.TellsSockets
import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.DatagramsWaitStand
import StackProofs.Top.Glue.PollLowerCrossed
import StackProofs.Top.Glue.PollNetTraceOwnedLoopbackExchange
import StackProofs.Top.Glue.PollReturnsConfigure
import StackProofs.Top.Glue.PollStandardOwnedPublicBind
import StackProofs.Top.Glue.PollPublicUdpCheckedBindOwnedRows
import StackProofs.Top.Glue.PollWaitingFragment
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

private abbrev Lo := OwnedLoopbackNet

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
  obtain ⟨fresh, next, make, gives, sources, sizes, ip, ready⟩ := bare_ip_loopback_ready StackEffect.sampleOwned_room keys ports ipv4Ids ⟨0#i64⟩
  obtain ⟨ss, set⟩ := standard_owned_socket_constructor_at_mtu 0#u32 zeros zeros 0#u32
  obtain ⟨start⟩ := startOf make set
  obtain ⟨a, b, s₁, s₂, pair⟩ := standard_owned_add_udp_pair set
  obtain ⟨mintedA, mintedB⟩ := minted set pair
  obtain ⟨s₃, s₄, told, queued, rowA, rowB, _, _, _, bindA, bindB, sent⟩ :=
    bare_ip_loopback_told_send sources sizes ready.generation ready.lower.noNotices ready.lower.linkLater ready.sixCurrent set
      pair 1#u16 2#u16 (by decide) (by decide) (by decide) one_ (by decide)
  have deferred : queued.udp.udp.deferred_at = core.num.U64.MAX := by rw [sent.udp]; exact sent.idle.udpDeferred
  obtain ⟨publicA, publicB⟩ := standard_owned_udp_pair_public_bind set pair (by decide) (by decide) (by decide)
    (bare_ip_loopback_unaddressed make) bindA bindB
  obtain ⟨_, _, rfl⟩ := ownedUdpBind_run bindA
  obtain ⟨_, _, rfl⟩ := ownedUdpBind_run bindB
  obtain ⟨u, send, rfl⟩ := ownedUdpSend_run (sent.send _ _ next (by rw [ready.one]; decide)
    (bare_ip_loopback_picks_own ready.one ready.head _)
    (bare_ip_loopback_reaches_own ready.one ready.head (by rw [ip.config]; rfl)) (loopback_send_fits sizes (by decide)))
  exact ⟨_, { iface := { core := next }, sockets := { told with udp := u } }, ⟨[], none⟩, start,
    .cons (.addUdp (.Ok a) s₁ (by exact pair.first)) <| .cons (.addUdp (.Ok b) s₂ (by exact pair.second)) <|
    .cons (.bindUdp a mintedA ⟨none, 1#u16⟩ (.Ok ()) _ (by exact publicA)) <|
    .cons (.bindUdp b mintedB ⟨none, 2#u16⟩ (.Ok ()) _ (by exact publicB)) <|
    .cons (.setIpAddrs bareIpLoopbackCidrs true next told (by
      exact set_ip_addrs_first gives sent.idle.generation ready.generation (sent.tells.sized _))) <|
    .cons (.udpSendSlice a mintedA _ _ (.Ok ()) _ (by rw [StackEffect.udp_view_send_slice]; exact send)) <|
    .nil _, rowA, rowB, ready.now, deferred, sent.rows,
    UdpLayerTop.queue_busy sent.view⟩

/-- A network with an address, no socket and nothing to do. -/
theorem resting : ∃ (initial : Lo.State) (n : NetOf Lo) (dev : Lo.D) (_ : PublicNetStart Lo initial)
    (_ : PublicTrace Lo initial (stateOf n dev)),
      BareIpLoopbackLowerIdle n.iface.core.stack ∧ n.iface.core.stack.link.owed_up_len = 0#usize ∧
      OwnedTcpIdle n.sockets.tcp.host ∧ n.sockets.udp.count = 0#usize ∧
      Stack.sync_link_due Lo.link.mem n.iface.core.stack = ok n.iface.core.stack := by
  obtain ⟨fresh, next, make, configured, _, _, source, _, _, _, _, sizes, _, _, generation, up, later, six, _, _, lower, _, sync⟩ :=
    bare_ip_loopback_interface_configure StackEffect.sampleOwned_room keys ports ipv4Ids ⟨0#i64⟩
  obtain ⟨ss, set⟩ := standard_owned_socket_constructor_at_mtu 0#u32 zeros zeros 0#u32
  obtain ⟨start⟩ := startOf make set
  obtain ⟨told, _, ran, _, idle⟩ := set.set_ip_addrs configured source sizes generation up later six
  exact ⟨_, { iface := { core := next }, sockets := told }, ⟨[], none⟩, start,
    .cons (.setIpAddrs bareIpLoopbackCidrs true next told (by exact ran)) (.nil _), lower, up, idle.tcpIdle, idle.udpCount, sync⟩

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
  have queued : UdpLayerSim.BusyRow Lo.udp.fictionet_layer_udpmemoryMemoryInst n.sockets.udp.udp.rows m.base.udpRows 0#usize rowA :=
    ⟨by rw [two]; decide, owned_udp_read_row n.sockets.udp 0#usize rowA (by rw [rows]; rfl), busy⟩
  obtain ⟨_, _, first⟩ := public_net_constructed_reached start
  have timed := ((StackAccept.DatagramsWait.trace calls first (StackAccept.DatagramsWait.start start)).waits 0#u64).timed
  obtain ⟨at_, rfl, value⟩ := right.udp 0#usize rowA queued (timed.may_go deferred queued)
  have zero : at_ = ⟨0#i64⟩ := by
    have none_ : readMicros n.iface.core.stack.last_now ⟨0#i64⟩ = 0 := by
      have start : n.iface.core.stack.last_now.val = 0 := clock_zero now reached.lower.timeRead
      simp [readMicros, start]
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
    change Stack.lower_wake Lo.link.mem n.iface.core.stack = ok lowerWake at lowerRun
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
    have half : n.iface.core.stack.last_now.val < U64.max / 2 := stack_time_half reached.lower.maxTime
    obtain ⟨link, linkRun, linkVal⟩ := LinkLayerTop.wake_later Lo.link.mem
      (t := n.iface.core.stack.last_now.val) lower.linkOwed up
      (by omega) (by omega) (.inl (by omega))
    have reasm : n.iface.core.stack.last_now.val < n.iface.core.stack.ip.reasm.earliest.val := lower.reassemblyLater
    have want : n.iface.core.stack.last_now.val < n.iface.core.stack.ip.host.want_wake.val := lower.resolutionLater
    obtain ⟨ip, ipRun, ipVal⟩ := IpLayerTop.wake_later (StackEffect.Tx.ipMem _ _)
      (Or.inr ⟨⟨_, rfl⟩, _, rfl⟩) lower.icmpEmpty (by omega) (by omega)
    rw [StackEffect.lower_wake_eq, linkRun, Std.bind_ok, ipRun, Std.bind_ok] at lowerRun
    split at lowerRun <;> (obtain rfl := Library.ok_inj lowerRun; omega)
  omega

end NetAccept
