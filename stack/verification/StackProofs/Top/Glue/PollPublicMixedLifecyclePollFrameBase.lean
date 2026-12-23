import StackProofs.Top.Glue.PollPublicMixedLifecycleTableInv
import StackProofs.Effect.Stack.ConfigGen

/-! # `UdpSocketsPollFrame` and `PollSocketPredPreserved` across every phase of `InterfaceOf.poll`

Lifts `UdpSocketsPollFrame` across every phase of `InterfaceOf.poll`:
- `sync_sockets_slow`, `prepare_sockets_bootstrap`,
- `deliver_frame` and `receive_frames`,
- `drain_link_up`, `poll_maintenance_now`, and `pull_phase`,
- `UdpSockets.pull_all`, `udp_step`, `tcp_step`, `turn`, and `close_sweeps`.

Packages the result in `PollSocketPredPreserved`, supporting arbitrary
`UdpCountInvariant` predicates, `UdpSocketTableInv udp ss.udp`,
`UdpAllRowsTxEmpty udp ss.udp.udp`, and their conjunctions. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section PollPhaseFrames

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Udp" => fictionet_layer_udp.Udp UM U P Rows Addr

/-- A drain of the refusals UDP owes. -/
private theorem udp_set_drained_pollFrame {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {tick : U64}
    (hRead : ∃ n, (udpRowsOf udp).count before.udp.rows = ok n)
    (run : UdpSetDrained udp tick before after) : UdpSocketsPollFrame udp before after :=
  let ⟨_, pulls, noted⟩ := run
  .noted entries noted (udp_error_drain_txMonotone udpRows hRead pulls.toDrain)

theorem udp_pull_all_pollFrame {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {tick : U64}
    (hRead : ∃ n, (udpRowsOf udp).count before.udp.rows = ok n)
    {handed : Bool} (run : sockets.udp.UdpSockets.pull_all udp before tick = ok (handed, after)) :
    UdpSocketsPollFrame udp before after :=
  let ⟨_, _, noted, _⟩ := pull_all_pulled run
  .noted entries noted (udp_pull_run_txMonotone udpRows hRead (udp_pull_all_to_run udp run).1)

theorem sync_sockets_slow_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : iface.InterfaceOf R MB} {ss after : Socks}
    (hRead : ∃ n, (udpRowsOf udp).count ss.udp.udp.rows = ok n)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok after) :
    UdpSocketsPollFrame udp ss.udp after.udp := by
  unfold iface.InterfaceOf.sync_sockets_slow at run
  obtain ⟨⟨v4, v6⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  pop run; pop run
  obtain ⟨addresses, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨uSized, hSizes, run⟩ := Library.bind_ok_inv run
  obtain ⟨uChk, hChk, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, hMtu, run⟩ := Library.bind_ok_inv run
  pop run; pop run; pop run
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  pop run
  obtain ⟨uUnb, hUnb, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  cases Library.ok_inj hMtu
  let us0 : UdpSocks := { ss.udp with udp := { ss.udp.udp with source4 := v4, source6 := v6, addresses } }
  have hSizesFr : UdpSocketsPollFrame udp us0 uSized := by
    obtain ⟨mid, sized, _, _, hD0, hRes, _, _, hD1⟩ := set_sizes_drained hSizes
    have h0 := udp_set_drained_pollFrame udpRows entries (before := us0) hRead hD0
    have hM := udp_set_sizes_txMonotone udpRows hRes
    obtain ⟨n, hn⟩ := hRead
    have h2 := udp_set_drained_pollFrame udpRows entries ⟨n, hM.1.trans (h0.2.2.2.1.trans hn)⟩ hD1
    refine h0.trans (.trans ?_ h2)
    exact .of_rows rfl rfl rfl hM
  have hChkMono := udp_check_sources_txMonotone udpRows hChk
  have hUnbFr : UdpSocketsPollFrame udp { uSized with udp := uChk } uUnb := by
    unfold sockets.udp.UdpSockets.unblock at hUnb
    split at hUnb
    · unfold sockets.udp.UdpSockets.unblock_cold at hUnb
      obtain ⟨uFin, hClr, hUnb⟩ := Library.bind_ok_inv hUnb
      cases Library.ok_inj hUnb
      obtain ⟨n, hn⟩ := hRead
      have hReadChk : ∃ m, (udpRowsOf udp).count uChk.rows = ok m :=
        ⟨n, hChkMono.1.trans (hSizesFr.2.2.2.1.trans hn)⟩
      exact .of_rows rfl rfl rfl (udp_unblocked_txMonotone udpRows hReadChk hClr)
    · cases Library.ok_inj hUnb; exact .refl _
  have hChkFr : UdpSocketsPollFrame udp uSized { uSized with udp := uChk } :=
    .of_rows rfl rfl rfl (hChkMono)
  exact hSizesFr.trans (hChkFr.trans hUnbFr)

theorem prepare_sockets_bootstrap_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s : iface.InterfaceOf R MB} {ss next : Socks} {active : Bool}
    (hRead : ∃ n, (udpRowsOf udp).count ss.udp.udp.rows = ok n)
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s ss = ok (active, next)) :
    UdpSocketsPollFrame udp ss.udp next.udp := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap at ran
  simp only [StackEffect.config_gen_eq] at ran
  rw [Std.bind_ok] at ran
  obtain ⟨needs, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨mid, synced, ran⟩ := Library.bind_ok_inv ran
  have hMid : UdpSocketsPollFrame udp ss.udp mid.udp := by
    cases needs with
    | false => cases Library.ok_inj synced; exact .refl _
    | true => exact sync_sockets_slow_pollFrame udpRows entries hRead synced
  unfold sockets.upper.SocketSet.refresh_ipv4_bootstrap at ran
  pop ran; pop ran
  cases (Library.ok_pair_inj ran).2
  exact hMid

theorem socket_arrive_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss after : Socks} {tick : U64} {record answer}
    (run : (socketUpper tcp udp).arrive ss tick record = ok (answer, after)) :
    UdpSocketsPollFrame udp ss.udp after.udp := by
  have hCold : ∀ {u1 : Socks} {rec1 ans1},
      sockets.upper.SocketSet.arrive_udp_cold tcp udp ss tick rec1 = ok (ans1, u1) →
      UdpSocketsPollFrame udp ss.udp u1.udp := by
    intro u1 rec1 ans1 hc
    unfold sockets.upper.SocketSet.arrive_udp_cold at hc
    obtain ⟨⟨a, u⟩, hArr, hc⟩ := Library.bind_ok_inv hc
    have hFrU : UdpSocketsPollFrame udp ss.udp { ss.udp with udp := u } :=
      .of_rows rfl rfl rfl (udp_arrive_txMonotone udpRows (tick := tick) hArr)
    cases a with
    | Done | Held | Refused => cases (Library.ok_pair_inj hc).2; exact hFrU
    | Up rep =>
      cases rep <;> try (cases (Library.ok_pair_inj hc).2; exact hFrU)
      rename_i slot _ err
      obtain ⟨usNote, hNote, hc⟩ := Library.bind_ok_inv hc
      cases (Library.ok_pair_inj hc).2
      exact hFrU.trans (udp_note_error_pollFrame entries hNote)
  change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp ss tick record = ok (answer, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run
  pop run; split at run
  · unfold sockets.tcp.TcpSockets.mark_input at run
    rw [Std.bind_ok] at run
    pop run; obtain ⟨⟨a, _⟩, -, run⟩ := Library.bind_ok_inv run
    cases a <;> (cases (Library.ok_pair_inj run).2; exact .refl _)
  · split at run
    · cases record with
      | ProbeDue => exact hCold run
      | Upward r =>
        cases r with
        | Error _ _ => exact hCold run
        | Transport _ _ =>
          unfold sockets.upper.SocketSet.arrive_udp at run
          obtain ⟨⟨_, acq⟩, -, run⟩ := Library.bind_ok_inv run
          cases acq with
          | true => exact hCold run
          | false =>
            obtain ⟨⟨a, u⟩, hTake, run⟩ := Library.bind_ok_inv run
            have hFr : UdpSocketsPollFrame udp ss.udp { ss.udp with udp := u } :=
              .of_rows rfl rfl rfl (udp_take_txMonotone udpRows (UdpEffect.take_to_run hTake))
            cases a <;> (cases (Library.ok_pair_inj run).2; exact hFr)
    · cases (Library.ok_pair_inj run).2; exact .refl _

theorem socket_unblocked_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {ss after : Socks}
    (hRead : ∃ n, (udpRowsOf udp).count ss.udp.udp.rows = ok n)
    (run : (socketUpper tcp udp).unblocked ss = ok after) :
    UdpSocketsPollFrame udp ss.udp after.udp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp ss = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked sockets.upper.SocketSet.unblocked_cold
    sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  pop run; obtain ⟨u1, hcl, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  unfold sockets.udp.UdpSockets.unblock at hcl
  split at hcl
  · unfold sockets.udp.UdpSockets.unblock_cold at hcl
    obtain ⟨u2, hUnb, hcl⟩ := Library.bind_ok_inv hcl
    cases Library.ok_inj hcl
    exact .of_rows rfl rfl rfl (udp_unblocked_txMonotone udpRows hRead hUnb)
  · cases Library.ok_inj hcl; exact .refl _

theorem socket_learned_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {ss after : Socks} {lesson}
    (run : (socketUpper tcp udp).too_big_taken ss = ok (lesson, after)) :
    UdpSocketsPollFrame udp ss.udp after.udp := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp ss = ok (lesson, after) at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLearnsTooBig.learned
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLearnsTooBig.learned at run
  simp only [Std.bind_ok, Std.uncurry_apply_pair] at run
  split at run
  · cases (Library.ok_pair_inj run).2
    exact .of_rows rfl rfl rfl (.of_rows_eq rfl)
  · cases (Library.ok_pair_inj run).2; exact .refl _

theorem socket_failed_v6_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss after : Socks} {now hop : U64}
    (hRead : ∃ n, (udpRowsOf udp).count ss.udp.udp.rows = ok n)
    (run : (socketUpper tcp udp).failed_v6 ss now hop = ok after) :
    UdpSocketsPollFrame udp ss.udp after.udp := by
  obtain ⟨_, _, _, _, lost, pulls, noted, _⟩ := socket_failed_v6_eq run
  have hM := udp_failed_v6_txMonotone udpRows (now := now) hRead lost
  obtain ⟨n, hn⟩ := hRead
  exact .noted entries noted (hM.trans (udp_error_drain_txMonotone udpRows ⟨n, hM.1.trans hn⟩ pulls.toDrain))

theorem deliver_frame_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {st st' : Stack R MB} {ss after : Socks} {frame}
    (hRead : ∃ n, (udpRowsOf udp).count ss.udp.udp.rows = ok n)
    (run : Stack.deliver_frame (socketUpper tcp udp) st ss frame = ok (st', after)) :
    UdpSocketsPollFrame udp ss.udp after.udp := by
  have hErr : ∀ {i i' : StackDriven.IpState R MB} {tick} {b a : Socks},
      error_taken (socketUpper tcp udp) i b tick = ok (i', a) →
      UdpSocketsPollFrame udp b.udp a.udp := by
    intro i i' tick b a he
    unfold error_taken at he
    obtain ⟨⟨lesson, m⟩, hread, he⟩ := Library.bind_ok_inv he
    have h1 := socket_learned_pollFrame hread
    cases lesson with
    | none => cases (Library.ok_pair_inj he).2; exact h1
    | some => pop he; cases (Library.ok_pair_inj he).2; exact h1
  have hHeld : ∀ {i i' : StackDriven.IpState R MB} {tick} {b a : Socks},
      deliver_ip_held (socketUpper tcp udp) i b tick = ok (i', a) →
      UdpSocketsPollFrame udp b.udp a.udp := by
    intro i i' tick b a hh
    unfold deliver_ip_held at hh
    obtain ⟨held, _, hh⟩ := Library.bind_ok_inv hh
    obtain ⟨⟨mid, _⟩, hoff, hh⟩ := Library.bind_ok_inv hh
    obtain ⟨⟨_, _⟩, hread, hh⟩ := Library.bind_ok_inv hh
    pop hh; cases (Library.ok_pair_inj hh).2
    have h1 : UdpSocketsPollFrame udp b.udp mid.udp := by
      cases held with
      | none => cases (Library.ok_pair_inj hoff).1; exact .refl _
      | some =>
        obtain ⟨⟨_, _⟩, harr, hoff⟩ := Library.bind_ok_inv hoff
        pop hoff; cases (Library.ok_pair_inj hoff).1
        exact socket_arrive_pollFrame udpRows entries harr
    exact h1.trans (hErr hread)
  have hPkt : ∀ {i i' : StackDriven.IpState R MB} {tick p answer} {b a : Socks},
      (∃ n, (udpRowsOf udp).count b.udp.udp.rows = ok n) →
      deliver_ip_packet (socketUpper tcp udp) i b tick p = ok (answer, i', a) →
      UdpSocketsPollFrame udp b.udp a.udp := by
    intro i i' tick p answer b a hRb hp
    unfold deliver_ip_packet at hp
    obtain ⟨⟨act, _⟩, _, hp⟩ := Library.bind_ok_inv hp
    cases act with
    | Done =>
      obtain ⟨_, hunb, hp⟩ := Library.bind_ok_inv hp
      cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2
      exact socket_unblocked_pollFrame udpRows hRb hunb
    | Up =>
      obtain ⟨isErr, _, hp⟩ := Library.bind_ok_inv hp
      obtain ⟨⟨_, _⟩, harr, hp⟩ := Library.bind_ok_inv hp
      pop hp
      have h1 := socket_arrive_pollFrame udpRows entries harr
      cases isErr with
      | false => cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2; exact h1
      | true =>
        obtain ⟨⟨_, _⟩, hread, hp⟩ := Library.bind_ok_inv hp
        cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2
        exact h1.trans (hErr hread)
    | Held =>
      obtain ⟨⟨_, _⟩, hdel, hp⟩ := Library.bind_ok_inv hp
      cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2
      exact hHeld hdel
    | Refused => cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2; exact .refl _
  unfold Stack.deliver_frame at run
  obtain ⟨⟨a, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, step, run⟩ := Library.bind_ok_inv run
  pop run; cases (Library.ok_pair_inj run).2
  cases a with
  | Done =>
    unfold Stack.link_took at step
    pop step; obtain ⟨_, hunb, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact socket_unblocked_pollFrame udpRows hRead hunb
  | Up =>
    obtain ⟨⟨o, _, mid⟩, hdel, step⟩ := Library.bind_ok_inv step
    have h1 := hPkt hRead hdel
    cases o with
    | none => cases (Library.ok_pair_inj step).2; exact h1
    | some =>
      unfold Stack.ip_refused at step
      pop step; obtain ⟨_, hunb, step⟩ := Library.bind_ok_inv step
      cases (Library.ok_pair_inj step).2
      obtain ⟨n, hn⟩ := hRead
      exact h1.trans (socket_unblocked_pollFrame udpRows ⟨n, h1.2.2.2.1.trans hn⟩ hunb)
  | Held =>
    obtain ⟨_, hunb, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact socket_unblocked_pollFrame udpRows hRead hunb
  | Refused => cases (Library.ok_pair_inj step).2; exact .refl _

theorem receive_frames_pollFrame
    {isIp acquiring : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s next : iface.InterfaceOf R MB} {tick : time.Instant} {d d' : D}
    {before after : Socks} {received : Bool}
    (hRead : ∃ n, (udpRowsOf udp).count before.udp.udp.rows = ok n)
    (medium : acquiring = false → (isIp = true → s.stack.link.medium = .Ip) ∧
      (isIp = false → s.stack.link.medium = .Ethernet))
    (run : iface.ingress.InterfaceOf.receive_frames isIp acquiring driver tcp udp s tick d before =
      ok (received, next, d', after)) :
    UdpSocketsPollFrame udp before.udp after.udp := by
  have hLoop : ∀ {s0 : iface.InterfaceOf R MB} {d0 : D} {b0 : Socks} {rec0 : Bool} {res},
      ReceiveLoopRun isIp acquiring driver tcp udp tick s0 d0 b0 rec0 res →
      (∃ n, (udpRowsOf udp).count b0.udp.udp.rows = ok n) →
      (acquiring = false → (isIp = true → s0.stack.link.medium = .Ip) ∧
        (isIp = false → s0.stack.link.medium = .Ethernet)) →
      UdpSocketsPollFrame udp b0.udp res.2.2.2.udp := by
    intro s0 d0 b0 rec0 res hrun
    induction hrun with
    | stop _ => intro _ _; exact .refl _
    | @step s1 next1 _ _ _ b1 _ _ frame _ _ delivered _ _ ih =>
      intro hR hMed
      rw [deliver_branch_eq isIp acquiring tcp udp s1.stack b1 frame hMed] at delivered
      have hDel := deliver_frame_pollFrame udpRows entries hR delivered
      obtain ⟨_, _, sameMed⟩ := deliver_frame_keeps_fields (socketUpper tcp udp) delivered
      obtain ⟨n, hn⟩ := hR
      have hMed' : acquiring = false → (isIp = true → next1.link.medium = .Ip) ∧
          (isIp = false → next1.link.medium = .Ethernet) := by
        intro h; obtain ⟨hi, he⟩ := hMed h
        exact ⟨fun y => sameMed.trans (hi y), fun m => sameMed.trans (he m)⟩
      exact hDel.trans (ih ⟨n, hDel.2.2.2.1.trans hn⟩ hMed')
  exact hLoop ((receive_frames_loop_iff isIp acquiring driver tcp udp tick s d before false _).mp run) hRead medium


end PollPhaseFrames

end StackGlue.Poll
