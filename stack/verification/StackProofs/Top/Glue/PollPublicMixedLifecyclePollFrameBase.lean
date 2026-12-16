import StackProofs.Top.Glue.PollPublicMixedLifecycleTableInv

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

private theorem udp_pull_heads_meta {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {before after : UdpSocks} {tick : U64}
    (run : sockets.udp.UdpSockets.pull_heads udp before tick = ok after) :
    after.set = before.set ∧ after.entries = before.entries ∧ after.count = before.count := by
  unfold sockets.udp.UdpSockets.pull_heads at run
  obtain ⟨result, ran, rest⟩ := Library.bind_ok_inv run
  have hStays : ∀ (u : UdpSocks) res, sockets.udp.UdpSockets.pull_heads_loop udp u tick = ok res →
      res.1 = u.set ∧
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = u.entries ∧
      res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = u.count := by
    apply sockets.udp.UdpSockets.pull_heads_loop.fixpoint_induct udp tick
      (motive := fun loop => ∀ u res, loop u = ok res →
        res.1 = u.set ∧
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = u.entries ∧
        res.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = u.count)
    · exact Loop.answers_admissible1 _
    · intro loop ih u res ran
      obtain ⟨⟨more, u'⟩, _, ran⟩ := Library.bind_ok_inv ran
      cases more with
      | true => exact ih { u with udp := u' } res ran
      | false =>
        change (if u'.turn = u.udp.turn then _ else _) = ok res at ran
        split at ran
        · cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
        · exact ih { u with udp := u' } res ran
  have hMeta := hStays before result ran
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := result
  cases Library.ok_inj rest
  exact hMeta

theorem udp_pull_all_pollFrame {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {before after : UdpSocks} {tick : U64}
    (hRead : ∃ n, (udpRowsOf udp).count before.udp.rows = ok n)
    (run : sockets.udp.UdpSockets.pull_all udp before tick = ok after) :
    UdpSocketsPollFrame udp before after := by
  have hMono := udp_pull_run_txMonotone udpRows hRead (udp_pull_all_to_run udp run).1
  have hMeta : after.set = before.set ∧ after.entries = before.entries ∧ after.count = before.count := by
    unfold sockets.udp.UdpSockets.pull_all at run
    obtain ⟨_, _, ran⟩ := Library.bind_ok_inv run
    split at ran
    · unfold sockets.udp.UdpSockets.pull_single at ran
      dsimp only at ran
      split at ran
      · split at ran
        · obtain ⟨row, _, ran⟩ := Library.bind_ok_inv ran
          cases row with
          | none => pop ran; cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
          | some _ =>
            obtain ⟨head, _, ran⟩ := Library.bind_ok_inv ran
            cases head with
            | none => pop ran; cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
            | some _ =>
              obtain ⟨sendable, _, ran⟩ := Library.bind_ok_inv ran
              cases sendable with
              | true => cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
              | false => pop ran; cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
        · pop ran; cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
      · pop ran; cases Library.ok_inj ran; exact ⟨rfl, rfl, rfl⟩
    · exact udp_pull_heads_meta ran
  obtain ⟨hSet, hEnt, hCnt⟩ := hMeta
  exact ⟨hSet, hCnt, fun es hRef => ⟨es, hEnt ▸ hRef, rfl, fun _ _ _ h1 h2 => by
    cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩, hMono⟩

theorem sync_sockets_slow_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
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
    unfold sockets.udp.UdpSockets.set_sizes at hSizes
    obtain ⟨out0, hL0, hSizes⟩ := Library.bind_ok_inv hSizes
    obtain ⟨uRes, hRes, hSizes⟩ := Library.bind_ok_inv hSizes
    pop hSizes; pop hSizes
    obtain ⟨out1, hL1, hSizes⟩ := Library.bind_ok_inv hSizes
    cases Library.ok_inj hSizes
    obtain ⟨hD0, _, hSet0, hEnt0, hCnt0, _⟩ := set_sizes_loop0_to_drain udp _ us0 out0 hL0
    obtain ⟨hD1, _⟩ := set_sizes_loop1_to_drain udp _ uRes out1 hL1
    have hRead0 : ∃ n, (udpRowsOf udp).count us0.udp.rows = ok n := hRead
    have hM0 := udp_error_drain_txMonotone udpRows hRead0 hD0
    obtain ⟨n, hn⟩ := hRead
    have hM1 := udp_set_sizes_txMonotone udpRows hRes
    have hM2 := udp_error_drain_txMonotone udpRows ⟨n, hM1.1.trans (hM0.1.trans hn)⟩ hD1
    have hTot : UdpRowsTxEmptyMonotone (udpMemOf udp) us0.udp _ :=
      hM0.trans (hM1.trans hM2)
    exact ⟨hSet0, hCnt0, fun es hRef => ⟨es, hEnt0 ▸ hRef, rfl, fun _ _ _ h1 h2 => by
      cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩, hTot⟩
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
      exact ⟨rfl, rfl, fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
        cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩,
        udp_unblocked_txMonotone udpRows hReadChk hClr⟩
    · cases Library.ok_inj hUnb; exact .refl _
  have hChkFr : UdpSocketsPollFrame udp uSized { uSized with udp := uChk } :=
    ⟨rfl, rfl, fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
      cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩, hChkMono⟩
  exact hSizesFr.trans (hChkFr.trans hUnbFr)

theorem prepare_sockets_bootstrap_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {s : iface.InterfaceOf R MB} {ss next : Socks} {active : Bool}
    (hRead : ∃ n, (udpRowsOf udp).count ss.udp.udp.rows = ok n)
    (ran : iface.InterfaceOf.prepare_sockets_bootstrap tcp udp s ss = ok (active, next)) :
    UdpSocketsPollFrame udp ss.udp next.udp := by
  unfold iface.InterfaceOf.prepare_sockets_bootstrap Stack.impl.config_gen at ran
  rw [Std.bind_ok] at ran
  obtain ⟨needs, -, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨mid, synced, ran⟩ := Library.bind_ok_inv ran
  have hMid : UdpSocketsPollFrame udp ss.udp mid.udp := by
    cases needs with
    | false => cases Library.ok_inj synced; exact .refl _
    | true => exact sync_sockets_slow_pollFrame udpRows hRead synced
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
      ⟨rfl, rfl, fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
        cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩,
        udp_arrive_txMonotone udpRows (tick := tick) hArr⟩
    cases a with
    | Done | Held | Refused => cases (Library.ok_pair_inj hc).2; exact hFrU
    | Up rep =>
      cases rep <;> try (cases (Library.ok_pair_inj hc).2; exact hFrU)
      rename_i slot _ err
      obtain ⟨usNote, hNote, hc⟩ := Library.bind_ok_inv hc
      cases (Library.ok_pair_inj hc).2
      exact hFrU.trans (udp_note_icmp_pollFrame entries hNote)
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
              ⟨rfl, rfl, fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
                cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩,
                udp_take_txMonotone udpRows (UdpEffect.take_to_run hTake)⟩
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
    exact ⟨rfl, rfl, fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
      cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩,
      udp_unblocked_txMonotone udpRows hRead hUnb⟩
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
    exact ⟨rfl, rfl, fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
      cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩, .of_rows_eq rfl⟩
  · cases (Library.ok_pair_inj run).2; exact .refl _

private def failureUdpSocks
    (out : U32 × Rows × Usize × Usize × U32 × U128 × Addr × Usize × Usize ×
      Option fictionet_interface_datagrams.SendRefusal × Usize × Std.Array U8 32#usize ×
      U64 × U64 × BootstrapMode UM × Option fictionet_interface_datagrams.TooBig × UE ×
      Usize × Usize × Usize × Usize × Usize × Bool) : UdpSocks :=
  let (i, t1, i1, i2, i3, i4, t2, i5, i6, o, i7, a, i8, i9, bm, o1, t3, i10, i11, i12, i13, i14, _) := out
  { set := i
    udp :=
      { rows := t1, turn := i1, chosen := i2, source4 := i3, source6 := i4, addresses := t2,
        size4_max := i5, size6_max := i6, send_error := o, send_error_at := i7,
        ephemeral_key := a, ephemeral_binds := i8, deferred_at := i9, bootstrap := bm, too_big := o1 }
    entries := t3, count := i10, queue_entries := i11, queue_bytes := i12,
    payload4_max := i13, payload6_max := i14 }

theorem socket_failed_v6_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss after : Socks} {now hop : U64}
    (hRead : ∃ n, (udpRowsOf udp).count ss.udp.udp.rows = ok n)
    (run : (socketUpper tcp udp).failed_v6 ss now hop = ok after) :
    UdpSocketsPollFrame udp ss.udp after.udp := by
  have hLoop : ∀ (us : UdpSocks) (b : Bool) out,
      sockets.upper.SocketSet.report_failed_v6_loop tcp udp us b now = ok out →
      (∃ n, (udpRowsOf udp).count us.udp.rows = ok n) →
      UdpSocketsPollFrame udp us (failureUdpSocks out) := by
    apply sockets.upper.SocketSet.report_failed_v6_loop.fixpoint_induct tcp udp now
      (motive := fun loop => ∀ us b out,
        loop us b = ok out → (∃ n, (udpRowsOf udp).count us.udp.rows = ok n) →
        UdpSocketsPollFrame udp us (failureUdpSocks out))
    · exact Loop.answers_admissible2 _
    · intro loop ih us b out hrun hR
      dsimp only at hrun
      split at hrun
      · obtain ⟨⟨p, next⟩, hPull, hrun⟩ := Library.bind_ok_inv hrun
        have hM := udp_pull_txMonotone udpRows hR hPull
        obtain ⟨n, hn⟩ := hR
        have hRN : ∃ m, (udpRowsOf udp).count next.rows = ok m := ⟨n, hM.1.trans hn⟩
        have hFr1 : UdpSocketsPollFrame udp us { us with udp := next } :=
          ⟨rfl, rfl, fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
            cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩, hM⟩
        cases p with
        | Taken | Nothing => exact hFr1.trans (ih { us with udp := next } b out hrun hRN)
        | Up rep =>
          cases rep with
          | IpResult handle result =>
            cases handle with
            | none => exact hFr1.trans (ih { us with udp := next } b out hrun hRN)
            | some slot =>
              cases result with
              | Sent => exact hFr1.trans (ih { us with udp := next } b out hrun hRN)
              | Refused refusal =>
                cases refusal with
                | AddressUnreachable6 =>
                  obtain ⟨usN, hNote, hrun⟩ := Library.bind_ok_inv hrun
                  have hFrN := udp_note_icmp_pollFrame entries hNote
                  have hRNN : ∃ m, (udpRowsOf udp).count usN.udp.rows = ok m :=
                    ⟨n, hFrN.2.2.2.1.trans (hM.1.trans hn)⟩
                  exact (hFr1.trans hFrN).trans (ih usN true out hrun hRNN)
                | _ => exact hFr1.trans (ih { us with udp := next } b out hrun hRN)
          | _ => exact hFr1.trans (ih { us with udp := next } b out hrun hRN)
      · cases Library.ok_inj hrun; exact .refl us
  change sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 tcp udp ss now hop = ok after at run
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 sockets.upper.SocketSet.report_failed_v6 at run
  pop run
  obtain ⟨u1, hF6, run⟩ := Library.bind_ok_inv run
  obtain ⟨out, hL, run⟩ := Library.bind_ok_inv run
  have hAfter : after.udp = failureUdpSocks out := by
    rcases out with ⟨i, t1, i1, i2, i3, i4, t2, i5, i6, o, i7, a, i8, i9, bm, o1, t3, i10, i11, i12, i13, i14, b⟩
    have hEq := Library.ok_inj run
    exact congrArg sockets.SocketSet.udp hEq.symm
  rw [hAfter]
  have hM1 := udp_failed_v6_txMonotone udpRows (now := now) hRead hF6
  obtain ⟨n, hn⟩ := hRead
  have hFr1 : UdpSocketsPollFrame udp ss.udp { ss.udp with udp := u1 } :=
    ⟨rfl, rfl, fun es hRef => ⟨es, hRef, rfl, fun _ _ _ h1 h2 => by
      cases Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl⟩⟩, hM1⟩
  exact hFr1.trans (hLoop { ss.udp with udp := u1 } ss.arrived_changed out hL ⟨n, hM1.1.trans hn⟩)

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
