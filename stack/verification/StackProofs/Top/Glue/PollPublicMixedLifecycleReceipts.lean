import StackProofs.Top.Glue.PollPublicMixedLifecycleOutcome

/-! # `PollFrameInvariant` poll-phase, pull-phase, and egress lifting receipts

Generalizes `egressHistorySpec`, `pull_phase`, and the single-poll step
theorem from `UdpCountInvariant` to any `PollFrameInvariant udp socketPred`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open FictionetSpec.Ip.Host
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackEffect.StorageSliceVec
open UdpLayerTop UdpLayerSim
open TcpLayerTopJoin (TcpSettleCall TcpSettleAnswer tcpHostApiWithSettleOn)

set_option autoImplicit false

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

/-! ### `PollFrameInvariant` poll-phase and egress lifting -/

section MixedPollReceipts

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
variable {driver : device.Device D}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
variable {E₁ B₁ U₁ W₁ D₁ E₂ B₂ U₂ W₂ D₂ E₃ B₃ U₃ W₃ D₃ E₄ B₄ U₄ W₄ D₄ : Type}
variable {r₁ : Rfc E₁ B₁ U₁ W₁ D₁} {rd₁ : PollLinkReading B₁ U₁ W₁ D₁} {b₁ : Nat}
variable {bk₁ : fictionet_interface_packets.Taken → fictionet_interface_packets.ToIp (Slice U8) → Prop}
variable {Rel₁ : StackDriven.LinkState → List E₁ → List PollLinkEv → Prop}
variable {sz₁ : fictionet_interface_packets.Frame U32 → Nat → Prop}
variable {sz₁d : fictionet_interface_frames.Device → Nat → Prop}
variable {r₂ : Rfc E₂ B₂ U₂ W₂ D₂} {rd₂ : PollIpReading B₂ U₂ W₂ D₂} {b₂ : Nat}
variable {bk₂ : fictionet_interface_datagrams.PortUnreachable
  (fictionet_interface_datagrams.Datagram (Slice U8)) → PollIpUp → Prop}
variable {Rel₂ : StackDriven.IpState R MB → List E₂ → List PollIpEv → Prop}
variable {sz₂ : fictionet_interface_datagrams.IpSend U32 Unit → Nat → Prop}
variable {al₂ : Bool} {ev₂ : Option (fictionet_interface_packets.ToIp (Slice U8) → Prop)}
variable {r₃ : Rfc E₃ B₃ U₃ W₃ D₃}
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpSettleCall TcpSettleAnswer} {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpSettleCall TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer} {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "State" => EgressState R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Input" => PollEgressInput R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Point" => EgressPoint R MB D TM UM TE UE B G C O U P Rows Addr
local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst
local notation "MixedBundle" devMtu:max init:max =>
  AdmittedClockJoinedBundle R MB tcp udp
    (tcpHostApiWithSettleOn Tcp devMtu)
    (UdpLayerTop.udpApiWithPull Udp (StackDriven.udpApi Udp))
    r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
    r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ init

private theorem egressCursor_map_inv_m {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {now : time.Instant} {dev0 : D} {ready : State} {inv₁ inv₂ : Point → Prop}
    (hMap : ∀ pt, inv₁ pt → inv₂ pt)
    (cursor : EgressCursor driver now tcp udp api initial inv₁ dev0 ready) :
    EgressCursor driver now tcp udp api initial inv₂ dev0 ready := by
  cases cursor with
  | exact reach tx live => exact .exact reach tx (hMap _ live)
  | afterLowerIdle reach tx lower sEq iEq lPre lPost =>
    exact .afterLowerIdle reach tx lower sEq iEq (hMap _ lPre) (hMap _ lPost)

private theorem egressCursor_inv_m {Q A : Type} {api : Api Layers Q A} {initial : Layers}
    {now : time.Instant} {dev0 : D} {ready : State} {inv : Point → Prop} {P : Socks → Prop}
    (cursor : EgressCursor driver now tcp udp api initial (fun pt => inv pt ∧ P pt.concrete.sockets) dev0 ready) :
    P ready.sockets ∧ ∃ pt, inv pt ∧ pt.concrete.sockets = ready.sockets := by
  cases cursor with
  | exact _ _ live => exact ⟨live.2, _, live.1, rfl⟩
  | afterLowerIdle _ _ _ _ _ _ livePost => exact ⟨livePost.2, _, livePost.1, rfl⟩

/-- Lift any `EgressHistorySpec` whose invariant implies readable UDP rows to
preserve any `PollFrameInvariant udp socketPred`. -/
theorem egressHistorySpec_with_poll_frame_inv {Q A : Type} {api : Api Layers Q A}
    {initial : Layers} {now : time.Instant} {isIp udpEmpty tcpIdle : Bool}
    {inv : Point → Prop} {socketPred : Socks → Prop} {phase : Option (State → Prop)}
    (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (hReadOf : ∀ pt, inv pt → ∃ n, (UdpRows).count pt.concrete.sockets.udp.udp.rows = ok n)
    (hInvPred : PollFrameInvariant udp socketPred)
    (base : EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial inv phase) :
    EgressHistorySpec driver now tcp udp isIp udpEmpty tcpIdle api initial
      (fun pt => inv pt ∧ socketPred pt.concrete.sockets) phase where
  lowerStep := fun pt ans st dev ⟨hI, hP⟩ hLow => by
    obtain ⟨ctrl, j, out, hCall, hI'⟩ := base.lowerStep pt ans st dev hI hLow
    exact ⟨ctrl, j, out, hCall, hI', hP⟩
  lowerExpire := fun pt ip ⟨hI, hP⟩ ended => by
    obtain ⟨ctrl, j, hReach, hI'⟩ := base.lowerExpire pt ip hI ended
    exact ⟨ctrl, j, hReach, hI', hP⟩
  setTcpNow := fun pt ⟨hI, hP⟩ => ⟨base.setTcpNow pt hI, hInvPred hP (.refl _)⟩
  udpPullAll := fun pt us' ⟨hI, hP⟩ _ hPull => by
    obtain ⟨ctrl', j', hReach, hI'⟩ := base.udpPullAll pt us' hI hPull
    exact ⟨ctrl', j', hReach, hI', hInvPred hP (udp_pull_all_pollFrame udpRows entries (hReadOf pt hI) hPull)⟩
  textWaits := fun pt host ⟨hI, hP⟩ due run => by
    obtain ⟨ctrl', j', hReach, hI'⟩ := base.textWaits pt host hI due run
    exact ⟨ctrl', j', hReach, hI', hInvPred hP (.refl _)⟩
  runTimers := fun pt host ⟨hI, hP⟩ due run => by
    obtain ⟨ctrl', j', hReach, hI'⟩ := base.runTimers pt host hI due run
    exact ⟨ctrl', j', hReach, hI', hInvPred hP (.refl _)⟩
  udpPullAfterIdle := fun pre post us' hLow hS ⟨hI1, hP1⟩ ⟨hI2, hP2⟩ _ hPull => by
    obtain ⟨pre', post', hReach, hLow', hPre, hPost, hS', hI1', hI2'⟩ :=
      base.udpPullAfterIdle pre post us' hLow hS hI1 hI2 hPull
    have hFr := udp_pull_all_pollFrame udpRows entries (hReadOf post hI2) hPull
    have hP1' : socketPred pre'.concrete.sockets := by
      rw [hPre]
      have hFr1 : UdpSocketsPollFrame udp pre.concrete.sockets.udp us' := by
        rw [← hS]; exact hFr
      exact hInvPred hP1 hFr1
    have hP2' : socketPred post'.concrete.sockets := by
      rw [hPost]; exact hInvPred hP2 hFr
    exact ⟨pre', post', hReach, hLow', hPre, hPost, hS', ⟨hI1', hP1'⟩, ⟨hI2', hP2'⟩⟩
  quietRound := fun cursor elig hQuiet => by
    have hPred := (egressCursor_inv_m cursor).1
    obtain ⟨pt, ops, hConc, hReach, hTx, hI⟩ :=
      base.quietRound (egressCursor_map_inv_m (fun _ h => h.1) cursor) elig hQuiet
    exact ⟨pt, ops, hConc, hReach, hTx, hI, by rw [hConc]; exact hPred⟩
  turn := fun cursor elig hAct hTurn => by
    obtain ⟨hPred, pt0, hI0, hEq0⟩ := egressCursor_inv_m cursor
    have hRead0 : ∃ n, (UdpRows).count _ = ok n := hEq0 ▸ hReadOf pt0 hI0
    have hPred' : socketPred _ := hInvPred hPred (turn_pollFrame udpRows hRead0 hTurn)
    have hOut := base.turn (egressCursor_map_inv_m (fun _ h => h.1) cursor) elig hAct hTurn
    apply withArrivalEvidence_map _ hOut
    intro outcome
    cases outcome with
    | settled notRetry reach tx live => exact .settled notRetry reach tx ⟨live, hPred'⟩
    | retry reach tx handoff liveMid => exact .retry reach tx handoff ⟨liveMid, hPred'⟩

  readyAfterSetTcpNow := base.readyAfterSetTcpNow
  readyAfterLowerDrain := by
    intro point stack dev before marked live lower
    exact base.readyAfterLowerDrain point live.1 lower
  readyAfterRound := base.readyAfterRound

/-- Generalized `pull_phase` preservation over any `PollFrameInvariant` socket
predicate (with an optional slow-sync callback invoked only when
`changed = true ∧ needs = true`). -/
theorem mixed_staged_outer_pull_phase
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {socketPred : Socks → Prop}
    {bundle : MixedBundle deviceMtu bundleInitial}
    (linkLaws : LinkStagedClockLaws R MB Rel₁)
    (hInvPred : PollFrameInvariant udp socketPred)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s after : iface.InterfaceOf R MB} {ss next : Socks} {control : Control} {udpEmpty : Bool}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : AdmittedNativePollReady udp s ss)
    (hSock : socketPred ss)
    (st : AdmittedStagedOuter bundle linkLaws s.stack joined)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (hSyncStep : ∀ {changed} {lower : Stack R MB} {middle synced : Socks} {midJ : Layers},
      Stack.poll_maintenance_now (socketUpper tcp udp) s.stack ss = ok (changed, lower, middle) →
      changed = true →
      facade.needs_config_sync middle.config_gen lower.config_gen = ok true →
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial midJ →
      RelatedByRows TcpRows { s with stack := lower } middle control midJ →
      AdmittedNativePollReady udp { s with stack := lower } middle →
      socketPred middle →
      AdmittedStagedOuter bundle linkLaws lower midJ →
      iface.InterfaceOf.sync_sockets_slow tcp udp { s with stack := lower } middle = ok synced →
      ∃ final,
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
        RelatedByRows TcpRows { s with stack := lower } synced control final ∧
        AdmittedStagedOuter bundle linkLaws lower final)
    (run : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, after, next)) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows after next control final ∧
      AdmittedNativePollReady udp after next ∧
      socketPred next ∧
      after.now = s.now ∧ after.cx = s.cx ∧ after.changed = s.changed ∧
      after.stack.last_now = s.stack.last_now ∧ after.stack.turn = s.stack.turn ∧
      after.stack.link.medium = s.stack.link.medium ∧
      after.stack.link_due.val = min after.stack.link.due.val after.stack.link.arp_due.val ∧
      next.tcp.host.reports_owed = false ∧
      next.tcp.host.too_big = ss.tcp.host.too_big ∧
      next.udp.udp.too_big = ss.udp.udp.too_big ∧
      (udpEmpty = true →
        next.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp next.udp = ok false) ∧
      AdmittedStagedOuter bundle linkLaws after.stack final := by
  have hFinalPred : socketPred next :=
    hInvPred hSock (pull_phase_pollFrame udpRows entries ready.socketsReady.readable run)
  have readyAfter := PrefixUdp.pull_phase_ready udpRows ready.socketsReady run
  have readyStackAfter := (pull_phase_keeps_ready tcp udp run ready.lowerReady).1
  have native := run
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, lower, middle⟩, maintained, _⟩ := Library.bind_ok_inv native
  have midMedium := maintenance_keeps_medium tcp udp (self := s) maintained
  have maintStep : ∃ reached,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial reached ∧
      RelatedByRows TcpRows { s with stack := lower } middle control reached ∧
      lower.last_now = s.stack.last_now ∧ lower.turn = s.stack.turn ∧
      StackUdpSourcesValid lower ∧
      middle.tcp.host.reports_owed = false ∧
      middle.tcp.host.too_big = ss.tcp.host.too_big ∧
      middle.udp.udp.too_big = ss.udp.udp.too_big ∧
      (middle.udp_quiet = true →
        middle.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp middle.udp = ok false) ∧
      AdmittedStagedOuter bundle linkLaws lower reached := by
    have mEq := maintained
    rw [poll_maintenance_now_eq] at mEq
    obtain ⟨⟨low0, afterLink⟩, drain, mEq⟩ := Library.bind_ok_inv mEq
    obtain ⟨afterPull, pulled, mEq⟩ := Library.bind_ok_inv mEq
    obtain ⟨⟨_, synced⟩, syncedRun, mEq⟩ := Library.bind_ok_inv mEq
    have result := Library.ok_inj mEq
    simp only [Prod.mk.injEq] at result
    obtain ⟨rfl, rfl, rfl⟩ := result
    have lowerReady : ∃ current,
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial current ∧
        RelatedByRows TcpRows { s with stack := low0 } afterLink control current ∧
        AdmittedNativePollReady udp { s with stack := low0 } afterLink ∧
        low0.last_now = s.stack.last_now ∧ low0.turn = s.stack.turn ∧
        afterLink.tcp.host.too_big = ss.tcp.host.too_big ∧
        afterLink.udp.udp.too_big = ss.udp.udp.too_big ∧
        AdmittedStagedOuter bundle linkLaws low0 current := by
      split at drain
      · obtain ⟨cur, rCur, relCur, readyCur, clk, trn, _, tNot, uNot, stCur⟩ :=
          admitted_staged_outer_drain_link_up (linkLaws := linkLaws) tcpRows udpRows
            prior related ready st drain
        exact ⟨cur, rCur, relCur, readyCur, clk, trn, tNot, uNot, stCur⟩
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj drain
        exact ⟨joined, prior, related, ready, rfl, rfl, rfl, rfl, st⟩
    obtain ⟨cur, rCur, relCur, readyCur, clk, trn, tNot, uNot, stCur⟩ := lowerReady
    obtain ⟨final, rPull, relPull, _, reports, tcpPull, udpPull, udpQuiet, stPull⟩ :=
      admitted_staged_outer_pull_transports (linkLaws := linkLaws) tcpRows udpRows
        rCur relCur readyCur stCur pulled
    have ipEq : cur.lower.upper = low0.ip := by rw [relCur.2]; rfl
    obtain ⟨_, _, ipLive⟩ := emptyRoutes_staged_outer_ip_live stCur ipEq
    have sources := readyCur.udpSources.sync6 syncedRun (fun copied => copyValid ipLive copied)
    obtain ⟨linkSame, ipSame, turnSame, clockSame, _, _, _⟩ :=
      sync6_related { s with stack := low0 } afterPull syncedRun (control := control) rfl
    refine ⟨final, rPull, ⟨relPull.1, ?_⟩, clockSame.trans clk, turnSame.trans trn,
      sources, reports, tcpPull.trans tNot, udpPull.trans uNot, udpQuiet, ?_⟩
    · calc final = _ := relPull.2
        _ = _ := by simp only [joinedView, linkSame, ipSame, turnSame]
    · rcases stPull with hOut | ⟨t₀, ht₀, hClk0⟩
      · exact Or.inl hOut
      · exact Or.inr ⟨t₀, by rw [clockSame]; exact ht₀, hClk0⟩
  obtain ⟨midJoined, midReach, midRows, midClock, midTurn, midSources, midReports, midTcp, midUdp,
    midQuiet, midSt⟩ := maintStep
  have midReady := PrefixUdp.maintenance_ready udpRows (s := s) ready.socketsReady maintained
  have readyFinal (clockEq : after.stack.last_now = s.stack.last_now) (sourceEq : after.stack = lower) :
      AdmittedNativePollReady udp after next :=
    ⟨readyAfter, readyStackAfter, clockEq.symm ▸ ready.lastNowLeMax, sourceEq.symm ▸ midSources⟩
  have hMidFr : UdpSocketsPollFrame udp ss.udp middle.udp := by
    have hMaintPull := pull_phase_eq tcp udp s ss maintained
    rw [hMaintPull] at run
    cases changed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run
      exact pull_phase_pollFrame udpRows entries ready.socketsReady.readable native
    | true =>
      have mEq := maintained
      rw [poll_maintenance_now_eq] at mEq
      obtain ⟨⟨low0, m1⟩, hbr, mEq⟩ := Library.bind_ok_inv mEq
      obtain ⟨m2, hpull, mEq⟩ := Library.bind_ok_inv mEq
      pop2 mEq
      have eq := Library.ok_inj mEq; simp only [Prod.mk.injEq] at eq; obtain ⟨_, _, rfl⟩ := eq
      have hRead0 := ready.socketsReady.readable
      have hDrainFr : ∀ {start ip out tick} {b : Socks},
          (∃ n, (UdpRows).count b.udp.udp.rows = ok n) →
          StackEffect.DrainRun (R := R) (MB := MB) (socketUpper tcp udp) tick start ip b out →
          UdpSocketsPollFrame udp b.udp out.2.2.udp := by
        intro start ip out tick b hRb hd
        induction hd with
        | stop => exact .refl _
        | taken _ told _ ih =>
          have h1 := socket_unblocked_pollFrame udpRows hRb told
          obtain ⟨n, hn⟩ := hRb
          exact h1.trans (ih ⟨n, h1.2.2.2.1.trans hn⟩)
        | @up _ _ _ _ _ _ _ _ _ failure _ _ _ _ handed told _ ih =>
          have h1 := match failure, handed with
            | none, h => by cases Library.ok_inj h; exact UdpSocketsPollFrame.refl _
            | some _, h => socket_failed_v6_pollFrame udpRows entries hRb h
          obtain ⟨n, hn⟩ := hRb
          have h2 := socket_unblocked_pollFrame udpRows ⟨n, h1.2.2.2.1.trans hn⟩ told
          exact (h1.trans h2).trans (ih ⟨n, h2.2.2.2.1.trans (h1.2.2.2.1.trans hn)⟩)
      have hm1 : UdpSocketsPollFrame udp ss.udp m1.udp := by
        split at hbr
        · unfold Stack.drain_link_up at hbr
          obtain ⟨⟨l, i, last⟩, hd, hbr⟩ := Library.bind_ok_inv hbr
          pop hbr; cases (Library.ok_pair_inj hbr).2
          exact hDrainFr hRead0
            ((StackEffect.drain_link_up_loop_iff (socketUpper tcp udp) s.stack.link s.stack.ip ss s.stack.last_now (l, i, m1)).1 hd)
        · cases (Library.ok_pair_inj hbr).2; exact .refl _
      obtain ⟨n, hn⟩ := hRead0
      unfold sockets.upper.SocketSet.pull_transports at hpull
      pop hpull; pop hpull; obtain ⟨q, -, hpull⟩ := Library.bind_ok_inv hpull
      cases q with
      | true => cases Library.ok_inj hpull; exact hm1
      | false =>
        obtain ⟨_, _, hpall, rfl⟩ := StackEffect.pull_transports_udp hpull
        exact hm1.trans (udp_pull_all_pollFrame udpRows entries ⟨n, hm1.2.2.2.1.trans hn⟩ hpall)
  have hMidPred : socketPred middle := hInvPred hSock hMidFr
  rw [pull_phase_eq tcp udp s ss maintained] at run
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact ⟨midJoined, midReach, midRows, readyFinal midClock rfl, hFinalPred, rfl, rfl, rfl,
      midClock, midTurn, midMedium, readyStackAfter.linkDue, midReports, midTcp, midUdp, midQuiet, midSt⟩
  | true =>
    simp only [↓reduceIte] at run
    obtain ⟨needs, hNeeds, run⟩ := Library.bind_ok_inv run
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      exact ⟨midJoined, midReach, midRows, readyFinal midClock rfl, hFinalPred, rfl, rfl, rfl,
        midClock, midTurn, midMedium, readyStackAfter.linkDue, midReports, midTcp, midUdp, midQuiet, midSt⟩
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨synced, hsync, run⟩ := Library.bind_ok_inv run
      simp only [ok.injEq, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      obtain ⟨final, finalReach, finalRows, finalSt⟩ :=
        hSyncStep maintained rfl hNeeds midReach midRows
          ⟨midReady, readyStackAfter, midClock.symm ▸ ready.lastNowLeMax, midSources⟩
          hMidPred midSt hsync
      obtain ⟨_, _, _, error, syncUdp, syncTcp, syncReports, _⟩ :=
        sync_socket_fields udpRows midReady hsync
      exact ⟨final, finalReach, finalRows, readyFinal midClock rfl, hFinalPred,
        rfl, rfl, rfl, midClock, midTurn, midMedium, readyStackAfter.linkDue, syncReports.trans midReports,
        syncTcp.trans midTcp, syncUdp.trans midUdp,
        fun quiet => ⟨error.trans (midQuiet quiet).1, sync_preserves_waiting_false udpRows midReady hsync (midQuiet quiet).2⟩,
        finalSt⟩

/-- Unified single-poll step theorem over `PollFrameInvariant udp socketPred`,
combining any prefix proof (`pollBeforeEgress`) with `egressHistorySpec_with_poll_frame_inv`,
`egress_loop_history_of_recovering_lower`, and `finish_egress_poll`. -/
theorem admitted_mixed_poll_step_from_prefix
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {socketPred : Socks → Prop}
    {bundle : MixedBundle deviceMtu bundleInitial}
    {linkLaws : LinkStagedClockLaws R MB Rel₁}
    {start out : State} {control : Control} {timestamp : time.Instant} {answer : iface.PollResult}
    (hInvPred : PollFrameInvariant udp socketPred)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (sizeBound : fictionet_layer_link.HEADER.val + b₂ ≤ Usize.max)
    (ipHeaderBound : b₂ ≤ U32.max)
    (exactTx : ∀ now, ExactTxGrant driver now)
    (linkMediumStable : ∀ {before after log₁ hist₁ log₂ hist₂},
      Rel₁ before log₁ hist₁ → Rel₁ after log₂ hist₂ → after.medium = before.medium)
    (ipPayloadFits : ∀ {ip log history}, Rel₂ ip log history → IpPayloadFitsMtu ip)
    (bareIpMtus : ∀ {link ip l₁ h₁ l₂ h₂}, link.medium = .Ip →
      Rel₁ link l₁ h₁ → Rel₂ ip l₂ h₂ →
      link.device_mtu.val = ip.host.config.mtu.val ∧ link.nd.link_mtu.val = ip.host.config.mtu.val)
    (ethCoherent : ∀ {link : StackDriven.LinkState} {log : List E₁} {history : List PollLinkEv},
      link.medium = fictionet_layer_link.Medium.Ethernet →
      Rel₁ link log history → LinkLayerArp.LinkCoherent link)
    (stateInv : PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
      (AdmittedEmptySixFitStagedLive bundle linkLaws socketPred) initial start.ifaceState start.sockets control joined)
    (hPrefix : ∀ {input : Input},
      pollBeforeEgress driver tcp udp start timestamp = ok input →
      ∃ controlEntry joinedEntry,
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false) initial joinedEntry ∧
        RelatedByRows TcpRows input.state.ifaceState input.state.sockets controlEntry joinedEntry ∧
        PollIfaceInvariants input.state.ifaceState ∧
        AdmittedNativePollReady udp input.state.ifaceState input.state.sockets ∧
        socketPred input.state.sockets ∧
        AdmittedStagedOuter bundle linkLaws input.state.ifaceState.stack joinedEntry ∧
        input.state.sockets.tcp.host.too_big = none ∧ input.state.sockets.udp.udp.too_big = none)
    (pullByRows : PullKeepsStaged bundle linkLaws deviceMtu initial socketPred)
    (returned : iface.InterfaceOf.poll driver tcp udp start.ifaceState timestamp start.dev start.sockets =
      ok (answer, out.toTuple)) :
    ∃ controlOut final,
      PublicPollStepObservation driver tcp udp start out timestamp answer ∧
      PollStepTrace driver tcp udp start out timestamp ∧
      PollLiveStateByRows tcp udp (openPollAddressedConfigApi tcp udp deviceMtu false)
        (AdmittedEmptySixFitStagedLive bundle linkLaws socketPred) initial out.ifaceState out.sockets controlOut final ∧
      AdmittedLayerStatesLive bundle final := by
  obtain ⟨input, mid, changed, swept, prepared, egressRun, sweep, hAns, ifaceEq, devEq⟩ :=
    (public_poll_run_iff driver tcp udp start out timestamp answer).1 returned
  obtain ⟨rx, hRx, hFlag⟩ := poll_before_egress_observes_rx driver tcp udp prepared
  obtain ⟨controlEntry, joinedEntry, hEntryReach, hEntryRel, hEntryIface, hEntryReady, hEntryPred,
    hEntryStaged, hEntryQuiet⟩ := hPrefix prepared
  obtain ⟨hMidIface, _, hMidClock⟩ := egress_loop_keeps_iface_invariants egressRun hEntryIface
  have hOutIface : PollIfaceInvariants out.ifaceState := by rw [← ifaceEq]; exact hMidIface
  have exactLink : joined.lower.lower = start.ifaceState.stack.link :=
    congrArg (fun j : Layers => j.lower.lower) stateInv.related.2
  have media := pollBeforeEgress_medium_and_isIp prepared
  have medium {link log history} (reached : Rel₁ link log history) :
      link.medium = if input.isIp then .Ip else .Ethernet := by
    rw [staged_outer_link_medium_eq_sf stateInv.startLive.2.2.2.2 linkMediumStable reached,
      exactLink, ← media.1]
    exact media.2.2
  have hEgress : ∀ udpEmpty tcpIdle,
      EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle
        (openPollAddressedConfigApi tcp udp deviceMtu false) initial
        (fun pt => RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined ∧
          (AdmittedNativePollReady udp pt.concrete.ifaceState pt.concrete.sockets ∧
            pt.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
            OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now pt.joined) ∧
          socketPred pt.concrete.sockets) := by
    intro udpEmpty tcpIdle
    have hBase : EgressHistorySpec driver input.now tcp udp input.isIp udpEmpty tcpIdle
        (openPollAddressedConfigApi tcp udp deviceMtu false) initial
        (AdmittedStableEgressPoint bundle input.state.ifaceState.stack.last_now) := by
      apply admitted_stable_egress_history_of_turn tcpRows udpRows sizeBound (exactTx input.now)
      intro _ _ _ _ _ _ _ _ cursor _ active returnedStep
      refine admitted_egress_turn_of_active_step tcpRows udpRows ?_ cursor active returnedStep
      intro turn _ _ went cursor nonIdle step
      cases went with
      | Nothing => exact (nonIdle rfl).elim
      | Retry => exact admitted_transport_retry_at_cursor (turn := turn) tcpRows udpRows ipHeaderBound cursor step
      | Full =>
        exact admitted_transport_full_at_cursor (turn := turn) tcpRows udpRows medium
          (fun _ => ipPayloadFits) (fun _ => bareIpMtus) cursor step
      | Sent =>
        exact admitted_transport_sent_at_cursor (turn := turn) tcpRows udpRows medium
          (fun _ => ipPayloadFits) (fun _ => bareIpMtus) ethCoherent (exactTx input.now) cursor step
    have hLift := egressHistorySpec_with_poll_frame_inv udpRows entries
      (fun pt h => h.2.1.socketsReady.readable) hInvPred hBase
    have hEq : (fun pt : Point => AdmittedStableEgressPoint bundle input.state.ifaceState.stack.last_now pt ∧
          socketPred pt.concrete.sockets) =
        (fun pt : Point => RelatedByRows TcpRows pt.concrete.ifaceState pt.concrete.sockets pt.control pt.joined ∧
          (AdmittedNativePollReady udp pt.concrete.ifaceState pt.concrete.sockets ∧
            pt.concrete.ifaceState.stack.last_now = input.state.ifaceState.stack.last_now ∧
            OuterChainInvAtIpCeiling bundle input.state.ifaceState.stack.last_now pt.joined) ∧
          socketPred pt.concrete.sockets) := by
      funext pt; exact propext ⟨fun ⟨⟨r, n, c, o⟩, p⟩ => ⟨r, ⟨n, c, o⟩, p⟩, fun ⟨r, ⟨n, c, o⟩, p⟩ => ⟨⟨r, n, c, o⟩, p⟩⟩
    rwa [hEq] at hLift
  obtain ⟨midPt, tx, hMidConc, hMidReach, hTxMid, hMidRel, hMidLive⟩ :=
    egress_loop_history_of_recovering_lower
      (base := pollUdpCallsApi udp (tcpHostApiWithSettleOn Tcp deviceMtu))
      (start := ⟨input.state, controlEntry, joinedEntry⟩)
      (fun ran => with_addressed_config_api ran false)
      hEgress (hEntryStaged.recovers rfl hEntryReady hEntryRel hEntryPred sizeBound (exactTx _))
      (fun live same reached pulled => by
        obtain ⟨joined, reached, rows, ready, pred, kept, staged⟩ := pullByRows reached live.1 live.2.1.1 live.2.2
          (by rw [same, (poll_before_egress_settles prepared).1]; exact stateInv.startLive.2.1)
          (Or.inl live.2.1.2.2.to_outer) pulled
        exact ⟨⟨_, _, joined⟩, rfl, reached,
          staged.recovers (kept.trans live.2.1.2.1) ready rows pred sizeBound (exactTx _)⟩)
      hEntryReach egressRun
  have hSweep' : sockets.upper.SocketSet.finish_egress_poll tcp udp midPt.concrete.sockets =
      ok (swept, out.sockets) := by simpa only [hMidConc] using sweep
  have hIface' : midPt.concrete.ifaceState = out.ifaceState := by rw [hMidConc, ifaceEq]
  obtain ⟨final, hFinalReach, hFinalRel, hBook, _, hFinalLayers⟩ :=
    bundle.finish_egress_poll_preserves_outerChainInvAtIpCeiling tcpRows
      (fun r => with_addressed_config_api r false) hMidReach hMidRel hMidLive.1.2.2 hSweep' hIface'
  have hTx : TxDeviceTrace driver input.now input.state.dev tx out.dev := by
    rw [← devEq]; exact hTxMid
  have hOutQuiet := egress_and_closing_keep_empty_notices tcpRows egressRun sweep hEntryQuiet
  have hCtxEq := public_poll_keeps_context returned
  have hOutPred : socketPred out.sockets :=
    hInvPred hMidLive.2 (by rw [hBook.udpKept]; exact .refl _)
  have hOutLive : AdmittedEmptySixFitStagedLive bundle linkLaws socketPred
      out.ifaceState out.sockets midPt.control final :=
    ⟨hMidLive.1.1.of_closing hIface' hBook, by rw [hCtxEq]; exact stateInv.startLive.2.1,
      by rw [hCtxEq]; exact stateInv.startLive.2.2.1, hOutPred, Or.inl hFinalLayers.outerInv⟩
  have hStateOut := PollLiveStateByRows.of_parts hFinalRel hFinalReach hOutIface hOutQuiet hOutLive
  have hObs : PublicPollStepObservation driver tcp udp start out timestamp answer :=
    ⟨input, mid, changed, swept, rx, tx, prepared, hRx, hFlag, egressRun, hTx, sweep, hAns, ifaceEq, devEq⟩
  exact ⟨midPt.control, final, hObs, hObs.toPollStepTrace, hStateOut, hFinalLayers⟩

end MixedPollReceipts

end StackGlue.Poll
