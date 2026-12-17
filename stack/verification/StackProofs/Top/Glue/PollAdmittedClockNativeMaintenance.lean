import StackProofs.Top.Glue.PollAdmittedClockNativeLinkDrain
import StackProofs.Top.Glue.PollEntrySync

/-! Combine the native maintenance drains and optional cache refresh. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_link fictionet_layer_ip
open Machines Machines.Calls Machines.Storage
open UdpLayerTop (UdpPullHistoryItem)
open UdpLayerTop (UdpPullHistoryItem)
open UdpLayerSim (Ab)
open StackHeadlineJoin (ipUpRouted)
open StackIpTold (ipLessonCall ipLessonAnswer)
open StackDriven.Prepare (linkTakes ipTakes networkTakes transportsTakes linkTold ipLearns)
open LinkLayerState LinkLayerTop LinkEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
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
variable {rd₃ : PollTcpReading B₃ U₃ W₃ D₃ TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer}
variable {b₃ : Nat}
variable {Rel₃ : fictionet_layer_tcp.Tcp TM B G C O → List E₃ →
  List (PollTcpEv TcpLayerTopJoin.TcpSettleCall TcpLayerTopJoin.TcpSettleAnswer) → Prop}
variable {al₃ : Bool} {ev₃ : Option (PollIpUp → Prop)}
variable {r₄ : Rfc E₄ B₄ U₄ W₄ D₄}
variable {rd₄ : PollUdpReading B₄ U₄ W₄ D₄ UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer}
variable {b₄ : Nat}
variable {Rel₄ : fictionet_layer_udp.Udp UM U P Rows Addr → List E₄ →
  List (PollUdpEv UdpLayerTop.UdpPullCall UdpLayerTop.UdpPullAnswer) → Prop}
variable {al₄ : Bool} {ev₄ : Option (PollIpUp → Prop)}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr
local notation "TcpRows" =>
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

local notation "Tcp" => tcp.fictionet_layer_tcpmemoryMemoryInst
local notation "Udp" => udp.fictionet_layer_udpmemoryMemoryInst
local notation "UdpRows" =>
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Native `InterfaceOf.pull_phase` preserves `AdmittedStagedOuter` across maintenance,
link/transport drains, and optional atomic `sync_sockets_slow`. -/
theorem admitted_staged_outer_pull_phase
    {bundleInitial initial joined : Layers} {deviceMtu : U32} {allowTcp : Bool}
    {bundle : AdmittedClockJoinedBundle R MB tcp udp
      (TcpLayerTopJoin.tcpHostApiWithSettleOn tcp.fictionet_layer_tcpmemoryMemoryInst deviceMtu)
      (UdpLayerTop.udpApiWithPull udp.fictionet_layer_udpmemoryMemoryInst
        (StackDriven.udpApi udp.fictionet_layer_udpmemoryMemoryInst))
      r₁ rd₁ b₁ bk₁ Rel₁ sz₁ sz₁d r₂ rd₂ b₂ bk₂ Rel₂ sz₂ al₂ ev₂
      r₃ rd₃ b₃ Rel₃ al₃ ev₃ r₄ rd₄ b₄ Rel₄ al₄ ev₄ bundleInitial}
    (laws : NativeConfigBatchLaws R MB tcp udp deviceMtu allowTcp Rel₁ Rel₂ Rel₃ Rel₄ StackUdpSourcesValid)
    (tcpRows : RowsLawful TcpRows) (udpRows : RowsLawful UdpRows)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {s next : iface.InterfaceOf R MB} {ss after : Socks} {control : Control} {udpEmpty : Bool}
    (prior : PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial joined)
    (related : RelatedByRows TcpRows s ss control joined)
    (ready : AdmittedNativePollReady udp s ss)
    (contextMtu : allowTcp = false → s.cx.device_ip_mtu = deviceMtu)
    (st : AdmittedStagedOuter bundle laws.linkLaws s.stack joined)
    (copyValid : ∀ {source copied : Stack R MB} {log history},
      Rel₂ source.ip log history → Stack.copied source = ok copied → StackUdpSourcesValid copied)
    (ran : iface.InterfaceOf.pull_phase tcp udp s ss = ok (udpEmpty, next, after)) :
    ∃ final,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial final ∧
      RelatedByRows TcpRows next after control final ∧
      AdmittedNativePollReady udp next after ∧
      next.now = s.now ∧ next.cx = s.cx ∧ next.changed = s.changed ∧
      next.stack.last_now = s.stack.last_now ∧ next.stack.turn = s.stack.turn ∧
      next.stack.link.medium = s.stack.link.medium ∧
      next.stack.link_due.val = min next.stack.link.due.val next.stack.link.arp_due.val ∧
      after.tcp.host.reports_owed = false ∧
      after.tcp.host.too_big = ss.tcp.host.too_big ∧ after.udp.udp.too_big = ss.udp.udp.too_big ∧
      (udpEmpty = true →
        after.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp after.udp = ok false) ∧
      AdmittedStagedOuter bundle laws.linkLaws next.stack final := by
  have readyAfter := PrefixUdp.pull_phase_ready udpRows entries ready.socketsReady ran
  have readyStackAfter := (pull_phase_keeps_ready tcp udp ran ready.lowerReady).1
  have native := ran
  unfold iface.InterfaceOf.pull_phase at native
  obtain ⟨⟨changed, stack, middle⟩, maintained, _⟩ := Library.bind_ok_inv native
  have medium := maintenance_keeps_medium tcp udp (self := s) maintained
  have maintStep : ∃ reached,
      PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial reached ∧
      RelatedByRows TcpRows { s with stack := stack } middle control reached ∧
      stack.last_now = s.stack.last_now ∧ stack.turn = s.stack.turn ∧
      StackUdpSourcesValid stack ∧
      middle.tcp.host.reports_owed = false ∧
      middle.tcp.host.too_big = ss.tcp.host.too_big ∧
      middle.udp.udp.too_big = ss.udp.udp.too_big ∧
      (middle.udp_quiet = true →
        middle.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp middle.udp = ok false) ∧
      AdmittedStagedOuter bundle laws.linkLaws stack reached := by
    have mEq := maintained
    rw [poll_maintenance_now_eq] at mEq
    obtain ⟨⟨lower, afterLink⟩, drain, mEq⟩ := Library.bind_ok_inv mEq
    obtain ⟨afterPull, pulled, mEq⟩ := Library.bind_ok_inv mEq
    obtain ⟨⟨_, synced⟩, syncedRun, mEq⟩ := Library.bind_ok_inv mEq
    have result := Library.ok_inj mEq
    simp only [Prod.mk.injEq] at result
    obtain ⟨rfl, rfl, rfl⟩ := result
    have lowerReady : ∃ current,
        PollReach tcp udp (openPollAddressedConfigApi tcp udp deviceMtu allowTcp) initial current ∧
        RelatedByRows TcpRows { s with stack := lower } afterLink control current ∧
        AdmittedNativePollReady udp { s with stack := lower } afterLink ∧
        lower.last_now = s.stack.last_now ∧ lower.turn = s.stack.turn ∧
        afterLink.tcp.host.too_big = ss.tcp.host.too_big ∧
        afterLink.udp.udp.too_big = ss.udp.udp.too_big ∧
        AdmittedStagedOuter bundle laws.linkLaws lower current := by
      split at drain
      · obtain ⟨cur, rCur, relCur, readyCur, clk, trn, _, tNot, uNot, stCur⟩ :=
          admitted_staged_outer_drain_link_up (linkLaws := laws.linkLaws) tcpRows udpRows entries
            prior related ready st drain
        exact ⟨cur, rCur, relCur, readyCur, clk, trn, tNot, uNot, stCur⟩
      · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj drain
        exact ⟨joined, prior, related, ready, rfl, rfl, rfl, rfl, st⟩
    obtain ⟨cur, rCur, relCur, readyCur, clk, trn, tNot, uNot, stCur⟩ := lowerReady
    obtain ⟨final, rPull, relPull, _, reports, tcpPull, udpPull, udpQuiet, stPull⟩ :=
      admitted_staged_outer_pull_transports (linkLaws := laws.linkLaws) tcpRows udpRows
        rCur relCur readyCur stCur pulled
    have ipEq : cur.lower.upper = lower.ip := by rw [relCur.2]; rfl
    obtain ⟨_, _, ipLive⟩ := AdmittedStagedOuter.ip_live laws stCur ipEq
    have sources := readyCur.udpSources.sync6 syncedRun (fun copied => copyValid ipLive copied)
    obtain ⟨linkSame, ipSame, turnSame, clockSame, _, _, _⟩ :=
      sync6_related { s with stack := lower } afterPull syncedRun (control := control) rfl
    refine ⟨final, rPull, ⟨relPull.1, ?_⟩, clockSame.trans clk, turnSame.trans trn,
      sources, reports, tcpPull.trans tNot, udpPull.trans uNot, udpQuiet, ?_⟩
    · calc final = _ := relPull.2
        _ = _ := by simp only [joinedView, linkSame, ipSame, turnSame]
    · rcases stPull with hOut | ⟨t₀, ht₀, hClk0⟩
      · exact Or.inl hOut
      · exact Or.inr ⟨t₀, by rw [clockSame]; exact ht₀, hClk0⟩
  obtain ⟨reached, phaseReach, maintainedRows, clock, turn, sources, reports, tcpNotice, udpNotice, udpQuiet, stMaint⟩ :=
    maintStep
  have readyFinal (clockEq : next.stack.last_now = s.stack.last_now) (sourceEq : next.stack = stack) :
      AdmittedNativePollReady udp next after :=
    ⟨readyAfter, readyStackAfter, clockEq.symm ▸ ready.lastNowLeMax, sourceEq.symm ▸ sources⟩
  rw [pull_phase_eq tcp udp s ss maintained] at ran
  cases changed with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ran
    obtain ⟨rfl, rfl, rfl⟩ := ran
    exact ⟨reached, phaseReach, maintainedRows, readyFinal clock rfl, rfl, rfl, rfl,
      clock, turn, medium, readyStackAfter.linkDue, reports, tcpNotice, udpNotice, udpQuiet, stMaint⟩
  | true =>
    simp only [↓reduceIte] at ran
    obtain ⟨needs, _, ran⟩ := Library.bind_ok_inv ran
    cases needs with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl, rfl⟩ := ran
      exact ⟨reached, phaseReach, maintainedRows, readyFinal clock rfl, rfl, rfl, rfl,
        clock, turn, medium, readyStackAfter.linkDue, reports, tcpNotice, udpNotice, udpQuiet, stMaint⟩
    | true =>
      simp only [↓reduceIte] at ran
      obtain ⟨_, synced, ran⟩ := Library.bind_ok_inv ran
      have result := Library.ok_inj ran
      simp only [Prod.mk.injEq] at result
      obtain ⟨rfl, rfl, rfl⟩ := result
      have readyMiddle := PrefixUdp.maintenance_ready udpRows entries (s := s) ready.socketsReady maintained
      obtain ⟨final, finalReach, finalRows, stFinal⟩ :=
        admitted_staged_outer_sync_sockets_slow laws tcpRows phaseReach maintainedRows
          ⟨readyMiddle, readyStackAfter, clock.symm ▸ ready.lastNowLeMax, sources⟩ contextMtu stMaint synced
      obtain ⟨_, _, _, empty, syncUdp, syncTcp, syncReports, _⟩ := sync_socket_fields udpRows readyMiddle synced
      refine ⟨final, finalReach, finalRows, readyFinal clock rfl, rfl, rfl, rfl,
        clock, turn, medium, readyStackAfter.linkDue, syncReports.trans reports, syncTcp.trans tcpNotice,
        syncUdp.trans udpNotice, fun quiet => ⟨empty, ?_⟩, stFinal⟩
      exact sync_preserves_waiting_false udpRows readyMiddle synced (udpQuiet quiet).2

#print axioms admitted_staged_outer_pull_phase

end StackGlue.Poll
