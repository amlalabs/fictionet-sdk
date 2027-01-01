import StackProofs.Effect.Sockets.FailedV6
import StackProofs.Effect.Sockets.PullTransports
import LinkLayer.Top.Deps.TopDeps
import LinkLayer.Effect.Pull
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Top.Glue.PollEntryFailedV6
import StackProofs.Top.Glue.PollReach
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import StackProofs.Top.Glue.SocketMarks
import StackProofs.Top.Glue.SocketDispatch

/-! Lift `Stack.drain_link_up`, `SocketSet.pull_transports`,
`Stack.poll_maintenance_now`, and `InterfaceOf.pull_phase` directly from
succeeding runs into `PollReach`, `Related`, and egress-entry invariants. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack
open Machines Machines.Calls
open StackDriven.Prepare (ipTakes networkTakes networkTold transportsTakes transportsLearns)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

private abbrev tcpMem (tcp : sockets.TcpMemory TM TE B Runs Rows Owed) :=
  tcp.fictionet_layer_tcpmemoryMemoryInst
private abbrev udpMem (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses) :=
  udp.fictionet_layer_udpmemoryMemoryInst

private theorem chain_pull_nothing
    {L U Bl Ab Rf Ur Rd K Ab2 Ur2 Rq2 Rd2 N2 K2 Ls : Type _}
    (tU : layer.Takes U Ab Ab2 Ur Ur2 Rq2 Rd2 N2 K2)
    (lU : layer.Layer U Rq2 Rd2 N2)
    (tL : layer.Takes L Bl Ab Rf Ur Rd2 Rd N2 K)
    (toldL : layer.Told L Ls) (learnsU : layer.Learns U Ls)
    {lo lo' : L} {up up' : U} {pending : layer.Pending Rd2} {now : U64} {p : layer.Pulled Ab2}
    (hlo : tL.pull lo now = ok (.Nothing, lo'))
    (hup : tU.pull up now = ok (p, up')) :
    (layer.Chain.Insts.Fictionet_coreLayerTakes tU lU tL toldL learnsU).pull
      ⟨lo, up, pending⟩ now = ok (p, ⟨lo', up', pending⟩) := by
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.pull layer.pull_through
  simp only [hlo, hup, bind_ok, uncurry_apply_pair]

private theorem chain_pull_taken
    {L U Bl Ab Rf Ur Rd K Ab2 Ur2 Rq2 Rd2 N2 K2 Ls : Type _}
    (tU : layer.Takes U Ab Ab2 Ur Ur2 Rq2 Rd2 N2 K2)
    (lU : layer.Layer U Rq2 Rd2 N2)
    (tL : layer.Takes L Bl Ab Rf Ur Rd2 Rd N2 K)
    (toldL : layer.Told L Ls) (learnsU : layer.Learns U Ls)
    {lo lo1 lo2 : L} {up up1 up2 : U} {pending : layer.Pending Rd2} {now : U64}
    {failure : Option U128}
    (hlo : tL.pull lo now = ok (.Taken, lo1))
    (hread : tL.LayerInst.take_failed_v6 lo1 = ok (failure, lo2))
    (hfail : (match (generalizing := false) failure with | none => ok up | some hop => tU.LayerInst.failed_v6 up now hop) = ok up1)
    (hunb : tU.LayerInst.unblocked up1 = ok up2) :
    (layer.Chain.Insts.Fictionet_coreLayerTakes tU lU tL toldL learnsU).pull
      ⟨lo, up, pending⟩ now = ok (.Taken, ⟨lo2, up2, pending⟩) := by
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.pull layer.pull_through
  simp only [hlo, hread, bind_ok, uncurry_apply_pair]
  cases failure with
  | none =>
    simp only [ok.injEq] at hfail
    subst up1
    simp only [hunb, bind_ok]; rfl
  | some hop =>
    simp only [hfail, hunb, bind_ok]; rfl

theorem chain_pull_up_done
    {L U Bl Ab Rf Ur Rd K Ab2 Ur2 Rq2 Rd2 N2 K2 Ls : Type _}
    (tU : layer.Takes U Ab Ab2 Ur Ur2 Rq2 Rd2 N2 K2)
    (lU : layer.Layer U Rq2 Rd2 N2)
    (tL : layer.Takes L Bl Ab Rf Ur Rd2 Rd N2 K)
    (toldL : layer.Told L Ls) (learnsU : layer.Learns U Ls)
    {lo lo1 : L} {up up1 : U} {pending : layer.Pending Rd2} {now : U64} {rec : Ab}
    (hlo : tL.pull lo now = ok (.Up rec, lo1))
    (harr : tU.arrive up now rec = ok (.Done, up1))
    (hnoLesson : learnsU.learned up1 = ok (none, up1)) :
    (layer.Chain.Insts.Fictionet_coreLayerTakes tU lU tL toldL learnsU).pull
      ⟨lo, up, pending⟩ now = ok (.Taken, ⟨lo1, up1, pending⟩) := by
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes]
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.pull layer.pull_through layer.pulled_up layer.teach
  simp only [hlo, harr, hnoLesson, bind_ok, uncurry_apply_pair]

theorem chain_take_failed_v6
    {L U Bl Ab Rf Ur Rd K Ab2 Ur2 Rq2 Rd2 N2 K2 Ls : Type _}
    (tU : layer.Takes U Ab Ab2 Ur Ur2 Rq2 Rd2 N2 K2)
    (lU : layer.Layer U Rq2 Rd2 N2)
    (tL : layer.Takes L Bl Ab Rf Ur Rd2 Rd N2 K)
    (toldL : layer.Told L Ls) (learnsU : layer.Learns U Ls)
    {lo : L} {up up1 : U} {pending : layer.Pending Rd2} {failure : Option U128}
    (hread : lU.take_failed_v6 up = ok (failure, up1)) :
    (layer.Chain.Insts.Fictionet_coreLayerTakes tU lU tL toldL learnsU).LayerInst.take_failed_v6
      ⟨lo, up, pending⟩ = ok (failure, ⟨lo, up1, pending⟩) := by
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes, layer.Chain.Insts.Fictionet_coreLayerLayer,
    layer.Chain.Insts.Fictionet_coreLayerLayer.take_failed_v6]
  simp only [hread, bind_ok, uncurry_apply_pair]

/-- An empty `linkPull` gives an empty `(networkTakes im).pull` because
`Ip.pull` always returns `(.Nothing, ip)`. -/
theorem network_pull_nothing_of_link_pull
    {l l' : lm.State} {ip : StackDriven.IpState im}
    {inner : layer.Pending (fictionet_interface_packets.Frame U32)} {now : U64}
    (h : StackEffect.linkPull l now = ok (.Nothing, l')) :
    (networkTakes lm im).pull ⟨l, ip, inner⟩ now = ok (.Nothing, ⟨l', ip, inner⟩) :=
  chain_pull_nothing (ipTakes im) (ipTakes im).LayerInst lm.takes
    (StackDriven.Prepare.linkTold) (StackDriven.Prepare.ipLearns im) h rfl

theorem pair_unblocked_socket_eq
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {ss ss' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    (turn holder : layer.Turn)
    (h : (socketUpper tcp udp).unblocked ss = ok ss') :
    (transportsTakes (tcpMem tcp) (udpMem udp)).LayerInst.unblocked
      ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ =
      ok ⟨ss'.tcp.host, fictionet_layer_tcp.PROTOCOL, ss'.udp.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ ∧
    ss'.tcp.host.too_big = ss.tcp.host.too_big ∧ ss'.udp.udp.too_big = ss.udp.udp.too_big := by
  have hEq := StackGlue.socket_unblocked_eq tcp udp ss turn holder
  have h' : sockets.SocketSet.Insts.Fictionet_stackUpper.unblocked tcp udp ss = ok ss' := h
  simp only [h', Std.bind_tc_eq, bind_ok] at hEq
  obtain ⟨pair, hpair, hok⟩ := Library.bind_ok_inv hEq.symm
  have hst := Library.ok_inj hok
  have h1 : pair.first = ss'.tcp.host := congrArg StackDriven.Transports.tcp hst
  have h2 : pair.second = ss'.udp.udp := congrArg StackDriven.Transports.udp hst
  have hpairEq : (transportsTakes (tcpMem tcp) (udpMem udp)).LayerInst.unblocked
      ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ =
      ok ⟨ss'.tcp.host, fictionet_layer_tcp.PROTOCOL, ss'.udp.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ := by
    have hpair1 : (transportsTakes (tcpMem tcp) (udpMem udp)).LayerInst.unblocked
        ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL, turn, holder⟩ =
        ok pair := hpair
    dsimp only [transportsTakes,
      layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at hpair1 ⊢
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unblocked at hpair1 ⊢
    obtain ⟨t1, ht1, hpair1⟩ := Library.bind_ok_inv hpair1
    obtain ⟨u1, hu1, hpair1⟩ := Library.bind_ok_inv hpair1
    cases Library.ok_inj hpair1
    simp only at h1 h2
    subst h1; subst h2
    rw [ht1, Std.bind_ok, hu1, Std.bind_ok]
  refine ⟨hpairEq, ?_, ?_⟩
  · unfold transportsTakes at hpairEq
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at hpairEq
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unblocked at hpairEq
    obtain ⟨t1, ht1, hpairEq⟩ := Library.bind_ok_inv hpairEq
    obtain ⟨_, _, hpairEq⟩ := Library.bind_ok_inv hpairEq
    have : t1 = ss'.tcp.host := congrArg layer.Pair.first (Library.ok_inj hpairEq)
    subst this
    exact tcp_unblocked_keeps_too_big (tcpMem tcp) ht1
  · unfold transportsTakes at hpairEq
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
      layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at hpairEq
    unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unblocked at hpairEq
    obtain ⟨_, _, hpairEq⟩ := Library.bind_ok_inv hpairEq
    obtain ⟨u1, hu1, hpairEq⟩ := Library.bind_ok_inv hpairEq
    have : u1 = ss'.udp.udp := congrArg layer.Pair.second (Library.ok_inj hpairEq)
    subst this
    exact udp_unblocked_keeps_too_big (udpMem udp) hu1

theorem deliver_link_up_notice_true_to_arrive
    {ip ip1 : StackDriven.IpState im} {now : U64}
    {rec : fictionet_interface_packets.ToIp (Slice U8)}
    (h : deliver_link_up_notice im.mem ip now rec = ok (true, ip1)) :
    (ipTakes im).arrive ip now rec = ok (.Done, ip1) := by
  unfold deliver_link_up_notice at h
  obtain ⟨⟨a, ip'⟩, harr, h⟩ := Library.bind_ok_inv h
  cases a with
  | Done => cases (Library.ok_pair_inj h).2; exact harr
  | Up _ | Held | Refused _ => cases (Library.ok_pair_inj h).1

/-- Each step of the native drain is a pull of the join, at the clock of the stack. -/
theorem drain_link_up_replays
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Inv : Joined lm im TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Prop}
    {st st' : stackOn! lm im}
    {ss ss' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    (pullStep : ∀ {before net after},
      Inv before → (networkTakes lm im).pull before.lower st.last_now = ok (.Taken, net) →
      (pollTakes tcp udp lm im).pull before st.last_now = ok (.Taken, after) → Inv after)
    (prior : Inv
      ⟨⟨st.link, st.ip, control.networkPending⟩,
       ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
         st.turn, control.holder⟩,
       control.transportPending⟩)
    (hdrain : Stack.drain_link_up lm.mem im.mem (socketUpper tcp udp) st ss = ok (st', ss')) :
    ∃ lLast,
      Inv
        ⟨⟨lLast, st'.ip, control.networkPending⟩,
         ⟨ss'.tcp.host, fictionet_layer_tcp.PROTOCOL, ss'.udp.udp, fictionet_layer_udp.PROTOCOL,
           st'.turn, control.holder⟩,
         control.transportPending⟩ ∧
      StackEffect.linkPull lLast st.last_now = ok (.Nothing, st'.link) ∧
      st'.last_now = st.last_now ∧
      st'.turn = st.turn ∧
      st'.link_due.val = min st'.link.due.val st'.link.arp_due.val ∧
      ss'.tcp.host.too_big = ss.tcp.host.too_big ∧
      ss'.udp.udp.too_big = ss.udp.udp.too_big := by
  unfold Stack.drain_link_up at hdrain
  obtain ⟨⟨lFin, iFin, ssFin⟩, hloop, hdrain⟩ := Library.bind_ok_inv hdrain
  obtain ⟨sSync, hsync, hdrain⟩ := Library.bind_ok_inv hdrain
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hdrain
  have hsyncProps : sSync.link = lFin ∧ sSync.ip = iFin ∧ sSync.last_now = st.last_now ∧
      sSync.turn = st.turn ∧ sSync.link_due.val = min sSync.link.due.val sSync.link.arp_due.val := by
    rw [StackEffect.sync_link_due_eq] at hsync
    by_cases hlt : lFin.due < lFin.arp_due
    · rw [ite_eq_left hlt, ok.injEq] at hsync
      subst hsync
      have hltv : lFin.due.val < lFin.arp_due.val := hlt
      exact ⟨rfl, rfl, rfl, rfl, by show lFin.due.val = min lFin.due.val lFin.arp_due.val; omega⟩
    · rw [ite_eq_right hlt, ok.injEq] at hsync
      subst hsync
      have hge : ¬ (lFin.due.val < lFin.arp_due.val) := hlt
      exact ⟨rfl, rfl, rfl, rfl, by show lFin.arp_due.val = min lFin.due.val lFin.arp_due.val; omega⟩
  obtain ⟨hlEq, hiEq, hnowEq, hturnEq, hdueEq⟩ := hsyncProps
  have hrun := (StackEffect.drain_link_up_loop_iff (socketUpper tcp udp) st.link st.ip ss st.last_now
    (lFin, iFin, ssFin)).1 hloop
  suffices ∀ {l0 : lm.State} {i0 : StackDriven.IpState im}
      {u0 : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {r : lm.State × StackEffect.DrainIp im ×
        sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses},
      StackEffect.DrainRun (socketUpper tcp udp) st.last_now l0 i0 u0 r →
      r = (lFin, iFin, ssFin) →
      Inv
        ⟨⟨l0, i0, control.networkPending⟩,
         ⟨u0.tcp.host, fictionet_layer_tcp.PROTOCOL, u0.udp.udp, fictionet_layer_udp.PROTOCOL,
           st.turn, control.holder⟩,
         control.transportPending⟩ →
      ∃ lLast,
        Inv
          ⟨⟨lLast, iFin, control.networkPending⟩,
           ⟨ssFin.tcp.host, fictionet_layer_tcp.PROTOCOL, ssFin.udp.udp, fictionet_layer_udp.PROTOCOL,
             st.turn, control.holder⟩,
           control.transportPending⟩ ∧
        StackEffect.linkPull lLast st.last_now = ok (.Nothing, lFin) ∧
        ssFin.tcp.host.too_big = u0.tcp.host.too_big ∧
        ssFin.udp.udp.too_big = u0.udp.udp.too_big by
    obtain ⟨lLast, hreach, hstop, htbT, htbU⟩ := this hrun rfl prior
    refine ⟨lLast, ?_, ?_, hnowEq, hturnEq, hdueEq, htbT, htbU⟩
    · simpa [hiEq, hturnEq] using hreach
    · rwa [hlEq]
  intro l0 i0 u0 r hdrainRun
  induction hdrainRun with
  | stop hpull =>
    intro hr hreach
    simp only [Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl, rfl⟩ := hr
    exact ⟨_, hreach, hpull, rfl, rfl⟩
  | taken hpull _ _ =>
    intro _ _
    exact (LinkLayerTop.pull_ne_taken _ _ _ hpull).elim
  | @up l0 l1 i0 i1 i2 u0 u1 u2 _ failure rec hpull hdeliv hread hhanded htold _ ih =>
    intro hr hreach
    have hipArr := deliver_link_up_notice_true_to_arrive hdeliv
    have hnetPull : (networkTakes lm im).pull ⟨l0, i0, control.networkPending⟩ st.last_now =
        ok (.Taken, ⟨l1, i1, control.networkPending⟩) :=
      chain_pull_up_done (ipTakes im) (ipTakes im).LayerInst lm.takes
        StackDriven.Prepare.linkTold (StackDriven.Prepare.ipLearns im) hpull hipArr rfl
    have hnetRead : (networkTakes lm im).LayerInst.take_failed_v6 ⟨l1, i1, control.networkPending⟩ =
        ok (failure, ⟨l1, i2, control.networkPending⟩) :=
      chain_take_failed_v6 (ipTakes im) (ipTakes im).LayerInst lm.takes
        StackDriven.Prepare.linkTold (StackDriven.Prepare.ipLearns im) hread
    obtain ⟨hunbPair, htbUnbT, htbUnbU⟩ := pair_unblocked_socket_eq tcp udp st.turn control.holder htold
    obtain ⟨hfail, htbT, htbU⟩ : (match (generalizing := false) failure with
          | none => ok (socketPair u0 st.turn control.holder)
          | some hop => (transportsTakes (tcpMem tcp) (udpMem udp)).LayerInst.failed_v6
              (socketPair u0 st.turn control.holder) st.last_now hop) = ok (socketPair u1 st.turn control.holder) ∧
        u1.tcp.host.too_big = u0.tcp.host.too_big ∧ u1.udp.udp.too_big = u0.udp.udp.too_big := by
      cases failure with
      | none => cases Library.ok_inj hhanded; exact ⟨rfl, rfl, rfl⟩
      | some hop =>
        refine ⟨pair_failed_v6_socket_eq tcp udp st.turn control.holder hhanded, ?_⟩
        obtain ⟨_, _, htcp, hudp, rfl⟩ := StackEffect.socket_failed_v6_iff.mp hhanded
        exact ⟨tcp_failed_v6_keeps_too_big (tcpMem tcp) htcp, udp_failed_v6_keeps_too_big (udpMem udp) hudp⟩
    have hstep := chain_pull_taken (transportsTakes (tcpMem tcp) (udpMem udp))
      (transportsTakes (tcpMem tcp) (udpMem udp)).LayerInst
      (networkTakes lm im) (networkTold lm im) (transportsLearns (tcpMem tcp) (udpMem udp))
      (pending := control.transportPending) hnetPull hnetRead hfail hunbPair
    obtain ⟨lLast, hreach', hstop, htbT', htbU'⟩ := ih hr (pullStep hreach hnetPull hstep)
    exact ⟨lLast, hreach', hstop, htbT'.trans (htbUnbT.trans htbT), htbU'.trans (htbUnbU.trans htbU)⟩

local notation "PullSocks" => sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses

/-- The native report drain clears the TCP report flag, preserves path notices,
and justifies the observed UDP quiet flag. -/
theorem pull_transports_facts
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {before after : PullSocks} {tick : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp before tick = ok after) :
    after.tcp.host.reports_owed = false ∧
    after.tcp.host.too_big = before.tcp.host.too_big ∧
    after.udp.udp.too_big = before.udp.udp.too_big ∧
    (after.udp_quiet = true →
      after.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp after.udp = ok false) := by
  obtain ⟨_, first, rest⟩ := StackEffect.socketSet_pull_transports_iff.mp run
  obtain ⟨_, _, tcpPull, rfl⟩ := StackEffect.socketSet_pull_tcp_iff.mp first
  obtain ⟨_, owed, tooBig⟩ := tcp_pull_reports_to_run tcp tcpPull
  rcases rest with ⟨free, waits, rfl⟩ | ⟨_, _, _, drain, rfl⟩
  · exact ⟨owed, tooBig, rfl, fun _ => ⟨free, waits⟩⟩
  · exact ⟨owed, tooBig, (udp_pull_all_to_run udp drain).2, fun quiet => by cases quiet⟩

#print axioms network_pull_nothing_of_link_pull
end StackGlue.Poll
