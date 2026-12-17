import LinkLayer.Effect.PullNothing
import StackProofs.Effect.Stack.SyncLinkDue
import StackProofs.Top.Glue.PollReach
import StackProofs.Top.Glue.PollReceivePrep
import StackProofs.Top.Glue.PollReceivePrepPull
import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import StackProofs.Top.Glue.SocketDispatch

/-! Lift `Stack.drain_link_up`, `SocketSet.pull_transports`,
`Stack.poll_maintenance_now`, and `InterfaceOf.pull_phase` directly from
succeeding runs into `PollReach`, `Related`, and egress-entry invariants. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines Machines.Calls
open StackDriven.Prepare (linkTakes ipTakes networkTakes networkTold
  transportsTakes transportsLearns)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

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
    {failure : Option U64}
    (hlo : tL.pull lo now = ok (.Taken, lo1))
    (hread : tL.LayerInst.take_failed_v6 lo1 = ok (failure, lo2))
    (hfail : (match failure with | none => ok up | some hop => tU.LayerInst.failed_v6 up now hop) = ok up1)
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
    {lo : L} {up up1 : U} {pending : layer.Pending Rd2} {failure : Option U64}
    (hread : lU.take_failed_v6 up = ok (failure, up1)) :
    (layer.Chain.Insts.Fictionet_coreLayerTakes tU lU tL toldL learnsU).LayerInst.take_failed_v6
      ⟨lo, up, pending⟩ = ok (failure, ⟨lo, up1, pending⟩) := by
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes, layer.Chain.Insts.Fictionet_coreLayerLayer,
    layer.Chain.Insts.Fictionet_coreLayerLayer.take_failed_v6]
  simp only [hread, bind_ok, uncurry_apply_pair]

/-- An empty `linkPull` gives an empty `(networkTakes R MB).pull` because
`Ip.pull` always returns `(.Nothing, ip)`. -/
theorem network_pull_nothing_of_link_pull
    {l l' : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {inner : layer.Pending (fictionet_interface_packets.Frame U32)} {now : U64}
    (h : StackEffect.linkPull l now = ok (.Nothing, l')) :
    (networkTakes R MB).pull ⟨l, ip, inner⟩ now = ok (.Nothing, ⟨l', ip, inner⟩) :=
  chain_pull_nothing (ipTakes R MB) (ipTakes R MB).LayerInst linkTakes
    (StackDriven.Prepare.linkTold) (StackDriven.Prepare.ipLearns R MB) h rfl

/-- Combine an empty network pull and a transport-pair pull into one
`pollTakes.pull` step. -/
theorem joined_pull_of_network_nothing
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {l l' : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {inner : layer.Pending (fictionet_interface_packets.Frame U32)}
    {outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)}
    {u u' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64} {p : _}
    (hnet : (networkTakes R MB).pull ⟨l, ip, inner⟩ now = ok (.Nothing, ⟨l', ip, inner⟩))
    (hpair : (transportsTakes (tcpMem tcp) (udpMem udp)).pull u now = ok (p, u')) :
    (pollTakes tcp udp R MB).pull ⟨⟨l, ip, inner⟩, u, outer⟩ now =
      ok (p, ⟨⟨l', ip, inner⟩, u', outer⟩) :=
  chain_pull_nothing (transportsTakes (tcpMem tcp) (udpMem udp))
    (transportsTakes (tcpMem tcp) (udpMem udp)).LayerInst
    (networkTakes R MB) (networkTold R MB) (transportsLearns (tcpMem tcp) (udpMem udp)) hnet hpair

private theorem pair_pull_of_tcp_non_nothing
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {t t' : fictionet_layer_tcp.Tcp TM B Runs Rows Owed}
    {u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
    {now : U64} {turn holder : layer.Turn} {p : _}
    (hne : p ≠ .Nothing)
    (hp : (tcpLayerTakes (tcpMem tcp)).pull t now = ok (p, t')) :
    ∃ p', (transportsTakes (tcpMem tcp) (udpMem udp)).pull
      ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now =
      ok (p', ⟨t', fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, turn, holder⟩) := by
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither]
  unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull
  dsimp only [tcpLayerTakes] at hp
  cases p with
  | Nothing => exact (hne rfl).elim
  | Taken => exact ⟨.Taken, by simp only [hp, bind_ok, uncurry_apply_pair]⟩
  | Up notice => exact ⟨.Up (.First notice), by simp only [hp, bind_ok, uncurry_apply_pair]⟩

private theorem pair_pull_udp_after_tcp_nothing
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {pair : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {t' : fictionet_layer_tcp.Tcp TM B Runs Rows Owed}
    {u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
    {now : U64} {p : _}
    (ht : (tcpLayerTakes (tcpMem tcp)).pull pair.first now = ok (.Nothing, t'))
    (hu : (udpLayerTakes (udpMem udp)).pull pair.second now = ok (p, u')) :
    ∃ p', (transportsTakes (tcpMem tcp) (udpMem udp)).pull pair now =
      ok (p', { pair with first := t', second := u' }) := by
  unfold transportsTakes
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither]
  unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.pull
  dsimp only [tcpLayerTakes] at ht
  dsimp only [udpLayerTakes] at hu
  cases p with
  | Nothing => exact ⟨.Nothing, by simp only [ht, hu, bind_ok, uncurry_apply_pair]⟩
  | Taken => exact ⟨.Taken, by simp only [ht, hu, bind_ok, uncurry_apply_pair]⟩
  | Up report => exact ⟨.Up (.Second report), by simp only [ht, hu, bind_ok, uncurry_apply_pair]⟩

private theorem pair_pull_of_tcp_nothing_and_udp
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {t t' : fictionet_layer_tcp.Tcp TM B Runs Rows Owed}
    {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
    {now : U64} {turn holder : layer.Turn} {p : _}
    (ht : (tcpLayerTakes (tcpMem tcp)).pull t now = ok (.Nothing, t'))
    (hu : (udpLayerTakes (udpMem udp)).pull u now = ok (p, u')) :
    ∃ p', (transportsTakes (tcpMem tcp) (udpMem udp)).pull
      ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, turn, holder⟩ now =
      ok (p', ⟨t', fictionet_layer_tcp.PROTOCOL, u', fictionet_layer_udp.PROTOCOL, turn, holder⟩) :=
  pair_pull_udp_after_tcp_nothing tcp udp
    (pair := ⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL, turn, holder⟩) ht hu

/-- Pull returned UDP reports through the pair once TCP and the network
are idle. Both reservations and the actual TCP table are preserved. -/
theorem udp_pull_run_reaches
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} {api : Api (Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) Q A}
    {initial joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {out : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses} {now : U64}
    (prior : PollReach tcp udp api initial joined)
    (networkIdle : (networkTakes R MB).pull joined.lower now = ok (.Nothing, joined.lower))
    (tcpIdle : joined.upper.first.reports_owed = false)
    (run : UdpPullRun (udpMem udp) now joined.upper.second out) :
    PollReach tcp udp api initial { joined with upper := { joined.upper with second := out } } := by
  have tcpPull : (tcpLayerTakes (tcpMem tcp)).pull joined.upper.first now =
      ok (.Nothing, joined.upper.first) := by
    dsimp only [tcpLayerTakes]
    rw [TcpLayerTopClosePull.takes_pull_spec, tcpIdle]
    rfl
  generalize h : joined.upper.second = before at run
  have step {u u' p} (pull : (udpLayerTakes (udpMem udp)).pull u now = ok (p, u'))
      (reach : PollReach tcp udp api initial { joined with upper := { joined.upper with second := u } }) :
      PollReach tcp udp api initial { joined with upper := { joined.upper with second := u' } } := by
    obtain ⟨_, pairPull⟩ := pair_pull_udp_after_tcp_nothing tcp udp
      (pair := { joined.upper with second := u }) tcpPull pull
    exact Reach.pull reach
      (chain_pull_nothing (transportsTakes (tcpMem tcp) (udpMem udp))
        (transportsTakes (tcpMem tcp) (udpMem udp)).LayerInst (networkTakes R MB)
        (networkTold R MB) (transportsLearns (tcpMem tcp) (udpMem udp)) networkIdle pairPull)
  have go : ∀ {u v}, UdpPullRun (udpMem udp) now u v →
      PollReach tcp udp api initial { joined with upper := { joined.upper with second := u } } →
      PollReach tcp udp api initial { joined with upper := { joined.upper with second := v } } := by
    intro u v trace
    induction trace with
    | nil _ => exact id
    | single pull => exact step pull
    | cons pull _ ih => intro reach; exact ih (step pull reach)
  apply go run
  rw [← h]
  cases joined with
  | mk lower upper pending => cases upper; exact prior

/-- Lift a `TcpPullRun` + `UdpPullRun` into `PollReach`, starting with an initial
`linkPull l0 now = ok (.Nothing, l1)` and continuing with `linkPull l1 now = ok (.Nothing, l1)`. -/
theorem tcp_udp_pull_runs_reaches
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} {api : Api (Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) Q A}
    {initial : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {l0 l1 : StackDriven.LinkState} {ip : StackDriven.IpState R MB}
    {inner : layer.Pending (fictionet_interface_packets.Frame U32)}
    {outer : layer.Pending (fictionet_interface_datagrams.IpSend U32 Unit)}
    {t0 t1 : fictionet_layer_tcp.Tcp TM B Runs Rows Owed}
    {u0 u1 : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
    {now : U64} {turn holder : layer.Turn}
    (prior : PollReach tcp udp api initial
      ⟨⟨l0, ip, inner⟩, ⟨t0, fictionet_layer_tcp.PROTOCOL, u0, fictionet_layer_udp.PROTOCOL, turn, holder⟩, outer⟩)
    (hlink0 : StackEffect.linkPull l0 now = ok (.Nothing, l1))
    (hlink1 : StackEffect.linkPull l1 now = ok (.Nothing, l1))
    (htcp : TcpPullRun (tcpMem tcp) now t0 t1)
    (hudp : UdpPullRun (udpMem udp) now u0 u1) :
    PollReach tcp udp api initial
      ⟨⟨l1, ip, inner⟩, ⟨t1, fictionet_layer_tcp.PROTOCOL, u1, fictionet_layer_udp.PROTOCOL, turn, holder⟩, outer⟩ := by
  have hnet0 := network_pull_nothing_of_link_pull (R := R) (MB := MB) (ip := ip) (inner := inner) hlink0
  have hnet1 := network_pull_nothing_of_link_pull (R := R) (MB := MB) (ip := ip) (inner := inner) hlink1
  have go : ∀ {ta tb : fictionet_layer_tcp.Tcp TM B Runs Rows Owed},
      TcpPullRun (tcpMem tcp) now ta tb → tb = t1 →
      ∀ {la : StackDriven.LinkState},
        (networkTakes R MB).pull ⟨la, ip, inner⟩ now = ok (.Nothing, ⟨l1, ip, inner⟩) →
        PollReach tcp udp api initial
          ⟨⟨la, ip, inner⟩, ⟨ta, fictionet_layer_tcp.PROTOCOL, u0, fictionet_layer_udp.PROTOCOL, turn, holder⟩, outer⟩ →
        PollReach tcp udp api initial
          ⟨⟨l1, ip, inner⟩, ⟨t1, fictionet_layer_tcp.PROTOCOL, u1, fictionet_layer_udp.PROTOCOL, turn, holder⟩, outer⟩ := by
    intro ta tb htrun
    induction htrun with
    | stop hempty =>
      intro htb la hneta hreach
      subst htb
      have hro1 := tcp_pull_nothing_reports_false (tcpMem tcp) hempty
      cases hudp with
      | nil hidle =>
        obtain ⟨_, hpair⟩ := pair_pull_of_tcp_nothing_and_udp tcp udp hempty hidle
        exact Reach.pull hreach (joined_pull_of_network_nothing tcp udp hneta hpair)
      | single hu =>
        obtain ⟨_, hpair⟩ := pair_pull_of_tcp_nothing_and_udp tcp udp hempty hu
        exact Reach.pull hreach (joined_pull_of_network_nothing tcp udp hneta hpair)
      | cons hu hrest =>
        obtain ⟨_, hpair⟩ := pair_pull_of_tcp_nothing_and_udp tcp udp hempty hu
        exact udp_pull_run_reaches tcp udp
          (Reach.pull hreach (joined_pull_of_network_nothing tcp udp hneta hpair)) hnet1 hro1 hrest
    | step hne hpull _ ih =>
      intro htb la hneta hreach
      obtain ⟨_, hpair⟩ := pair_pull_of_tcp_non_nothing tcp udp hne hpull
      exact ih htb hnet1 (Reach.pull hreach (joined_pull_of_network_nothing tcp udp hneta hpair))
  exact go htcp rfl hnet0 prior

/-- Lift `SocketSet.pull_transports` into `PollReach`, `Related`, and post-pull
transport invariants (`reports_owed = false`, `too_big` kept, and `udp_quiet`
witness). -/
theorem pull_transports_reaches
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} {api : Api (Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) Q A}
    {initial joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {l0 : StackDriven.LinkState} {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    (prior : PollReach tcp udp api initial
      ⟨⟨l0, s.stack.ip, control.networkPending⟩, joined.upper, control.transportPending⟩)
    (related : Related s ss control joined)
    (hlink0 : StackEffect.linkPull l0 s.stack.last_now = ok (.Nothing, s.stack.link))
    (hlink1 : StackEffect.linkPull s.stack.link s.stack.last_now = ok (.Nothing, s.stack.link))
    (hpull : sockets.upper.SocketSet.pull_transports tcp udp ss s.stack.last_now = ok ss')
    (udpIdleWhenQuiet :
      ss'.udp_quiet = true →
      (l0 ≠ s.stack.link ∨ ss.tcp.host.reports_owed = true) →
      (udpLayerTakes (udpMem udp)).pull ss.udp.udp s.stack.last_now = ok (.Nothing, ss.udp.udp)) :
    let joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses :=
      joinedView s ss' control
    PollReach tcp udp api initial joined' ∧
    Related s ss' control joined' ∧
    ss'.tcp.host.reports_owed = false ∧
    ss'.tcp.host.too_big = ss.tcp.host.too_big ∧
    ss'.udp.udp.too_big = ss.udp.udp.too_big ∧
    (ss'.udp_quiet = true →
      ss'.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp ss'.udp = ok false) := by
  have hj := related
  unfold Related joinedView at hj
  subst joined
  unfold sockets.upper.SocketSet.pull_transports at hpull
  obtain ⟨⟨b, ts⟩, htcpRun, hpull⟩ := Library.bind_ok_inv hpull
  obtain ⟨htcp, hro, htbTcp⟩ := tcp_pull_reports_to_run tcp htcpRun
  obtain ⟨ts1, hts1, hpull⟩ := Library.bind_ok_inv hpull
  have hts1Host : ts1.host = ts.host := by cases b <;> (cases Library.ok_inj hts1; rfl)
  obtain ⟨quiet, hquiet, hpull⟩ := Library.bind_ok_inv hpull
  cases quiet with
  | true =>
    simp only [↓reduceIte, ok.injEq] at hpull
    subst ss'
    have hqSpec : ss.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp ss.udp = ok false := by
      cases he : ss.udp.udp.send_error with
      | some _ =>
        simp only [he, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          ok.injEq] at hquiet
      | none =>
        simp only [he, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at hquiet
        obtain ⟨bw, hwait, hquiet⟩ := Library.bind_ok_inv hquiet
        cases bw with
        | true => cases Library.ok_inj hquiet
        | false => exact ⟨rfl, hwait⟩
    refine ⟨?_, rfl, by rwa [hts1Host], by rwa [hts1Host], rfl, fun _ => hqSpec⟩
    by_cases htriv : l0 = s.stack.link ∧ ss.tcp.host.reports_owed = false
    · obtain ⟨hlEq, hro0⟩ := htriv
      subst hlEq
      have htcpSame : ts.host = ss.tcp.host := by
        cases htcp with
        | stop hempty =>
          dsimp only [tcpLayerTakes] at hempty
          rw [TcpLayerTopClosePull.takes_pull_spec, hro0] at hempty
          exact (Library.ok_pair_inj hempty).2.symm
        | step hne hp _ =>
          dsimp only [tcpLayerTakes] at hp
          rw [TcpLayerTopClosePull.takes_pull_spec, hro0] at hp
          exact (hne (Library.ok_pair_inj hp).1.symm).elim
      simpa [joinedView, hts1Host, htcpSame] using prior
    · have hneed : l0 ≠ s.stack.link ∨ ss.tcp.host.reports_owed = true := by
        by_cases hl : l0 = s.stack.link
        · right
          cases hro0 : ss.tcp.host.reports_owed with
          | true => rfl
          | false => exact (htriv ⟨hl, hro0⟩).elim
        · exact .inl hl
      have hidle := udpIdleWhenQuiet rfl hneed
      have hreach := tcp_udp_pull_runs_reaches (R := R) (MB := MB) tcp udp prior hlink0 hlink1 htcp (.nil hidle)
      simpa [joinedView, hts1Host] using hreach
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hpull
    obtain ⟨us, hudpRun, hpull⟩ := Library.bind_ok_inv hpull
    cases Library.ok_inj hpull
    obtain ⟨hudp, htbUdp⟩ := udp_pull_all_to_run udp hudpRun
    have hreach := tcp_udp_pull_runs_reaches (R := R) (MB := MB) tcp udp prior hlink0 hlink1 htcp hudp
    refine ⟨by simpa [joinedView, hts1Host] using hreach, rfl, by rwa [hts1Host], by rwa [hts1Host], htbUdp,
      fun h => by cases h⟩

/-- Hook for the optional `SocketSet.report_failed_v6_loop` drain that runs
inside `SocketSet.failed_v6` before `unblocked` only when `Udp.failed_v6` leaves
`send_error = some why`. Vacuous whenever `failure = none` or `uFail.send_error = none`. -/
def FailedV6ReportReplay
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (Inv : U64 → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Prop) : Prop :=
  ∀ (l0 l1 : StackDriven.LinkState) (i0 i1 i2 : StackDriven.IpState R MB)
    (u0 u1 u2 : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control) (turn : layer.Turn) (now hop : U64)
    (rec : fictionet_interface_packets.ToIp (Slice U8))
    (tFail : fictionet_layer_tcp.Tcp TM B Runs Rows Owed)
    (uFail : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses)
    (why : fictionet_interface_datagrams.SendRefusal),
    Inv now
      ⟨⟨l0, i0, control.networkPending⟩,
       ⟨u0.tcp.host, fictionet_layer_tcp.PROTOCOL, u0.udp.udp, fictionet_layer_udp.PROTOCOL, turn, control.holder⟩,
       control.transportPending⟩ →
    StackEffect.linkPull l0 now = ok (.Up rec, l1) →
    deliver_link_up_notice i0 now rec = ok (true, i1) →
    StackEffect.takeResolutionFailure i1 = ok (some hop, i2) →
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      (tcpMem tcp) u0.tcp.host now hop = ok tFail →
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.failed_v6
      (udpMem udp) u0.udp.udp now hop = ok uFail →
    uFail.send_error = some why →
    (socketUpper tcp udp).failed_v6 u0 now hop = ok u1 →
    (socketUpper tcp udp).unblocked u1 = ok u2 →
    Inv now
      ⟨⟨l1, i2, control.networkPending⟩,
       ⟨u2.tcp.host, fictionet_layer_tcp.PROTOCOL, u2.udp.udp, fictionet_layer_udp.PROTOCOL, turn, control.holder⟩,
       control.transportPending⟩

def FailedV6ReportHook
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} (api : Api (Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) Q A)
    (initial : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) : Prop :=
  FailedV6ReportReplay tcp udp (fun _ => PollReach tcp udp api initial)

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
  have h1 : pair.first = ss'.tcp.host := congrArg upper.Transports.tcp hst
  have h2 : pair.second = ss'.udp.udp := congrArg upper.Transports.udp hst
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
    {ip ip1 : StackDriven.IpState R MB} {now : U64}
    {rec : fictionet_interface_packets.ToIp (Slice U8)}
    (h : deliver_link_up_notice ip now rec = ok (true, ip1)) :
    (ipTakes R MB).arrive ip now rec = ok (.Done, ip1) := by
  unfold deliver_link_up_notice at h
  obtain ⟨⟨a, ip'⟩, harr, h⟩ := Library.bind_ok_inv h
  cases a with
  | Done => cases (Library.ok_pair_inj h).2; exact harr
  | Up _ | Held | Refused _ => cases (Library.ok_pair_inj h).1

/-- Replay each native drain step with its exact clock and the native socket writebacks. -/
theorem drain_link_up_replays
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Inv : U64 → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Prop}
    {st st' : Stack R MB}
    {ss ss' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    (pullStep : ∀ {tick : U64} {before after},
      Inv tick before →
      (pollTakes tcp udp R MB).pull before tick = ok (.Taken, after) →
      Inv tick after)
    (prior : Inv st.last_now
      ⟨⟨st.link, st.ip, control.networkPending⟩,
       ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
         st.turn, control.holder⟩,
       control.transportPending⟩)
    (hdrain : Stack.drain_link_up (socketUpper tcp udp) st ss = ok (st', ss'))
    (reportHook : FailedV6ReportReplay tcp udp Inv) :
    ∃ lLast,
      Inv st.last_now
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
  suffices ∀ {l0 : StackDriven.LinkState} {i0 : StackDriven.IpState R MB}
      {u0 : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
      {r : StackEffect.DrainLink × StackEffect.DrainIp R MB ×
        sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses},
      StackEffect.DrainRun (socketUpper tcp udp) st.last_now l0 i0 u0 r →
      r = (lFin, iFin, ssFin) →
      Inv st.last_now
        ⟨⟨l0, i0, control.networkPending⟩,
         ⟨u0.tcp.host, fictionet_layer_tcp.PROTOCOL, u0.udp.udp, fictionet_layer_udp.PROTOCOL,
           st.turn, control.holder⟩,
         control.transportPending⟩ →
      ∃ lLast,
        Inv st.last_now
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
    exact (link_pull_ne_taken hpull rfl).elim
  | @up l0 l1 i0 i1 i2 u0 u1 u2 _ failure rec hpull hdeliv hread hhanded htold _ ih =>
    intro hr hreach
    have hipArr := deliver_link_up_notice_true_to_arrive hdeliv
    have hnetPull : (networkTakes R MB).pull ⟨l0, i0, control.networkPending⟩ st.last_now =
        ok (.Taken, ⟨l1, i1, control.networkPending⟩) :=
      chain_pull_up_done (ipTakes R MB) (ipTakes R MB).LayerInst linkTakes
        StackDriven.Prepare.linkTold (StackDriven.Prepare.ipLearns R MB) hpull hipArr rfl
    have hnetRead : (networkTakes R MB).LayerInst.take_failed_v6 ⟨l1, i1, control.networkPending⟩ =
        ok (failure, ⟨l1, i2, control.networkPending⟩) :=
      chain_take_failed_v6 (ipTakes R MB) (ipTakes R MB).LayerInst linkTakes
        StackDriven.Prepare.linkTold (StackDriven.Prepare.ipLearns R MB) hread
    obtain ⟨hunbPair, htbUnbT, htbUnbU⟩ := pair_unblocked_socket_eq tcp udp st.turn control.holder htold
    cases failure with
    | none =>
      cases Library.ok_inj hhanded
      have hstep := chain_pull_taken (transportsTakes (tcpMem tcp) (udpMem udp))
        (transportsTakes (tcpMem tcp) (udpMem udp)).LayerInst
        (networkTakes R MB) (networkTold R MB) (transportsLearns (tcpMem tcp) (udpMem udp))
        (pending := control.transportPending) hnetPull hnetRead rfl hunbPair
      obtain ⟨lLast, hreach', hstop, htbT, htbU⟩ := ih hr (pullStep hreach hstep)
      exact ⟨lLast, hreach', hstop, htbT.trans htbUnbT, htbU.trans htbUnbU⟩
    | some hop =>
      have hhandedOrig : (socketUpper tcp udp).failed_v6 u0 st.last_now hop = ok u1 := hhanded
      change sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6 tcp udp u0 st.last_now hop = ok u1 at hhanded
      unfold sockets.SocketSet.Insts.Fictionet_stackUpper.failed_v6
        sockets.upper.SocketSet.report_failed_v6 at hhanded
      obtain ⟨tFail, htFail, hhanded⟩ := Library.bind_ok_inv hhanded
      obtain ⟨uFail, huFail, hhanded⟩ := Library.bind_ok_inv hhanded
      obtain ⟨res, hrepLoop, hhanded⟩ := Library.bind_ok_inv hhanded
      cases Library.ok_inj hhanded
      have htbFailT := tcp_failed_v6_keeps_too_big (tcpMem tcp) htFail
      have htbFailU := udp_failed_v6_keeps_too_big (udpMem udp) huFail
      have htbRepU := report_failed_v6_loop_keeps_too_big tcp udp st.last_now
        { u0.udp with udp := uFail } u0.arrived_changed res hrepLoop
      cases herr : uFail.send_error with
      | none =>
        rw [sockets.upper.SocketSet.report_failed_v6_loop.eq_def] at hrepLoop
        simp only [herr, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          ok.injEq] at hrepLoop
        subst res
        have huFailEta : fictionet_layer_udp.Udp.mk uFail.rows uFail.turn uFail.chosen
            uFail.source4 uFail.source6 uFail.addresses uFail.size4_max uFail.size6_max none
            uFail.send_error_at uFail.ephemeral_key uFail.ephemeral_binds uFail.deferred_at
            uFail.bootstrap uFail.too_big = uFail := by
          cases uFail; cases herr; rfl
        have hfailPair : (transportsTakes (tcpMem tcp) (udpMem udp)).LayerInst.failed_v6
            ⟨u0.tcp.host, fictionet_layer_tcp.PROTOCOL, u0.udp.udp, fictionet_layer_udp.PROTOCOL,
              st.turn, control.holder⟩ st.last_now hop =
            ok ⟨tFail, fictionet_layer_tcp.PROTOCOL, uFail, fictionet_layer_udp.PROTOCOL,
              st.turn, control.holder⟩ := by
          unfold transportsTakes
          dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
            layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable]
          unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.failed_v6
          simp only [htFail, huFail, bind_ok]
        rw [huFailEta] at hunbPair htbUnbU
        have hstep := chain_pull_taken (transportsTakes (tcpMem tcp) (udpMem udp))
          (transportsTakes (tcpMem tcp) (udpMem udp)).LayerInst
          (networkTakes R MB) (networkTold R MB) (transportsLearns (tcpMem tcp) (udpMem udp))
          (pending := control.transportPending) hnetPull hnetRead hfailPair hunbPair
        obtain ⟨lLast, hreach', hstop, htbT, htbU⟩ := ih hr (pullStep hreach hstep)
        exact ⟨lLast, hreach', hstop, htbT.trans (htbUnbT.trans htbFailT), htbU.trans (htbUnbU.trans htbFailU)⟩
      | some why =>
        have hstep := reportHook l0 l1 i0 i1 i2 u0 _ u2 control st.turn st.last_now hop rec
          tFail uFail why hreach hpull hdeliv hread htFail huFail herr hhandedOrig htold
        obtain ⟨lLast, hreach', hstop, htbT, htbU⟩ := ih hr hstep
        exact ⟨lLast, hreach', hstop, htbT.trans (htbUnbT.trans htbFailT),
          htbU.trans (htbUnbU.trans (htbRepU.trans htbFailU))⟩

theorem drain_link_up_reaches
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} {api : Api (Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) Q A}
    {initial : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {st st' : Stack R MB}
    {ss ss' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    (prior : PollReach tcp udp api initial
      ⟨⟨st.link, st.ip, control.networkPending⟩,
       ⟨ss.tcp.host, fictionet_layer_tcp.PROTOCOL, ss.udp.udp, fictionet_layer_udp.PROTOCOL,
         st.turn, control.holder⟩,
       control.transportPending⟩)
    (hdrain : Stack.drain_link_up (socketUpper tcp udp) st ss = ok (st', ss'))
    (reportHook : FailedV6ReportHook (R := R) (MB := MB) tcp udp api initial) :
    ∃ lLast,
      PollReach tcp udp api initial
        ⟨⟨lLast, st'.ip, control.networkPending⟩,
         ⟨ss'.tcp.host, fictionet_layer_tcp.PROTOCOL, ss'.udp.udp, fictionet_layer_udp.PROTOCOL,
           st'.turn, control.holder⟩,
         control.transportPending⟩ ∧
      StackEffect.linkPull lLast st.last_now = ok (.Nothing, st'.link) ∧
      st'.last_now = st.last_now ∧
      st'.turn = st.turn ∧
      st'.link_due.val = min st'.link.due.val st'.link.arp_due.val ∧
      ss'.tcp.host.too_big = ss.tcp.host.too_big ∧
      ss'.udp.udp.too_big = ss.udp.udp.too_big :=
  drain_link_up_replays tcp udp
    (Inv := fun _ => PollReach tcp udp api initial)
    (fun live pulled => Reach.pull live pulled) prior hdrain reportHook

local notation "PullLayers" => Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses
local notation "PullSocks" => sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses

/-- Replay the final link pull from the actual lower state reached by the drain. -/
abbrev IdleLinkPullReplay
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} (api : Api PullLayers Q A) : Prop :=
  ∀ {initial joined : PullLayers} {tick : U64} {next : StackDriven.LinkState},
    PollReach tcp udp api initial joined →
    StackEffect.linkPull joined.lower.lower tick = ok (.Nothing, next) →
    PollReach tcp udp api initial { joined with lower := { joined.lower with lower := next } }

/-- Replay exactly the reports taken by native transport maintenance. -/
abbrev TransportReportReplay
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} (api : Api PullLayers Q A) : Prop :=
  ∀ {initial : PullLayers} {s : iface.InterfaceOf R MB} {before after : PullSocks}
    {control : Control},
    PollReach tcp udp api initial (joinedView s before control) →
    sockets.upper.SocketSet.pull_transports tcp udp before s.stack.last_now = ok after →
    PollReach tcp udp api initial (joinedView s after control)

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
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨⟨pulled, tcpOut⟩, tcpPull, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, owed, tooBig⟩ := tcp_pull_reports_to_run tcp tcpPull
  obtain ⟨reported, reportFlag, run⟩ := Library.bind_ok_inv run
  have host : reported.host = tcpOut.host := by
    cases pulled <;> (cases Library.ok_inj reportFlag; rfl)
  obtain ⟨quiet, checked, run⟩ := Library.bind_ok_inv run
  cases quiet with
  | true =>
    simp only [↓reduceIte, ok.injEq] at run
    subst after
    refine ⟨by rw [host, owed], by rw [host, tooBig], rfl, fun _ => ?_⟩
    cases err : before.udp.udp.send_error with
    | some _ =>
      simp only [err, core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true,
        ↓reduceIte, ok.injEq] at checked
    | none =>
      simp only [err, core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at checked
      obtain ⟨waiting, read, checked⟩ := Library.bind_ok_inv checked
      cases waiting with
      | true => cases Library.ok_inj checked
      | false => exact ⟨rfl, read⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨udpOut, drain, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨by rw [host, owed], by rw [host, tooBig], (udp_pull_all_to_run udp drain).2,
      fun quiet => by cases quiet⟩

/-- Lift native maintenance, including the final link read and the
transport reports that the socket scheduler actually takes. -/
theorem poll_maintenance_now_reaches
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} {api : Api (Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) Q A}
    {initial joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {self : iface.InterfaceOf R MB} {s1 : Stack R MB}
    {ss ss1 : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {changed : Bool} {control : Control}
    (prior : PollReach tcp udp api initial joined)
    (related : Related self ss control joined)
    (linkDue : self.stack.link_due.val = min self.stack.link.due.val self.stack.link.arp_due.val)
    (hmaint : Stack.poll_maintenance_now (socketUpper tcp udp) self.stack ss = ok (changed, s1, ss1))
    (reportHook : FailedV6ReportHook (R := R) (MB := MB) tcp udp api initial)
    (idleLink : IdleLinkPullReplay tcp udp api)
    (transportReports : TransportReportReplay tcp udp api) :
    let joined1 : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses :=
      joinedView { self with stack := s1 } ss1 control
    PollReach tcp udp api initial joined1 ∧
    Related { self with stack := s1 } ss1 control joined1 ∧
    s1.last_now = self.stack.last_now ∧
    s1.turn = self.stack.turn ∧
    s1.link_due.val = min s1.link.due.val s1.link.arp_due.val ∧
    ss1.tcp.host.reports_owed = false ∧
    ss1.tcp.host.too_big = ss.tcp.host.too_big ∧
    ss1.udp.udp.too_big = ss.udp.udp.too_big ∧
    (ss1.udp_quiet = true →
      ss1.udp.udp.send_error = none ∧ sockets.udp.UdpSockets.waiting udp ss1.udp = ok false) := by
  have hj := related
  unfold Related joinedView at hj
  subst joined
  rw [poll_maintenance_now_eq] at hmaint
  obtain ⟨⟨lower, afterLink⟩, hdrainBranch, hmaint⟩ := Library.bind_ok_inv hmaint
  obtain ⟨afterPull, hpullTrans, hmaint⟩ := Library.bind_ok_inv hmaint
  obtain ⟨⟨chg', synced⟩, hsync6, hmaint⟩ := Library.bind_ok_inv hmaint
  have hEq := Library.ok_inj hmaint
  simp only [Prod.mk.injEq] at hEq
  obtain ⟨rfl, rfl, rfl⟩ := hEq
  obtain ⟨hs6Link, hs6Ip, hs6Turn, hs6Now, hs6Due, _, _⟩ :=
    sync6_related { self with stack := lower } afterPull hsync6 (control := control) rfl
  have reachedLower :
      PollReach tcp udp api initial (joinedView { self with stack := lower } afterLink control) ∧
      lower.last_now = self.stack.last_now ∧
      lower.turn = self.stack.turn ∧
      lower.link_due.val = min lower.link.due.val lower.link.arp_due.val ∧
      afterLink.tcp.host.too_big = ss.tcp.host.too_big ∧
      afterLink.udp.udp.too_big = ss.udp.udp.too_big := by
    cases hcond : ((self.stack.link.owed_up_len > 0#usize) || (self.stack.last_now ≥ self.stack.link_due)) with
    | false =>
      simp only [hcond, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hdrainBranch
      obtain ⟨rfl, rfl⟩ := hdrainBranch
      exact ⟨prior, rfl, rfl, linkDue, rfl, rfl⟩
    | true =>
      simp only [hcond, ↓reduceIte] at hdrainBranch
      obtain ⟨_, reached, stop, clock, turn, due, tcpNotice, udpNotice⟩ :=
        drain_link_up_reaches tcp udp prior hdrainBranch reportHook
      exact ⟨idleLink reached stop, clock, turn, due, tcpNotice, udpNotice⟩
  obtain ⟨hreached, hlowNow, hlowTurn, hlowDue, htbLinkT, htbLinkU⟩ := reachedLower
  have hreachPull := transportReports hreached hpullTrans
  obtain ⟨hro, htbPT, htbPU, hqSpec⟩ := pull_transports_facts tcp udp hpullTrans
  have hviewEq : joinedView { self with stack := synced } afterPull control =
      joinedView { self with stack := lower } afterPull control := by
    simp [joinedView, hs6Link, hs6Ip, hs6Turn]
  refine ⟨by rwa [hviewEq], rfl, hs6Now.trans hlowNow, hs6Turn.trans hlowTurn,
    by rw [hs6Due, hs6Link]; exact hlowDue, hro, htbPT.trans htbLinkT, htbPU.trans htbLinkU, hqSpec⟩

#print axioms network_pull_nothing_of_link_pull
#print axioms joined_pull_of_network_nothing
#print axioms udp_pull_run_reaches
#print axioms tcp_udp_pull_runs_reaches
#print axioms pull_transports_reaches
#print axioms drain_link_up_reaches
#print axioms poll_maintenance_now_reaches

end StackGlue.Poll
