import StackProofs.Top.Glue.PollReach
import StackProofs.Top.Glue.PollReceiveLoop
import StackProofs.Top.Glue.SocketDispatch
import StackProofs.Top.Glue.SocketUdpArrival
import StackProofs.Effect.Stack.SyncLinkDue
import TcpLayer.Effect.Tcp.TakesArrive
import UdpLayer.Effect.Arrive

/-! Discharge `SocketDispatchHyp` and `stepInv` for `receive_frames_of_ok_sim`,
and lift every `JoinArriveRun` step directly into `PollReach`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open Machines Machines.Calls
open StackDriven.Prepare (transportsTakes transportsLearns networkTakes networkTold)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}
variable {D TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

private abbrev tcpMem (tcp : sockets.TcpMemory TM TE B Runs Rows Owed) :=
  tcp.fictionet_layer_tcpmemoryMemoryInst
private abbrev udpMem (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses) :=
  udp.fictionet_layer_udpmemoryMemoryInst
private abbrev tcpRows (tcp : sockets.TcpMemory TM TE B Runs Rows Owed) :=
  tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

/-- `Udp.report` never holds a record (`Arrival.Held`). -/
theorem udp_report_ne_held
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
    {e : fictionet_interface_datagrams.Errored (Slice U8)}
    {answer : UdpEffect.TakeArrival}
    (h : fictionet_layer_udp.Udp.report mem u e = ok answer) :
    answer ≠ .Held := by
  unfold fictionet_layer_udp.Udp.report at h
  split at h
  · cases Library.ok_inj h; intro hc; cases hc
  · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨de, v4⟩, _, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨de1, b⟩, _, h⟩ := Library.bind_ok_inv h
    change (if (v4 != b) = true then ok layer.Arrival.Done else _) = ok answer at h
    split at h
    · cases Library.ok_inj h; intro hc; cases hc
    · obtain ⟨im, _, h⟩ := Library.bind_ok_inv h
      split at h
      · cases Library.ok_inj h; intro hc; cases hc
      · obtain ⟨⟨src, dst⟩, _, h⟩ := Library.bind_ok_inv h
        obtain ⟨b1, _, h⟩ := Library.bind_ok_inv h
        change (if b1 = true then _ else ok layer.Arrival.Done) = ok answer at h
        split at h
        · change (if _ < 4#usize then ok layer.Arrival.Done else _) = ok answer at h
          split at h
          · cases Library.ok_inj h; intro hc; cases hc
          · obtain ⟨b2, _, h⟩ := Library.bind_ok_inv h
            split at h
            · cases Library.ok_inj h; intro hc; cases hc
            · obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
              obtain ⟨o, _, h⟩ := Library.bind_ok_inv h
              cases o with
              | none => cases Library.ok_inj h; intro hc; cases hc
              | some _ =>
                obtain ⟨o1, _, h⟩ := Library.bind_ok_inv h
                cases o1 with
                | none => cases Library.ok_inj h; intro hc; cases hc
                | some _ =>
                  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
                  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
                  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
                  obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
                  cases Library.ok_inj h; intro hc; cases hc
        · cases Library.ok_inj h; intro hc; cases hc

/-- `Udp`'s `Takes.arrive` never returns `Arrival.Held`. -/
theorem udp_arrive_ne_held
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
    {now : U64}
    {record : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    {answer : UdpEffect.TakeArrival}
    (h : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem u now record = ok (answer, u')) :
    answer ≠ .Held := by
  cases UdpEffect.arrive_to_run h with
  | transport takeRun =>
    cases takeRun with
    | acquiring_branch _ acqRun =>
      cases acqRun <;> (intro hc; cases hc)
    | bad_header | bad_checksum | bad_source | unmatched_silent | unmatched_refused | matched =>
      intro hc; cases hc
  | error rep _ => exact udp_report_ne_held mem rep
  | probe_due => intro hc; cases hc

/-- `Tcp`'s `Takes.arrive` never returns `Arrival.Held`. -/
theorem tcp_arrive_ne_held
    (mem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    {t t' : fictionet_layer_tcp.Tcp TM B Runs Rows Owed}
    {now : U64}
    {record : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    {answer : _}
    (h : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
      mem t now record = ok (answer, t')) :
    answer ≠ .Held := by
  rw [TcpEffect.Tcp.takes_arrive_mtu_eq] at h
  cases record with
  | Upward up =>
    cases up with
    | Transport _ d =>
      dsimp only at h
      cases hd : d.delivery with
      | Unicast =>
        rw [hd] at h
        obtain ⟨grp, _, h⟩ := Library.bind_ok_inv h
        cases grp with
        | true =>
          obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
          cases (Library.ok_pair_inj h).1; intro hc; cases hc
        | false =>
          obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
          obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
          cases (Library.ok_pair_inj h).1; intro hc; cases hc
      | Broadcast | Multicast =>
        rw [hd] at h
        obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
        cases (Library.ok_pair_inj h).1; intro hc; cases hc
    | Error _ _ =>
      dsimp only at h
      obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, _, h⟩ := Library.bind_ok_inv h
      cases (Library.ok_pair_inj h).1; intro hc; cases hc
  | ProbeDue _ _ =>
    dsimp only at h
    obtain ⟨⟨_, _⟩, _, h⟩ := Library.bind_ok_inv h
    cases (Library.ok_pair_inj h).1; intro hc; cases hc

/-- The TCP/UDP `Pair` `Takes.arrive` never returns `Arrival.Held`. -/
theorem transports_arrive_ne_held
    (tcpM : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpM : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {pair pair' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64}
    {record : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))}
    {answer : _}
    (h : (transportsTakes tcpM udpM).arrive pair now record = ok (answer, pair')) :
    answer ≠ .Held := by
  unfold transportsTakes at h
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither] at h
  unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive at h
  obtain ⟨num, _, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨⟨a, t'⟩, ht, h⟩ := Library.bind_ok_inv h
    have hne := tcp_arrive_ne_held tcpM ht
    cases a with
    | Done | Up _ | Refused _ => cases (Library.ok_pair_inj h).1; intro hc; cases hc
    | Held => exact (hne rfl).elim
  · split at h
    · obtain ⟨⟨a, u'⟩, hu, h⟩ := Library.bind_ok_inv h
      have hne := udp_arrive_ne_held udpM (now := now) hu
      cases a with
      | Done | Up _ | Refused _ => cases (Library.ok_pair_inj h).1; intro hc; cases hc
      | Held => exact (hne rfl).elim
    · cases (Library.ok_pair_inj h).1; intro hc; cases hc

/-- `StackGlue.ifaceArrive` (the outer `pollTakes.arrive`) never returns
`Arrival.Held`: any IP reassembly hold is resolved inside `arrive_through`,
and neither TCP nor UDP ever holds an arrival. -/
theorem iface_arrive_ne_held
    (tcpM : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpM : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64} {frame : fictionet_interface_frames.Wire (Slice U8)} {answer : _}
    (h : StackGlue.ifaceArrive tcpM udpM R MB joined now frame = ok (answer, joined')) :
    answer ≠ .Held := by
  unfold StackGlue.ifaceArrive at h
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes] at h
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive at h
  obtain ⟨⟨ans, l', u'⟩, hthr, h⟩ := Library.bind_ok_inv h
  cases (Library.ok_pair_inj h).1
  unfold layer.arrive_through at hthr
  obtain ⟨⟨a, lower1⟩, _, hthr⟩ := Library.bind_ok_inv hthr
  cases a with
  | Done =>
    obtain ⟨_, _, hthr⟩ := Library.bind_ok_inv hthr
    cases (Library.ok_pair_inj hthr).1; intro hc; cases hc
  | Held =>
    obtain ⟨⟨_, _⟩, _, hthr⟩ := Library.bind_ok_inv hthr
    cases (Library.ok_pair_inj hthr).1; intro hc; cases hc
  | Refused _ =>
    cases (Library.ok_pair_inj hthr).1; intro hc; cases hc
  | Up handed =>
    unfold layer.up_through at hthr
    obtain ⟨⟨au, u1⟩, hu, hthr⟩ := Library.bind_ok_inv hthr
    have hne := transports_arrive_ne_held tcpM udpM hu
    cases au with
    | Done =>
      obtain ⟨⟨_, _⟩, h1, hthr⟩ := Library.bind_ok_inv hthr
      cases (Library.ok_pair_inj h1).2
      obtain ⟨⟨_, _⟩, _, hthr⟩ := Library.bind_ok_inv hthr
      cases (Library.ok_pair_inj hthr).1; intro hc; cases hc
    | Up _ =>
      obtain ⟨⟨_, _⟩, h1, hthr⟩ := Library.bind_ok_inv hthr
      cases (Library.ok_pair_inj h1).2
      obtain ⟨⟨_, _⟩, _, hthr⟩ := Library.bind_ok_inv hthr
      cases (Library.ok_pair_inj hthr).1; intro hc; cases hc
    | Held => exact (hne rfl).elim
    | Refused _ =>
      obtain ⟨⟨_, _⟩, h1, hthr⟩ := Library.bind_ok_inv hthr
      obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h1
      cases (Library.ok_pair_inj h1).2
      obtain ⟨⟨_, _⟩, _, hthr⟩ := Library.bind_ok_inv hthr
      cases (Library.ok_pair_inj hthr).1; intro hc; cases hc

/-- Lift a `JoinArriveRun` directly into `PollReach` via `Reach.arrive`. -/
theorem join_arrive_run_reaches
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} {api : Api (Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) Q A}
    {initial joined joined' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64} {frames : List (Slice U8)}
    (prior : PollReach tcp udp api initial joined)
    (run : JoinArriveRun (tcpMem tcp) (udpMem udp) now joined frames joined') :
    PollReach tcp udp api initial joined' := by
  induction run with
  | nil => exact prior
  | cons step _ ih =>
    exact ih (Reach.arrive prior step (iface_arrive_ne_held (tcpMem tcp) (udpMem udp) step))

/-- `Up.Insts.Fictionet_coreLayerRouted.protocol` always returns a protocol byte. -/
theorem upward_protocol_total
    (record : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8))) :
    ∃ number, fictionet_interface_datagrams.Up.Insts.Fictionet_coreLayerRouted.protocol record =
      ok number := by
  cases record with
  | Upward u =>
    cases u with
    | Transport p _ => exact ⟨p, rfl⟩
    | Error p _ => exact ⟨p, rfl⟩
  | ProbeDue p _ => exact ⟨p, rfl⟩

/-- Construct `SocketDispatchHyp` from lawful UDP entry storage and totality of
UDP arrival at the current state and clock. -/
theorem socket_dispatch_of_udp_total
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {s : iface.InterfaceOf R MB}
    {ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    (udpEntriesLaw : Machines.Storage.SliceLawful
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpArriveTotal : ∀ record, ∃ answer nextUdp,
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
        (udpMem udp) ss.udp.udp s.stack.last_now record = ok (answer, nextUdp)) :
    SocketDispatchHyp tcp udp s ss control := by
  refine ⟨StackGlue.socket_unblocked_eq tcp udp ss s.stack.turn control.holder, ?_, ?_⟩
  · intro record
    obtain ⟨number, hproto⟩ := upward_protocol_total record
    by_cases hUdp : number = fictionet_layer_udp.PROTOCOL
    · subst hUdp
      obtain ⟨answer, nextUdp, harr⟩ := udpArriveTotal record
      exact StackGlue.socket_arrive_udp_pair_eq tcp udp udpEntriesLaw ss s.stack.turn control.holder
        s.stack.last_now record answer nextUdp hproto harr
    · exact StackGlue.socket_arrive_except_udp_eq tcp udp ss s.stack.turn control.holder
        s.stack.last_now record number hproto hUdp
  · intro ss1 holder1
    exact StackGlue.socket_too_big_taken_eq tcp udp ss1 s.stack.turn holder1

/-- Extract UDP arrival totality directly from any live `MeetsRfc` UDP state. -/
theorem udp_arrive_total_of_meets_rfc
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {UEv UFl UUp UWr UNo UQ UA : Type}
    {udpApi : Api (fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) UQ UA}
    {udpRfc : Machines.Rfc UEv UFl UUp UWr UNo}
    {udpReading udpBound udpBack udpBackUp udpRel udpSized udpSizedDown udpWait udpLogs udpHistory}
    (udpSpec : MeetsRfc
      (fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple (udpMem udp))
      udpApi udpRfc udpReading udpBound udpBack udpBackUp udpRel udpSized udpSizedDown udpWait)
    {u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
    (udpLive : udpRel u udpLogs udpHistory) (now : U64) :
    ∀ record, ∃ answer nextUdp,
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
        (udpMem udp) u now record = ok (answer, nextUdp) := by
  intro record
  obtain ⟨answer, nextUdp, harr, _⟩ := udpSpec.arrive now record udpLive
  exact ⟨answer, nextUdp, harr⟩

/-- Upgrade exact `Related` to `RelatedByRows` via reflexivity of `RowsAgree`. -/
theorem relatedByRows_of_related
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    {s : iface.InterfaceOf R MB}
    {ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {control : Control}
    {joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (h : Related s ss control joined) :
    RelatedByRows (tcpRows tcp) s ss control joined := by
  unfold Related at h
  subst joined
  exact ⟨RowsAgree.refl (tcpRows tcp) _, rfl⟩

/-- Every succeeding `Stack.deliver_frame` ends with `Stack.sync_link_due`, so
`link_due` matches `min link.due link.arp_due`. -/
theorem deliver_frame_syncs_link_due
    {U : Type} (upperInst : Upper U) {st st' : Stack R MB} {u u' : U} {frame : Slice U8}
    (h : Stack.deliver_frame upperInst st u frame = ok (st', u')) :
    st'.link_due.val = min st'.link.due.val st'.link.arp_due.val := by
  unfold Stack.deliver_frame at h
  obtain ⟨⟨a, l⟩, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨s1, u1⟩, _, h⟩ := Library.bind_ok_inv h
  obtain ⟨s2, hsync, h⟩ := Library.bind_ok_inv h
  cases (Library.ok_pair_inj h).1
  rw [StackEffect.sync_link_due_eq] at hsync
  by_cases hlt : s1.link.due < s1.link.arp_due
  · rw [ite_eq_left hlt, ok.injEq] at hsync
    subst hsync
    have hltv : s1.link.due.val < s1.link.arp_due.val := hlt
    show s1.link.due.val = min s1.link.due.val s1.link.arp_due.val
    omega
  · rw [ite_eq_right hlt, ok.injEq] at hsync
    subst hsync
    have hge : ¬ (s1.link.due.val < s1.link.arp_due.val) := hlt
    show s1.link.arp_due.val = min s1.link.due.val s1.link.arp_due.val
    omega

/-- Receive-loop simulation directly into `PollReach`, `Related`, and
`RelatedByRows`, discharging `SocketDispatchHyp` from lawful UDP entries and a
step-preserved liveness invariant supplying UDP arrival totality. -/
theorem receive_frames_reaches
    (IS_IP ACQUIRING : Bool)
    (dev : device.Device D)
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    {Q A : Type} {api : Api (Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses) Q A}
    (timestamp : time.Instant)
    (Live : iface.InterfaceOf R MB →
      sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
      Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Prop)
    (udpEntriesLaw : Machines.Storage.SliceLawful
      udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (udpTotalOf : ∀ s ss control joined,
      Related s ss control joined → Live s ss control joined →
      ∀ record, ∃ answer nextUdp,
        fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive
          (udpMem udp) ss.udp.udp s.stack.last_now record = ok (answer, nextUdp))
    (liveStep : ∀ s ss control joined frame st' ss' answer joined',
      Related s ss control joined → Live s ss control joined →
      Stack.deliver_frame (socketUpper tcp udp) s.stack ss frame = ok (st', ss') →
      StackGlue.ifaceArrive (tcpMem tcp) (udpMem udp) R MB joined s.stack.last_now { bytes := frame } =
        ok (answer, joined') →
      Related { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined' →
      Live { s with stack := st' } ss' { control with holder := joined'.upper.holder } joined')
    {initial joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {s s' : iface.InterfaceOf R MB} {d d' : D}
    {ss ss' : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses}
    {received' : Bool} {control : Control}
    (prior : PollReach tcp udp api initial joined)
    (run : iface.ingress.InterfaceOf.receive_frames IS_IP ACQUIRING dev tcp udp s timestamp
      d ss = ok (received', s', d', ss'))
    (mediumOk : ACQUIRING = false →
      (IS_IP = true → s.stack.link.medium = .Ip) ∧ (IS_IP = false → s.stack.link.medium = .Ethernet))
    (related : Related s ss control joined)
    (quiet : ss.tcp.host.too_big = none ∧ ss.udp.udp.too_big = none)
    (linkDue : s.stack.link_due.val = min s.stack.link.due.val s.stack.link.arp_due.val)
    (live : Live s ss control joined) :
    ∃ frames control' joined',
      RxDeviceTrace dev timestamp d frames d' ∧
      received' = !frames.isEmpty ∧
      PollReach tcp udp api initial joined' ∧
      Related s' ss' control' joined' ∧
      RelatedByRows (tcpRows tcp) s' ss' control' joined' ∧
      ss'.tcp.host.too_big = none ∧ ss'.udp.udp.too_big = none ∧
      control'.networkPending = control.networkPending ∧
      control'.transportPending = control.transportPending ∧
      s'.now = s.now ∧ s'.cx = s.cx ∧ s'.changed = s.changed ∧
      s'.stack.last_now = s.stack.last_now ∧
      s'.stack.turn = s.stack.turn ∧
      s'.stack.link.medium = s.stack.link.medium ∧
      s'.stack.link_due.val = min s'.stack.link.due.val s'.stack.link.arp_due.val ∧
      Live s' ss' control' joined' := by
  let Inv : iface.InterfaceOf R MB →
      sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses →
      Control → Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses → Prop :=
    fun st sk ctrl j =>
      PollReach tcp udp api initial j ∧
      st.stack.link_due.val = min st.stack.link.due.val st.stack.link.arp_due.val ∧
      Live st sk ctrl j
  obtain ⟨frames, control', joined', hrx, hflag, hjoin, hrel', hqt', hqu', hnp', htp',
      hnow', hcx', hchg', hlast', hturn', hmed', hinv'⟩ :=
    receive_frames_of_ok_sim IS_IP ACQUIRING dev tcp udp timestamp Inv
      (fun st sk ctrl j hrel hinv =>
        socket_dispatch_of_udp_total tcp udp udpEntriesLaw (udpTotalOf st sk ctrl j hrel hinv.2.2))
      (fun st sk ctrl j frame st1 sk1 ans j1 hrel hinv hdel harr hrel1 =>
        ⟨Reach.arrive hinv.1 harr (iface_arrive_ne_held (tcpMem tcp) (udpMem udp) harr),
         deliver_frame_syncs_link_due (socketUpper tcp udp) hdel,
         liveStep st sk ctrl j frame st1 sk1 ans j1 hrel hinv.2.2 hdel harr hrel1⟩)
      run mediumOk related quiet ⟨prior, linkDue, live⟩
  exact ⟨frames, control', joined', hrx, hflag, hinv'.1, hrel',
    relatedByRows_of_related tcp hrel',
    hqt', hqu', hnp', htp', hnow', hcx', hchg', hlast', hturn', hmed', hinv'.2.1, hinv'.2.2⟩

#print axioms udp_report_ne_held
#print axioms udp_arrive_ne_held
#print axioms tcp_arrive_ne_held
#print axioms transports_arrive_ne_held
#print axioms iface_arrive_ne_held
#print axioms join_arrive_run_reaches
#print axioms socket_dispatch_of_udp_total
#print axioms udp_arrive_total_of_meets_rfc
#print axioms deliver_frame_syncs_link_due
#print axioms receive_frames_reaches

end StackGlue.Poll
