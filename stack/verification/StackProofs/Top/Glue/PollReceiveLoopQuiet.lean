import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.IpUp
import StackProofs.Top.Driven.Rel
import TcpLayer.Effect.Tcp.TakeLesson
import UdpLayer.Effect.Arrive

/-! # Join control preservation and path-lesson quietness across frame arrival

An arrival through `Chain (Chain Link Ip) (Pair Tcp Udp)` keeps both chain
pending reservations, the pair's protocol numbers, and its turn. Any non-error
record arriving at the transport pair leaves both `too_big` lesson slots
untouched. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

open StackDriven.Prepare (linkTakes ipTakes ipLayer ipLearns
  transportsTakes transportsLearns networkTakes networkTold)

variable {R MB : Usize}
variable {TM UM B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-! ## Join control preservation across `ifaceArrive` -/

private theorem pair_unblocked_keeps_control
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {p p' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (run : (transportsTakes tcpMem udpMem).LayerInst.unblocked p = ok p') :
    p'.first_number = p.first_number ∧ p'.second_number = p.second_number ∧ p'.turn = p.turn := by
  unfold transportsTakes at run
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at run
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unblocked at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact ⟨rfl, rfl, rfl⟩

private theorem pair_learned_keeps_control
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {p p' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {lesson : Option fictionet_interface_datagrams.TooBig}
    (run : (transportsLearns tcpMem udpMem).learned p = ok (lesson, p')) :
    p'.first_number = p.first_number ∧ p'.second_number = p.second_number ∧ p'.turn = p.turn := by
  unfold transportsLearns at run
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerLearns] at run
  unfold layer.Pair.Insts.Fictionet_coreLayerLearns.learned at run
  obtain ⟨⟨o, _⟩, -, run⟩ := Library.bind_ok_inv run
  cases o with
  | some _ =>
    cases Library.ok_inj run
    exact ⟨rfl, rfl, rfl⟩
  | none =>
    obtain ⟨⟨_, _⟩, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨rfl, rfl, rfl⟩

theorem pair_arrive_keeps_control
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {p p' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64} {record : StackDriven.IpUp} {answer : _}
    (run : (transportsTakes tcpMem udpMem).arrive p now record = ok (answer, p')) :
    p'.first_number = p.first_number ∧ p'.second_number = p.second_number ∧ p'.turn = p.turn := by
  unfold transportsTakes at run
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither] at run
  unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨⟨a, _⟩, -, run⟩ := Library.bind_ok_inv run
    cases a <;> (cases Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩)
  · split at run
    · obtain ⟨⟨a, _⟩, -, run⟩ := Library.bind_ok_inv run
      cases a <;> (cases Library.ok_inj run; exact ⟨rfl, rfl, rfl⟩)
    · cases Library.ok_inj run
      exact ⟨rfl, rfl, rfl⟩

private theorem pair_release_keeps_control
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {p p' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64} {refused : _}
    (run : (transportsTakes tcpMem udpMem).HoldsInst.release p now refused = ok p') :
    p'.first_number = p.first_number ∧ p'.second_number = p.second_number ∧ p'.turn = p.turn := by
  unfold transportsTakes at run
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerHoldsEither] at run
  unfold layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release at run
  cases h : p.holder <;> rw [h] at run
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨rfl, rfl, rfl⟩

private theorem network_arrive_keeps_pending
    {n n' : Network R MB} {now : U64} {wire : StackDriven.Frame} {answer : _}
    (run : (networkTakes R MB).arrive n now wire = ok (answer, n')) :
    n'.pending = n.pending := by
  unfold networkTakes at run
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes] at run
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.arrive at run
  obtain ⟨⟨_, _, _⟩, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

private theorem network_refused_keeps_pending
    {n n' : Network R MB} {now : U64} {why : _}
    (run : (networkTakes R MB).refused n now why = ok n') :
    n'.pending = n.pending := by
  unfold networkTakes at run
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes] at run
  unfold layer.Chain.Insts.Fictionet_coreLayerTakes.refused at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

private theorem network_release_keeps_pending
    {n n' : Network R MB} {now : U64} {refused : _}
    (run : (networkTakes R MB).HoldsInst.release n now refused = ok n') :
    n'.pending = n.pending := by
  unfold networkTakes at run
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTakes, layer.Chain.Insts.Fictionet_coreLayerHolds] at run
  unfold layer.Chain.Insts.Fictionet_coreLayerHolds.release at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

private theorem network_told_keeps_pending
    {n n' : Network R MB} {now : U64} {lesson : fictionet_interface_datagrams.TooBig}
    (run : (networkTold R MB).told n now lesson = ok n') :
    n'.pending = n.pending := by
  unfold networkTold at run
  dsimp only [layer.Chain.Insts.Fictionet_coreLayerTold] at run
  unfold layer.Chain.Insts.Fictionet_coreLayerTold.told at run
  obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  rfl

private theorem teach_keeps_control
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {n n' : Network R MB}
    {p p' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64}
    (run : layer.teach (transportsLearns tcpMem udpMem) (networkTold R MB) n p now = ok (n', p')) :
    n'.pending = n.pending ∧
      p'.first_number = p.first_number ∧ p'.second_number = p.second_number ∧ p'.turn = p.turn := by
  unfold layer.teach at run
  obtain ⟨⟨lesson, p1⟩, hlearn, run⟩ := Library.bind_ok_inv run
  have hp := pair_learned_keeps_control tcpMem udpMem hlearn
  cases lesson with
  | none =>
    cases Library.ok_inj run
    exact ⟨rfl, hp⟩
  | some tb =>
    obtain ⟨n1, htold, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact ⟨network_told_keeps_pending htold, hp⟩

/-- `ifaceArrive` preserves both chain pending reservations, the pair's protocol
numbers, and its turn. Only `holder` may change (if a transport holds). -/
theorem ifaceArrive_control_eq
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {j j' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64} {frame : Slice U8} {answer : _}
    (step : StackGlue.ifaceArrive tcpMem udpMem R MB j now { bytes := frame } = ok (answer, j')) :
    j'.lower.pending = j.lower.pending ∧
      j'.pending = j.pending ∧
      j'.upper.first_number = j.upper.first_number ∧
      j'.upper.second_number = j.upper.second_number ∧
      j'.upper.turn = j.upper.turn := by
  unfold StackGlue.ifaceArrive layer.Chain.Insts.Fictionet_coreLayerTakes.arrive at step
  obtain ⟨⟨a, low1, up1⟩, hthrough, hret⟩ := Library.bind_ok_inv step
  cases Library.ok_inj hret
  unfold layer.arrive_through at hthrough
  obtain ⟨⟨la, n1⟩, hnet, hthrough⟩ := Library.bind_ok_inv hthrough
  have hnp : n1.pending = j.lower.pending := network_arrive_keeps_pending hnet
  cases la with
  | Done =>
    obtain ⟨u1, hunb, hret2⟩ := Library.bind_ok_inv hthrough
    cases Library.ok_inj hret2
    obtain ⟨h1, h2, h3⟩ := pair_unblocked_keeps_control tcpMem udpMem hunb
    exact ⟨hnp, rfl, h1, h2, h3⟩
  | Refused _ =>
    cases Library.ok_inj hthrough
    exact ⟨hnp, rfl, rfl, rfl, rfl⟩
  | Up handed =>
    unfold layer.up_through at hthrough
    obtain ⟨⟨ua, u1⟩, harr, hthrough⟩ := Library.bind_ok_inv hthrough
    obtain ⟨h1, h2, h3⟩ := pair_arrive_keeps_control tcpMem udpMem harr
    obtain ⟨⟨n2, _⟩, href, htch⟩ := Library.bind_ok_inv hthrough
    have hnp2 : n2.pending = n1.pending := by
      cases ua with
      | Done | Up _ | Held => cases Library.ok_inj href; rfl
      | Refused why =>
        obtain ⟨n3, hnr, hret3⟩ := Library.bind_ok_inv href
        cases Library.ok_inj hret3
        exact network_refused_keeps_pending hnr
    obtain ⟨⟨n3, u3⟩, htch1, hret4⟩ := Library.bind_ok_inv htch
    cases Library.ok_inj hret4
    obtain ⟨hnp3, hf, hs, ht⟩ := teach_keeps_control tcpMem udpMem htch1
    exact ⟨hnp3.trans (hnp2.trans hnp), rfl, hf.trans h1, hs.trans h2, ht.trans h3⟩
  | Held =>
    obtain ⟨⟨n2, u2⟩, hheld, hret2⟩ := Library.bind_ok_inv hthrough
    cases Library.ok_inj hret2
    unfold layer.held_through at hheld
    obtain ⟨o, -, hheld⟩ := Library.bind_ok_inv hheld
    obtain ⟨⟨u1, ref⟩, hstep, hheld⟩ := Library.bind_ok_inv hheld
    have hu1 : u1.first_number = j.upper.first_number ∧
        u1.second_number = j.upper.second_number ∧ u1.turn = j.upper.turn := by
      cases o with
      | none => cases Library.ok_inj hstep; exact ⟨rfl, rfl, rfl⟩
      | some record =>
        obtain ⟨⟨ua, u0⟩, harr, hstep⟩ := Library.bind_ok_inv hstep
        obtain ⟨h1, h2, h3⟩ := pair_arrive_keeps_control tcpMem udpMem harr
        cases ua with
        | Done | Up _ => cases Library.ok_inj hstep; exact ⟨h1, h2, h3⟩
        | Held =>
          obtain ⟨u3, hrel, hret3⟩ := Library.bind_ok_inv hstep
          cases Library.ok_inj hret3
          obtain ⟨r1, r2, r3⟩ := pair_release_keeps_control tcpMem udpMem hrel
          exact ⟨r1.trans h1, r2.trans h2, r3.trans h3⟩
        | Refused _ =>
          obtain ⟨_, -, hret3⟩ := Library.bind_ok_inv hstep
          cases Library.ok_inj hret3
          exact ⟨h1, h2, h3⟩
    obtain ⟨⟨n3, u3⟩, htch, hrel⟩ := Library.bind_ok_inv hheld
    obtain ⟨hnp3, hf, hs, ht⟩ := teach_keeps_control tcpMem udpMem htch
    obtain ⟨n4, hnr, hret4⟩ := Library.bind_ok_inv hrel
    cases Library.ok_inj hret4
    exact ⟨(network_release_keeps_pending hnr).trans (hnp3.trans hnp), rfl,
      hf.trans hu1.1, hs.trans hu1.2.1, ht.trans hu1.2.2⟩

/-! ## Non-error arrival preserves both `too_big` lesson slots -/

private theorem udp_queue_arrival_keeps_too_big
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
    {at_ : Usize} {d : fictionet_interface_datagrams.Datagram (Slice U8)}
    {octets : Slice U8} {p : addresses.Address × addresses.Address}
    {source_port : U16} {specific1 : Option addresses.Address}
    (run : UdpEffect.QueueArrivalRun udpMem u at_ d octets p source_port specific1 u') :
    u'.too_big = u.too_big := by
  cases run <;> rfl

/-- Any non-error record arriving at UDP leaves `too_big` unchanged. -/
theorem udp_arrive_non_error_keeps_too_big
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
    {now : U64} {record : StackDriven.IpUp} {answer : _}
    (nonError : is_error record = ok false)
    (arrived : (StackDriven.udpTakes udpMem).arrive u now record = ok (answer, u')) :
    u'.too_big = u.too_big := by
  dsimp only [StackDriven.udpTakes,
    fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple] at arrived
  cases UdpEffect.arrive_to_run arrived with
  | probe_due => rfl
  | error => simp [is_error] at nonError
  | transport takeRun =>
    cases takeRun with
    | bad_header | bad_checksum | bad_source | unmatched_silent | unmatched_refused => rfl
    | matched _ _ _ qrun => exact udp_queue_arrival_keeps_too_big udpMem qrun
    | acquiring_branch _ acqRun =>
      cases acqRun with
      | bad_header | bad_checksum | bad_source | unmatched => rfl
      | matched _ _ _ qrun =>
        cases qrun with
        | mk _ qr => exact udp_queue_arrival_keeps_too_big udpMem qr

/-- Any non-error record arriving at TCP leaves `too_big` unchanged. -/
theorem tcp_arrive_non_error_keeps_too_big
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    {t t' : fictionet_layer_tcp.Tcp TM B Runs Rows Owed}
    {now : U64} {record : StackDriven.IpUp} {answer : _}
    (nonError : is_error record = ok false)
    (arrived : (fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple
      tcpMem).arrive t now record = ok (answer, t')) :
    t'.too_big = t.too_big := by
  cases record with
  | Upward up =>
    cases up with
    | Transport _ _ => exact TcpEffect.PathLesson.arrives_transport_keeps_lesson tcpMem arrived
    | Error _ _ => simp [is_error] at nonError
  | ProbeDue _ _ =>
    dsimp only [fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple] at arrived
    rw [TcpEffect.Tcp.takes_arrive_eq, TcpEffect.Tcp.arrive_slow_eq] at arrived
    obtain ⟨⟨_, _⟩, clock, hret⟩ := Library.bind_ok_inv arrived
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj hret
    exact TcpEffect.PathLesson.step_clock_keeps_lesson tcpMem clock

/-- Any non-error record arriving at the transport pair leaves both `too_big`
lesson slots unchanged (discharging `ordinary` from pre-arrival quietness). -/
theorem pair_arrive_non_error_keeps_too_big
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {pair pair' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64} {record : StackDriven.IpUp} {answer : _}
    (nonError : is_error record = ok false)
    (arrived : (transportsTakes tcpMem udpMem).arrive pair now record = ok (answer, pair')) :
    pair'.first.too_big = pair.first.too_big ∧ pair'.second.too_big = pair.second.too_big := by
  unfold transportsTakes at arrived
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither] at arrived
  unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive at arrived
  obtain ⟨_, -, arrived⟩ := Library.bind_ok_inv arrived
  split at arrived
  · obtain ⟨⟨a, t'⟩, htcp, hret⟩ := Library.bind_ok_inv arrived
    have ht := tcp_arrive_non_error_keeps_too_big tcpMem nonError htcp
    cases a <;> (cases Library.ok_inj hret; exact ⟨ht, rfl⟩)
  · split at arrived
    · obtain ⟨⟨a, u'⟩, hudp, hret⟩ := Library.bind_ok_inv arrived
      have hu := udp_arrive_non_error_keeps_too_big udpMem nonError hudp
      cases a <;> (cases Library.ok_inj hret; exact ⟨rfl, hu⟩)
    · cases Library.ok_inj arrived
      exact ⟨rfl, rfl⟩

/-! ## Inductive preservation of `too_big = none` across every `ifaceArrive` -/

private theorem tcp_unblocked_keeps_too_big
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    {t t' : fictionet_layer_tcp.Tcp TM B Runs Rows Owed}
    (run : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      tcpMem t = ok t') :
    t'.too_big = t.too_big := by
  unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at run
  split at run
  · unfold fictionet_layer_tcp.Tcp.clear_deferred at run
    simp only [lift, Std.bind_ok] at run
    split at run
    · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
      cases Library.ok_inj run
      rfl
    · cases Library.ok_inj run
      rfl
  · cases Library.ok_inj run
    rfl

private theorem udp_unblocked_keeps_too_big
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {u u' : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses}
    (run : fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked
      udpMem u = ok u') :
    u'.too_big = u.too_big := by
  unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unblocked at run
  split at run
  · unfold fictionet_layer_udp.Udp.clear_deferred at run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    rfl
  · cases Library.ok_inj run
    rfl

private theorem pair_unblocked_keeps_too_big
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {p p' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    (run : (transportsTakes tcpMem udpMem).LayerInst.unblocked p = ok p') :
    p'.first.too_big = p.first.too_big ∧ p'.second.too_big = p.second.too_big := by
  unfold transportsTakes at run
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable] at run
  unfold layer.Pair.Insts.Fictionet_coreLayerLayerEitherClause2_Clause0_RequestedClause2_Clause0_Unsendable.unblocked at run
  obtain ⟨t1, ht, run⟩ := Library.bind_ok_inv run
  obtain ⟨u1, hu, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  exact ⟨tcp_unblocked_keeps_too_big tcpMem ht, udp_unblocked_keeps_too_big udpMem hu⟩

private theorem pair_release_keeps_too_big
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {p p' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64} {refused : _}
    (run : (transportsTakes tcpMem udpMem).HoldsInst.release p now refused = ok p') :
    p'.first.too_big = p.first.too_big ∧ p'.second.too_big = p.second.too_big := by
  unfold transportsTakes at run
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither,
    layer.Pair.Insts.Fictionet_coreLayerHoldsEither] at run
  unfold layer.Pair.Insts.Fictionet_coreLayerHoldsEither.release at run
  cases h : p.holder <;> rw [h] at run
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨t1, ht, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    dsimp only [fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple,
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerHoldsTuple,
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerHoldsTuple.release] at ht
    cases Library.ok_inj ht
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    obtain ⟨u1, hu, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    dsimp only [fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple,
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerHoldsTuple,
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerHoldsTuple.release] at hu
    cases Library.ok_inj hu
    exact ⟨rfl, rfl⟩

private theorem pair_arrive_keeps_one_too_big_none
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {p p' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64} {record : StackDriven.IpUp} {answer : _}
    (quiet : p.first.too_big = none ∧ p.second.too_big = none)
    (arrived : (transportsTakes tcpMem udpMem).arrive p now record = ok (answer, p')) :
    p'.first.too_big = none ∨ p'.second.too_big = none := by
  unfold transportsTakes at arrived
  dsimp only [layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither] at arrived
  unfold layer.Pair.Insts.Fictionet_coreLayerTakesAClause2_BelowEitherPairRefusalEitherEitherClause2_Clause0_RequestedClause2_Clause0_UnsendableEither.arrive at arrived
  obtain ⟨_, -, arrived⟩ := Library.bind_ok_inv arrived
  split at arrived
  · obtain ⟨⟨a, _⟩, -, arrived⟩ := Library.bind_ok_inv arrived
    cases a <;> (cases Library.ok_inj arrived; exact Or.inr quiet.2)
  · split at arrived
    · obtain ⟨⟨a, _⟩, -, arrived⟩ := Library.bind_ok_inv arrived
      cases a <;> (cases Library.ok_inj arrived; exact Or.inl quiet.1)
    · cases Library.ok_inj arrived
      exact Or.inl quiet.1

private theorem teach_clears_when_one_none
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {n n' : Network R MB}
    {p p' : TransportPair TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64}
    (oneNone : p.first.too_big = none ∨ p.second.too_big = none)
    (run : layer.teach (transportsLearns tcpMem udpMem) (networkTold R MB) n p now = ok (n', p')) :
    p'.first.too_big = none ∧ p'.second.too_big = none := by
  unfold layer.teach at run
  obtain ⟨⟨lesson, p1⟩, hlearn, run⟩ := Library.bind_ok_inv run
  have hclear : p1.first.too_big = none ∧ p1.second.too_big = none := by
    unfold transportsLearns at hlearn
    dsimp only [layer.Pair.Insts.Fictionet_coreLayerLearns] at hlearn
    unfold layer.Pair.Insts.Fictionet_coreLayerLearns.learned at hlearn
    dsimp only [fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLearnsTooBig,
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLearnsTooBig.learned,
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLearnsTooBig,
      fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLearnsTooBig.learned] at hlearn
    rw [Std.bind_ok] at hlearn
    cases hf : p.first.too_big with
    | some tb =>
      rw [hf] at hlearn
      cases Library.ok_inj hlearn
      rcases oneNone with h1 | h2
      · rw [hf] at h1; cases h1
      · exact ⟨rfl, h2⟩
    | none =>
      rw [hf] at hlearn
      simp only [Std.bind_ok, uncurry_apply_pair] at hlearn
      cases Library.ok_inj hlearn
      exact ⟨rfl, rfl⟩
  cases lesson with
  | none =>
    cases Library.ok_inj run
    exact hclear
  | some tb =>
    obtain ⟨_, -, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact hclear

/-- Every `ifaceArrive` step preserves `too_big = none` on both transports
inductively, including across ICMP Packet Too Big / error frames (where `teach`
drains the single transport's lesson slot right away) and non-error frames. -/
theorem ifaceArrive_preserves_too_big_none
    (tcpMem : fictionet_layer_tcp.memory.Memory TM B Runs Rows Owed)
    (udpMem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    {j j' : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses}
    {now : U64} {frame : Slice U8} {answer : _}
    (quiet : j.upper.first.too_big = none ∧ j.upper.second.too_big = none)
    (step : StackGlue.ifaceArrive tcpMem udpMem R MB j now { bytes := frame } = ok (answer, j')) :
    j'.upper.first.too_big = none ∧ j'.upper.second.too_big = none := by
  unfold StackGlue.ifaceArrive layer.Chain.Insts.Fictionet_coreLayerTakes.arrive at step
  obtain ⟨⟨a, low1, up1⟩, hthrough, hret⟩ := Library.bind_ok_inv step
  cases Library.ok_inj hret
  unfold layer.arrive_through at hthrough
  obtain ⟨⟨la, n1⟩, -, hthrough⟩ := Library.bind_ok_inv hthrough
  cases la with
  | Done =>
    obtain ⟨u1, hunb, hret2⟩ := Library.bind_ok_inv hthrough
    cases Library.ok_inj hret2
    obtain ⟨h1, h2⟩ := pair_unblocked_keeps_too_big tcpMem udpMem hunb
    exact ⟨h1.trans quiet.1, h2.trans quiet.2⟩
  | Refused _ =>
    cases Library.ok_inj hthrough
    exact quiet
  | Up handed =>
    unfold layer.up_through at hthrough
    obtain ⟨⟨ua, u1⟩, harr, hthrough⟩ := Library.bind_ok_inv hthrough
    have oneNone := pair_arrive_keeps_one_too_big_none tcpMem udpMem quiet harr
    obtain ⟨⟨n2, _⟩, -, htch⟩ := Library.bind_ok_inv hthrough
    obtain ⟨⟨n3, u3⟩, htch1, hret4⟩ := Library.bind_ok_inv htch
    cases Library.ok_inj hret4
    exact teach_clears_when_one_none tcpMem udpMem oneNone htch1
  | Held =>
    obtain ⟨⟨n2, u2⟩, hheld, hret2⟩ := Library.bind_ok_inv hthrough
    cases Library.ok_inj hret2
    unfold layer.held_through at hheld
    obtain ⟨o, -, hheld⟩ := Library.bind_ok_inv hheld
    obtain ⟨⟨u1, ref⟩, hstep, hheld⟩ := Library.bind_ok_inv hheld
    have oneNone : u1.first.too_big = none ∨ u1.second.too_big = none := by
      cases o with
      | none =>
        cases Library.ok_inj hstep
        exact Or.inl quiet.1
      | some record =>
        obtain ⟨⟨ua, u0⟩, harr, hstep⟩ := Library.bind_ok_inv hstep
        have h0 := pair_arrive_keeps_one_too_big_none tcpMem udpMem quiet harr
        cases ua with
        | Done | Up _ =>
          cases Library.ok_inj hstep
          exact h0
        | Held =>
          obtain ⟨u3, hrel, hret3⟩ := Library.bind_ok_inv hstep
          cases Library.ok_inj hret3
          obtain ⟨r1, r2⟩ := pair_release_keeps_too_big tcpMem udpMem hrel
          rcases h0 with h1 | h2
          · exact Or.inl (r1.trans h1)
          · exact Or.inr (r2.trans h2)
        | Refused _ =>
          obtain ⟨_, -, hret3⟩ := Library.bind_ok_inv hstep
          cases Library.ok_inj hret3
          exact h0
    obtain ⟨⟨n3, u3⟩, htch, hrel⟩ := Library.bind_ok_inv hheld
    have hclear := teach_clears_when_one_none tcpMem udpMem oneNone htch
    obtain ⟨n4, -, hret4⟩ := Library.bind_ok_inv hrel
    cases Library.ok_inj hret4
    exact hclear

#print axioms ifaceArrive_control_eq
#print axioms pair_arrive_non_error_keeps_too_big
#print axioms ifaceArrive_preserves_too_big_none

end StackGlue.Poll
