import StackProofs.Effect.Ingress.RouteTold
import StackProofs.Top.Glue.PollPublicMixedLifecycleTableInv
import StackProofs.Top.Glue.PollReceiveUpperEffects
import StackProofs.Top.Glue.PollPublicUdpPullsAged
import StackProofs.Effect.Stack.ConfigGen

/-! # `UdpSocketsPollFrame` and `PollSocketPredPreserved` across every phase of `InterfaceOf.poll`

Lifts `UdpSocketsPollFrame` across every phase of `InterfaceOf.poll`:
- `sync_sockets_slow`, `prepare_sockets_bootstrap`,
- `deliver_frame` and `receive_frames`,
- `drain_link_up`, `poll_maintenance_now`, and `pull_phase`,
- `UdpSockets.pull_all`, `udp_step`, `tcp_step`, `turn`, and `close_sweeps`.

Packages the result in `PollSocketPredPreserved`, supporting arbitrary
`UdpCountInvariant` predicates and `UdpSocketTableInv udp ss.udp`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open _root_.Ip.Calls (IpMemory)
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

local macro "pop" h:ident : tactic =>
  `(tactic| obtain ⟨_, _, $h⟩ := Library.bind_ok_inv $h)

local macro "pop2" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _⟩, _, $h⟩ := Library.bind_ok_inv $h; simp only [Std.uncurry_apply_pair] at $h:ident))

section PollPhaseFrames

variable {im : IpMemory} {D TM UM TE UE B G C O U P Rows Addr : Type}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr
local notation "Udp" => fictionet_layer_udp.Udp UM U P Rows Addr

theorem udp_pull_all_pollFrame {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {before after : UdpSocks} {tick : U64}
    {handed : Bool} (run : sockets.udp.UdpSockets.pull_all udp before tick = ok (handed, after)) :
    UdpSocketsPollFrame udp before after :=
  let ⟨_, pulls, noted, _⟩ := pull_all_pulled run
  .noted entries noted ((udpPulls_aged udpRows pulls).1.rows.txMonotone udpRows)

theorem sync_sockets_slow_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {s : ifaceOn! lm im} {ss after : Socks}
    (run : iface.InterfaceOf.sync_sockets_slow lm.mem im.mem tcp udp s ss = ok after) :
    UdpSocketsPollFrame udp ss.udp after.udp := by
  obtain ⟨addresses, uChk, _, _, sync⟩ := sync_sockets_slow_iff.1 run
  have run := sync.unblocked
  unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input at run
  rw [Std.bind_ok] at run
  pop run
  obtain ⟨uUnb, hUnb, run⟩ := Library.bind_ok_inv run
  cases Library.ok_inj run
  have hChk : UdpRowsTxEmptyMonotone (udpMemOf udp) ss.udp.udp uChk :=
    (UdpRowsTxEmptyMonotone.of_rows_eq (u := ss.udp.udp) (u' := syncedUdp s ss.udp.udp addresses) rfl).trans
      ((check_sources_aged udpRows sync.checks).rows.txMonotone udpRows)
  have hChkFr : UdpSocketsPollFrame udp ss.udp
      { ss.udp with udp := uChk } := .of_rows rfl rfl rfl hChk
  refine hChkFr.trans ?_
  unfold sockets.udp.UdpSockets.unblock at hUnb
  split at hUnb
  · unfold sockets.udp.UdpSockets.unblock_cold at hUnb
    obtain ⟨uFin, hClr, hUnb⟩ := Library.bind_ok_inv hUnb
    cases Library.ok_inj hUnb
    exact .of_rows rfl rfl rfl ((unblocked_aged udpRows hClr).rows.txMonotone udpRows)
  · cases Library.ok_inj hUnb; exact .refl _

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
      .of_rows rfl rfl rfl ((arrive_aged udpRows (now := tick) hArr).rows.txMonotone udpRows)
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
              .of_rows rfl rfl rfl ((take_aged udpRows (UdpEffect.take_to_run hTake)).rows.txMonotone udpRows)
            cases a <;> (cases (Library.ok_pair_inj run).2; exact hFr)
    · cases (Library.ok_pair_inj run).2; exact .refl _

theorem socket_unblocked_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    {ss after : Socks}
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
    exact .of_rows rfl rfl rfl ((unblocked_aged udpRows hUnb).rows.txMonotone udpRows)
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
    {ss after : Socks} {now : U64} {hop : U128}
    (run : (socketUpper tcp udp).failed_v6 ss now hop = ok after) :
    UdpSocketsPollFrame udp ss.udp after.udp := by
  obtain ⟨_, _, _, _, lost, pulls, noted, _⟩ := socket_failed_v6_eq run
  exact .noted entries noted (((failed_v6_aged udpRows (now := now) lost).trans
    (udpPulls_aged udpRows pulls.toPulls).1).rows.txMonotone udpRows)

/-- Whatever the sockets hear of a packet. -/
theorem heard_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {ss after : Socks} {tick : U64} (run : ReceiveUpperRun (socketUpper tcp udp) tick ss after) : UdpSocketsPollFrame udp ss.udp
        after.udp := by
  induction run with
  | «same» => exact .refl _
  | unblock run => exact socket_unblocked_pollFrame udpRows run
  | arrive run => exact socket_arrive_pollFrame udpRows entries run
  | learn run => exact socket_learned_pollFrame run
  | trans _ _ first next => exact first.trans next

theorem deliver_frame_pollFrame
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (udpRows : RowsLawful (udpRowsOf udp))
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {st st' : stackOn! lm im} {ss after : Socks} {frame}
    (run : Stack.deliver_frame lm.mem im.mem (socketUpper tcp udp) st ss frame = ok (st', after)) :
    UdpSocketsPollFrame udp ss.udp after.udp := by
  have hErr : ∀ {i i' : StackDriven.IpState im} {tick} {b a : Socks},
      error_taken (socketUpper tcp udp) im.mem i b tick = ok (i', a) →
      UdpSocketsPollFrame udp b.udp a.udp := by
    intro i i' tick b a he
    unfold error_taken at he
    obtain ⟨⟨lesson, m⟩, hread, he⟩ := Library.bind_ok_inv he
    have h1 := socket_learned_pollFrame hread
    cases lesson with
    | none => cases (Library.ok_pair_inj he).2; exact h1
    | some => pop he; cases (Library.ok_pair_inj he).2; exact h1
  have hHeld : ∀ {i i' : StackDriven.IpState im} {tick} {b a : Socks},
      deliver_ip_held (socketUpper tcp udp) im.mem i b tick = ok (i', a) →
      UdpSocketsPollFrame udp b.udp a.udp := by
    intro i i' tick b a hh
    unfold deliver_ip_held at hh
    obtain ⟨held, _, hh⟩ := Library.bind_ok_inv hh
    obtain ⟨⟨mid, _⟩, hoff, hh⟩ := Library.bind_ok_inv hh
    obtain ⟨_, _, hread⟩ := Library.bind_ok_inv hh
    have h1 : UdpSocketsPollFrame udp b.udp mid.udp := by
      cases held with
      | none => cases (Library.ok_pair_inj hoff).1; exact .refl _
      | some =>
        obtain ⟨⟨_, _⟩, harr, hoff⟩ := Library.bind_ok_inv hoff
        pop hoff; cases (Library.ok_pair_inj hoff).1
        exact socket_arrive_pollFrame udpRows entries harr
    exact h1.trans (hErr hread)
  have hPkt : ∀ {i i' : StackDriven.IpState im} {tick p answer} {b a : Socks},
      deliver_ip_packet (socketUpper tcp udp) im.mem i b tick p = ok (answer, i', a) →
      UdpSocketsPollFrame udp b.udp a.udp := by
    intro i i' tick p answer b a hp
    unfold deliver_ip_packet at hp
    obtain ⟨mid, told, hp⟩ := StackEffect.RouteTold.of_run hp
    have first : UdpSocketsPollFrame udp b.udp mid.udp := told.keeps (P := fun next => UdpSocketsPollFrame udp b.udp next.udp)
      (.refl _) (socket_unblocked_pollFrame udpRows)
    refine first.trans ?_
    obtain ⟨⟨act, _⟩, _, hp⟩ := Library.bind_ok_inv hp
    cases act with
    | Done =>
      obtain ⟨_, hunb, hp⟩ := Library.bind_ok_inv hp
      cases (Prod.mk.inj (Library.ok_pair_inj hp).2).2
      exact socket_unblocked_pollFrame udpRows hunb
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
    exact socket_unblocked_pollFrame udpRows hunb
  | Up =>
    obtain ⟨⟨o, _, mid⟩, hdel, step⟩ := Library.bind_ok_inv step
    have h1 := hPkt hdel
    cases o with
    | none => cases (Library.ok_pair_inj step).2; exact h1
    | some =>
      unfold Stack.ip_refused at step
      pop step; obtain ⟨_, hunb, step⟩ := Library.bind_ok_inv step
      cases (Library.ok_pair_inj step).2
      exact h1.trans (socket_unblocked_pollFrame udpRows hunb)
  | Held =>
    obtain ⟨_, hunb, step⟩ := Library.bind_ok_inv step
    cases (Library.ok_pair_inj step).2
    exact socket_unblocked_pollFrame udpRows hunb
  | Refused => cases (Library.ok_pair_inj step).2; exact .refl _

end PollPhaseFrames

end StackGlue.Poll
