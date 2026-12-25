import StackProofs.Top.Accept.AddressesShown
import StackProofs.Top.Accept.DialsHeard
import StackProofs.Top.Accept.FirstFrame
import StackProofs.Top.Accept.PolledRecords
import StackProofs.Top.Accept.ResetFrame
import StackProofs.Top.Accept.TcpFrame
import TcpLayer.Top.Calls.ResetCloses

/-! # The reset that comes first since a dial, in a poll

`StandsWith.reset_polled`: after a poll whose first frame resets a dial that no frame came for before, TCP's record has
the end of the dial's connection. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip IpLayerHost IpLayerTop
open TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopJoin (project)
open StackGlue.Poll

set_option autoImplicit false

namespace StackAccept

variable {p : PublicProfile}

/-- The host that a poll routes for before its first frame holds the addresses that the interface shows. -/
theorem Unread.nets {start s : p.State} {m next : PublicModel p} (unread : Unread start m s next) :
    netsOf (ipAdmissionView s.ifaceState.stack.ip.host).addresses4 = heldBy start.ifaceState.cx.addressing false := by
  have held := unread.reached.lower.held
  have addresses := held.addrs4
  rw [← held.addressing_of_clear unread.applied, unread.context] at addresses
  exact congrArg netsOf addresses

/-- **The reset closes the connection**, where TCP's record has the OPEN and the SYN, and nothing from the peer. -/
theorem reset_closes_at {state : p.State} {m : PublicModel p} (reached : PublicReached p state m)
    (synced : PublicSynced p state m)
    (bare : state.ifaceState.stack.link.medium = .Ip) {frame : Slice U8}
    (fits : frame.length ≤ state.ifaceState.stack.link.receive_limit.val)
    (plain : TakenPacket (netsOf (ipAdmissionView state.ifaceState.stack.ip.host).addresses4) frame.val)
    {stack : Stack p.R p.MB} {set : p.Sockets}
    (run : Stack.deliver_frame (socketUpper p.tcp p.udp) state.ifaceState.stack state.sockets frame = ok (stack, set))
    {nm : fictionet_interface_streams.tcp.TcpName} {flow : Flow} {past later : List TcpLayerTopJoin.TcpSettleEv}
    (split : m.tcpLog = past ++ later) (dialled : TcpTop.OpenQuiet past nm flow.pair)
    (unheard : (subLog (tcpNameId nm) (toHostLog (project m.tcpLog))).countP (Heard ·.ev) = 0) {y tx more}
    (went : .conn (tcpNameId nm) y ∈ toHostLog (project m.tcpLog)) (sent : y.ev = .entry (.sent tx more))
    (syn : tx.seg.header.flags.syn = true) (resets : ResetsSyn flow tx.seg.header.seq.toNat frame.val) :
    TcpTop.NameClosed p.tcp.fictionet_layer_tcpmemoryMemoryInst set.tcp.host nm := by
  obtain ⟨b, a, x, takes, evidence, bytes, alone, valid, reads⟩ :=
    frame_to_tcp reached bare fits plain resets.1.2.2.2.2.2.2.2.1 run
  obtain ⟨_, _, _, _, opened⟩ := dialled.opened
  obtain ⟨rst, ack, noSyn, acks⟩ := reset_header resets
  obtain ⟨none_, accept⟩ := intact_received resets.1 resets.2.1
  have same : tcpAtMtu state.sockets.tcp.host m.base.mtu = state.sockets.tcp.host := by
    unfold tcpAtMtu; rw [← synced.1]
  rw [← bytes] at rst ack noSyn acks none_ accept
  refine TcpTop.reset_closes (same ▸ reached.tcp.1) (evidence _) takes
    (by rw [split, TcpLayerTopJoin.project_append, toHostLog_append]; exact List.mem_append_left _ opened)
    (fun x inside r m is => ?_) reads (by rw [bytes]; exact intact_pair resets.1) (by rw [bytes]; rfl) accept none_
    (fun a header there source => ?_) (TcpTop.mem_subLog_of_entry went) sent syn rst ack noSyn (acks.trans (by simp))
  · exact List.countP_eq_zero.mp unheard x inside (by simp [is, Heard])
  · simp [TcpProtoSpec.Lookup.discardsIngress, TcpProtoSpec.discardsBroadcast, TcpProtoSpec.discardsSyn, header, there,
      alone, noSyn]

variable {before after : p.State} {call : PublicCall p before after} {s : Settings} {n : Nat}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {items : List UdpItem} {g : Program} {r : Records}
  {step : Step}

/-- A finished poll leaves the context of the interface. -/
private theorem polled_context (call : PublicCall p before after) (finished : FinishesPoll (shownBy call)) :
    after.ifaceState.cx = before.ifaceState.cx := by
  have kept := call.context_kept
  cases call <;> first | exact kept | cases finished

/-- **After a poll whose first frame resets a dial**, for which none came before, the connection of the dial is over. -/
theorem StandsWith.reset_polled (stands : StandsWith codeOffsets s n before m g r) (dials : DialsKept s g r)
    (syns : DialSyns s.medium g r) (heard : DialsHeard g r) (finished : FinishesPoll (shownBy call))
    (valid : call.Valid p m next seen) (reached : PublicReached p after next) (ran : RunStepOf call step)
    (read : UdpItemsOf (PublicObservation.udps seen) items)
    (single : ∀ d ∈ g.dials, ∀ x ∈ g.sent.drop d.sent, ∀ seq, CarriesSyn s.medium x.2 d.toFlow seq →
      isV6 d.remote.address = false →
      valueOf d.remote.address / 2 ^ 24 ≠ 127 ∧ valueOf d.remote.address / 2 ^ 28 ≠ 14 ∧
        valueOf d.remote.address ≠ 2 ^ 32 - 1)
    {d : Dial} (dialled : d ∈ g.dials) (came : ResetCame s g step d) :
    ConnectionNow codeOffsets s (r.and (recordsSeen seen items)) d.nm fun _ log => OverAs .reset log := by
  have isPoll := finished.polls
  have has := (dials.each d dialled).nm
  obtain ⟨past, later, split, quiet, -⟩ := syns d dialled
  have named : tcpNameId d.nm ∈ TcpProtoSpec.HostForm.names (toHostLog (project r.tcpLog)) := by
    obtain ⟨_, _, _, _, opened⟩ := quiet.opened
    rw [split, TcpLayerTopJoin.project_append, toHostLog_append]
    exact mem_names_of_conn_mem (List.mem_append_left _ opened)
  have rel := tcpRel_of_reached stands.reached stands.records stands.holds
  suffices closed : ∃ (table : p.TcpTable) (reads : U64), TcpTablePolled p.tcp p.udp reads table after.sockets ∧
      TcpTop.NameClosed p.tcp.fictionet_layer_tcpmemoryMemoryInst table.host d.nm by
    obtain ⟨_, _, moved, closed⟩ := closed
    exact connectionNow_of_log ((TcpTop.unheld_connectionLog (tcpRel_of_reached reached (stands.records.step valid read)
      (stands.holds.follows valid.follows)) (named_after rfl named)
      ((stands.name_since isPoll has moved).closed closed)).mono
      fun _ _ => Or.inl)
  obtain ⟨ip, takes, none_, _, seq, _, frame, more, ⟨_, inside, carries, -⟩, brought, fits, resets⟩ := came
  rcases syns.on_record rel d dialled _ inside seq carries with ⟨y, tx, _, entry, sent, syn, rfl⟩ | over
  · obtain ⟨frame, rfl, mid, next, stack, set, first⟩ := first_frame_read stands.reached ran finished brought
    obtain ⟨unread, synced, delivered, reads, moved⟩ := first
    obtain ⟨others, follows, silent⟩ := unread.follows
    refine ⟨_, reads, moved, reset_closes_at unread.reached synced ?_ ?_ ?_ delivered (past := past)
      (later := later ++ PublicObservation.tcpSteps others) ?_ quiet ?_ ?_ sent syn resets⟩
    · rw [unread.reached.lower.medium, follows.base, ← stands.holds.medium, ip]
    · rw [unread.limit, ← stands.settings.limit]
      exact fits.trans (Nat.min_le_left ..)
    · rw [unread.nets, ← polled_context call finished, ← ran.shown.addressing_eq]
      exact intact_taken resets.1 takes (single d dialled _ inside _ carries resets.1.2.1)
    · rw [follows.tcpLog, ← stands.records.tcpLog, split, List.append_assoc]
    · have before := heard d dialled
      have during := heard_le_frames stands.reached unread.reached follows (tcpNameId d.nm)
      have since := congrArg List.length none_
      rw [List.length_drop, List.length_nil] at since
      rw [silent, List.length_nil] at during
      rw [recordOf, stands.records.tcpLog] at before
      rw [follows.tcpLog, TcpLayerTopJoin.project_append, TcpLayerTopJoin.subLog_hostLog_append, List.countP_append]
      omega
    · rw [follows.tcpLog, TcpLayerTopJoin.project_append, toHostLog_append, ← stands.records.tcpLog]
      exact List.mem_append_left _ entry
  · obtain ⟨_, moved⟩ := stands.reached.tcp_polled call isPoll
    obtain ⟨cs, c, clog, -, reads, now, -, over⟩ := over
    rw [tcpHost_code, codeOffsets_cookie] at reads
    have closed := TcpTop.NameClosed.of_reading rel reads now over
    exact ⟨_, _, moved, closed⟩

#print axioms reset_closes_at
#print axioms StandsWith.reset_polled

end StackAccept
