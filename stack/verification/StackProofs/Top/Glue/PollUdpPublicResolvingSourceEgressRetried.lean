import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressHistory
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressUnsent
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceEgressLater

/-! # A native `udp_step` that answered `.Retry`, on the history of every public SEND -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "UdpState" => Udp UM U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- The calls after the answer, when a lookup is named only for an IPv6 SEND. -/
theorem publicSource_retried_of_udp_calls (storage : UdpStorageLaws (udpMemOf udp))
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {history : PublicSourceHistory} {set set' : Sockets}
    {ready : UdpState} {now : U64} {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {answer : TransportRetryAnswer}
    (calls : UdpRetryCalls (udpMemOf udp) now set.udp.udp ready set'.udp.udp unit answer)
    (v6 : ∀ hop, answer = .later (some hop) → ∃ address, unit.requested.destination = .V6 address)
    (initial : history.OnRows udp c₀ facts₀ n set) :
    PublicSourceRetried udp c₀ facts₀ n now history set set' ready unit answer ∧
      set'.udp.udp.send_error = answer.owes := by
  obtain ⟨logged, retained, inside, free, q, tagged, st, ⟨e, taken, asked, _⟩ |
    ⟨earlier, packet, later, src, addrs, sent, selected, destination, taken⟩⟩ := initial.prepared storage calls.prepared
  · obtain ⟨_, _, sock, _, _, m, rest, _, _, rfl, _, read, view, _⟩ := retained.ready
    have live : sock.tx.len ≠ 0#usize := fun empty => by
      have := view.len; rw [empty] at this; simp at this
    cases calls with
    | @later marked token _ recorded deferred =>
      cases token with
      | none =>
        obtain rfl := Library.ok_inj recorded
        obtain ⟨put, error, next⟩ := st.deferred storage inside read deferred
        refine ⟨.entry taken put (PublicSourceHistory.extended_quiet ?_ ?_ (logged.settled.more []) next),
          error.trans free⟩ <;> cases e <;> rfl
      | some hop =>
        obtain ⟨address, family⟩ := v6 hop rfl
        have isV6 : e.occ.isV6 := e.isV6_remote.mpr ⟨address, asked.destination.symm.trans family⟩
        obtain ⟨written, waits⟩ :=
          st.waits_entry storage taken.queued taken.head taken.chosen isV6 read live recorded
        have chosen : marked.chosen = ready.chosen := by rw [written.fields]
        have readM := written.written
        rw [← chosen] at readM
        obtain ⟨put, error, next⟩ := waits.deferred storage (by rw [chosen]; exact inside) readM deferred
        have started := logged.settled.waits (List.mem_map_of_mem taken.queued) (by simpa using taken.head)
          (e.sendSource set.udp.udp) hop
        rw [e.settled_slot, e.settled_occ] at started
        refine ⟨.entry taken (.after_waiting written put) (PublicSourceHistory.extended_quiet
          (waits := [.waits e.occ (e.sendSource set.udp.udp) hop]) ?_ ?_ started next),
          (error.trans (by rw [written.fields])).trans free⟩ <;> cases e <;> rfl
    | @never why _ unsent =>
      obtain ⟨rows, next⟩ := st.unsent_entry (now := now) storage taken.queued taken.head taken.chosen retained unsent
      refine ⟨.entry taken rows (PublicSourceHistory.extended_quiet ?_ ?_ ((logged.settled.left _).more []) next),
        by rw [rows.frame]; rfl⟩ <;> cases e <;> rfl
  · obtain ⟨sock, _, _, _, _, read, _⟩ := selected.entry
    cases calls with
    | @later marked token _ recorded deferred =>
      cases token with
      | none =>
        obtain rfl := Library.ok_inj recorded
        obtain ⟨put, error, next⟩ := st.deferred storage inside read deferred
        have told := next.told_deferred now
        rw [← List.append_nil history.ordinary] at told
        exact ⟨.ordinary taken put (PublicSourceHistory.extended (items := [.deferred (callTime now)])
          (publicLayerLog_model _).1 (publicLayerLog_model _).2 (logged.settled.more []) told), error.trans free⟩
      | some hop =>
        obtain ⟨address, family⟩ := v6 hop rfl
        obtain ⟨⟨_, written⟩, waits⟩ := st.waits_ordinary storage free inside taken.ordinary selected
          (by rw [destination, family]; rfl) recorded
        have chosen : marked.chosen = ready.chosen := by rw [written.fields]
        have readM := written.written
        rw [← chosen] at readM
        obtain ⟨put, error, next⟩ := waits.deferred storage (by rw [chosen]; exact inside) readM deferred
        have told := next.told_deferred now
        rw [List.append_assoc] at told
        exact ⟨.ordinary taken (.after_waiting written put) (PublicSourceHistory.extended
          (items := [.waiting hop.val, .deferred (callTime now)])
          (publicLayerLog_model _).1 (publicLayerLog_model _).2 (logged.settled.more []) told),
          (error.trans (by rw [written.fields])).trans free⟩
    | @never why _ unsent =>
      obtain ⟨rows, next⟩ := st.unsent_ordinary (now := now) storage sendFacts taken.ordinary retained selected unsent
      have left := logged.settled.left ready.chosen
      rw [ColdWildcardLookups.set_idle taken.idle] at left
      exact ⟨.ordinary taken rows (PublicSourceHistory.extended
        (items := [.down (.request unit.requested), .unsent why]) (publicLayerLog_model _).1
        (publicLayerLog_model _).2 (left.more []) next), by rw [rows.frame]; rfl⟩

/-- A lookup is named only for an IPv6 SEND. -/
theorem TransportRetryCrossed.token_v6 {isIp : Bool} {s s' : Stack R MB}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} {answer : TransportRetryAnswer}
    {linkCrossed : List PollLinkEv} {ipCrossed : List IpLayerTop.IpEv}
    (crossed : TransportRetryCrossed isIp s s' rq answer linkCrossed ipCrossed) (hop : U64)
    (named : answer = .later (some hop)) : ∃ address, rq.destination = .V6 address := by
  subst named
  obtain ⟨_, _, _, hd, _, _, _, header, next, _⟩ := crossed.token_names_next_hop
  cases family : rq.destination with
  | V6 address => exact ⟨address, rfl⟩
  | V4 _ =>
    obtain ⟨_, v4⟩ := ip_ready_v4_next_hop family header
    rw [next] at v4; cases v4

/-- Every native `udp_step` that answered `.Retry`, for the calls it made. -/
theorem publicSource_retried_of_calls (storage : UdpStorageLaws (udpMemOf udp))
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {isIp : Bool}
    {s s' : Stack R MB} {set set' : Sockets} {history : PublicSourceHistory} {ready : UdpState} {now : U64}
    {unit : layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {answer : TransportRetryAnswer}
    {linkCrossed : List PollLinkEv} {ipCrossed : List IpLayerTop.IpEv}
    (calls : UdpRetryCalls (udpMemOf udp) now set.udp.udp ready set'.udp.udp unit answer)
    (crossed : TransportRetryCrossed isIp s s' unit.requested answer linkCrossed ipCrossed)
    (initial : history.OnRows udp c₀ facts₀ n set) :
    PublicSourceRetried udp c₀ facts₀ n now history set set' ready unit answer ∧
      set'.udp.udp.send_error = answer.owes :=
  publicSource_retried_of_udp_calls storage sendFacts calls crossed.token_v6 initial

#print axioms publicSource_retried_of_udp_calls
#print axioms publicSource_retried_of_calls

end StackGlue.Poll
