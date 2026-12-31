import TcpLayer.Inv.TopInv.FirstValues
import TcpLayer.Lemmas.Close.Call.CloseRequestedOfCloseCall
import TcpLayer.Lemmas.HandshakeStays.HardIcmp
import TcpLayer.Lemmas.ReceiveGives.BeforeOpen

/-! # A connection its user closed does not go back to LISTEN

`not_listen_of_close`: after a CLOSE in SYN-RECEIVED the user has let the connection go, and what ends it there ends it
for good (`relistens`, `HardIcmpCloseOk`; RFC 9293 3.10.4, 3.10.7.4). Only a connection that a SYN reopened in TIME-WAIT
goes back all the same (3.6.1). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerReceiveGives

set_option autoImplicit false

namespace TcpLayerHandshakeStays

variable {Secret M : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}

/-- The peer's SYN of a log that did not start reopened reopened nothing. -/
private theorem not_reopenedLog {cfgOf : Secret → LocalConfig} {net : Network} {a : Agreed} {tr : List (Entry M)}
    {offer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr false offer handedOff cookie) :
    reopenedLog (proj tr) = false := by
  suffices ∀ before after, tr = before ++ after → reopenedLog (proj before) = false from
    this tr [] (List.append_nil _).symm
  intro before
  induction before using List.reverseRecOn with
  | nil => intro _ _; rfl
  | append_singleton before e ih =>
    intro after split
    rw [List.append_assoc, List.singleton_append] at split
    have old := ih _ split
    rw [proj_append]
    unfold reopenedLog at old ⊢
    cases known : peerSyn (proj before) with
    | some r => rw [TcpLayerTopInv.peerSyn_append known]; rwa [known] at old
    | none =>
      have rule := trace.syn_requires_open (before, e) (split ▸ mem_prefixes_split before e after)
      have shape := trace.1 e (split ▸ List.mem_append_right _ List.mem_cons_self)
      unfold peerSyn rxs at known ⊢
      rw [List.filterMap_append, List.find?_append, known]
      cases e with
      | received x m =>
        by_cases syn : x.seg.isSyn = true ∧ x.d.action = .process
        · have := (rule.2 (by unfold peerSyn rxs; rw [known]; rfl) syn.1 syn.2).2
          simp [proj, Entry.event?, Event.rx?, syn, this]
        · simp [proj, Entry.event?, Event.rx?]; grind
      | wire w => cases w <;> first | exact shape.elim | rfl
      | user _ call => cases call <;> rfl
      | _ => rfl

theorem not_listen_of_close {cookies : Option Cookie.Tag} {log : List (HostEv M)} {cs : Nat → List (Inc M)}
    (reads : HostReads cfgOf secret tolPpm cfg log cs cookies) {nm : Nat} (named : nm ∈ names log)
    (clean : AllListenStartClean (cs nm)) {z : Inc M} (inside : z ∈ cs nm) (start : z.start.isReopened = false)
    (closed : (entries z.log).any Entry.closeCall = true) : nextStart z.toConn ≠ .listen := fun next => by
  obtain ⟨_, _, _, trace⟩ := (reads.1 nm named).2.2.2.2.2.2.2.2 z inside
  rw [start] at trace
  obtain ⟨q, e, split, -, same, back⟩ := listens_end trace.valid_trace next
  have asked := same.symm.trans (TcpLayerCloseRequested.closeRequestedIn_of_closeCall _ closed)
  rcases back with back | ⟨⟨t, rfl⟩, -⟩
  · have none_ := not_reopenedLog trace
    have reopened : reopenedLog q = true := by simp_all [relistens]
    unfold reopenedLog at reopened none_
    cases known : peerSyn q with
    | none => rw [known] at reopened; cases reopened
    | some r =>
      rw [show proj (entries z.log) = _ from split, TcpLayerTopInv.peerSyn_append known, ← known, reopened] at none_
      cases none_
  · rw [(quoted_of_hardIcmp reads named inside split clean).2] at asked
    cases asked

end TcpLayerHandshakeStays
