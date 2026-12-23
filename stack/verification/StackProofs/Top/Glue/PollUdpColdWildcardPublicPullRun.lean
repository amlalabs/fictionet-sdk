import StackProofs.Top.Glue.PollUdpColdWildcardPullQuiet
import StackProofs.Top.Glue.PollEntryPrefixPullRuns
import StackProofs.Top.Glue.PollUdpRetainedBundlePull

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- The queued occurrence can survive any native pull or give one separate
wildcard refusal. Every later pull then uses the ordinary retained state. -/
inductive ColdWildcardPulledState (mem : memory.Memory UM U P Rows Addr)
    (cfg : Cfg) (facts : Udp.Host.Facts) (n : Usize)
    (occ : ColdWildcardOccurrence) (wcLog : List ColdWildcardEvent) :
    UdpState → List RetainedUdpEvent → List UdpPullHistoryItem → Bool → Prop where
  | queued {u l h q tagged pos phase}
      (state : ColdWildcardTableState mem cfg facts n u l h q tagged occ pos phase wcLog)
      (phaseReady : phase = .unchecked ∨ phase = .syncedHeld)
      (idle : u.send_error = none) :
      ColdWildcardPulledState mem cfg facts n occ wcLog u l h false
  | refused {u l h q tagged}
      (state : RetainedUdpBundleState mem cfg facts n u l h q tagged) :
      ColdWildcardPulledState mem cfg facts n occ wcLog u l h true

/-- The observations are the native pull answers in order. The Boolean mark
identifies the one answer carried separately from the ordinary model history: the
wildcard's refusal, which names its row and its destination. -/
inductive ColdWildcardPullObservations (mem : memory.Memory UM U P Rows Addr)
    (occ : ColdWildcardOccurrence) (now : U64) :
    UdpState → Bool → UdpState → Bool → List (layer.Pulled Ab × Bool) → Prop where
  | done {u marked} : ColdWildcardPullObservations mem occ now u marked u marked []
  | step {u mid out before after marked p rest}
      (run : (UdpTakes mem).pull u now = ok (p, mid))
      (mark : before = after ∨
        (before = false ∧ after = true ∧ p = .Up (.Unsent occ.slot .DoesNotFit occ.remote)))
      (tail : ColdWildcardPullObservations mem occ now mid after out marked rest) :
      ColdWildcardPullObservations mem occ now u before out marked ((p, before != after) :: rest)

private theorem ColdWildcardPulledState.step
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg : Cfg} {facts : Udp.Host.Facts} (sendFacts : facts.sendFacts = sendFactsOf cfg)
    {n : Usize} {occ : ColdWildcardOccurrence} {wcLog : List ColdWildcardEvent}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {marked : Bool} {now : U64} {p : layer.Pulled Ab}
    (state : ColdWildcardPulledState mem cfg facts n occ wcLog u l h marked)
    (run : (UdpTakes mem).pull u now = ok (p, u')) :
    ∃ el eh marked',
      ColdWildcardPulledState mem cfg facts n occ wcLog u' (l ++ el) (h ++ eh) marked' ∧
      (marked = marked' ∨
        (marked = false ∧ marked' = true ∧ p = .Up (.Unsent occ.slot .DoesNotFit occ.remote))) := by
  cases state with
  | queued state phaseReady idle =>
    cases coldWildcardAdmission_pull_no_send_error_of_run storage sendFacts state phaseReady idle run with
    | quiet _ frame _ out =>
      have noError : u'.send_error = none := by rw [frame]; exact idle
      have kept := ColdWildcardPulledState.queued out phaseReady noError
      exact ⟨[], [], false, by simpa using kept, Or.inl rfl⟩
    | waiting _ frame _ _ _ _ _ _ out =>
      have noError : u'.send_error = none := by rw [frame]; exact idle
      have kept := ColdWildcardPulledState.queued out phaseReady noError
      exact ⟨[], [], false, by simpa using kept, Or.inl rfl⟩
    | ordinaryRefused i earlier later packet why q' _ frame _ _ _ _ _ _ _ out =>
      refine ⟨_, _, false, .queued out ?_
        (by rw [frame]; exact idle), Or.inl rfl⟩
      split
      · unfold ColdWildcardOccurrence.recheckedPhase
        split <;> simp
      · exact phaseReady
    | wildcardRefused answer _ _ _ _ out =>
      exact ⟨[], [], true, by simpa using ColdWildcardPulledState.refused (occ := occ) (wcLog := wcLog) out,
        Or.inr ⟨rfl, rfl, answer⟩⟩
  | refused state =>
    obtain ⟨p₁, u₁, es, q₁, tagged₁, native, _, _, out, _⟩ :=
      state.pull (Lawful.of_chain storage.metas) (udpRowsOkOfLawful storage.rows) sendFacts now
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (native.symm.trans run))
    exact ⟨es, _, true, .refused out, Or.inl rfl⟩

/-- Follow every UDP pull of the native drain on the exact queue,
preserving ordinary and wildcard outputs even when the wildcard is removed
before the drain terminates. -/
theorem ColdWildcardPulledState.follow
    {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem)
    {cfg : Cfg} {facts : Udp.Host.Facts} (sendFacts : facts.sendFacts = sendFactsOf cfg)
    {n : Usize} {occ : ColdWildcardOccurrence} {wcLog : List ColdWildcardEvent}
    {u u' : UdpState} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {marked : Bool} {now : U64}
    (state : ColdWildcardPulledState mem cfg facts n occ wcLog u l h marked)
    (run : UdpPullRun mem now u u') :
    ∃ el eh marked' observations,
      ColdWildcardPulledState mem cfg facts n occ wcLog u' (l ++ el) (h ++ eh) marked' ∧
      ColdWildcardPullObservations mem occ now u marked u' marked' observations := by
  induction run generalizing l h marked with
  | nil =>
    exact ⟨[], [], marked, [], by simpa using state, .done⟩
  | single native =>
    obtain ⟨el, eh, marked', out, mark⟩ := state.step storage sendFacts native
    exact ⟨el, eh, marked', _, out, .step native mark .done⟩
  | cons native _ ih =>
    obtain ⟨el, eh, midMarked, mid, mark⟩ := state.step storage sendFacts native
    obtain ⟨tailEvents, tailHistory, finalMarked, obs, out, observed⟩ := ih mid
    exact ⟨el ++ tailEvents, eh ++ tailHistory, finalMarked, _,
      by simpa only [List.append_assoc] using out, .step native mark observed⟩

section SocketPull

variable {TM TE B G C O UE : Type}
local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr

/-- The actual transport pull either keeps the UDP sockets or completes
the UDP layer's native drain at the same clock. -/
theorem socket_pull_transports_udp_run
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    {before after : Socks} {now : U64}
    (run : sockets.upper.SocketSet.pull_transports tcp udp before now = ok after) :
    (after.udp_quiet = true ∧ after.udp = before.udp) ∨
    (after.udp_quiet = false ∧
      UdpPullRun udp.fictionet_layer_udpmemoryMemoryInst now before.udp.udp after.udp.udp) := by
  unfold sockets.upper.SocketSet.pull_transports at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨quiet, _, run⟩ := Library.bind_ok_inv run
  cases quiet with
  | true =>
    cases Library.ok_inj run
    exact Or.inl ⟨rfl, rfl⟩
  | false =>
    obtain ⟨_, _, drain, rfl⟩ := StackEffect.pull_transports_udp run
    exact Or.inr ⟨rfl, (udp_pull_all_to_run udp drain).1⟩

/-- Apply the wildcard drain proof to the exact socket-set transport return. -/
theorem ColdWildcardPulledState.follow_transports
    (tcp : sockets.TcpMemory TM TE B G C O) (udp : sockets.UdpMemory UM UE U P Rows Addr)
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    {cfg : Cfg} {facts : Udp.Host.Facts} (sendFacts : facts.sendFacts = sendFactsOf cfg)
    {n : Usize} {occ : ColdWildcardOccurrence} {wcLog : List ColdWildcardEvent}
    {before after : Socks} {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    {marked : Bool} {now : U64}
    (state : ColdWildcardPulledState udp.fictionet_layer_udpmemoryMemoryInst cfg facts n occ wcLog
      before.udp.udp l h marked)
    (run : sockets.upper.SocketSet.pull_transports tcp udp before now = ok after) :
    ∃ el eh marked' observations,
      ColdWildcardPulledState udp.fictionet_layer_udpmemoryMemoryInst cfg facts n occ wcLog
        after.udp.udp (l ++ el) (h ++ eh) marked' ∧
      ColdWildcardPullObservations udp.fictionet_layer_udpmemoryMemoryInst occ now
        before.udp.udp marked after.udp.udp marked' observations := by
  rcases socket_pull_transports_udp_run tcp udp run with ⟨_, keptUdp⟩ | ⟨_, drain⟩
  · rw [keptUdp]
    exact ⟨[], [], marked, [], by simpa using state, .done⟩
  · exact state.follow storage sendFacts drain

end SocketPull

#print axioms socket_pull_transports_udp_run
#print axioms ColdWildcardPulledState.follow_transports
#print axioms ColdWildcardPulledState.follow

end StackGlue.Poll
