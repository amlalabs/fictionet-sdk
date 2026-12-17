import StackProofs.Top.Glue.PollUdpRetainedSourceCompletion
import StackProofs.Top.Glue.PollEntryUdpSizeReplay

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem

/-- Reading a staged size refusal consumes the outer pull call and reports the
already-popped datagram in the retained history. -/
theorem retained_history_of_staged_size_report
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (facts : facts₀.sendFacts = sendFactsOf c₀)
    (st : StagedUnfit (cfgWithLive c₀ q.live) q.res tagged)
    (pending : q.res.pending = tagged.map Prod.snd) (agrees : q.res.agrees)
    (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h) :
    let f := sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap st.packet.request
    let refusal := RetainedUdpEvent.retainedRefuse f st.packet.request st.packet.taken.source
      st.packet.taken.ended .doesNotFit
    let events := [.configured (.pull (.reportPull none)), refusal]
    let report : Ab := .Sent (.Refused .DoesNotFit)
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ events)
      { q with res := st.poppedRun } ∧
    Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ events)
      (h ++ pullHistoryOfReports [report]) ∧
    st.poppedRun.pending = (st.pre ++ st.post).map Prod.snd ∧
    st.poppedRun.pending.length < q.res.pending.length := by
  intro f refusal events report
  have splitPending : q.res.pending = st.pre.map Prod.snd ++ st.packet :: st.post.map Prod.snd := by
    rw [pending]
    simpa only [List.map_append, List.map_cons] using congrArg (List.map Prod.snd) st.tagged_eq
  have allowed : RetainedSendAllowed f st.packet.taken (.refused .doesNotFit) := by
    unfold RetainedSendAllowed
    change ¬ Udp.Host.SendFits (heldFacts f st.packet.taken.ended)
      (committedReq st.packet.taken.req st.packet.taken.source)
    rw [sendFits_committedReq]
    cases ended : st.packet.taken.ended <;> exact st.unfit
  have nextAgrees : st.poppedRun.agrees := rfl
  have refuseStep : RetainedUdpEvent.step facts₀ c₀ q refusal { q with res := st.poppedRun } := by
    refine ⟨rfl, agrees, nextAgrees, ?_, st.pre.map Prod.snd, st.packet, st.post.map Prod.snd,
      splitPending, rfl, rfl, st.not_failed, allowed, ?_, ?_⟩
    · rw [effectiveConfigFacts_sendFacts q.live facts]
    · simp [StagedUnfit.poppedRun]
    · simp [StagedUnfit.poppedRun]
  have pullStep : RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.reportPull none))) q :=
    rfl
  have nextRun : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀)
      (l ++ events) { q with res := st.poppedRun } := by
    simpa only [events, List.append_assoc, List.singleton_append] using
      Rfc.Runs.snoc (Rfc.Runs.snoc run pullStep) refuseStep
  let boundary := pullHistoryOfReports [report]
  have boundaryBelow : events.flatMap (retainedUdpForm facts₀ c₀).below =
      tookBelow udpPullReading h boundary := rfl
  have boundaryAbove : events.flatMap (retainedUdpForm facts₀ c₀).above =
      tookAbove udpPullReading h boundary := rfl
  have boundaryUp : List.Forall₂ udpPullReading.up (ups boundary)
      ((retainedUdpForm facts₀ c₀).madeUp events) :=
    .cons udpPullReading_up_doesNotFit .nil
  have boundaryDown : List.Forall₂ udpPullReading.down (downs boundary)
      ((retainedUdpForm facts₀ c₀).madeDown events) := .nil
  refine ⟨nextRun, ⟨⟨_, nextRun⟩, ?_, ?_, ?_, ?_⟩, rfl, ?_⟩
  · rw [List.flatMap_append, kept.below, boundaryBelow]
    simpa only [List.nil_append] using (tookBelow_append (rd := udpPullReading) [] h boundary).symm
  · rw [List.flatMap_append, kept.above, boundaryAbove]
    simpa only [List.nil_append] using (tookAbove_append (rd := udpPullReading) [] h boundary).symm
  · rw [Rfc.madeUp, List.flatMap_append, ups_append]
    exact forall₂_append kept.up boundaryUp
  · rw [Rfc.madeDown, List.flatMap_append, downs_append]
    exact forall₂_append kept.down boundaryDown
  · rw [splitPending]
    simp [StagedUnfit.poppedRun]

/-- One actual pull of the staged refusal extends the retained history and
keeps the native staging and failed IPv6 queue calls that follow the report. -/
theorem retained_history_of_native_staged_size_report
    {UM U P Rows Addr : Type} (mem : memory.Memory UM U P Rows Addr)
    {u next : Udp UM U P Rows Addr} {now : U64} {n : Usize}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {q : RunWithConfig}
    {tagged : List (Usize × Udp.Host.PendingSend)}
    {l : List RetainedUdpEvent} {h : List UdpPullHistoryItem}
    (facts : facts₀.sendFacts = sendFactsOf c₀)
    (st : StagedUnfit (cfgWithLive c₀ q.live) q.res tagged)
    (pending : q.res.pending = tagged.map Prod.snd) (agrees : q.res.agrees)
    (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) l q)
    (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (count : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok n)
    (err : u.send_error = some st.refusal) (unfit : u.send_error_at = UNFIT)
    (drain : sockets.udp.pull_once mem u now = ok (true, next)) :
    let f := sendFactsOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap st.packet.request
    let refusal := RetainedUdpEvent.retainedRefuse f st.packet.request st.packet.taken.source
      st.packet.taken.ended .doesNotFit
    let events := [.configured (.pull (.reportPull none)), refusal]
    let report : Ab := .Sent (.Refused .DoesNotFit)
    (UdpTakes mem).pull u now = ok (.Up report, next) ∧
    (∃ staged, Udp.drop_unfit mem { u with send_error := none } = ok staged ∧
      DropUnfitOutcome mem { u with send_error := none } staged n ∧
      Udp.queue_failed_v6 mem staged = ok next ∧
      (staged.send_error ≠ none → next = staged)) ∧
    Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ events)
      { q with res := st.poppedRun } ∧
    Kept (retainedUdpForm facts₀ c₀) udpPullReading (l ++ events)
      (h ++ pullHistoryOfReports [report]) ∧
    st.poppedRun.pending = (st.pre ++ st.post).map Prod.snd ∧
    st.poppedRun.pending.length < q.res.pending.length := by
  obtain ⟨_, hPull⟩ := pull_once_to_pull mem drain
  obtain ⟨rfl, native⟩ := pull_unfit_exact mem err unfit count hPull
  exact ⟨hPull, native,
    retained_history_of_staged_size_report facts st pending agrees run kept⟩

#print axioms retained_history_of_staged_size_report
#print axioms retained_history_of_native_staged_size_report

end StackGlue.Poll
