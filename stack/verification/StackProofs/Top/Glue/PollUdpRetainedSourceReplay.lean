import StackProofs.Top.Glue.PollUdpRetainedSourceContinuations
import StackProofs.Top.Glue.PollUdpRetainedSourceModel

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}

variable {mem : memory.Memory UM U P Rows Addr}
  {cOld cNew : Cfg} {s0 s : Udp UM U P Rows Addr} {n at_ : Usize} {now : U64}
  {sock : Socket U P} {m' : Meta} {rest : List Meta}
  {met : Slice Meta} {pay : Slice U8} {ps : Udp.Host.PendingSend}

/-- The selected native head's size test and the RFC fit test use the same
destination, ports, payload length, and current family limit. -/
theorem retained_selectedHead_fits_rfc
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    (ports boots : List Udp.Host.ReceivePort) :
    fits_family m'.remote m'.len s.size4_max s.size6_max = ok true ↔
      Udp.Host.SendFits (sendFactsOf cNew ports boots ps.request) ps.request := by
  obtain ⟨_, ent⟩ := h.entry
  obtain ⟨o, _, hSrc, _, _, _⟩ := ent.outbound
  have hBounds : m'.offset.val + m'.len.val ≤ pay.val.length :=
    UdpRing.layout_bounds h.view.layout (UdpQueue.run m')
      (List.mem_map.2 ⟨m', List.mem_cons_self, rfl⟩)
  have hLen : ps.request.data.length = m'.len.val := by
    rw [← ent.data, octs_length, octetsOf, List.length_take, List.length_drop]
    omega
  have hFam : ps.request.destination.isV4 =
      (match m'.remote with | .V4 _ => true | .V6 _ => false) := by
    rw [← ent.destination]
    cases m'.remote <;> rfl
  have hMms : (sendFactsOf cNew ports boots ps.request).mmsS =
      (match m'.remote with | .V4 _ => s.size4_max.val | .V6 _ => s.size6_max.val) := by
    change (if ps.request.destination.isV4 then cNew.z4.val else cNew.z6.val) = _
    rw [hFam, h.config.size4_max, h.config.size6_max]
    cases m'.remote <;> rfl
  obtain ⟨b, hb, hbFit⟩ := UdpLayerSend.fits_family_rfc m'.remote m'.len s.size4_max
    s.size6_max (sendFactsOf cNew ports boots ps.request) ps.request hFam hLen
    ent.no_options.1 rfl (by
      rw [← hSrc]
      exact o.srcPort.hBounds) (by
      rw [← ent.dst_port]
      exact m'.port.hBounds) rfl (by
      revert hFam
      generalize m'.remote = remote at hMms ⊢
      cases remote <;> exact fun _ => hMms)
  rw [hb, Result.ok.injEq]
  exact hbFit

/-- For a fitting head without evidence of an accepted source, native pull
reports `DoesNotFit`. The RFC's size rule forbids that refusal for the
pending request under the current configuration's send facts. -/
theorem retained_selectedHead_lost_refusal_boundary
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort .Unchecked o.tos o.ttl o.df)
    (hNz : (toAddress m'.local).zero = false)
    (hCheck : UdpEffect.checkOf cNew.s4 cNew.s6 cNew.addrs m'.local = .Unchecked)
    (hSource : source_ok m'.local m'.remote cNew.s4 cNew.s6 = ok false)
    (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok true) :
    (∃ sPull, udpPull mem s0 now = ok (.Up (.Sent (.Refused .DoesNotFit)), sPull)) ∧
    ∀ (q q' : Udp.Host.Run),
      ¬ Udp.Host.RunStep (Message := Msg) q
        (refuseEv (sendFactsOf cNew q.host.ports q.host.bootstrap ps.request)
          ps.request ps.taken.source ps.taken.ended .doesNotFit) q' := by
  obtain ⟨_, sPull, hPull, _⟩ := retained_ordinaryLost_outcomes mem hM hRows h hEnt hNz hCheck hSource
  refine ⟨⟨sPull, hPull⟩, fun q q' => ?_⟩
  have hFit := (retained_selectedHead_fits_rfc h q.host.ports q.host.bootstrap).mp hFits
  exact (fitting_send_forbids_doesNotFit_in_rfc (t := ps.taken) hFit).2 q q'

/-- The native prepare of a fitting held head keeps its historical source.
After implicit-source drift the RFC excludes that reported source for the
same pending request under current send facts. -/
theorem retained_selectedHead_implicit_drift_boundary
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    (hRows : RowsOk (uRowsCont mem))
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort .Held o.tos o.ttl o.df)
    (hFam : same_family m'.local m'.remote = ok true)
    (hChecked : CheckedSource cNew m' .Held)
    (hImplicit : ps.request.source = none)
    (hDrift : (sendFactsOf cNew [] [] ps.request).chosenSource ≠ some (toAddress m'.local))
    (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok true) :
    (∃ hd, udpPrepare mem s0 now = ok (some hd, { s with chosen := at_ }) ∧
      hd.requested.source = m'.local) ∧
    ∀ (q q' : Udp.Host.Run) (out : Udp.Host.IpSend),
      ¬ Udp.Host.RunStep (Message := Msg) q
        (.send (sendFactsOf cNew q.host.ports q.host.bootstrap ps.request)
          ps.request (some (toAddress m'.local)) out) q' := by
  have hPrepared := (retained_ordinaryHeld_fit_outcomes mem hRows h hEnt hFam hChecked hFits).2.1
  obtain ⟨hd, hPrep, _, _, hSource, _⟩ := hPrepared
  refine ⟨⟨hd, hPrep, hSource⟩, fun q q' out => ?_⟩
  have hChosen : (sendFactsOf cNew q.host.ports q.host.bootstrap ps.request).chosenSource ≠
      some (toAddress m'.local) := hDrift
  exact (implicit_held_drift_forbids_current_rfc_send (t := ps.taken) hImplicit hChosen).2 q q' out

/-- A genuine size failure yields the same refusal in native pull and the
RFC dequeue, regardless of the retained head's source status. -/
theorem retained_selectedHead_unfit_refusal_replay
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    (hUnfit : fits_family m'.remote m'.len s.size4_max s.size6_max = ok false)
    {q : Udp.Host.Run} {pre post : List Udp.Host.Taken}
    (hQueue : q.sending = pre ++ ps.taken :: post) :
    (udpPrepare mem s0 now = ok (none, { s with chosen := core.num.Usize.MAX }) ∧
      ∃ sPull, udpPull mem s0 now = ok (.Up (.Sent (.Refused .DoesNotFit)), sPull) ∧
        ∃ sPop t', Udp.refuse mem s at_ = ok sPop ∧ Rechecked mem sPop at_ t' ∧
          sPull = { sPop with rows := t' }) ∧
    Udp.Host.RunStep (Message := Msg) q
      (refuseEv (sendFactsOf cNew q.host.ports q.host.bootstrap ps.request)
        ps.request ps.taken.source ps.taken.ended .doesNotFit)
      { q with sending := pre ++ post } := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, ent⟩ := h.entry
    cases ent.status with
    | bootstrapActive o hEnt hBoot _ =>
        exact (retained_bootstrapActive_outcomes mem hM hRows h hEnt hBoot hUnfit).2
          (fun hActive => Bool.noConfusion hActive.2)
    | bootstrapRevoked o hEnt hRev _ =>
        exact retained_bootstrapRevoked_outcomes mem hM hRows h hEnt hRev hUnfit
    | ordinaryHeldCurrent o hEnt =>
        exact retained_ordinaryHeld_unfit_outcomes mem hM hRows h hEnt hUnfit
    | ordinaryHeldImplicitDrift o hEnt =>
        exact retained_ordinaryHeld_unfit_outcomes mem hM hRows h hEnt hUnfit
    | ordinaryLost o hEnt hNz _ _ hCheck hSource _ =>
        simpa [answerOf] using
          retained_unavailable_named_outcomes mem hM hRows h hEnt hCheck.2 hNz hCheck.1 hSource hUnfit
  · have hModelUnfit : ¬ Udp.Host.SendFits
        (sendFactsOf cNew q.host.ports q.host.bootstrap ps.request) ps.request := by
      intro hFit
      have hNative := (retained_selectedHead_fits_rfc h q.host.ports q.host.bootstrap).mpr hFit
      rw [hUnfit] at hNative
      cases Library.ok_inj hNative
    exact (current_rfc_replay_unfit_doesNotFit (t := ps.taken) hModelUnfit).2 q pre post hQueue

/-- A fitting revoked bootstrap head is dropped and rechecked with
`SourceNotLocal`. The RFC dequeues the same pending send via `failEnded`. -/
theorem retained_selectedHead_revoked_refusal_replay
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort .Revoked o.tos o.ttl o.df)
    (hRev : RevokedSource cNew m' ps.request .Revoked)
    (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok true)
    {q : Udp.Host.Run} {pre post : List Udp.Host.Taken}
    (hQueue : q.sending = pre ++ ps.taken :: post) :
    (udpPrepare mem s0 now = ok (none, { s with chosen := core.num.Usize.MAX }) ∧
      ∃ sPull, udpPull mem s0 now = ok (.Up (.Sent (.Refused .SourceNotLocal)), sPull) ∧
        ∃ sPop t', Udp.refuse mem s at_ = ok sPop ∧ Rechecked mem sPop at_ t' ∧
          sPull = { sPop with rows := t' }) ∧
    Udp.Host.RunStep (Message := Msg) q
      (.failEnded (sendFactsOf cNew q.host.ports q.host.bootstrap ps.request)
        ps.request ps.taken.source .sourceNotLocal)
      { q with sending := pre ++ post } := by
  refine ⟨retained_bootstrapRevoked_outcomes mem hM hRows h hEnt hRev hFits, ?_⟩
  obtain ⟨_, ent⟩ := h.entry
  have hEnded : ps.taken.ended = true := by
    rw [ent.ended, revokedEntry, hEnt]
  have hStep := (current_rfc_replay_bootstrapRevoked_refuse
    (fNow := sendFactsOf cNew q.host.ports q.host.bootstrap ps.request) (t := ps.taken)
    ent.reported hRev.boot.asked hRev.boot.zero (Or.inl hEnded)).2.1 q pre post hQueue
  simp [refuseEv, hEnded, ← ent.reported] at hStep
  exact hStep

/-- Turn a host refusal at the selected FIFO head into a resolution-aware
step that removes the corresponding tagged occurrence. -/
private theorem retained_selectedHead_refusal_resolution_step
    {before : Udp UM U P Rows Addr}
    {q : Udp.Host.RunWithResolution} {facts : Udp.Host.Facts}
    {ups : List Up'} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew before s0 q ups n tagged)
    (hHead : (pendingAtRow at_ tagged).head? = some ps)
    (hNotFailed : ps.resolution.isFailed = false)
    (hFacts : sendFactsOf cNew q.udp.host.ports q.udp.host.bootstrap ps.request =
      facts.sendFacts q.udp.host.ports q.udp.host.bootstrap ps.request)
    {why : fictionet_interface_datagrams_with_ports.SendRefusal} {reason : Udp.Host.SendRefusal}
    (refuse : ∀ {pre post}, q.udp.sending = pre ++ ps.taken :: post →
      ∃ sPull, udpPull mem s0 now = ok (.Up (.Sent (.Refused why)), sPull) ∧
        Udp.Host.RunStep (Message := Msg) q.udp
          (refuseEv (sendFactsOf cNew q.udp.host.ports q.udp.host.bootstrap ps.request)
            ps.request ps.taken.source ps.taken.ended reason)
          { q.udp with sending := pre ++ post }) :
    ∃ pre post sPull,
      tagged = pre ++ (at_, ps) :: post ∧ pendingAtRow at_ pre = [] ∧
      udpPull mem s0 now = ok (.Up (.Sent (.Refused why)), sPull) ∧
      (∀ j, pendingAtRow j (pre ++ post) =
        if j = at_ then (pendingAtRow j tagged).drop 1 else pendingAtRow j tagged) ∧
      let after : Udp.Host.RunWithResolution :=
        { udp := { q.udp with sending := (pre ++ post).map (fun entry => entry.2.taken) }
          pending := (pre ++ post).map Prod.snd }
      Udp.Host.ResolutionEvent.step (Message := Msg) facts q
        (.ordinary (refuseEv (sendFactsOf cNew q.udp.host.ports q.udp.host.bootstrap ps.request)
          ps.request ps.taken.source ps.taken.ended reason)) after := by
  obtain ⟨pre, post, hTagged, hEarlier, _⟩ := pendingAtRow_head_position hHead
  have hPending : q.pending = pre.map Prod.snd ++ ps :: post.map Prod.snd := by
    rw [← rec.queueMap, hTagged, List.map_append, List.map_cons]
  have hSending : q.udp.sending = pre.map (fun entry => entry.2.taken) ++
      ps.taken :: post.map (fun entry => entry.2.taken) := by
    rw [← rec.agrees, hPending]
    simp only [List.map_append, List.map_cons, List.map_map, Function.comp_def]
  obtain ⟨sPull, hPull, hStep⟩ := refuse hSending
  refine ⟨pre, post, sPull, hTagged, hEarlier, hPull, fun _ =>
    pendingAtRow_drop_head hTagged hEarlier, rec.agrees, ?_, ?_, ?_, ?_⟩
  · simp only [Udp.Host.RunWithResolution.agrees, List.map_map, Function.comp_def]
  · exact refuseEv_factual hFacts
  · simpa only [List.map_append] using hStep
  · rw [hPending]
    simpa only [List.map_append, Udp.Host.PendingSend.taken] using
      (refuseEv_pending (earlier := pre.map Prod.snd) (later := post.map Prod.snd)
        (packet := ps) rfl rfl hNotFailed)

/-- Replay an unfit selected receipt head through the resolution-aware RFC
step. The selected tagged occurrence supplies the dequeue position, while
other sockets' pending queues retain their order. -/
theorem retained_selectedHead_unfit_resolution_replay
    {before : Udp UM U P Rows Addr}
    {q : Udp.Host.RunWithResolution} {facts : Udp.Host.Facts}
    {ups : List Up'} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew before s0 q ups n tagged)
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    (hHead : (pendingAtRow at_ tagged).head? = some ps)
    (hUnfit : fits_family m'.remote m'.len s.size4_max s.size6_max = ok false)
    (hNotFailed : ps.resolution.isFailed = false)
    (hFacts : sendFactsOf cNew q.udp.host.ports q.udp.host.bootstrap ps.request =
      facts.sendFacts q.udp.host.ports q.udp.host.bootstrap ps.request) :
    ∃ pre post sPull,
      tagged = pre ++ (at_, ps) :: post ∧ pendingAtRow at_ pre = [] ∧
      udpPull mem s0 now = ok (.Up (.Sent (.Refused .DoesNotFit)), sPull) ∧
      (∀ j, pendingAtRow j (pre ++ post) =
        if j = at_ then (pendingAtRow j tagged).drop 1 else pendingAtRow j tagged) ∧
      let after : Udp.Host.RunWithResolution :=
        { udp := { q.udp with sending := (pre ++ post).map (fun entry => entry.2.taken) }
          pending := (pre ++ post).map Prod.snd }
      Udp.Host.ResolutionEvent.step (Message := Msg) facts q
        (.ordinary (refuseEv (sendFactsOf cNew q.udp.host.ports q.udp.host.bootstrap ps.request)
          ps.request ps.taken.source ps.taken.ended .doesNotFit)) after := by
  apply retained_selectedHead_refusal_resolution_step rec hHead hNotFailed hFacts
  intro pre post hSending
  obtain ⟨⟨_, sPull, hPull, _⟩, hStep⟩ :=
    retained_selectedHead_unfit_refusal_replay h hM hRows hUnfit hSending
  exact ⟨sPull, hPull, hStep⟩

/-- Replay the native refusal of a fitting revoked bootstrap head as
`failEnded`, preserving the pending queues of the other sockets. -/
theorem retained_selectedHead_revoked_resolution_replay
    {before : Udp UM U P Rows Addr}
    {q : Udp.Host.RunWithResolution} {facts : Udp.Host.Facts}
    {ups : List Up'} {tagged : List (Usize × Udp.Host.PendingSend)}
    (rec : RetainedCheckSourcesReceipt mem cOld cNew before s0 q ups n tagged)
    (h : RetainedSelectedHead mem cOld cNew s0 s n at_ now sock m' rest met pay ps)
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (hRows : RowsOk (uRowsCont mem))
    (hHead : (pendingAtRow at_ tagged).head? = some ps)
    {o : Outbound} (hEnt : m'.entry = .Outbound o.srcPort .Revoked o.tos o.ttl o.df)
    (hRev : RevokedSource cNew m' ps.request .Revoked)
    (hFits : fits_family m'.remote m'.len s.size4_max s.size6_max = ok true)
    (hNotFailed : ps.resolution.isFailed = false)
    (hFacts : sendFactsOf cNew q.udp.host.ports q.udp.host.bootstrap ps.request =
      facts.sendFacts q.udp.host.ports q.udp.host.bootstrap ps.request) :
    ∃ pre post sPull,
      tagged = pre ++ (at_, ps) :: post ∧ pendingAtRow at_ pre = [] ∧
      udpPull mem s0 now = ok (.Up (.Sent (.Refused .SourceNotLocal)), sPull) ∧
      (∀ j, pendingAtRow j (pre ++ post) =
        if j = at_ then (pendingAtRow j tagged).drop 1 else pendingAtRow j tagged) ∧
      let after : Udp.Host.RunWithResolution :=
        { udp := { q.udp with sending := (pre ++ post).map (fun entry => entry.2.taken) }
          pending := (pre ++ post).map Prod.snd }
      Udp.Host.ResolutionEvent.step (Message := Msg) facts q
        (.ordinary (.failEnded (sendFactsOf cNew q.udp.host.ports q.udp.host.bootstrap ps.request)
          ps.request ps.taken.source .sourceNotLocal)) after := by
  obtain ⟨_, ent⟩ := h.entry
  have hEnded : ps.taken.ended = true := by
    rw [ent.ended, revokedEntry, hEnt]
  have hEvent : refuseEv (sendFactsOf cNew q.udp.host.ports q.udp.host.bootstrap ps.request)
      ps.request ps.taken.source ps.taken.ended .sourceNotLocal =
      .failEnded (sendFactsOf cNew q.udp.host.ports q.udp.host.bootstrap ps.request)
        ps.request ps.taken.source .sourceNotLocal := by
    simp [refuseEv, hEnded]
  rw [← hEvent]
  apply retained_selectedHead_refusal_resolution_step rec hHead hNotFailed hFacts
  intro pre post hSending
  obtain ⟨⟨_, sPull, hPull, _⟩, hStep⟩ :=
    retained_selectedHead_revoked_refusal_replay h hM hRows hEnt hRev hFits hSending
  exact ⟨sPull, hPull, hEvent ▸ hStep⟩

#print axioms retained_selectedHead_fits_rfc
#print axioms retained_selectedHead_lost_refusal_boundary
#print axioms retained_selectedHead_implicit_drift_boundary
#print axioms retained_selectedHead_unfit_refusal_replay
#print axioms retained_selectedHead_revoked_refusal_replay
#print axioms retained_selectedHead_unfit_resolution_replay
#print axioms retained_selectedHead_revoked_resolution_replay

end StackGlue.Poll
