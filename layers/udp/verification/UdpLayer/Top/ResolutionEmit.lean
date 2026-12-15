import RfcFormUdp.ResolutionReportSlot
import UdpLayer.Top.ResolutionConsumed
import UdpLayer.Lemmas.Bridge
import UdpLayer.Step.Emit
import UdpLayer.Step.Unsent
import RfcFormUdp.ResolutionIpv4

/-! The selected socket commits the sameRequest datagram to IP in both native and
RFC histories. A refusal also records the IP result owed to the user. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

private theorem send_at_occurrence {facts : Facts} {q : RunWithResolution} {udp : Run}
    {f : SendFacts} {request : SendRequest} {source : Option Address} {unit : IpSend}
    {earlier later : List PendingSend} {packet : PendingSend}
    (agrees : q.agrees) (position : q.pending = earlier ++ packet :: later)
    (key : packet.taken = ⟨request, source, false⟩) (pending : packet.resolution.isFailed = false)
    (fact : (Udp.Host.Ev.send f request source unit : Udp.Host.Ev Msg).Factual facts q.udp)
    (step : RunAtSend (Message := Msg) q.udp f request source unit udp) :
    ResolutionEvent.step (Message := Msg) facts q (.ordinary (.send f request source unit))
      { udp := { udp with sending := (earlier ++ later).map PendingSend.taken }
        pending := earlier ++ later } := by
  have kreq : packet.request = request := congrArg Taken.req key
  have ksrc : packet.reportedSource = source := congrArg Taken.source key
  have kend : packet.ended = false := congrArg Taken.ended key
  refine ⟨agrees, rfl, fact, runStep_send_iff.mpr
    { step with held := ⟨earlier.map PendingSend.taken,
                          later.map PendingSend.taken, ?_, List.map_append⟩ },
    earlier, packet, later, position,
    (by simp [PendingSend.requestAndSource, kreq, ksrc]), kend, pending, rfl⟩
  rw [← agrees, position, List.map_append, List.map_cons, key]

private theorem kept_send_match {facts : Facts} {l h xs}
    {events : List (Udp.Host.Ev Msg)} {after : RunWithResolution}
    (kept : Kept (formWithResolution Msg facts) udpResolutionReading l h)
    (run : Rfc.Runs (fun state : RunWithResolution =>
      facts.Coherent ∧ state = { udp := { host := { ports := [] } } })
      (ResolutionEvent.step facts) (l ++ events.map ResolutionEvent.ordinary) after)
    (below : (events.flatMap Udp.Host.Ev.below).map Sum.inl =
      tookBelow udpResolutionReading h xs)
    (above : events.flatMap Udp.Host.Ev.above = tookAbove udpResolutionReading h xs)
    (noneUp : ups xs = []) (up : events.flatMap Udp.Host.Ev.up = [])
    (down : List.Forall₂ downRel (downs xs) (events.flatMap Udp.Host.Ev.down)) :
    Kept (formWithResolution Msg facts) udpResolutionReading
      (l ++ events.map ResolutionEvent.ordinary) (h ++ xs) := by
  have belowMap : ∀ es : List (Udp.Host.Ev Msg),
      (es.map ResolutionEvent.ordinary).flatMap (formWithResolution Msg facts).below =
        (es.flatMap Udp.Host.Ev.below).map Sum.inl := by
    intro es
    induction es with
    | nil => rfl
    | cons first rest ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]
      rfl
  refine extend_kept kept ⟨after, run⟩ (by rw [belowMap]; exact below) ?_ ?_ ?_
  · rw [List.flatMap_map]
    exact above
  · rw [noneUp]
    have lifted : (events.map ResolutionEvent.ordinary).flatMap (formWithResolution Msg facts).up = [] := by
      rw [List.flatMap_map]
      exact up
    rw [lifted]
    exact .nil
  · simp only [List.flatMap_map]
    exact down.imp (fun x y reading => (udpReading_down_iff x y).2 reading)

theorem ResolutionCallRel.unsent {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged} {hd : fictionet_core.layer.Header Rd}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (ready : Ready mem s n hd)
    (noDebt : ∀ packet ∈ q.pending, packet.resolution.isFailed = false)
    (now : U64) (reason : Nr) (sendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ next after events tagged',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent mem s now reason = ok next ∧
      ResolutionCallRel mem c facts n next (l ++ events)
        (h ++ [.down (.request hd.requested), .unsent reason]) after tagged' ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨g, canonical, rowView⟩ := related.row_witness
  obtain ⟨next, native⟩ := unsent_sim_from_rows mem rows related.sim ready rowView now reason facts sendFacts
  obtain ⟨request, source, unit, udp, proof, consumed⟩ := native.after
  obtain ⟨earlier, packet, later, position, key, finish⟩ :=
    related.consumed_send canonical consumed proof.sim (fun _ _ _ _ _ => rfl)
  have pending := noDebt packet (by rw [position]; simp)
  let sent : Udp.Host.Ev Msg :=
    .send (sendFactsOf c q.udp.host.ports q.udp.host.bootstrap request) request source unit
  let refused : Udp.Host.Ev Msg := .takeError (ipSendRefusalOf reason)
  let events := [sent, refused].map ResolutionEvent.ordinary
  let newSending := (earlier.map Prod.snd ++ later.map Prod.snd).map PendingSend.taken
  let after : RunWithResolution :=
    { udp := { udp with sending := newSending }, pending := earlier.map Prod.snd ++ later.map Prod.snd }
  have steps := proof.steps
  change RunSteps facts q.udp [sent, refused] udp at steps
  cases steps with
  | cons sendFact sendStep steps =>
    cases steps with
    | cons refusedFact refusedStep last =>
      cases last
      rename_i middle
      let mid : RunWithResolution := { after with udp := { middle with sending := newSending } }
      have send : ResolutionEvent.step facts q (.ordinary sent) mid :=
        send_at_occurrence related.agrees position key pending sendFact (runStep_send_iff.mp sendStep)
      have take := runStep_takeError_iff.mp refusedStep
      have refuse : ResolutionEvent.step facts mid (.ordinary refused) after := by
        refine ⟨rfl, rfl, refusedFact, runStep_takeError_iff.mpr ?_, rfl⟩
        exact { take with sending := rfl }
      have run : Rfc.Runs (fun state : RunWithResolution =>
          facts.Coherent ∧ state = { udp := { host := { ports := [] } } })
          (ResolutionEvent.step facts) (l ++ events) after := by
        simpa only [events, List.map_cons, List.map_nil, List.append_assoc, List.singleton_append]
          using Rfc.Runs.snoc (Rfc.Runs.snoc related.run send) refuse
      have kept := kept_send_match (xs := [.down (.request hd.requested), .unsent reason])
        related.kept (events := [sent, refused]) run
        (by
          rw [proof.below]
          change [Sum.inl (belowOf (.never reason))] =
            [Sum.inl (udpReading.below (downs (h ++ [.down (.request hd.requested)])) (.never reason))]
          rw [udpReading_below_eq])
        proof.above rfl proof.up proof.down
      have up : ups (h ++ [.down (.request hd.requested), .unsent reason]) = ups h := by
        rw [ups_append]
        exact List.append_nil _
      refine ⟨next, after, events, earlier ++ later, native.returns, ?_, ?_⟩
      swap
      · intro sound
        exact (sound.ordinary send (fun _ h => by dsimp only [sent] at h; cases h)).ordinary
          refuse (fun _ h => by dsimp only [refused] at h; cases h)
      have finished := finish (l ++ events) _ (fun i => by rw [up])
        (by simpa only [List.map_append, after, newSending] using run) kept
      simpa only [List.map_append, after, newSending] using finished

private theorem ResolutionCallRel.ipv4_marker {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    {i : Usize} {sock : Socket M P} {packet : PendingSend}
    (inside : i.val < n.val)
    (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock))
    (head : (pendingAtRow i tagged).head? = some packet)
    (ipv4 : packet.request.destination.isV4 = true) : sock.wait_v6 = .None := by
  by_cases empty : sock.tx.len = 0#usize
  · exact related.emptyReady i sock inside read empty
  · obtain ⟨other, selected, status⟩ := related.heads i sock inside read empty
    obtain rfl := (Option.some.inj (selected.symm.trans head)).symm
    have member : packet ∈ q.pending := by
      obtain ⟨earlier, later, split, _, _⟩ := pendingAtRow_head_position head
      rw [← related.queueMap, split, List.map_append, List.map_cons]
      exact List.mem_append_right _ List.mem_cons_self
    have ready := Ipv4SendsReady.of_run related.run packet member ipv4
    rw [ready] at status
    generalize sock.wait_v6 = marker at status ⊢
    cases status
    rfl

theorem ResolutionCallRel.emit {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged} {hd : fictionet_core.layer.Header Rd}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (ready : Ready mem s n hd)
    (noDebt : ∀ packet ∈ q.pending, packet.resolution.isFailed = false)
    (now : U64) (out : Slice U8) (length : out.length = hd.len.val)
    (sendFacts : facts.sendFacts = sendFactsOf c) :
    ∃ next encoded after events tagged',
      Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s now out =
        ok (next, encoded) ∧ encoded.length = hd.len.val ∧
      ResolutionCallRel mem c facts n next (l ++ events)
        (h ++ [.down (.unit hd.requested encoded.val)]) after tagged' ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨g, canonical, rowView⟩ := related.row_witness
  obtain ⟨next, encoded, native⟩ :=
    emit_sim_from_rows mem rows related.sim ready rowView now out length facts sendFacts
  obtain ⟨request, source, unit, udp, proof, consumed⟩ := native.after
  have reset : ∀ i sock, i.val < n.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some sock) →
      g i.val = ⟨request, source, false⟩ :: (g i.val).drop 1 →
      (if request.destination.isV4 then sock.wait_v6 else .None) = .None := by
    intro i sock inside read gAt
    by_cases ipv4 : request.destination.isV4 = true
    · rw [ite_eq_left ipv4]
      rw [canonical i] at gAt
      cases queue : pendingAtRow i tagged with
      | nil => simp [queue] at gAt
      | cons packet rest =>
        rw [queue, List.map_cons] at gAt
        have sameRequest := congrArg Taken.req (List.cons.inj gAt).1
        change packet.request = request at sameRequest
        exact related.ipv4_marker inside read (by rw [queue]; rfl) (by rw [sameRequest]; exact ipv4)
    · rw [ite_eq_right ipv4]
  obtain ⟨earlier, packet, later, position, key, finish⟩ :=
    related.consumed_send canonical consumed proof.sim reset
  have pending := noDebt packet (by rw [position]; simp)
  let sent : Udp.Host.Ev Msg :=
    .send (sendFactsOf c q.udp.host.ports q.udp.host.bootstrap request) request source unit
  let after : RunWithResolution :=
    { udp := { udp with sending := (earlier.map Prod.snd ++ later.map Prod.snd).map PendingSend.taken }
      pending := earlier.map Prod.snd ++ later.map Prod.snd }
  have send : ResolutionEvent.step facts q (.ordinary sent) after :=
    send_at_occurrence related.agrees position key pending proof.factual (runStep_send_iff.mp proof.step)
  have run := Rfc.Runs.snoc related.run send
  have kept := kept_send_match (xs := [.down (.unit hd.requested encoded.val)])
    related.kept (events := [sent]) run rfl rfl rfl rfl proof.down
  have up : ups (h ++ [.down (.unit hd.requested encoded.val)]) = ups h := by
    rw [ups_append]
    exact List.append_nil _
  refine ⟨next, encoded, after, [.ordinary sent], earlier ++ later, native.returns, proof.length, ?_, ?_⟩
  swap
  · intro sound
    exact sound.ordinary send (fun _ h => by dsimp only [sent] at h; cases h)
  have finished := finish (l ++ [.ordinary sent]) _ (fun i => by rw [up]) (by simpa only [List.map_append, after] using run) kept
  simpa only [List.map_append, after] using finished

#print axioms ResolutionCallRel.unsent
#print axioms ResolutionCallRel.emit

end UdpLayerTop
