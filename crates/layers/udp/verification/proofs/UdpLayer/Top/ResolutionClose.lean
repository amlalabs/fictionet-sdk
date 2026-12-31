import UdpLayer.Effect.Call
import RfcFormUdp.ResolutionReportSlot
import UdpLayer.Top.ResolutionSameSends
import UdpLayer.Lemmas.Bridge
import UdpLayer.Step.Close
import UdpLayer.Step.Boot
import UdpLayer.Step.Query
import UdpLayer.Step.Receive
import UdpLayer.Lemmas.Rfc.Ended

/-! Closing a receive handle leaves its pending sends and resolution state intact. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerSim UdpLayerRfc
open Machines Machines.Calls Udp.Host

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

private theorem close_keeps_send_queues
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    {s next : Udp X M P R AD} {now : U64} {hd : Usize} {out : Slice U8}
    {x : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg)}
    (run : Udp.call mem s now (.Close hd) out = ok (x, next, out)) :
    SameSendQueues mem s.rows next.rows := by
  obtain ⟨slot, put, access⟩ := rows.law.agree s.rows hd
  cases slot with
  | none =>
    have noWrite := rows.none_back s.rows hd put access.row_mut
    rw [UdpEffect.call_close_none now out access.row_mut, noWrite] at run
    have matching := (Prod.mk.inj (Library.ok_inj run)).2
    have nextEq := (Prod.mk.inj matching).1
    subst next
    exact SameSendQueues.refl rows s.rows
  | some sock =>
    rw [UdpEffect.call_close_some now out access.row_mut] at run
    have matching := (Prod.mk.inj (Library.ok_inj run)).2
    have nextEq := (Prod.mk.inj matching).1
    subst next
    exact SameSendQueues.write rows access.row access.row_mut rfl

private theorem call_reading {h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr)}
    (request : Qy) (answer : An) :
    tookAbove udpResolutionReading h [.above (.call request), .up (.answer answer)] =
      [callOf (ups h) request] :=
  congrArg List.singleton (udpReading_above_call_eq (ups h) request)

private theorem ResolutionCallRel.host_call {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (queues : SameSendQueues mem s.rows next.rows)
    {request : Qy} {answer : An} {event : Event Msg} {reply : Udp.Host.Result Msg}
    {after : Run}
    (effect : HostAnswer mem c q.udp.host event reply after.host answer next after (ups h) n)
    (noEnd : ∀ p, event = .permitBootstrap p → reply = .bootstrap .permitted → False)
    (notBound : ∀ p, reply ≠ .bind (.bound p)) (fact : (Udp.Host.Ev.step event reply).Factual facts q.udp)
    (sending : after.sending = q.udp.sending) (errors : after.errors = q.udp.errors)
    (sockets : after.sockets = nextSockets q.udp.sockets event)
    (ephemeral : after.ephemeralBinds =
      nextEphemeralBinds (Message := Msg) q.udp.ephemeralBinds event reply)
    (readCall : (Udp.Host.Ev.step event reply).above =
      tookAbove udpResolutionReading h [.above (.call request), .up (.answer answer)])
    (reads : (Udp.Host.Ev.step event reply).below = [])
    (writes : (Udp.Host.Ev.step event reply).down = [])
    (replies : (Udp.Host.Ev.step event reply).up = [.result reply]) :
    ResolutionCallRel mem c ledger n next (l ++ [.ordinary (.step event reply)])
      (h ++ [.above (.call request), .up (.answer answer)]) { q with udp := after } tagged ∧
    (q.ReportSlotSound → ({ q with udp := after } : RunWithResolution).ReportSlotSound) := by
  have ordinary : RunStep (Message := Msg) q.udp (.step event reply) after :=
    runStep_step_iff.mpr
      { send_error_room := fun reason eq => by
          subst event
          rw [call_reading] at readCall
          cases readCall
        unreachable := fun _ _ _ eq => by
          subst event
          rw [call_reading] at readCall
          cases readCall
        not_bound := notBound
        step := effect.step
        sockets
        sending := sending.trans (sending_after_eq_self noEnd _).symm
        errors
        ephemeral_binds := ephemeral }
  have agrees : ({ q with udp := after } : RunWithResolution).agrees :=
    related.agrees.trans sending.symm
  have step : ResolutionEvent.step facts q (.ordinary (.step event reply)) { q with udp := after } :=
    ⟨related.agrees, agrees, fact, ordinary, (pending_after_eq_self noEnd _).symm⟩
  have held := ledger.extend [.above (.call request), .up (.answer answer)] related.held (runs_one step)
    (by change (Udp.Host.Ev.step event reply).below.map Sum.inl ++ [] = []; rw [reads]; rfl)
    (by
      change (Udp.Host.Ev.step event reply).above ++ [] = _
      rw [List.append_nil, readCall])
    (by
      change List.Forall₂ udpResolutionReading.up [.answer answer] ((Udp.Host.Ev.step event reply).up ++ [])
      rw [replies, List.append_nil]
      exact .cons ((udpReading_up_iff (.answer answer) (.result reply)).2 effect.answer) .nil)
    (by change List.Forall₂ udpResolutionReading.down [] ((Udp.Host.Ev.step event reply).down ++ [])
        rw [writes]; exact .nil)
  refine ⟨related.same_send_queues queues held (by rw [ups_append]; exact effect.sim) agrees rfl, ?_⟩
  intro stable
  exact stable.ordinary step (fun _ impossible => by cases impossible)

theorem ResolutionCallRel.close {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next after events,
      Udp.call mem s now (.Close hd) out = ok (x, next, out) ∧
      ResolutionCallRel mem c ledger n next (l ++ events)
        (h ++ [.above (.call (.Close hd, out)), .up (.answer (x, out))]) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨x, next, native⟩ := close_sim mem rows related.sim now hd out
  obtain ⟨host, effect⟩ := native.after
  exact ⟨x, next, _, _, native.returns, related.host_call
    (event := .close (handlePort (ups h) hd)) (reply := .closed) (after := { q.udp with host, sockets := q.udp.sockets.close (handlePort (ups h) hd) })
    (close_keeps_send_queues rows native.returns) effect (fun _ h _ => by cases h) nofun trivial rfl rfl rfl rfl (by rw [call_reading]; rfl) rfl rfl rfl⟩

theorem ResolutionCallRel.query {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (cfg : CfgOk c) (view : facts.host = hostViewOf c)
    (now : U64) (query : fictionet_interface_datagrams.Query fictionet_core.addresses.Address)
    (out : Slice U8) :
    ∃ x next after events,
      Udp.call mem s now (.Query query) out = ok (x, next, out) ∧
      ResolutionCallRel mem c ledger n next (l ++ events)
        (h ++ [.above (.call (.Query query, out)), .up (.answer (x, out))]) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨x, next, native⟩ := query_sim mem cfg related.sim now query out
  obtain ⟨_, effect⟩ := native.after
  have kept := UdpEffect.call_query_keeps native.returns
  subst next
  exact ⟨x, s, _, _, native.returns, related.host_call
    (SameSendQueues.refl rows s.rows) effect (fun _ h _ => by cases h) nofun view.symm rfl rfl rfl rfl (by rw [call_reading]; rfl) rfl rfl rfl⟩

theorem ResolutionCallRel.receive {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next out' after events,
      Udp.call mem s now (.Receive hd) out = ok (x, next, out') ∧
      ResolutionCallRel mem c ledger n next (l ++ events)
        (h ++ [.above (.call (.Receive hd, out)), .up (.answer (x, out'))]) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨x, next, out', native⟩ := receive_sim mem rows related.sim now hd out
  obtain ⟨reply, host, effect, queues⟩ := native.after
  exact ⟨x, next, out', _, _, native.returns,
    related.host_call (event := .receive (handlePort (ups h) hd) (some out.length)) (reply := reply)
      (after := { q.udp with host }) queues effect (fun _ h _ => by cases h) (fun _ is => by subst is; exact effect.step) trivial
      rfl rfl rfl rfl (by rw [call_reading]; rfl) rfl rfl rfl⟩

/-- The application's call about a socket's bootstrap permission, read with
the occurrences of the sends taken: a permission given to a socket that held
none ends the sends held from 0.0.0.0 on its port, each occurrence after it. -/
theorem ResolutionCallRel.permit_bootstrap {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (hM : UdpLayerRfc.Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next after events tagged',
      Udp.call mem s now (.PermitBootstrap hd) out = ok (x, next, out) ∧
      ResolutionCallRel mem c ledger n next (l ++ events)
        (h ++ [.above (.call (.PermitBootstrap hd, out)), .up (.answer (x, out))]) after tagged' ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨x, next, native⟩ := permit_sim mem hM rows related.sim now hd out
  obtain ⟨reply, host, effect, prows⟩ := native.after
  set A := permitTaken q.udp (handlePort (ups h) hd) reply with hA
  set P := PendingSend.after q.udp.host (Event.permitBootstrap (Message := Msg) (handlePort (ups h) hd)) (.bootstrap reply) with hP
  set tagged' := tagged.map fun e => (e.1, P e.2) with htagged'
  set after : RunWithResolution :=
    { udp := { q.udp with host := host, sending := q.udp.sending.map A }
      pending := q.pending.map P } with hafter
  have hrowsP : ∀ i : Usize, pendingAtRow i tagged' = (pendingAtRow i tagged).map P :=
    fun i => pendingAtRow_map i P tagged
  have hPA : ∀ packet : PendingSend, (P packet).taken = A packet.taken := fun packet =>
    PendingSend.taken_after _ _ _ packet
  have agrees : after.agrees := by
    show (q.pending.map P).map PendingSend.taken = q.udp.sending.map A
    rw [← related.agrees, List.map_map, List.map_map]
    exact List.map_congr_left fun packet _ => hPA packet
  have ordinary : RunStep (Message := Msg) q.udp (.step (Event.permitBootstrap (Message := Msg) (handlePort (ups h) hd)) (.bootstrap reply)) after.udp :=
    runStep_step_iff.mpr
      { send_error_room := fun _ eq => by cases eq
        unreachable := fun _ _ _ eq => by cases eq
        not_bound := nofun
        step := effect.step
        sending := rfl
        errors := rfl
        ephemeral_binds := rfl
        sockets := rfl }
  have step : ResolutionEvent.step facts q (.ordinary (.step (Event.permitBootstrap (Message := Msg) (handlePort (ups h) hd)) (.bootstrap reply))) after :=
    ⟨related.agrees, agrees, trivial, ordinary, rfl⟩
  have held := ledger.extend [.above (.call (.PermitBootstrap hd, out)), .up (.answer (x, out))] related.held
    (runs_one step)
    (by change (Udp.Host.Ev.step (Event.permitBootstrap (Message := Msg) (handlePort (ups h) hd)) (.bootstrap reply)).below.map Sum.inl ++ [] = []; rfl)
    (by
      change (Udp.Host.Ev.step (Event.permitBootstrap (Message := Msg) (handlePort (ups h) hd)) (.bootstrap reply)).above ++ [] = _
      rw [List.append_nil, call_reading]
      rfl)
    (by
      change List.Forall₂ udpResolutionReading.up [.answer (x, out)]
        ((Udp.Host.Ev.step (Event.permitBootstrap (Message := Msg) (handlePort (ups h) hd)) (.bootstrap reply)).up ++ [])
      exact .cons ((udpReading_up_iff (.answer (x, out)) (.result (.bootstrap reply))).2 effect.answer) .nil)
    (by
      change List.Forall₂ udpResolutionReading.down []
        ((Udp.Host.Ev.step (Event.permitBootstrap (Message := Msg) (handlePort (ups h) hd)) (.bootstrap reply)).down ++ [])
      exact .nil)
  obtain ⟨g, canonical, rowView⟩ := related.row_witness
  have rowView' := prows.rows g rowView
  refine ⟨x, next, after,
    [.ordinary (.step (Event.permitBootstrap (Message := Msg) (handlePort (ups h) hd)) (.bootstrap reply))],
    tagged', native.returns, ?_, ?_⟩
  · refine .of_sends rows held (by rw [ups_append]; exact effect.sim) agrees ?_ (by rw [ups_append]; exact rowView')
      (fun i _ => ?_) (fun entry member => ?_) fun i sock inside read => ?_
    · show tagged'.map Prod.snd = q.pending.map P
      rw [htagged', List.map_map, ← related.queueMap, List.map_map]
      rfl
    · rw [canonical, hrowsP, List.map_map, List.map_map]
      exact List.map_congr_left fun packet _ => (hPA packet).symm
    · obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
      exact (related.tagPresent old oldMember).1
    · rw [hrowsP]
      rcases prows.waits i inside with ⟨_, absent⟩ | ⟨old, new, oldRead, newRead, waits⟩
      · cases Library.ok_inj (absent.symm.trans read)
      · obtain rfl := Option.some.inj (Library.ok_inj (newRead.symm.trans read))
        exact (waits _ (related.waits i old inside oldRead)).congr (fun es met pay v => ⟨es, met, pay, v, rfl⟩)
          (by rw [List.map_map]; rfl)
  · intro sound empty packet member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    exact sound empty old oldMember

theorem ResolutionCallRel.end_bootstrap {c : Cfg} {facts : Facts} {ledger : Ledger facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c ledger n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next after events,
      Udp.call mem s now (.EndBootstrap hd) out = ok (x, next, out) ∧
      ResolutionCallRel mem c ledger n next (l ++ events)
        (h ++ [.above (.call (.EndBootstrap hd, out)), .up (.answer (x, out))]) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨x, next, native⟩ := end_sim mem rows related.sim now hd out
  obtain ⟨host, effect, queues⟩ := native.after
  exact ⟨x, next, _, _, native.returns, related.host_call
    (event := .endBootstrap (handlePort (ups h) hd)) (reply := .bootstrap .ended)
    (after := { q.udp with host }) queues effect (fun _ h _ => by cases h) nofun trivial rfl rfl rfl rfl
    (by rw [call_reading]; rfl) rfl rfl rfl⟩

#print axioms ResolutionCallRel.close
#print axioms ResolutionCallRel.query
#print axioms ResolutionCallRel.receive
#print axioms ResolutionCallRel.permit_bootstrap
#print axioms ResolutionCallRel.end_bootstrap

end UdpLayerTop
