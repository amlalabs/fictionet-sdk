import RfcFormUdp.ResolutionReportSlot
import UdpLayer.Inv.CallRel
import UdpLayer.Lemmas.Bridge
import UdpLayer.Step.Close
import UdpLayer.Step.Boot
import UdpLayer.Step.Query
import UdpLayer.Step.Receive
import UdpLayer.Inv.SendQueues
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
    simp only [Udp.call, access.row_mut, bind_ok, uncurry_apply_pair, noWrite] at run
    have matching := (Prod.mk.inj (Library.ok_inj run)).2
    have nextEq := (Prod.mk.inj matching).1
    subst next
    exact SameSendQueues.refl rows s.rows
  | some sock =>
    simp only [Udp.call, access.row_mut, UdpQueue.close_eq, bind_ok, uncurry_apply_pair] at run
    have matching := (Prod.mk.inj (Library.ok_inj run)).2
    have nextEq := (Prod.mk.inj matching).1
    subst next
    exact SameSendQueues.write rows access.row access.row_mut rfl rfl

/-- A receive-only update can use the new receive simulation together with the
old socket-indexed SEND witness. Equal request metadata is irrelevant. -/
theorem ResolutionCallRel.same_send_queues {c : Cfg} {facts : Facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged} {l' h' q'}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (queues : SameSendQueues mem s.rows next.rows)
    (run : Rfc.Runs (fun state : RunWithResolution =>
      facts.Coherent ∧ state = { udp := { host := { ports := [] } } })
      (ResolutionEvent.step facts) l' q')
    (kept : Kept (formWithResolution Msg facts) udpResolutionReading l' h')
    (sim : Sim mem c next q'.udp (ups h') n)
    (agrees : q'.agrees) (pending : q'.pending = q.pending) :
    ResolutionCallRel mem c facts n next l' h' q' tagged := by
  have rowBefore {i sock} (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows i =
      ok (some sock)) :
      ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old) ∧
        sock.tx = old.tx ∧ sock.wait_v6 = old.wait_v6 := by
    rcases queues i with ⟨_, absent⟩ | ⟨old, new, oldRead, newRead, tx, wait⟩
    · rw [absent] at read
      cases Library.ok_inj read
    · obtain rfl := Option.some.inj (Library.ok_inj (newRead.symm.trans read))
      exact ⟨old, oldRead, tx, wait⟩
  obtain ⟨_, seen, _, _⟩ := sim.rows
  refine ⟨run, kept, sim, agrees, related.queueMap.trans pending.symm, ?_, ?_,
    related.tailsReady, ?_, ?_⟩
  · intro i sock inside read nonempty
    obtain ⟨old, oldRead, tx, wait⟩ := rowBefore read
    rw [tx] at nonempty
    rw [wait]
    exact related.heads i old inside oldRead nonempty
  · intro i sock inside read
    obtain ⟨old, oldRead, tx, _⟩ := rowBefore read
    have recv := seen i sock inside read
    refine ⟨recv.handle, recv.rx, ?_⟩
    rw [tx]
    exact (related.fifo i old inside oldRead).tx
  · intro entry member
    obtain ⟨inside, old, read⟩ := related.tagPresent entry member
    rcases queues entry.1 with ⟨absent, _⟩ | ⟨_, sock, _, newRead, _, _⟩
    · rw [absent] at read
      cases Library.ok_inj read
    · exact ⟨inside, sock, newRead⟩
  · intro i sock inside slot empty
    obtain ⟨old, oldRead, tx, wait⟩ := rowBefore slot
    rw [tx] at empty
    rw [wait]
    exact related.emptyReady i old inside oldRead empty

private theorem call_reading {h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr)}
    (request : Qy) (answer : An) :
    tookAbove udpResolutionReading h [.above (.call request), .up (.answer answer)] =
      [callOf (ups h) request] :=
  congrArg List.singleton (udpReading_above_call_eq (ups h) request)

private theorem ResolutionCallRel.host_call {c : Cfg} {facts : Facts} {n : Usize}
    {s next : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (queues : SameSendQueues mem s.rows next.rows)
    {request : Qy} {answer : An} {event : Event Msg} {reply : Udp.Host.Result Msg}
    {after : Run}
    (effect : HostAnswer mem c q.udp.host event reply after.host answer next after (ups h) n)
    (noEnd : ∀ p, event = .permitBootstrap p → reply = .bootstrap .permitted → False)
    (fact : (Udp.Host.Ev.step event reply).Factual facts q.udp)
    (sending : after.sending = q.udp.sending) (errors : after.errors = q.udp.errors)
    (ephemeral : after.ephemeralBinds =
      nextEphemeralBinds (Message := Msg) q.udp.ephemeralBinds event reply)
    (readCall : (Udp.Host.Ev.step event reply).above =
      tookAbove udpResolutionReading h [.above (.call request), .up (.answer answer)])
    (reads : (Udp.Host.Ev.step event reply).below = [])
    (writes : (Udp.Host.Ev.step event reply).down = [])
    (replies : (Udp.Host.Ev.step event reply).up = [.result reply]) :
    ResolutionCallRel mem c facts n next (l ++ [.ordinary (.step event reply)])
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
        step := effect.step
        sending := sending.trans (sending_after_eq_self noEnd _).symm
        errors
        ephemeral_binds := ephemeral }
  have agrees : ({ q with udp := after } : RunWithResolution).agrees :=
    related.agrees.trans sending.symm
  have step : ResolutionEvent.step facts q (.ordinary (.step event reply)) { q with udp := after } :=
    ⟨related.agrees, agrees, fact, ordinary, (pending_after_eq_self noEnd _).symm⟩
  have run := Rfc.Runs.snoc related.run step
  have kept := extend_kept related.kept ⟨_, run⟩
    (xs := [.above (.call request), .up (.answer answer)])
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
  refine ⟨related.same_send_queues queues run kept (by rw [ups_append]; exact effect.sim) agrees rfl, ?_⟩
  intro stable
  exact stable.ordinary step (fun _ impossible => by cases impossible)

theorem ResolutionCallRel.close {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next after events,
      Udp.call mem s now (.Close hd) out = ok (x, next, out) ∧
      ResolutionCallRel mem c facts n next (l ++ events)
        (h ++ [.above (.call (.Close hd, out)), .up (.answer (x, out))]) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨x, next, native⟩ := close_sim mem rows related.sim now hd out
  obtain ⟨host, effect⟩ := native.after
  exact ⟨x, next, _, _, native.returns, related.host_call
    (event := .close (handlePort (ups h) hd)) (reply := .closed) (after := { q.udp with host })
    (close_keeps_send_queues rows native.returns) effect (fun _ h _ => by cases h) trivial rfl rfl rfl (by rw [call_reading]; rfl) rfl rfl rfl⟩

theorem ResolutionCallRel.query {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (cfg : CfgOk c) (view : facts.host = hostViewOf c)
    (now : U64) (query : fictionet_interface_datagrams.Query fictionet_core.addresses.Address)
    (out : Slice U8) :
    ∃ x next after events,
      Udp.call mem s now (.Query query) out = ok (x, next, out) ∧
      ResolutionCallRel mem c facts n next (l ++ events)
        (h ++ [.above (.call (.Query query, out)), .up (.answer (x, out))]) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨x, next, native⟩ := query_sim mem cfg related.sim now query out
  obtain ⟨_, effect⟩ := native.after
  have called := native.returns
  unfold Udp.call at called
  obtain ⟨_, _, recorded⟩ := Library.bind_eq_ok.mp called
  obtain rfl := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj recorded)).2).1
  exact ⟨x, s, _, _, native.returns, related.host_call
    (SameSendQueues.refl rows s.rows) effect (fun _ h _ => by cases h) view.symm rfl rfl rfl (by rw [call_reading]; rfl) rfl rfl rfl⟩

theorem ResolutionCallRel.receive {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next out' after events,
      Udp.call mem s now (.Receive hd) out = ok (x, next, out') ∧
      ResolutionCallRel mem c facts n next (l ++ events)
        (h ++ [.above (.call (.Receive hd, out)), .up (.answer (x, out'))]) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨x, next, out', native⟩ := receive_sim mem rows related.sim now hd out
  obtain ⟨reply, host, effect, queues⟩ := native.after
  exact ⟨x, next, out', _, _, native.returns,
    related.host_call (event := .receive (handlePort (ups h) hd) (some out.length)) (reply := reply)
      (after := { q.udp with host }) queues effect (fun _ h _ => by cases h) trivial rfl rfl rfl
      (by rw [call_reading]; rfl) rfl rfl rfl⟩

/-- The occurrences of a socket's queue, each after an event. -/
theorem pendingAtRow_map (i : Usize) (tagged : List (Usize × PendingSend))
    (F : PendingSend → PendingSend) :
    pendingAtRow i (tagged.map fun e => (e.1, F e.2)) = (pendingAtRow i tagged).map F := by
  unfold pendingAtRow
  rw [List.filterMap_map, List.map_filterMap]
  congr 1
  funext e
  simp only [Function.comp_apply]
  split <;> rfl

/-- The application's call about a socket's bootstrap permission, read with
the occurrences of the sends taken: a permission given to a socket that held
none ends the sends held from 0.0.0.0 on its port, each occurrence after it. -/
theorem ResolutionCallRel.permit_bootstrap {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (hM : UdpLayerRfc.Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next after events tagged',
      Udp.call mem s now (.PermitBootstrap hd) out = ok (x, next, out) ∧
      ResolutionCallRel mem c facts n next (l ++ events)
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
    fun i => pendingAtRow_map i tagged P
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
        step := effect.step
        sending := rfl
        errors := rfl
        ephemeral_binds := rfl }
  have step : ResolutionEvent.step facts q (.ordinary (.step (Event.permitBootstrap (Message := Msg) (handlePort (ups h) hd)) (.bootstrap reply))) after :=
    ⟨related.agrees, agrees, trivial, ordinary, rfl⟩
  have run := Rfc.Runs.snoc related.run step
  have kept := extend_kept related.kept ⟨_, run⟩
    (xs := [.above (.call (.PermitBootstrap hd, out)), .up (.answer (x, out))])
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
  have shape := prows.shape
  have rowBefore {i sock} (read : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row next.rows i =
      ok (some sock)) :
      ∃ old, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok (some old) ∧
        sock.tx.len = old.tx.len ∧ sock.wait_v6 = old.wait_v6 := by
    rcases shape i with ⟨_, absent⟩ | ⟨old, new, oldRead, newRead, len, wait⟩
    · rw [absent] at read
      cases Library.ok_inj read
    · obtain rfl := Option.some.inj (Library.ok_inj (newRead.symm.trans read))
      exact ⟨old, oldRead, len, wait⟩
  refine ⟨x, next, after,
    [.ordinary (.step (Event.permitBootstrap (Message := Msg) (handlePort (ups h) hd)) (.bootstrap reply))],
    tagged', native.returns, ?_, ?_⟩
  · refine ⟨run, kept, (by rw [ups_append]; exact effect.sim), agrees, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show tagged'.map Prod.snd = q.pending.map P
      rw [htagged', List.map_map, ← related.queueMap, List.map_map]
      rfl
    · intro i sock inside read nonempty
      obtain ⟨old, oldRead, len, wait⟩ := rowBefore read
      rw [len] at nonempty
      obtain ⟨packet, head, status⟩ := related.heads i old inside oldRead nonempty
      have head' : (pendingAtRow i tagged).head? = some packet := head
      refine ⟨P packet, ?_, by rw [wait]; exact status⟩
      change (pendingAtRow i tagged').head? = some (P packet)
      rw [hrowsP, List.head?_map]
      rw [head']
      rfl
    · intro i sock inside read
      have row := rowView'.1 i sock inside read
      dsimp only at row
      rw [canonical i] at row
      rw [hrowsP, List.map_map]
      have hmap : (pendingAtRow i tagged).map (PendingSend.taken ∘ P) =
          ((pendingAtRow i tagged).map PendingSend.taken).map A := by
        rw [List.map_map]
        exact List.map_congr_left fun packet _ => hPA packet
      rw [hmap, ups_append]
      exact row
    · intro i packet member
      rw [hrowsP, ← List.map_drop] at member
      obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
      exact related.tailsReady i old oldMember
    · intro entry member
      rw [htagged', List.mem_map] at member
      obtain ⟨old, oldMember, rfl⟩ := member
      obtain ⟨inside, sock, read⟩ := related.tagPresent old oldMember
      refine ⟨inside, ?_⟩
      rcases shape old.1 with ⟨absent, _⟩ | ⟨_, new, _, newRead, _, _⟩
      · rw [absent] at read
        cases Library.ok_inj read
      · exact ⟨new, newRead⟩
    · intro i sock inside slot empty
      obtain ⟨old, oldRead, len, wait⟩ := rowBefore slot
      rw [len] at empty
      rw [wait]
      exact related.emptyReady i old inside oldRead empty
  · intro sound empty
    intro packet member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    exact sound empty old oldMember

theorem ResolutionCallRel.end_bootstrap {c : Cfg} {facts : Facts} {n : Usize}
    {s : Udp X M P R AD} {l h q tagged}
    (related : ResolutionCallRel mem c facts n s l h q tagged)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next after events,
      Udp.call mem s now (.EndBootstrap hd) out = ok (x, next, out) ∧
      ResolutionCallRel mem c facts n next (l ++ events)
        (h ++ [.above (.call (.EndBootstrap hd, out)), .up (.answer (x, out))]) after tagged ∧
      (q.ReportSlotSound → after.ReportSlotSound) := by
  obtain ⟨x, next, native⟩ := end_sim mem rows related.sim now hd out
  obtain ⟨host, effect, queues⟩ := native.after
  exact ⟨x, next, _, _, native.returns, related.host_call
    (event := .endBootstrap (handlePort (ups h) hd)) (reply := .bootstrap .ended)
    (after := { q.udp with host }) queues effect (fun _ h _ => by cases h) trivial rfl rfl rfl
    (by rw [call_reading]; rfl) rfl rfl rfl⟩

#print axioms ResolutionCallRel.close
#print axioms ResolutionCallRel.query
#print axioms ResolutionCallRel.receive
#print axioms ResolutionCallRel.permit_bootstrap
#print axioms ResolutionCallRel.end_bootstrap

end UdpLayerTop
