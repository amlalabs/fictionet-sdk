import StackProofs.Top.Glue.PollUdpConfiguredPull
import StackProofs.Top.Driven.Rel
import UdpLayer.Step.Arrive
import UdpLayer.Step.Bind
import UdpLayer.Step.BindAt
import UdpLayer.Step.Close
import UdpLayer.Step.Boot
import UdpLayer.Step.Query
import UdpLayer.Step.Receive
import UdpLayer.Step.Send

/-! Evolved-configuration UDP ingress (`arrive`), all seven ordinary `ToUdp`
calls (`Bind`, `Close`, `Send`, `Receive`, `Query`, `PermitBootstrap`,
`EndBootstrap`), and the complete `MeetsRfc.arrive` / `MeetsRfc.call` clauses
for `udpApiWithPull mem (StackDriven.udpApi mem)` over `UdpConfiguredStableRel`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ConfiguredCalls

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple mem
private abbrev uRowsCall (mem : memory.Memory UM U P Rows Addr) := mem.fictionet_corelayerRowsSelf_RowsSocketInst

private theorem close_keeps_send_queues_cfg {mem : memory.Memory UM U P Rows Addr}
    (rows : RowsOk (uRowsCall mem))
    {s next : UdpState} {now : U64} {hd : Usize} {out : Slice U8}
    {x : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg)}
    (run : Udp.call mem s now (.Close hd) out = ok (x, next, out)) :
    SameSendQueues mem s.rows next.rows := by
  obtain ⟨slot, put, access⟩ := rows.law.agree s.rows hd
  cases slot with
  | none =>
    have noWrite := rows.none_back s.rows hd put access.row_mut
    simp only [Udp.call, access.row_mut, bind_ok, uncurry_apply_pair, noWrite] at run
    have nextEq := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj run)).2).1
    subst next
    exact SameSendQueues.refl rows s.rows
  | some sock =>
    simp only [Udp.call, access.row_mut, UdpQueue.close_eq, bind_ok, uncurry_apply_pair] at run
    have nextEq := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj run)).2).1
    subst next
    exact SameSendQueues.write rows access.row access.row_mut rfl rfl

private theorem send_fifo_length_cfg {mem : memory.Memory UM U P Rows Addr}
    {c : Cfg} {q : Udp.Host.Run} {history : List Up'} {i : Usize}
    {sock : Socket U P} {g : List Udp.Host.Taken}
    (row : Row mem.coreconvertAsRefSelf_MetaSliceMetaInst
      mem.coreconvertAsRefSelf_PayloadSliceU8Inst c q history i sock g) :
    sock.tx.len.val = g.length := by
  obtain ⟨_, _, _, tx⟩ := row.tx
  exact tx.view.len.trans tx.sends.length_eq

private theorem pendingAtRow_append_cfg {i j : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {packet : Udp.Host.PendingSend} :
    pendingAtRow j (tagged ++ [(i, packet)]) =
      if j = i then pendingAtRow j tagged ++ [packet] else pendingAtRow j tagged := by
  by_cases chosen : j = i
  · subst j; simp [pendingAtRow, List.filterMap_append]
  · simp [pendingAtRow, List.filterMap_append, chosen, Ne.symm chosen]

/-- Incoming IP datagram or ICMP notice on `UdpConfiguredStable` under the
live effective configuration (including acquiring-mode bootstrap datagrams and
port-unreachable refusals). -/
theorem UdpConfiguredStable.arrive {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    (now : U64) (b : Bl) (evidence : Udp.Host.udpArrivalEvidence b) :
    ∃ a next q' es,
      (UdpTakes mem).arrive s now b = ok (a, next) ∧
      a ≠ .Held ∧ Hands Udp.Host.udpBack b a ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es) (h ++ .below b :: answer a) q' tagged ∧
      q'.live = q.live := by
  let c := cfgWithLive c₀ q.live
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have lfLive := layerFactsOf_effective lf q.live
  obtain ⟨a, next, native⟩ :=
    arrive_sim mem metaLaw payload rows st.body.sim.config.cfg_ok st.body.sim now b fLive
      lfLive.settings lfLive.host_addresses lfLive.send_tunnel_ports evidence
  obtain ⟨ev, udp, result⟩ := native.event
  let afterRes : Udp.Host.RunWithResolution := { q.res with udp }
  let q' : RunWithConfig := { res := afterRes, live := q.live }
  have agrees : afterRes.agrees := st.body.agrees.trans result.sending.symm
  have hResStep : Udp.Host.ResolutionEvent.step fLive q.res (.ordinary ev) afterRes :=
    ⟨st.body.agrees, agrees, result.factual, result.step, result.pending _⟩
  have hRun' := Rfc.Runs.snoc st.run
    (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base (.ordinary ev))) q' from ⟨rfl, hResStep⟩)
  let xs : List UdpPullHistoryItem := .below b :: answer a
  have hKept' := kept_append_cfg_base_events (events := [.ordinary ev]) (step := xs) st.kept ⟨q', hRun'⟩
    (by
      have rest : tookBelow udpPullReading (h ++ [.below b]) (answer a) = [] := by cases a <;> rfl
      change ev.below.map Sum.inl ++ [] = _
      rw [result.below]
      change [Sum.inl (belowOf (.record b))] ++ [] =
        [Sum.inl (Udp.Host.udpReading.below (downs h) (.record b))] ++
          tookBelow udpPullReading (h ++ [.below b]) (answer a)
      rw [rest, udpReading_below_eq])
    (by
      have rest : tookAbove udpPullReading (h ++ [.below b]) (answer a) = [] := by cases a <;> rfl
      change (ev.above ++ []).map (Sum.inl : Udp.Host.Call → Sum Udp.Host.Call Unit) = _
      rw [result.above]
      simp only [xs, tookAbove, rest, List.append_nil]; rfl)
    (by
      have records : ups xs = match (generalizing := false) a with | .Up x => [.record x] | _ => [] := by
        cases a <;> rfl
      change List.Forall₂ udpPullReading.up (ups xs) ((ev.up ++ []).map Sum.inl)
      rw [records, List.append_nil, List.forall₂_map_right_iff]
      have hup := result.up
      generalize hus : ev.up = us at hup ⊢
      cases a with
      | Up x => cases hup with | cons h1 h2 => cases h2; exact .cons ((udpReading_up_iff (.record x) _).2 h1) .nil
      | Done | Held | Refused _ => cases hup; exact .nil)
    (by
      have refusals : downs xs =
          match (generalizing := false) a with | .Refused reason => [.refusal reason] | _ => [] := by
        cases a <;> rfl
      change List.Forall₂ udpPullReading.down (downs xs) (ev.down ++ [])
      rw [refusals, List.append_nil]
      exact result.down.imp (fun x y read => (udpReading_down_iff x y).2 read))
  refine ⟨a, next, q', [.pull (.base (.ordinary ev))], native.arrive, native.not_held, native.hands,
    st.same_send_queues native.sendQueues rfl hRun' hKept' ?_ agrees rfl
      (st.slotSound.ordinary hResStep result.noDelivery),
    rfl⟩
  rw [projectUdpHistory_append, ups_append]
  cases a <;> exact result.sim

/-- Exact `MeetsRfc.arrive` clause for `UdpConfiguredStableRel` over
`udpConfiguredForm facts₀ c₀`, `udpPullReading`, and `udpArrivalEvidence`. -/
theorem udpConfiguredStableRel_arrive {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    (now : U64) (b : Bl) (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    let r := udpConfiguredForm facts₀ c₀
    withArrivalEvidence (some Udp.Host.udpArrivalEvidence) b
      (∃ a s', (UdpTakes mem).arrive s now b = ok (a, s') ∧ Hands Udp.Host.udpBack b a ∧
        ((∃ es, (a ≠ .Held → UdpConfiguredStableRel mem c₀ facts₀ n s' (l ++ es) (h ++ .below b :: answer a)) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
          (a = .Held → HeldThen (UdpTakes mem) r (fun _ _ => True)
            (UdpConfiguredStableRel mem c₀ facts₀ n) s' (l ++ es) (h ++ [.below b]) now) ∧
          ∀ x, a = .Up x → ∀ why : Ur, True → ∃ s'' es', (UdpTakes mem).refused s' now why = ok s'' ∧
            UdpConfiguredStableRel mem c₀ facts₀ n s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
         (a = .Done ∧ (OwesPrepare (UdpTakes mem) s now ∨ HeldBack (UdpTakes mem) s now) ∧
          r.controlOnly l (udpPullReading.below (downs h) (.record b)) ∧
          ∃ es, UdpConfiguredStableRel mem c₀ facts₀ n s' (l ++ es) (h ++ [.offered b]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))) := by
  intro r received
  obtain ⟨q, tagged, st⟩ := rel
  obtain ⟨a, next, q', es, hArr, notHeld, hands, st', _⟩ :=
    st.arrive metaLaw payload rows lf now b received
  refine ⟨a, next, hArr, hands, Or.inl ⟨es, fun _ => ⟨q', tagged, st'⟩,
    udpConfiguredForm_at _ _ _ _, st'.onTime rows lf.send_facts _ _,
    (fun hH => (notHeld hH).elim), fun x _ why _ => ?_⟩⟩
  have refused := st'.upper_refusal rows why
  exact ⟨next, [.pull (.base (.ordinary .upperRefusal))], rfl,
    ⟨q', tagged, by simpa only [List.append_assoc] using refused⟩,
    udpConfiguredForm_at _ _ _ _, refused.onTime rows lf.send_facts _ _⟩

private theorem UdpConfiguredStable.keep_bind_step {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    {req : fictionet_interface_datagrams_with_ports.BindRequest} {out : Slice U8}
    {answer : Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize Msg)}
    {next : UdpState} {g : Nat → List Udp.Host.Taken}
    (canonical : ∀ i : Usize, g i.val = (pendingAtRow i tagged).map Udp.Host.PendingSend.taken)
    (step : BindStep mem (cfgWithLive c₀ q.live) s q.res.udp (ups (projectUdpHistory h)) n
      g req out answer next) :
    ∃ q' es, UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
      (h ++ [.above (.call (.inl (.Bind req, out))), .up (.answer (.inl (answer, out)))]) q' tagged ∧
      q'.live = q.live := by
  let c := cfgWithLive c₀ q.live
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have lfLive := layerFactsOf_effective lf q.live
  obtain ⟨reply, host, result, keptQueues⟩ := step
  let selection := ephemeralDrawOf c.ephemeralKey q.res.udp.ephemeralBinds q.res.udp.host.ports (bindOf req)
  let command : Udp.Host.Event Msg :=
    .bind (hostAddressesOf c) ephemeralFacts selection (bindOf req) (some c.slotCount)
  let event : Udp.Host.Ev Msg := .step command (.bind reply)
  let afterRes : Udp.Host.RunWithResolution :=
    { q.res with udp := { q.res.udp with
        host
        ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.res.udp.ephemeralBinds command (.bind reply) } }
  let q' : RunWithConfig := { res := afterRes, live := q.live }
  let xs : List UdpPullHistoryItem :=
    [.above (.call (.inl (.Bind req, out))), .up (.answer (.inl (answer, out)))]
  have factual : event.Factual fLive q.res.udp :=
    ⟨lfLive.host_addresses.symm, lfLive.ephemeral.symm, by rw [lfLive.ephemeral_draw], lfLive.max_ports.symm⟩
  have noEnd : ∀ p, command = .permitBootstrap p →
      (Udp.Host.Result.bind reply : Udp.Host.Result Msg) = .bootstrap .permitted → False :=
    fun _ impossible _ => by dsimp only [command] at impossible; cases impossible
  have udpStep : Udp.Host.RunStep q.res.udp event afterRes.udp := Udp.Host.runStep_step_iff.mpr
    { send_error_room := fun _ impossible => by dsimp only [command] at impossible; cases impossible
      unreachable := fun _ _ _ impossible => by dsimp only [command] at impossible; cases impossible
      step := result.step
      sending := (Udp.Host.sending_after_eq_self noEnd _).symm
      errors := rfl
      ephemeral_binds := rfl }
  have hResStep : Udp.Host.ResolutionEvent.step fLive q.res (.ordinary event) afterRes :=
    ⟨st.body.agrees, st.body.agrees, factual, udpStep, (Udp.Host.pending_after_eq_self noEnd _).symm⟩
  have hRun' := Rfc.Runs.snoc st.run
    (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base (.ordinary event))) q' from ⟨rfl, hResStep⟩)
  have hKept' := kept_append_cfg_base_events (events := [.ordinary event]) (step := xs) st.kept ⟨q', hRun'⟩
    rfl
    (by
      change [_] = [udpPullReading.above (ups h) (.call (.inl (.Bind req, out)))]
      rw [udpPullReading_above_call_inl]; rfl)
    (.cons ((udpReading_up_iff (.answer (answer, out)) (.result (.bind reply))).2 result.answer) .nil)
    .nil
  have sim' : Sim mem c next afterRes.udp (ups (projectUdpHistory (h ++ xs))) n := by
    rw [projectUdpHistory_append, ups_append]; exact result.sim
  have slot' : afterRes.ReportSlotSound :=
    st.slotSound.ordinary hResStep (fun _ impossible => by dsimp only [event] at impossible; cases impossible)
  refine ⟨q', [.pull (.base (.ordinary event))], ?_, rfl⟩
  rcases keptQueues with sameRows | ⟨i, old, new, readOld, read, wait, length, nextRows⟩
  · have frame : SameSendQueues mem s.rows next.rows := by rw [sameRows]; exact SameSendQueues.refl rows s.rows
    exact st.same_send_queues frame rfl hRun' hKept' sim' st.body.agrees rfl slot'
  · refine ⟨hRun', hKept', sim'.config.send_error, ⟨sim', st.body.agrees, st.body.queueMap, ?_, ?_,
      st.body.tailsReady, ?_, ?_⟩, slot'⟩
    · intro j sock inside slot nonempty
      rw [read j] at slot
      by_cases selected : j = i
      · subst j; rw [ite_eq_left rfl] at slot
        obtain rfl := Option.some.inj (Library.ok_inj slot.symm)
        rw [length] at nonempty; rw [wait]; exact st.body.heads i old inside readOld nonempty
      · rw [ite_eq_right selected] at slot; exact st.body.heads j sock inside slot nonempty
    · intro j sock inside slot
      rw [projectUdpHistory_append, ups_append, ← canonical]
      exact nextRows.1 j sock inside slot
    · intro entry member
      obtain ⟨inside, socket, slot⟩ := st.body.tagPresent entry member
      refine ⟨inside, ?_⟩
      rw [read entry.1]
      by_cases selected : entry.1 = i
      · rw [ite_eq_left selected]; exact ⟨new, rfl⟩
      · rw [ite_eq_right selected]; exact ⟨socket, slot⟩
    · intro j sock inside slot empty
      rw [read j] at slot
      by_cases selected : j = i
      · subst j; rw [ite_eq_left rfl] at slot
        obtain rfl := Option.some.inj (Library.ok_inj slot.symm)
        rw [length] at empty; rw [wait]; exact st.body.emptyReady i old inside readOld empty
      · rw [ite_eq_right selected] at slot; exact st.body.emptyReady j sock inside slot empty

/-- `ToUdp.Bind` on `UdpConfiguredStable` under live host addresses and ephemeral draw. -/
theorem UdpConfiguredStable.bind {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    (now : U64) (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    ∃ answer next q' es,
      Udp.call mem s now (.Bind req) out = ok (answer, next, out) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Bind req, out))), .up (.answer (.inl (answer, out)))]) q' tagged ∧
      q'.live = q.live := by
  obtain ⟨g, canonical, rowView⟩ := st.body.row_witness
  obtain ⟨answer, next, native⟩ :=
    bind_sim_from_rows mem metaLaw rows st.body.sim.config.cfg_ok st.body.sim now rowView req out
  obtain ⟨q', es, kept, liveEq⟩ := st.keep_bind_step rows lf canonical native.after
  exact ⟨answer, next, q', es, native.returns, kept, liveEq⟩

/-- A bind on the native selected row uses the same configured call history,
including the effective address configuration and the actual ephemeral draw. -/
theorem UdpConfiguredStable.bind_at {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    {slot : Usize} (free : Free (uRowsCall mem) s.rows slot)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    ∃ answer next q' es, Udp.bind_at mem s slot req = ok (answer, next) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Bind req, out))),
          .up (.answer (.inl (some (.Bound answer (boundHandle slot answer)), out)))]) q' tagged ∧
      q'.live = q.live := by
  obtain ⟨g, canonical, rowView⟩ := st.body.row_witness
  obtain ⟨answer, next, native⟩ :=
    bind_at_sim_from_rows mem metaLaw rows st.body.sim.config.cfg_ok st.body.sim rowView free req out
  obtain ⟨q', es, kept, liveEq⟩ := st.keep_bind_step rows lf canonical native.after
  exact ⟨answer, next, q', es, native.returns, kept, liveEq⟩

/-- `ToUdp.Close` on `UdpConfiguredStable`. -/
theorem UdpConfiguredStable.close {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsCall mem)) (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next q' es,
      Udp.call mem s now (.Close hd) out = ok (x, next, out) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Close hd, out))), .up (.answer (.inl (x, out)))]) q' tagged ∧
      q'.live = q.live := by
  obtain ⟨x, next, native⟩ := close_sim mem rows st.body.sim now hd out
  obtain ⟨host, effect⟩ := native.after
  exact ⟨x, next, _, _, native.returns, st.host_call
    (event := .close (handlePort (ups (projectUdpHistory h)) hd)) (reply := .closed)
    (after := { q.res.udp with host }) (close_keeps_send_queues_cfg rows native.returns)
    effect (fun _ h _ => by cases h) trivial rfl rfl rfl rfl rfl rfl rfl, rfl⟩

/-- `ToUdp.Query` on `UdpConfiguredStable` under live `hostViewOf`. -/
theorem UdpConfiguredStable.query {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    (now : U64) (query : fictionet_interface_datagrams.Query fictionet_core.addresses.Address)
    (out : Slice U8) :
    ∃ x next q' es,
      Udp.call mem s now (.Query query) out = ok (x, next, out) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Query query, out))), .up (.answer (.inl (x, out)))]) q' tagged ∧
      q'.live = q.live := by
  have lfLive := layerFactsOf_effective lf q.live
  obtain ⟨x, next, native⟩ := query_sim mem st.body.sim.config.cfg_ok st.body.sim now query out
  obtain ⟨_, effect⟩ := native.after
  have called := native.returns
  unfold Udp.call at called
  obtain ⟨_, _, recorded⟩ := Library.bind_eq_ok.mp called
  obtain rfl := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj recorded)).2).1
  exact ⟨x, s, _, _, native.returns, st.host_call
    (SameSendQueues.refl rows s.rows) effect (fun _ h _ => by cases h) lfLive.host.symm
    rfl rfl rfl rfl rfl rfl rfl, rfl⟩

/-- `ToUdp.Receive` on `UdpConfiguredStable`. -/
theorem UdpConfiguredStable.receive {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsCall mem)) (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next out' q' es,
      Udp.call mem s now (.Receive hd) out = ok (x, next, out') ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Receive hd, out))), .up (.answer (.inl (x, out')))]) q' tagged ∧
      q'.live = q.live := by
  obtain ⟨x, next, out', native⟩ := receive_sim mem rows st.body.sim now hd out
  obtain ⟨reply, host, effect, queues⟩ := native.after
  exact ⟨x, next, out', _, _, native.returns, st.host_call
    (event := .receive (handlePort (ups (projectUdpHistory h)) hd) (some out.length))
    (reply := reply) (after := { q.res.udp with host }) queues effect (fun _ h _ => by cases h)
    trivial rfl rfl rfl rfl rfl rfl rfl, rfl⟩

/-- `ToUdp.Send` on `UdpConfiguredStable` under live `sendFactsOf` and slot count. -/
theorem UdpConfiguredStable.send {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    (now : U64) (req : fictionet_interface_datagrams_with_ports.SendRequest (Slice U8)) (out : Slice U8) :
    ∃ x next q' es nextTagged,
      Udp.call mem s now (.Send req) out = ok (x, next, out) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.Send req, out))), .up (.answer (.inl (x, out)))]) q' nextTagged ∧
      q'.live = q.live := by
  let c := cfgWithLive c₀ q.live
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  have lfLive := layerFactsOf_effective lf q.live
  obtain ⟨g, canonical, rowView⟩ := st.body.row_witness
  obtain ⟨x, next, result⟩ :=
    send_sim_from_rows mem metaLaw payload rows st.body.sim.config.cfg_ok st.body.sim now rowView req out
      fLive lfLive.send_facts lfLive.max_ports
  obtain ⟨ev, udp, send, changed⟩ := result.after
  let xs : List UdpPullHistoryItem :=
    [.above (.call (.inl (.Send req, out))), .up (.answer (.inl (x, out)))]
  have sim' : Sim mem c next udp (ups (projectUdpHistory (h ++ xs))) n := by
    rw [projectUdpHistory_append, ups_append]; exact send.sim
  have extend {afterRes : Udp.Host.RunWithResolution}
      (hResStep : Udp.Host.ResolutionEvent.step fLive q.res (.ordinary ev) afterRes) :
      Kept (udpConfiguredForm facts₀ c₀) udpPullReading
        (l ++ [.pull (.base (.ordinary ev))]) (h ++ xs) := by
    have hRun' := Rfc.Runs.snoc st.run
      (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base (.ordinary ev)))
        { res := afterRes, live := q.live } from ⟨rfl, hResStep⟩)
    refine kept_append_cfg_base_events (events := [.ordinary ev]) (step := xs) st.kept ⟨_, hRun'⟩ ?_ ?_ ?_ ?_
    · change ev.below.map Sum.inl ++ [] = []; rw [send.below]; rfl
    · change (ev.above ++ []).map Sum.inl = [udpPullReading.above (ups h) (.call (.inl (.Send req, out)))]
      rw [List.append_nil, send.above, List.map_singleton, udpPullReading_above_call_inl]; rfl
    · change List.Forall₂ udpPullReading.up [.answer (.inl (x, out))] ((ev.up ++ []).map Sum.inl)
      rw [List.append_nil, List.forall₂_map_right_iff]
      have hup := send.up
      generalize hus : ev.up = us at hup ⊢
      cases hup with | cons h1 h2 => cases h2; exact .cons ((udpReading_up_iff (.answer (x, out)) _).2 h1) .nil
    · change List.Forall₂ udpPullReading.down [] (ev.down ++ []); rw [send.down]; exact .nil
  refine ⟨x, next, ?_⟩
  cases ev with
  | step cmd answer =>
    obtain ⟨rfl, reads⟩ := changed
    have noEnd : ∀ p, cmd = .permitBootstrap p → answer = .bootstrap .permitted → False := by
      intro p hp _; subst hp; have above := send.above; simp [Udp.Host.Ev.above] at above
    have hResStep : Udp.Host.ResolutionEvent.step fLive q.res (.ordinary (.step cmd answer)) q.res :=
      ⟨st.body.agrees, st.body.agrees, send.factual, send.step, (Udp.Host.pending_after_eq_self noEnd _).symm⟩
    have hRun' := Rfc.Runs.snoc st.run
      (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base (.ordinary (.step cmd answer)))) q from ⟨rfl, hResStep⟩)
    exact ⟨q, [.pull (.base (.ordinary (.step cmd answer)))], tagged, result.returns,
      st.same_send_queues (SameSendQueues.of_row_eq rows reads) rfl hRun' (extend hResStep)
        sim' st.body.agrees rfl (st.slotSound.ordinary hResStep (fun _ impossible => by cases impossible)),
      rfl⟩
  | take f request source =>
    obtain ⟨i, sock, tx, inside, oldRead, reads, nextRows⟩ := changed
    let packet : Udp.Host.PendingSend := ⟨request, source, .ready, false⟩
    let tagged' := tagged ++ [(i, packet)]
    let afterRes : Udp.Host.RunWithResolution := { udp, pending := q.res.pending ++ [packet] }
    let q' : RunWithConfig := { res := afterRes, live := q.live }
    have advanced := (Udp.Host.runStep_take_iff.mp send.step).sending
    have agrees : afterRes.agrees := by
      change (q.res.pending ++ [packet]).map Udp.Host.PendingSend.taken = udp.sending
      rw [List.map_append, st.body.agrees, advanced]; rfl
    have hResStep : Udp.Host.ResolutionEvent.step fLive q.res (.ordinary (.take f request source)) afterRes :=
      ⟨st.body.agrees, agrees, send.factual, send.step, rfl⟩
    have hRun' := Rfc.Runs.snoc st.run
      (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base (.ordinary (.take f request source)))) q' from ⟨rfl, hResStep⟩)
    have queued : ∀ j, pendingAtRow j tagged' =
        if j = i then pendingAtRow j tagged ++ [packet] else pendingAtRow j tagged :=
      fun _ => pendingAtRow_append_cfg
    have fifo : ∀ j new, j.val < n.val →
        (uRowsCall mem).row next.rows j = ok (some new) →
        Row mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
          c afterRes.udp (ups (projectUdpHistory (h ++ xs))) j new
          ((pendingAtRow j tagged').map Udp.Host.PendingSend.taken) := by
      intro j new within read
      have row := nextRows.1 j new within read
      rw [projectUdpHistory_append, ups_append, queued]
      change Row _ _ c udp (ups (projectUdpHistory h) ++ [.answer (x, out)]) j new _
      by_cases selected : j = i
      · subst j
        simpa only [↓reduceIte, canonical, List.map_append, List.map_cons, List.map_nil, packet,
          Udp.Host.PendingSend.taken] using row
      · have different : j.val ≠ i.val := fun eq => selected (UScalar.eq_of_val_eq eq)
        simpa only [ite_eq_right selected, ite_eq_right different, canonical] using row
    refine ⟨q', [.pull (.base (.ordinary (.take f request source)))], tagged', result.returns,
      ⟨hRun', extend hResStep, sim'.config.send_error, ⟨sim', agrees, ?_, ?_, fifo, ?_, ?_, ?_⟩,
        st.slotSound.ordinary hResStep (fun _ impossible => by cases impossible)⟩, rfl⟩
    · simp only [tagged', List.map_append, List.map_cons, List.map_nil, st.body.queueMap, q', afterRes]
    · intro j new within read nonempty
      change ∃ entry, (pendingAtRow j tagged').head? = some entry ∧ HeadResolution new.wait_v6 entry.resolution
      rw [reads j] at read
      by_cases selected : j = i
      · subst j; rw [ite_eq_left rfl] at read
        obtain rfl := (Option.some.inj (Library.ok_inj read)).symm
        rw [queued, ite_eq_left rfl]
        have length := send_fifo_length_cfg (mem := mem) (st.body.fifo i sock inside oldRead)
        cases previous : pendingAtRow i tagged with
        | nil =>
          rw [previous, List.map_nil] at length
          have wait := st.body.emptyReady i sock inside oldRead (UScalar.eq_of_val_eq length)
          refine ⟨packet, rfl, ?_⟩
          change HeadResolution sock.wait_v6 .ready
          rw [wait]; exact HeadResolution.ready
        | cons first rest =>
          rw [previous, List.map_cons, List.length_cons] at length
          have wasBusy : sock.tx.len ≠ 0#usize := by intro empty; rw [empty] at length; simp at length
          obtain ⟨head, atHead, status⟩ := st.body.heads i sock inside oldRead wasBusy
          change (pendingAtRow i tagged).head? = some head at atHead
          rw [previous] at atHead
          obtain rfl := Option.some.inj atHead
          exact ⟨first, rfl, status⟩
      · rw [ite_eq_right selected] at read; rw [queued, ite_eq_right selected]
        exact st.body.heads j new within read nonempty
    · intro j entry member
      rw [queued] at member
      by_cases selected : j = i
      · subst j; rw [ite_eq_left rfl] at member
        cases previous : pendingAtRow i tagged with
        | nil => simp [previous] at member
        | cons hd tail =>
          rw [previous] at member
          change entry ∈ tail ++ [packet] at member
          rcases List.mem_append.mp member with old | added
          · apply st.body.tailsReady i entry; rw [previous]; exact old
          · have samePacket : entry = packet := List.mem_singleton.mp added; subst entry; rfl
      · rw [ite_eq_right selected] at member; exact st.body.tailsReady j entry member
    · intro entry member
      rcases List.mem_append.mp member with old | new
      · obtain ⟨within, prev, read⟩ := st.body.tagPresent entry old
        refine ⟨within, ?_⟩
        rw [reads entry.1]
        by_cases selected : entry.1 = i
        · rw [ite_eq_left selected]; exact ⟨_, rfl⟩
        · rw [ite_eq_right selected]; exact ⟨prev, read⟩
      · obtain rfl := List.mem_singleton.mp new
        exact ⟨inside, { sock with tx }, by rw [reads i, ite_eq_left rfl]⟩
    · intro j new within read empty
      by_cases selected : j = i
      · have length := send_fifo_length_cfg (mem := mem) (fifo j new within read)
        rw [queued, ite_eq_left selected, List.map_append, List.length_append, empty] at length
        simp at length
      · rw [reads j, ite_eq_right selected] at read
        exact st.body.emptyReady j new within read empty
  | _ => exact False.elim changed

/-- `ToUdp.PermitBootstrap` on `UdpConfiguredStable`, preserving exact bootstrap
permit lifetime bookkeeping (`PendingSend.after` / `permitTaken`) across all
queued datagrams under the live configuration. -/
theorem UdpConfiguredStable.permit_bootstrap {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk (uRowsCall mem)) (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next q' es tagged',
      Udp.call mem s now (.PermitBootstrap hd) out = ok (x, next, out) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.PermitBootstrap hd, out))), .up (.answer (.inl (x, out)))]) q' tagged' ∧
      q'.live = q.live := by
  obtain ⟨x, next, native⟩ := permit_sim mem metaLaw rows st.body.sim now hd out
  obtain ⟨reply, host, effect, prows⟩ := native.after
  let fLive := effectiveConfigFacts facts₀ c₀ q.live
  let port := handlePort (ups (projectUdpHistory h)) hd
  set A := permitTaken q.res.udp port reply with hA
  set Ps := Udp.Host.PendingSend.after q.res.udp.host (Udp.Host.Event.permitBootstrap (Message := Msg) port) (.bootstrap reply) with hPs
  set tagged' := tagged.map fun e => (e.1, Ps e.2) with htagged'
  set afterRes : Udp.Host.RunWithResolution :=
    { udp := { q.res.udp with host := host, sending := q.res.udp.sending.map A }
      pending := q.res.pending.map Ps } with hafterRes
  let q' : RunWithConfig := { res := afterRes, live := q.live }
  have hrowsP : ∀ i : Usize, pendingAtRow i tagged' = (pendingAtRow i tagged).map Ps :=
    fun i => pendingAtRow_map i Ps tagged
  have hPA : ∀ packet : Udp.Host.PendingSend, (Ps packet).taken = A packet.taken := fun packet =>
    Udp.Host.PendingSend.taken_after _ _ _ packet
  have agrees : afterRes.agrees := by
    show (q.res.pending.map Ps).map Udp.Host.PendingSend.taken = q.res.udp.sending.map A
    rw [← st.body.agrees, List.map_map, List.map_map]
    exact List.map_congr_left fun packet _ => hPA packet
  have ordinary : Udp.Host.RunStep (Message := Msg) q.res.udp
      (.step (Udp.Host.Event.permitBootstrap (Message := Msg) port) (.bootstrap reply)) afterRes.udp :=
    Udp.Host.runStep_step_iff.mpr
      { send_error_room := fun _ eq => by cases eq
        unreachable := fun _ _ _ eq => by cases eq
        step := effect.step
        sending := rfl
        errors := rfl
        ephemeral_binds := rfl }
  let ev : Udp.Host.ResolutionEvent Msg :=
    .ordinary (.step (Udp.Host.Event.permitBootstrap (Message := Msg) port) (.bootstrap reply))
  have hResStep : Udp.Host.ResolutionEvent.step fLive q.res ev afterRes :=
    ⟨st.body.agrees, agrees, trivial, ordinary, rfl⟩
  have hRun' := Rfc.Runs.snoc st.run
    (show UdpConfiguredEvent.step facts₀ c₀ q (.pull (.base ev)) q' from ⟨rfl, hResStep⟩)
  let xs : List UdpPullHistoryItem :=
    [.above (.call (.inl (.PermitBootstrap hd, out))), .up (.answer (.inl (x, out)))]
  have hKept' := kept_append_cfg_base_events (events := [ev]) (step := xs) st.kept ⟨q', hRun'⟩
    rfl
    (by
      change [_] = [udpPullReading.above (ups h) (.call (.inl (.PermitBootstrap hd, out)))]
      rw [udpPullReading_above_call_inl]; rfl)
    (.cons ((udpReading_up_iff (.answer (x, out)) (.result (.bootstrap reply))).2 effect.answer) .nil)
    .nil
  obtain ⟨g, canonical, rowView⟩ := st.body.row_witness
  have rowView' := prows.rows g rowView
  have shape := prows.shape
  have rowBefore {i sock} (read : (uRowsCall mem).row next.rows i = ok (some sock)) :
      ∃ old, (uRowsCall mem).row s.rows i = ok (some old) ∧
        sock.tx.len = old.tx.len ∧ sock.wait_v6 = old.wait_v6 := by
    rcases shape i with ⟨_, absent⟩ | ⟨old, new, oldRead, newRead, len, wait⟩
    · rw [absent] at read; cases Library.ok_inj read
    · obtain rfl := Option.some.inj (Library.ok_inj (newRead.symm.trans read))
      exact ⟨old, oldRead, len, wait⟩
  have sim' : Sim mem (cfgWithLive c₀ q'.live) next afterRes.udp (ups (projectUdpHistory (h ++ xs))) n := by
    rw [projectUdpHistory_append, ups_append]; exact effect.sim
  have slot' : afterRes.ReportSlotSound := by
    intro empty packet member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    exact st.slotSound empty old oldMember
  refine ⟨x, next, q', [.pull (.base ev)], tagged', native.returns,
    ⟨hRun', hKept', sim'.config.send_error, ⟨sim', agrees, ?_, ?_, ?_, ?_, ?_, ?_⟩, slot'⟩, rfl⟩
  · show tagged'.map Prod.snd = q.res.pending.map Ps
    rw [htagged', List.map_map, ← st.body.queueMap, List.map_map]; rfl
  · intro i sock inside read nonempty
    obtain ⟨old, oldRead, len, wait⟩ := rowBefore read
    rw [len] at nonempty
    obtain ⟨packet, head, status⟩ := st.body.heads i old inside oldRead nonempty
    have head' : (pendingAtRow i tagged).head? = some packet := head
    refine ⟨Ps packet, ?_, by rw [wait]; exact status⟩
    change (pendingAtRow i tagged').head? = some (Ps packet)
    rw [hrowsP, List.head?_map, head']; rfl
  · intro i sock inside read
    have row := rowView'.1 i sock inside read
    dsimp only at row
    rw [canonical i] at row
    rw [hrowsP, List.map_map]
    have hmap : (pendingAtRow i tagged).map (Udp.Host.PendingSend.taken ∘ Ps) =
        ((pendingAtRow i tagged).map Udp.Host.PendingSend.taken).map A := by
      rw [List.map_map]
      exact List.map_congr_left fun packet _ => hPA packet
    rw [hmap, projectUdpHistory_append, ups_append]
    exact row
  · intro i packet member
    rw [hrowsP, ← List.map_drop] at member
    obtain ⟨old, oldMember, rfl⟩ := List.mem_map.mp member
    exact st.body.tailsReady i old oldMember
  · intro entry member
    rw [htagged', List.mem_map] at member
    obtain ⟨old, oldMember, rfl⟩ := member
    obtain ⟨inside, sock, read⟩ := st.body.tagPresent old oldMember
    refine ⟨inside, ?_⟩
    rcases shape old.1 with ⟨absent, _⟩ | ⟨_, new, _, newRead, _, _⟩
    · rw [absent] at read; cases Library.ok_inj read
    · exact ⟨new, newRead⟩
  · intro i sock inside slot empty
    obtain ⟨old, oldRead, len, wait⟩ := rowBefore slot
    rw [len] at empty; rw [wait]
    exact st.body.emptyReady i old inside oldRead empty

/-- `ToUdp.EndBootstrap` on `UdpConfiguredStable`. -/
theorem UdpConfiguredStable.end_bootstrap {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : UdpConfiguredStable mem c₀ facts₀ n s l h q tagged)
    (rows : RowsOk (uRowsCall mem)) (now : U64) (hd : Usize) (out : Slice U8) :
    ∃ x next q' es,
      Udp.call mem s now (.EndBootstrap hd) out = ok (x, next, out) ∧
      UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
        (h ++ [.above (.call (.inl (.EndBootstrap hd, out))), .up (.answer (.inl (x, out)))]) q' tagged ∧
      q'.live = q.live := by
  obtain ⟨x, next, native⟩ := end_sim mem rows st.body.sim now hd out
  obtain ⟨host, effect, queues⟩ := native.after
  exact ⟨x, next, _, _, native.returns, st.host_call
    (event := .endBootstrap (handlePort (ups (projectUdpHistory h)) hd))
    (reply := .bootstrap .ended) (after := { q.res.udp with host }) queues effect
    (fun _ h _ => by cases h) trivial rfl rfl rfl rfl rfl rfl rfl, rfl⟩

/-- Exact `MeetsRfc.call` clause for `udpApiWithPull mem (StackDriven.udpApi mem)`
over `UdpConfiguredStableRel`, covering all seven ordinary `ToUdp` commands and
the addressed report pull `.inr ()`. -/
theorem udpConfiguredStableRel_call {mem : memory.Memory UM U P Rows Addr}
    {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
    (metaLaw : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (payload : Lawful mem.coreconvertAsRefSelf_PayloadSliceU8Inst mem.coreconvertAsMutSelf_PayloadSliceU8Inst)
    (rows : RowsOk (uRowsCall mem)) (lf : LayerFactsOf c₀ facts₀)
    {s : UdpState} {l : List UdpConfiguredEvent} {h : List UdpPullHistoryItem}
    (now : U64) (req : UdpPullCall)
    (_admitted : (udpApiWithPull mem (StackDriven.udpApi mem)).admits s req)
    (rel : UdpConfiguredStableRel mem c₀ facts₀ n s l h) :
    let r := udpConfiguredForm facts₀ c₀
    ∃ ans s' es,
      (udpApiWithPull mem (StackDriven.udpApi mem)).call s now req = ok (ans, s') ∧
      UdpConfiguredStableRel mem c₀ facts₀ n s' (l ++ es)
        (h ++ [.above (.call req), .up (.answer ans)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨q, tagged, st⟩ := rel
  cases req with
  | inl command =>
    rcases command with ⟨cmd, out⟩
    have called : ∃ x next out' q' es tagged',
        Udp.call mem s now cmd out = ok (x, next, out') ∧
        UdpConfiguredStable mem c₀ facts₀ n next (l ++ es)
          (h ++ [.above (.call (.inl (cmd, out))), .up (.answer (.inl (x, out')))]) q' tagged' := by
      cases cmd with
      | Bind bReq =>
        obtain ⟨x, next, q', es, run, st', _⟩ := st.bind metaLaw rows lf now bReq out
        exact ⟨x, next, out, q', es, tagged, run, st'⟩
      | Close hd =>
        obtain ⟨x, next, q', es, run, st', _⟩ := st.close rows now hd out
        exact ⟨x, next, out, q', es, tagged, run, st'⟩
      | Send sReq =>
        obtain ⟨x, next, q', es, tagged', run, st', _⟩ := st.send metaLaw payload rows lf now sReq out
        exact ⟨x, next, out, q', es, tagged', run, st'⟩
      | Receive hd =>
        obtain ⟨x, next, out', q', es, run, st', _⟩ := st.receive rows now hd out
        exact ⟨x, next, out', q', es, tagged, run, st'⟩
      | Query qReq =>
        obtain ⟨x, next, q', es, run, st', _⟩ := st.query rows lf now qReq out
        exact ⟨x, next, out, q', es, tagged, run, st'⟩
      | PermitBootstrap hd =>
        obtain ⟨x, next, q', es, tagged', run, st', _⟩ := st.permit_bootstrap metaLaw rows now hd out
        exact ⟨x, next, out, q', es, tagged', run, st'⟩
      | EndBootstrap hd =>
        obtain ⟨x, next, q', es, run, st', _⟩ := st.end_bootstrap rows now hd out
        exact ⟨x, next, out, q', es, tagged, run, st'⟩
    obtain ⟨x, next, out', q', es, tagged', run, st'⟩ := called
    refine ⟨.inl (x, out'), next, es, ?_, ⟨q', tagged', st'⟩,
      udpConfiguredForm_at _ _ _ _, st'.onTime rows lf.send_facts _ _⟩
    dsimp only [udpApiWithPull, StackDriven.udpApi]
    simp [run]
  | inr marker =>
    cases marker
    obtain ⟨report, next, es, q', tagged', hPull, st', _⟩ :=
      st.pull_addressed metaLaw rows lf.send_facts now
    refine ⟨.inr report, next, (udpAddressedPullEvents report es).map .pull, ?_, ⟨q', tagged', st'⟩,
      udpConfiguredForm_at _ _ _ _, st'.onTime rows lf.send_facts _ _⟩
    change (do
      let (x, next) ← (UdpTakes mem).pull s now
      ok (Sum.inr x, next)) = ok (.inr report, next)
    rw [hPull, bind_ok]; rfl

end ConfiguredCalls

#print axioms UdpConfiguredStable.arrive
#print axioms udpConfiguredStableRel_arrive
#print axioms UdpConfiguredStable.bind
#print axioms UdpConfiguredStable.bind_at
#print axioms UdpConfiguredStable.close
#print axioms UdpConfiguredStable.query
#print axioms UdpConfiguredStable.receive
#print axioms UdpConfiguredStable.send
#print axioms UdpConfiguredStable.permit_bootstrap
#print axioms UdpConfiguredStable.end_bootstrap
#print axioms udpConfiguredStableRel_call

end StackGlue.Poll
