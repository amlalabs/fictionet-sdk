import StackProofs.Top.Glue.PollPublicPollJoinUdpLedger
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceIngressArrive
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceSyncLookupRun

/-! # UDP's `arrive`, and the socket's refusal of what it handed up

Both write receive queues alone. Each accepted datagram stays at its place. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section Native

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpTakes" mem => StackHeadlineJoin.udpTakes mem

/-- The native arrival returns, from any table the relation describes. It answers as it does at the same table without
its queued sends, which `Sim` describes. -/
theorem PublicSourceState.arrive_returns {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (storage : UdpStorageLaws mem) (layerFacts : LayerFactsOf c₀ facts₀)
    (st : PublicSourceState mem c₀ facts₀ n s l h q tagged entries refusal) (now : U64) {b : Bl}
    (evidence : Udp.Host.udpArrivalEvidence b) :
    ∃ a next r0 next0, (UdpTakes mem).arrive s now b = ok (a, next) ∧
      (UdpTakes mem).arrive { publicSourceOrdinaryState refusal s with rows := r0 } now b = ok (a, next0) ∧
      Sim mem (cfgWithLive c₀ q.live) { publicSourceOrdinaryState refusal s with rows := r0 }
        { q.res.udp with sending := [] } (publicUdpPortHistory h) n := by
  have rows := udpRowsOkOfLawful storage.rows
  have live := layerFactsOf_effective layerFacts q.live
  obtain ⟨before, reads⟩ := st.body.toNonTx
  rw [← publicSourceOrdinaryState_rows refusal s] at reads
  obtain ⟨r0, agree0, sim0⟩ := before.toEmptyTxSim rows reads
  obtain ⟨a, next0, native⟩ :=
    arrive_sim mem (UdpLayerRfc.Lawful.of_chain storage.metas) (UdpLayerRfc.Lawful.of_chain storage.payload) rows
      st.body.config.cfg_ok sim0 now b _ live evidence
  obtain ⟨next, run, _⟩ := arrive_sameNonTx rows agree0 native.arrive
  cases refusal with
  | none => exact ⟨a, next, r0, next0, run, native.arrive, sim0⟩
  | some _ =>
    have again := udp_arrive_with_send_error s.send_error run
    exact ⟨a, _, r0, next0, again, native.arrive, sim0⟩

/-- An ICMP error hands up no report of a queued datagram. -/
private theorem report_unfinished (mem : memory.Memory UM U P Rows Addr) {s : UdpState}
    {e : fictionet_interface_datagrams.Errored (Slice U8)} {x : Ab}
    (run : fictionet_layer_udp.Udp.report mem s e = ok (.Up x)) : udpReportFinish x = none := by
  unfold fictionet_layer_udp.Udp.report at run
  split at run
  · cases Library.ok_inj run
  · iterate 4 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨control, v4⟩, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨quoted, other⟩, _, run⟩ := Library.bind_ok_inv run
    change (if (v4 != other) = true then ok layer.Arrival.Done else _) = ok (.Up x) at run
    split at run
    · cases Library.ok_inj run
    · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      split at run
      · cases Library.ok_inj run
      · obtain ⟨⟨source, destination⟩, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨own, _, run⟩ := Library.bind_ok_inv run
        change (if own = true then _ else ok layer.Arrival.Done) = ok (.Up x) at run
        split at run
        · change (if _ < 4#usize then ok layer.Arrival.Done else _) = ok (.Up x) at run
          split at run
          · cases Library.ok_inj run
          · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
            split at run
            · cases Library.ok_inj run
            · iterate 12 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
              obtain ⟨slot, _, run⟩ := Library.bind_ok_inv run
              cases slot with
              | none => cases Library.ok_inj run
              | some _ =>
                obtain ⟨row, _, run⟩ := Library.bind_ok_inv run
                cases row with
                | none => cases Library.ok_inj run
                | some _ =>
                  iterate 4 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
                  cases Library.ok_inj run
                  rfl
        · cases Library.ok_inj run

/-- An arrival ends no accepted datagram. -/
private theorem arrival_unfinished {mem : memory.Memory UM U P Rows Addr} {s next : UdpState} {now : U64} {b : Bl}
    {x : Ab} {gain : Option UdpRxGain} (run : (UdpTakes mem).arrive s now b = ok (.Up x, next))
    (fate : UdpArrivalFate mem s b (.Up x) next gain) : udpReportFinish x = none := by
  have effect : UdpEffect.ArriveRun mem s b (.Up x, next) := UdpEffect.arrive_to_run (now := now) run
  cases b with
  | ProbeDue proto notice => cases effect
  | Upward record =>
    cases record with
    | Transport proto d =>
      cases fate with
      | noRow why => cases why
      | control other => exact (other _ _ rfl).elim
    | Error proto e =>
      cases effect with
      | error report _ => exact report_unfinished mem report

/-- The socket refused the record UDP handed up. Native UDP writes nothing. -/
theorem PublicSourceState.upper_refusal {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n : Usize} {s : UdpState} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    (st : PublicSourceState mem c₀ facts₀ n s l h q tagged entries refusal) (why : Ur) :
    PublicSourceState mem c₀ facts₀ n s (l ++ [.configured (.pull (.base (.ordinary .upperRefusal)))])
      (h ++ [PublicUdpHistoryItem.layerEvent (.above (.refusal why))]) q tagged entries refusal := by
  have step : Udp.Host.ResolutionEvent.step (Message := Msg) (effectiveConfigFacts facts₀ c₀ q.live) q.res
      (.ordinary .upperRefusal) q.res := ⟨st.body.agrees, st.body.agrees, trivial, rfl, rfl⟩
  have ran := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary .upperRefusal)))) q
      from ⟨rfl, step⟩)
  exact ⟨ran, publicUdpReading_append_layer (step := [.above (.refusal why)]) st.kept ⟨_, ran⟩ rfl rfl .nil .nil,
    st.body.with_ups (handlePort_layer_quiet h (step := [.above (.refusal why)]) rfl), st.slotSound,
    st.lookupSound, st.checks⟩

end Native

variable {p : PublicProfile} {m : PublicModel p}
local notation "udpOf" => StackHeadlineJoin.udpTakes p.udp.fictionet_layer_udpmemoryMemoryInst

private theorem arrival_items (b : Bl) (a : UdpEffect.TakeArrival) (lost : a ≠ .Held) :
    ((.below b :: answer a : List UdpPullHistoryItem).map PublicUdpHistoryItem.layerEvent) =
      (.below b :: answer a : List PublicUdpHistoryItem) := by
  cases a with
  | Held => exact (lost rfl).elim
  | _ => rfl

/-- Every arrival returns, is never held, and passes the record and UDP's answer. -/
theorem PublicUdpOn.arrive {u : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem} (now : U64)
    {b : Bl} (evidence : Udp.Host.udpArrivalEvidence b) (on : PublicUdpOn m u h) :
    ∃ a u', (udpOf).arrive u now b = ok (a, u') ∧ Hands TcpProtoSpec.HostCalls.tcpBack b a ∧ a ≠ .Held ∧
      PublicUdpOn m u' (h ++ .below b :: answer a) := by
  obtain ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := on
  obtain ⟨a, u', _, _, run, -, -⟩ := at_.state.arrive_returns p.storage.udpLayer m.base.udpLayer now evidence
  obtain ⟨ev, q', _, _, _, notHeld, hands, fate, state⟩ :=
    at_.state.arrive p.storage.udpLayer m.base.udpLayer evidence run
  have slot := (udp_arrive_rxOnly_of_run (udpRowsOkOfLawful p.storage.udpLayer.rows) run).sendError
  have quiet : UdpEndsRead accepted [] ((.below b :: answer a : List UdpPullHistoryItem).map
      PublicUdpHistoryItem.layerEvent) := by
    cases a with
    | Up x =>
      have none_ : PublicUdpHistoryItem.finish (.up (.record x)) = none := arrival_unfinished run fate
      rw [arrival_items b _ notHeld]
      change List.Forall₂ _ _ (List.filterMap PublicUdpHistoryItem.finish [.below b, .up (.record x)])
      rw [show List.filterMap PublicUdpHistoryItem.finish [.below b, .up (.record x)] = [] by
        simp [none_]; rfl]
      exact .nil
    | _ => exact .nil
  refine ⟨a, u', run, hands, notHeld, ?_⟩
  rw [← arrival_items b a notHeld]
  exact ⟨_, _, _, _, _, _, _, at_.items _ _ (by
      rw [arrival_items b a notHeld]
      cases a with
      | Refused why => exact ⟨trivial, ⟨b, by simp, hands⟩, trivial⟩
      | _ => simp [answer]) quiet (fun why here => by cases a <;> simp [answer] at here) slot state
    (by cases a <;> simp [answer, udpRecord_not_user] <;> simp [PublicUdpHistoryItem.layerEvent, UdpUserEvent])⟩

/-- What UDP hands up for an arrival ends no datagram of the program. -/
theorem PublicUdpOn.arrival_unended {u next : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem} {now : U64} {b : Bl}
    {x : Ab}
    (evidence : Udp.Host.udpArrivalEvidence b) (on : PublicUdpOn m u h) (run : (udpOf).arrive u now b = ok (.Up x, next)) :
    udpReportFinish x = none := by
  obtain ⟨_, _, _, _, _, _, _, at_⟩ := on
  obtain ⟨_, _, _, _, _, _, _, fate, -⟩ := at_.state.arrive p.storage.udpLayer m.base.udpLayer evidence run
  exact arrival_unfinished run fate

/-- The socket may refuse what UDP handed up. -/
theorem PublicUdpOn.refused {u : Udp p.UM p.U p.P p.Rows p.Addr} {h : List PublicUdpHistoryItem} (now : U64)
    (why : Ur) (on : PublicUdpOn m u h) :
    ∃ u', (udpOf).refused u now why = ok u' ∧ PublicUdpOn m u' (h ++ [.above (.refusal why)]) := by
  obtain ⟨next, log, accepted, ends, owing, q, tagged, at_⟩ := on
  exact ⟨u, rfl, _, _, _, _, _, _, _,
    at_.items _ [.above (.refusal why)] (by simp [PublicUdpHistoryItem.layerEvent]) .nil (by simp) ⟨rfl, rfl⟩
        (at_.state.upper_refusal why)
      (by simp [PublicUdpHistoryItem.layerEvent, UdpUserEvent])⟩

#print axioms PublicUdpOn.arrive
#print axioms PublicUdpOn.refused

end StackGlue.Poll
