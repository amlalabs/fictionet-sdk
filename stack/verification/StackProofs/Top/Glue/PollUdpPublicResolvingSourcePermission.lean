import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePermissionEnd
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapHistory

/-! # An answer about a permission on the history

A frame for every answer of `permit_ipv4_bootstrap`. The rows keep all but the permission
and the checks that `f` rewrites in their send queues. `f` touches no ordinary packet, and
`g` is what it does to an entry of the history. The model's host has the permissions the
rows have now. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsPm (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- What a rewrite `f` of native entries does to the history's entries. -/
structure PublicSourceRewrite (f : Meta → Meta) (g : PublicSourceEntry → PublicSourceEntry) : Prop where
  occ : ∀ e, (g e).occ = e.occ
  pos : ∀ e, (g e).pos = e.pos
  phase : ∀ e c chosen err, e.QueuedPhase c chosen err → (g e).QueuedPhase c chosen err
  entry : ∀ e c chosen err pay m, e.QueuedPhase c chosen err → e.Match pay m → (g e).Match pay (f m)
  other : ∀ m, ¬ IsBootstrapMeta m → f m = m
  run : ∀ m, run (f m) = run m

theorem PublicSourceRewrite.refl : PublicSourceRewrite id id :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ _ _ h => h, fun _ _ _ _ _ _ _ h => h, fun _ _ => rfl, fun _ => rfl⟩

/-- A new permission on `port` ends the one the queued datagrams had. -/
def PublicSourceEntry.permittedOn (port : U16) : PublicSourceEntry → PublicSourceEntry
  | .bootstrap t => .bootstrap (t.permittedOn port)
  | e => e

theorem publicSource_permittedOn_rewrite (port : U16) :
    PublicSourceRewrite (revokeMeta port) (.permittedOn port) := by
  refine ⟨fun e => ?_, fun e => ?_, fun e c chosen err h => ?_, fun e c chosen err pay m phase entry => ?_,
    fun m other => revokeMeta_other port other, fun m => by unfold revokeMeta; split <;> [split <;> rfl; rfl]⟩
  · cases e with
    | bootstrap t => exact congrArg PublicSourceOccurrence.bootstrap (t.permittedOn_occ port).1
    | _ => rfl
  · cases e with
    | bootstrap t => exact (t.permittedOn_occ port).2
    | _ => rfl
  · cases e <;> exact h
  · cases e with
    | bootstrap t =>
      have moved := BootstrapUdpEntry.revoked (t := t) port entry
      rw [← (t.permittedOn_occ port).1] at moved
      exact moved
    | wildcard _ | named _ =>
      rw [revokeMeta_other port (PublicSourceEntry.Match.not_bootstrap phase entry fun _ no => by cases no)]; exact entry

theorem RetainedSendOf.with_boots {c : Cfg} {ports boots boots' : List Udp.Host.ReceivePort} {pay : List U8} {m : Meta}
    {packet : Udp.Host.PendingSend} (sent : RetainedSendOf c ports boots pay m packet) :
    RetainedSendOf c ports boots' pay m packet := by
  obtain ⟨facts, out, witness, allowed, wire⟩ := sent.accepted.accepted
  exact { sent with accepted := { sent.accepted with
    accepted := ⟨facts, out, witness, allowed, wire.trans (sameWireSendFacts_of_sendFactsOf ..)⟩ } }

/-- An ordinary packet was not sent from 0.0.0.0, so a new permission ends none. -/
theorem RetainedSendOf.not_fromZero {c : Cfg} {ports boots : List Udp.Host.ReceivePort} {pay : List U8} {m : Meta}
    {packet : Udp.Host.PendingSend} (sent : RetainedSendOf c ports boots pay m packet) (other : ¬ IsBootstrapMeta m)
    (port : Nat) : Udp.Host.FromZero port packet.request = false := by
  have nonzero : (toAddress m.local).zero = false := by
    rcases sent.accepted.origin with ⟨o, e | e, _⟩ | ⟨_, _, _, nonzero, _⟩
    · exact (other ⟨_, _, _, _, _, e, .inl rfl⟩).elim
    · exact (other ⟨_, _, _, _, _, e, .inr rfl⟩).elim
    · exact nonzero
  obtain ⟨facts, out, _, allowed, _⟩ := sent.accepted.accepted
  obtain ⟨src, _, _, _, _, _, _, _, _, source, same_, _⟩ := allowed
  obtain rfl := same_ _ rfl
  unfold Udp.Host.FromZero
  cases from_ : packet.request.source with
  | none => simp
  | some a =>
    have : a = toAddress m.local := by
      unfold Udp.Host.sendSource at source
      simpa [from_] using source
    subst this
    simp [nonzero]

/-- The table after such an answer. `boots` are the ports that have the permission now. -/
theorem PublicSourceBody.permission {mem : memory.Memory UM U P Rows Addr} (laws : RowsLawful (uRowsPm mem))
    {c : Cfg} {s s' : Udp UM U P Rows Addr} {q : Udp.Host.RunWithResolution} {ups ups' : List Up'} {n : Usize}
    {tagged : List (Usize × Udp.Host.PendingSend)} {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {f : Meta → Meta} {g : PublicSourceEntry → PublicSourceEntry} {boots : List Udp.Host.ReceivePort}
    (b : PublicSourceBody mem c s q ups n tagged entries lookups refusal) (rewrite_ : PublicSourceRewrite f g)
    (kept : UdpRowsRechecked mem f s.rows s'.rows) (frame : s' = { s with rows := s'.rows })
    (boot : BootOk mem c s'.rows boots n) (ports : ∀ i, handlePort ups' i = handlePort ups i) :
    PublicSourceBody mem c s' { q with udp := { q.udp with host := { q.udp.host with bootstrap := boots } } } ups' n
      tagged (entries.map g) lookups refusal := by
  have back : ∀ {i new}, (uRowsPm mem).row s'.rows i = ok (some new) → ∃ old, (uRowsPm mem).row s.rows i = ok (some old) ∧
      new = { old with bootstrap := new.bootstrap, tx := new.tx } ∧
      ∀ es met pay, UdpTxView mem old.tx es met pay → ∃ met', UdpTxView mem new.tx (es.map f) met' pay := by
    intro i new now
    obtain ⟨o, _, was, _⟩ := laws.1 s.rows i
    cases o with
    | none => cases Library.ok_inj ((kept.none_ i was).symm.trans now)
    | some old =>
      obtain ⟨new', now', same_, views⟩ := kept.row i old was
      obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans now'))
      exact ⟨old, was, same_, views⟩
  have fwd : ∀ {i old}, (uRowsPm mem).row s.rows i = ok (some old) → ∃ new, (uRowsPm mem).row s'.rows i = ok (some new) ∧
      new = { old with bootstrap := new.bootstrap, tx := new.tx } := fun was =>
    let ⟨new, now, same_, _⟩ := kept.row _ _ was
    ⟨new, now, same_⟩
  have slotOf : ∀ e, (g e).slot = e.slot := fun e => congrArg PublicSourceOccurrence.slot (rewrite_.occ e)
  have placed : ∀ i k, publicSourceAt (entries.map g) i k = publicSourceAt entries i k :=
    publicSourceAt_map (fun e => ⟨slotOf e, rewrite_.pos e⟩) entries
  have portOf : ∀ {old new : Socket U P}, new = { old with bootstrap := new.bootstrap, tx := new.tx } →
      portOfSock new = portOfSock old := fun same_ => by rw [same_]; rfl
  have none_ : ∀ {i}, (uRowsPm mem).row s'.rows i = ok none → (uRowsPm mem).row s.rows i = ok none := by
    intro i now
    obtain ⟨o, _, was, _⟩ := laws.1 s.rows i
    cases o with
    | none => exact was
    | some old => obtain ⟨_, now', _⟩ := kept.row i old was; cases Library.ok_inj (now.symm.trans now')
  have length : ∀ {i old new}, i.val < n.val → (uRowsPm mem).row s.rows i = ok (some old) →
      (∀ es met pay, UdpTxView mem old.tx es met pay → ∃ met', UdpTxView mem new.tx (es.map f) met' pay) →
      (new : Socket U P).tx.len = old.tx.len := by
    intro i old new inside was views
    obtain ⟨es, met, pay, tx⟩ := (b.fifo i old inside was).tx
    obtain ⟨met', view⟩ := views es met pay tx.view
    exact UScalar.eq_of_val_eq (by rw [view.len, tx.view.len, List.length_map])
  exact {
    config := by rw [frame]; exact b.config
    bootstrapMode := by rw [frame]; exact b.bootstrapMode
    ephemeral := by rw [frame]; exact b.ephemeral
    count := kept.count.trans b.count
    slots := (udpSlotCount_replace (uRowsPm mem) b.count (kept.count.trans b.count) fun i _ =>
      ⟨fun ⟨_, now⟩ => let ⟨old, was, _⟩ := back now; ⟨old, was⟩, fun ⟨_, was⟩ => let ⟨new, now, _⟩ := fwd was; ⟨new, now⟩⟩).trans b.slots
    ports := fun p => by
      rw [b.ports p]
      constructor
      · rintro ⟨i, old, at_, rfl⟩
        obtain ⟨new, now, same_⟩ := fwd at_.row
        exact ⟨i, new, ⟨at_.lt, now, by rw [same_]; exact at_.bound⟩, (portOf same_).symm⟩
      · rintro ⟨i, new, at_, rfl⟩
        obtain ⟨old, was, same_, _⟩ := back at_.row
        exact ⟨i, old, ⟨at_.lt, was, by have := at_.bound; rw [same_] at this; exact this⟩, portOf same_⟩
    nodup := b.nodup
    apart := fun i j new new' hi hj now now' bound bound' ne => by
      obtain ⟨old, was, same_, _⟩ := back now
      obtain ⟨old', was', same_', _⟩ := back now'
      rw [portOf same_, portOf same_']
      exact b.apart i j old old' hi hj was was' (by rw [same_] at bound; exact bound) (by rw [same_'] at bound'; exact bound') ne
    heldPorts := b.heldPorts
    report := by
      have old := b.report
      cases refusal with
      | none => unfold PublicSourceReport at old ⊢; rw [frame]; exact old
      | some r =>
        obtain ⟨err, errAt, errors, lt, sock, was⟩ := old
        obtain ⟨new, now, _⟩ := fwd was
        exact ⟨by rw [frame]; exact err, by rw [frame]; exact errAt, errors, lt, new, now⟩
    sentBound := b.sentBound
    perm := b.perm
    far := fun i past => (ports i).trans (b.far i past)
    boot := boot
    agrees := b.agrees
    queueMap := b.queueMap
    ordered := List.pairwise_map.mpr (b.ordered.imp fun {x y} lt same_ => by
      rw [slotOf, slotOf] at same_; rw [rewrite_.pos, rewrite_.pos]; exact lt same_)
    queuedPhase := fun e here => by
      obtain ⟨e, old_, rfl⟩ := List.mem_map.mp here
      rw [frame]; exact rewrite_.phase e _ _ _ (b.queuedPhase e old_)
    present := fun e here => by
      obtain ⟨e, old_, rfl⟩ := List.mem_map.mp here
      obtain ⟨inside, _, was⟩ := b.present e old_
      obtain ⟨new, now, _⟩ := fwd was
      rw [slotOf]; exact ⟨inside, new, now⟩
    heads := fun i new hi now some_ => by
      obtain ⟨old, was, same_, views⟩ := back now
      rw [placed, show new.wait_v6 = old.wait_v6 by rw [same_]]
      exact b.heads i old hi was (by rw [← length hi was views]; exact some_)
    emptyRow := fun i hi now => ⟨(b.emptyRow i hi (none_ now)).1, (ports i).trans (b.emptyRow i hi (none_ now)).2⟩
    fifo := fun i new hi now => by
      obtain ⟨old, was, same_, views⟩ := back now
      obtain ⟨handle, rx, es, met, pay, tx⟩ := b.fifo i old hi was
      obtain ⟨met', view⟩ := views es met pay tx.view
      refine ⟨by rw [ports, handle, portOf same_]; rw [same_],
        RxQueue.socket rx (by rw [same_]) (by rw [same_]) (by rw [same_]) (by rw [same_]),
        es.map f, met', pay, view, tx.cap, fun e here at_ => ?_, ?_, ?_,
        by rw [List.map_map, show run ∘ f = run from funext rewrite_.run]; exact tx.packed⟩
      · obtain ⟨e, old_, rfl⟩ := List.mem_map.mp here
        obtain ⟨m, get, entry⟩ := tx.tracked e old_ ((slotOf e).symm.trans at_)
        exact ⟨f m, by rw [rewrite_.pos, List.getElem?_map, get]; rfl,
          rewrite_.entry e _ _ _ _ _ (b.queuedPhase e old_) entry⟩
      all_goals
        have same_es : publicOrdinaryFrom (entries.map g) i 0 (es.map f) = publicOrdinaryFrom entries i 0 es := by
          rw [publicOrdinaryFrom_congr fun j _ _ => placed i j]
          unfold publicOrdinaryFrom
          rw [List.zipIdx_map, List.filter_map, List.map_map]
          refine List.map_congr_left fun x here => ?_
          exact rewrite_.other _ (tx.plain _ (List.mem_map.mpr ⟨x, here, rfl⟩))
        rw [same_es]
        first
          | exact tx.ordinary.imp fun _ _ sent => sent.with_boots
          | exact tx.plain
    tailsReady := fun i packet here => b.tailsReady i packet (by rw [placed] at here; exact here)
    tagPresent := fun e here => by
      obtain ⟨inside, _, was⟩ := b.tagPresent e here
      obtain ⟨new, now, _⟩ := fwd was
      exact ⟨inside, new, now⟩
    emptyReady := fun i new hi now none_ => by
      obtain ⟨old, was, same_, views⟩ := back now
      rw [show new.wait_v6 = old.wait_v6 by rw [same_]]
      exact b.emptyReady i old hi was (by rw [← length hi was views]; exact none_)
    lookupHead := fun i some_ => by
      obtain ⟨e, here, slot, pos, v6⟩ := b.lookupHead i some_
      exact ⟨g e, List.mem_map_of_mem here, (slotOf e).trans slot, (rewrite_.pos e).trans pos, by rw [rewrite_.occ]; exact v6⟩ }

/-- The call and its answer, as the layer's history has them. -/
def udpPermitItems (slot : Usize) (o : fictionet_interface_datagrams_with_ports.BootstrapOutcome) (out : Slice U8) :
    List UdpPullHistoryItem :=
  [.above (.call (.inl (.PermitBootstrap slot, out))), .up (.answer (.inl (some (.Bootstrap slot o), out)))]

theorem PublicSourceState.permission {mem : memory.Memory UM U P Rows Addr} (storage : UdpStorageLaws mem) {c₀ : Cfg}
    {facts₀ : Udp.Host.Facts} {n slot : Usize} {s next : Udp UM U P Rows Addr} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {refusal : Option (PublicSourceOccurrence × fictionet_interface_datagrams.SendRefusal)}
    {f : Meta → Meta} {g : PublicSourceEntry → PublicSourceEntry} {boots : List Udp.Host.ReceivePort}
    {o : fictionet_interface_datagrams_with_ports.BootstrapOutcome}
    (st : PublicSourceState mem c₀ facts₀ n s l h q tagged entries lookups refusal) (rewrite_ : PublicSourceRewrite f g)
    (kept : UdpRowsRechecked mem f s.rows next.rows) (frame : next = { s with rows := next.rows })
    (boot : BootOk mem (cfgWithLive c₀ q.live) next.rows boots n)
    (allowed : ∀ i row, (uRowsPm mem).row next.rows i = ok (some row) → row.bootstrap = .Acquiring →
      (cfgWithLive c₀ q.live).boot = .Acquiring)
    (hosts : Udp.Host.Step (Message := Msg) q.res.udp.host
      (.permitBootstrap (handlePort (publicUdpPortHistory h) slot)) (.bootstrap (bootstrapOf o))
      { q.res.udp.host with bootstrap := boots }) (out : Slice U8) :
    ∃ q' : RunWithConfig, q'.live = q.live ∧ PublicSourceState mem c₀ facts₀ n next
      (l ++ [.configured (.pull (.base (.ordinary (.step
        (.permitBootstrap (handlePort (publicUdpPortHistory h) slot)) (.bootstrap (bootstrapOf o))))))])
      (h ++ (udpPermitItems slot o out).map PublicUdpHistoryItem.layerEvent) q' tagged (entries.map g) lookups
      refusal := by
  have laws := storage.rows
  have body := st.body
  have error : next.send_error = s.send_error ∧ next.send_error_at = s.send_error_at := by rw [frame]; exact ⟨rfl, rfl⟩
  let p := handlePort (publicUdpPortHistory h) slot
  let e : Udp.Host.Event Msg := .permitBootstrap p
  let r : Udp.Host.Result Msg := .bootstrap (bootstrapOf o)
  have ends : ∀ packet ∈ q.res.pending, Udp.Host.EndsSend q.res.udp.host e r packet.request = false := by
    intro packet here
    rw [← body.queueMap] at here
    obtain ⟨⟨i, packet⟩, tag, rfl⟩ := List.mem_map.mp here
    obtain ⟨inside, row, read⟩ := body.tagPresent _ tag
    obtain ⟨es, met, pay, tx⟩ := (body.fifo i row inside read).tx
    have onRow : packet ∈ pendingAtRow i tagged := by
      unfold pendingAtRow
      exact List.mem_filterMap.mpr ⟨_, tag, by simp⟩
    obtain ⟨m, there, sent⟩ : ∃ m ∈ publicOrdinaryFrom entries i 0 es,
        RetainedSendOf (cfgWithLive c₀ q.live) q.res.udp.host.ports q.res.udp.host.bootstrap pay.val m packet := by
      obtain ⟨k, lt, get⟩ := List.getElem_of_mem onRow
      have all := List.forall₂_iff_get.mp tx.ordinary
      have lt' := all.1 ▸ lt
      exact ⟨_, List.getElem_mem lt', by have := all.2 k lt' lt; rw [List.get_eq_getElem, List.get_eq_getElem, get] at this; exact this⟩
    have no := sent.not_fromZero (tx.plain m there) p.port
    show (match bootstrapOf o with | _ => _) = _
    cases o <;> simp [Udp.Host.EndsSend, e, r, bootstrapOf, no]
  let udp' : Udp.Host.Run := { q.res.udp with host := { q.res.udp.host with bootstrap := boots } }
  have sending : q.res.udp.sending = q.res.udp.sending.map (Udp.Host.Taken.after q.res.udp.host e r) := by
    refine (List.map_id _).symm.trans (List.map_congr_left fun t here => ?_)
    rw [← body.agrees] at here
    obtain ⟨packet, there, rfl⟩ := List.mem_map.mp here
    have no := ends packet there
    unfold Udp.Host.Taken.after
    rw [show packet.taken.req = packet.request from rfl, no, Bool.or_false]; rfl
  have pending : q.res.pending = q.res.pending.map (Udp.Host.PendingSend.after q.res.udp.host e r) := by
    refine (List.map_id _).symm.trans (List.map_congr_left fun packet here => ?_)
    unfold Udp.Host.PendingSend.after
    rw [ends packet here, Bool.or_false]; rfl
  have step : Udp.Host.RunStep (Message := Msg) q.res.udp (.step e r) udp' :=
    Udp.Host.runStep_step_iff.mpr ⟨(fun _ no => by
        change Udp.Host.Event.permitBootstrap p = _ at no; cases no), (fun _ _ _ no => by
        change Udp.Host.Event.permitBootstrap p = _ at no; cases no), hosts, sending, rfl, rfl⟩
  have resStep : Udp.Host.ResolutionEvent.step (effectiveConfigFacts facts₀ c₀ q.live) q.res
      (.ordinary (.step e r)) { q.res with udp := udp' } :=
    ⟨body.agrees, body.agrees, trivial, step, pending⟩
  have runs := Rfc.Runs.snoc st.run
    (show RetainedUdpEvent.step facts₀ c₀ q (.configured (.pull (.base (.ordinary (.step e r)))))
      { q with res := { q.res with udp := udp' } } from ⟨rfl, resStep⟩)
  have ports : publicUdpPortHistory (h ++ (udpPermitItems slot o out).map PublicUdpHistoryItem.layerEvent) =
      publicUdpPortHistory h ++ [.answer (some (.Bootstrap slot o), out)] := by
    rw [publicUdpPortHistory_append_layer, projectUdpHistory_append, ups_append, ← publicUdpPortHistory_eq]; rfl
  refine ⟨{ q with res := { q.res with udp := udp' } }, rfl, runs, ?_, ?_,
    fun empty => (st.slotSound (error.1.symm.trans empty)).ordinary resStep (by simp),
    fun empty => st.lookupSound (error.1.symm.trans empty), ?_⟩
  · refine publicUdp_append_base_events (events := [.ordinary (.step e r)])
      (step := udpPermitItems slot o out) st.kept ⟨_, runs⟩ rfl ?_ ?_ .nil
    · show [Sum.inl (Udp.Host.Call.permitBootstrap (handlePort (publicUdpPortHistory h) slot))] = _
      rw [publicUdpPortHistory_eq, show tookAbove udpPullReading (publicUdpLayerItems h) (udpPermitItems slot o out) =
        [udpPullReading.above (ups (publicUdpLayerItems h)) (.call (.inl (.PermitBootstrap slot, out)))] from rfl,
        udpPullReading_above_call_inl]
      rfl
    · exact .cons rfl .nil
  · exact body.permission laws rewrite_ kept frame boot fun i => by rw [ports, handlePort_append]
  · intro i new now
    obtain ⟨o', _, was, _⟩ := laws.1 s.rows i
    cases o' with
    | none => cases Library.ok_inj ((kept.none_ i was).symm.trans now)
    | some old =>
      obtain ⟨new', now', same_, _⟩ := kept.row i old was
      obtain rfl := Option.some.inj (Library.ok_inj (now.symm.trans now'))
      have before := (st.checks i old was).2
      refine ⟨allowed i new now, ?_⟩
      rw [same_]; exact before

end StackGlue.Poll
