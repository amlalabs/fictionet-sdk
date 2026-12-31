import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryAppend
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryEnds
import StackProofs.Top.Glue.PollUdpColdWildcardManyResolvingApplicationFrame
import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinals
import StackProofs.Top.Glue.PollNetTraceCrossing
import StackProofs.Top.Glue.PollNetTraceUdpLedger
import StackProofs.Top.Glue.PollNetTraceUdpSendMade
import StackProofs.Top.Glue.PollUdpPublicSourceQueuedOctets
import UdpLayer.Top.SocketsRead

/-! # One accepted datagram on a reached UDP history

`send_slice` and `send_written` both queue one datagram, last on its row. What that adds
is read off the datagram and the host as it is then: the steps of the model, the events,
and the place of the datagram in the ledger. It is stated over the queued entry, so both
calls use it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The native entry `m` over the octets `pay` is the send `s`. -/
structure UdpSendMeta (s : PublicUdpSend) (pay : List U8) (m : Meta) : Prop where
  source : m.local = s.source
  remote : m.remote = s.to_.remote.address
  port : m.port = s.to_.remote.port
  entry : m.entry = .Outbound s.srcPort s.check 0#u8 s.hop s.df
  octets : octetsOf pay m = s.data
  len : m.len.val = s.data.length
  wait : m.wait_v6 = .None

/-- What native code asks of every datagram before it queues it. -/
structure UdpSendShape (s : PublicUdpSend) : Prop where
  srcPort : s.srcPort ≠ 0#u16
  dstPort : s.to_.remote.port ≠ 0#u16
  family : same_family s.source s.to_.remote.address = ok true
  /-- The remote is a nonzero address. -/
  nonzero : (∃ o, s.source = .V4 o ∧ coldWildcardFamilyMatches .v4 s.to_.remote.address) ∨
    (∃ o, s.source = .V6 o ∧ coldWildcardFamilyMatches .v6 s.to_.remote.address)

/-- The check the datagram carries: none, `.Held` of a source the host holds, or the
mark of a send from 0.0.0.0 in a memory that allows the permission. -/
def UdpSendCheck (c : Cfg) (s : PublicUdpSend) : Prop :=
  s.check = .Unchecked ∨ s.check = .Held ∧ UdpEffect.checkOf c.s4 c.s6 c.addrs s.source = .Held ∨
    s.check = .Unspecified ∧ UdpUnspecified4 s.source ∧ c.boot = .Acquiring

/-- The events one accepted send adds: the send itself, with no lookup, and at the
model's boundary either nothing or the call and its answer. -/
structure UdpSendEvents (s : PublicUdpSend) (added : PublicUdpLog) : Prop where
  sends : added.sends = [s]
  lookups : added.lookups = []
  model : added.model = [] ∨ added.model = publicUdpReadySendItems s.slot s.packet
  /-- What they pass over UDP's boundaries is the model's items and nothing else. -/
  crossed : ∀ {old log crossed}, PublicUdpCrossing old log crossed →
    PublicUdpCrossing old (log ++ added) (crossed ++ added.model)

/-- A ledger aligned before an accepted send is aligned after it with one more row. -/
theorem PublicUdpOrdinalAlignment.born {ledger : List PublicUdpOrdinalEntry} {history after : PublicSourceHistory}
    {ordinary : List (Usize × Udp.Host.PendingSend)} (aligned : PublicUdpOrdinalAlignment ledger history ordinary)
    (s : PublicUdpSend) (pos : Nat) (queue : PublicUdpOrdinalPosition)
    (entries : after.entries = history.entries ++ queue.sourceEntry.toList)
    (refusal : after.refusal = history.refusal) (sends : after.log.sends = history.log.sends ++ [s]) :
    PublicUdpOrdinalAlignment (ledger ++ [publicUdpOrdinalBirth s pos queue]) after
      (ordinary ++ queue.ordinaryEntry.toList) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.filterMap_append, aligned.sources, entries]
    cases h : queue.sourceEntry <;> simp [publicUdpOrdinalBirth, PublicUdpOrdinalEntry.sourceEntry, h]
  · rw [List.filterMap_append, aligned.ordinary]
    cases h : queue.ordinaryEntry <;> simp [publicUdpOrdinalBirth, PublicUdpOrdinalEntry.ordinaryEntry, h]
  · simp [List.filterMap_append, publicUdpOrdinalBirth, aligned.owed, refusal]
  · simp [publicUdpOrdinalBirth, aligned.sends, sends]

variable {UM U P Rows Addr : Type}

/-- What one accepted datagram adds to a reached UDP state. -/
structure UdpSendAccepted (mem : memory.Memory UM U P Rows Addr) (c₀ : Cfg) (facts₀ : Udp.Host.Facts) (n : Usize)
    (u' : Udp UM U P Rows Addr) (history : PublicSourceHistory) (s : PublicUdpSend) (pos : Nat)
    (tagged : List (Usize × Udp.Host.PendingSend)) (run : List RetainedUdpEvent) (added : PublicUdpLog)
    (queue : PublicUdpOrdinalPosition) : Prop where
  events : UdpSendEvents s added
  slot : queue.slot = s.slot
  fifo : queue.fifo = pos
  /-- It goes behind all that wait on its row. -/
  last : pos = (history.entries.filter fun e => e.slot = s.slot).length + (pendingAtRow s.slot tagged).length
  holds : queue.Holds s
  /-- It waits for no lookup. -/
  fresh : ∀ e, queue.sourceEntry = some e → e.wait = .none
  state : ∃ q', PublicSourceState mem c₀ facts₀ n u' (history.ordinary ++ run) (history.log.model ++ added.model) q'
    (tagged ++ queue.ordinaryEntry.toList) (history.entries ++ queue.sourceEntry.toList) history.refusal

/-- The datagram `m` of the send `s` was queued last on its row, with a check that is true
of the host. -/
theorem PublicSourceState.pushed {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
    (sendFacts : facts₀.sendFacts = sendFactsOf c₀) {n : Usize} {u u' : Udp UM U P Rows Addr}
    {history : PublicSourceHistory} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (st : PublicSourceState mem c₀ facts₀ n u history.ordinary history.log.model q tagged history.entries
      history.refusal)
    {s : PublicUdpSend} {row : Socket U P} {tx' : Queue U P} {es : List Meta} {m : Meta} {met met' : Slice Meta}
    {pay pay' : Slice U8} {waited : List Meta} (inside : s.slot.val < n.val)
    (w : UdpSendRowWritten mem u u' s.slot row { row with tx := tx' })
    (p : UdpSendPushed mem row.tx tx' es waited met met' pay pay' m) (is_ : UdpSendMeta s pay'.val m) (shape : UdpSendShape s)
    (checked : UdpSendCheck (cfgWithLive c₀ q.live) s) :
    ∃ run added queue, UdpSendAccepted mem c₀ facts₀ n u' history s es.length tagged run added queue := by
  have error : u'.send_error = u.send_error := by rw [w.fields]
  have cfg := st.body.config
  have last : es.length = (history.entries.filter fun e => e.slot = s.slot).length + (pendingAtRow s.slot tagged).length := by
    obtain ⟨_, _, _, tx⟩ := (st.body.fifo s.slot row inside w.read).tx
    obtain ⟨rfl, -, -⟩ := view_det tx.view p.before
    simpa using tx.sum (fun _ => 1) st.body.ordered st.body.queuedPhase
  -- An entry outside the ordinary run.
  have outside : ∀ (e : PublicSourceEntry) (event : PublicSourceEvent),
      (∀ {old log crossed}, PublicUdpCrossing old log crossed →
        PublicUdpCrossing old (log ++ [.source event]) crossed) →
      (PublicUdpOrdinalPosition.source e).Holds s → e.slot = s.slot → e.pos = es.length →
      e.QueuedPhase (cfgWithLive c₀ q.live) → e.Holds pay'.val m → e.wait = .none →
      ∃ run added queue, UdpSendAccepted mem c₀ facts₀ n u' history s es.length tagged run added queue := by
    intro e event quiet holds slot pos phase entry fresh
    refine ⟨[], [.send s, .source event], .source e, ⟨rfl, rfl, .inl rfl, fun below => ?_⟩, slot, pos, last, holds,
      fun _ here => Option.some.inj here ▸ fresh, q, ?_⟩
    · have through := quiet (below.inside (event := .send s) trivial)
      have none_ : PublicUdpLog.model [.send s, .source event] = [] := rfl
      rw [none_]
      simpa using through
    have model : history.log.model ++ PublicUdpLog.model [.send s, .source event] = history.log.model := List.append_nil _
    have ordinary : tagged ++ (PublicUdpOrdinalPosition.source e).ordinaryEntry.toList = tagged := List.append_nil _
    rw [model, List.append_nil, ordinary]
    rw [← slot] at inside w
    refine ⟨st.run, st.kept, st.body.append_entry inside w p pos phase ⟨entry, by rw [is_.wait, fresh]; rfl⟩ fresh,
      fun free => st.slotSound (error.symm.trans free), fun free o queued => ?_,
      st.checks.queue_written w.toOneRow⟩
    rcases List.mem_append.mp queued with old | new
    · exact st.lookupSound (error.symm.trans free) o old
    · obtain rfl := List.mem_singleton.mp new; rw [fresh]; exact nofun
  rcases (or_assoc.mpr checked : (s.check = .Unchecked ∨ s.check = .Held ∧ _) ∨ _) with current | from_
  swap
  · -- A send from 0.0.0.0 under the permission.
    obtain ⟨check, ⟨o, isV4, unspecified⟩, acquiring⟩ := from_
    have zero : (toAddress s.source).zero = true := by
      by_contra no
      have nonzero := explicit_address_nonzero (Bool.eq_false_iff.mpr no)
      rw [isV4] at nonzero
      exact nonzero unspecified
    have source : s.source = bootstrapUdpZero := by
      rcases zero_address_wildcard zero with ⟨_, _, eq⟩ | ⟨_, isV6, _⟩
      · exact eq
      · rw [isV4] at isV6; cases isV6
    obtain ⟨r, remote, nonzero⟩ : ∃ r, s.to_.remote.address = .V4 r ∧ core.num.U32.from_be_bytes r ≠ 0#u32 := by
      rcases shape.nonzero with ⟨_, _, r, remote, nonzero⟩ | ⟨_, isV6, _⟩
      · exact ⟨r, remote, nonzero⟩
      · rw [isV4] at isV6; cases isV6
    let occ : BootstrapUdpOccurrence :=
      ⟨s.slot, r, s.srcPort, s.to_.remote.port, s.hop, s.df, s.data, nonzero, shape.srcPort, shape.dstPort⟩
    have sends : occ.Sends s := ⟨rfl, source.symm, remote.symm, rfl, rfl, rfl, rfl, rfl, check⟩
    have entry : BootstrapUdpEntry occ .Unspecified pay'.val m :=
      ⟨.inl rfl, is_.source.trans source, is_.remote.trans remote, is_.port, is_.octets, by rw [is_.entry, check]⟩
    exact outside (.bootstrap ⟨occ, es.length, .Unspecified⟩) (.bootstrap (.enqueue occ es.length))
      (fun b => b.inside ⟨rfl, rfl, rfl⟩) sends rfl rfl acquiring entry rfl
  have unpermitted : s.check ≠ .Unspecified := by
    rcases current with is_ | ⟨is_, _⟩ <;> rw [is_] <;> exact fun no => nomatch no
  cases zero : (toAddress s.source).zero with
  | true =>
    -- A wildcard, unchecked or already held.
    obtain ⟨family, source, matches_⟩ : ∃ family, s.source = coldWildcardZeroAddr family ∧
        coldWildcardFamilyMatches family s.to_.remote.address := by
      rcases zero_address_wildcard zero with ⟨o, isV4, eq⟩ | ⟨o, isV6, eq⟩ <;>
        rcases shape.nonzero with ⟨o', same_, m⟩ | ⟨o', same_, m⟩
      · exact ⟨_, eq, m⟩
      · rw [isV4] at same_; cases same_
      · rw [isV6] at same_; cases same_
      · exact ⟨_, eq, m⟩
    let occ : ColdWildcardOccurrence :=
      { slot := s.slot, family := family, srcPort := s.srcPort, dstPort := s.to_.remote.port
        remote := s.to_.remote.address, hop := s.hop, df := s.df, payload := s.data
        remoteOk := matches_, srcPortNz := shape.srcPort, dstPortNz := shape.dstPort }
    have sends : occ.Sends s := ⟨rfl, source.symm, rfl, rfl, rfl, rfl, rfl, rfl, unpermitted⟩
    have entry : ColdWildcardEntryMatch occ s.check pay'.val m :=
      ⟨is_.source.trans source, is_.remote, is_.port, is_.entry, is_.octets, is_.len⟩
    rcases current with check | ⟨check, held⟩
    · exact outside (.wildcard ⟨occ, es.length, .Unchecked, .none⟩) (.wildcard (.enqueueUnchecked occ es.length)) (fun b => b.inside ⟨rfl, rfl, rfl⟩) sends rfl rfl
        trivial (check ▸ entry) rfl
    · have fallback : coldWildcardFallbackOk family (cfgWithLive c₀ q.live).s4 (cfgWithLive c₀ q.live).s6 = true := by
        rw [source, coldWildcard_checkOf_eq] at held
        by_contra no
        simp [no] at held
      exact outside (.wildcard ⟨occ, es.length, .Held, .none⟩)
        (.enqueueHeld occ es.length (coldWildcardResolvedAddr family (cfgWithLive c₀ q.live).s4 (cfgWithLive c₀ q.live).s6))
        (fun b => b.inside ⟨rfl, rfl, rfl⟩) sends rfl rfl fallback (check ▸ entry) rfl
  | false =>
    let occ : ExplicitUdpOccurrence :=
      ⟨s.slot, s.source, s.to_.remote.address, s.srcPort, s.to_.remote.port, s.hop, s.df, s.data, zero, shape.family,
        shape.srcPort, shape.dstPort⟩
    have sends : occ.Sends s := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, unpermitted⟩
    have entry : ExplicitUdpEntry occ s.check pay'.val m :=
      ⟨is_.source, is_.remote, is_.port, is_.entry, is_.octets, is_.len⟩
    rcases current with check | ⟨check, held⟩
    · exact outside (.named ⟨occ, es.length, .Unchecked, .none⟩) (.named (.enqueue occ es.length .Unchecked))
        (fun b => b.inside ⟨rfl, rfl, rfl⟩) sends rfl rfl trivial
        (check ▸ entry) rfl
    have host := (checkOf_held_iff_mem_hostAddressesOf cfg.cfg_ok zero).mp held
    obtain ⟨fits, size, _⟩ := fits_family_ok m.remote m.len (cfgWithLive c₀ q.live).z4 (cfgWithLive c₀ q.live).z6
    cases fits with
    | false =>
      exact outside (.named ⟨occ, es.length, .Held, .none⟩) (.named (.enqueue occ es.length .Held))
        (fun b => b.inside ⟨rfl, rfl, rfl⟩) sends rfl rfl host (check ▸ entry) rfl
    | true =>
      have source : s.request.source = some (toAddress s.source) := by simp [PublicUdpSend.request, zero]
      have req : ExplicitUdpRequest occ s.packet :=
        ⟨source, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl⟩
      rw [check] at entry
      have sent := entry.retainedSendOf q.res.udp.host.ports q.res.udp.host.bootstrap cfg.cfg_ok host req size (by rw [is_.wait]; exact .ready)
      obtain ⟨_, allowed⟩ := sent.current_ordinary_acceptance (by rw [is_.source]; exact zero)
        (by rw [is_.source]; exact host) (by simp only [Udp.Host.sendSource, req.source, is_.source]; rfl) ((entry.fits_iff _ _ req).mp size)
      rw [← effectiveConfigFacts_sendFacts q.live sendFacts] at allowed
      have step := nativeReadyTake_step st.body.agrees (packet := s.packet) rfl rfl allowed <| by
        obtain ⟨_, there, many, some_⟩ := st.body.sockets.at_sends w.read w.size p.after (by simp)
        refine ⟨_, there, some_, ?_⟩
        change (octs s.data).length ≤ _
        rw [many, ← is_.octets, List.length_map, UdpQueue.octetsOf, List.length_take, List.length_drop]
        exact (Nat.min_le_right _ _).trans (Nat.sub_le _ _)
      have ports : publicUdpPortHistory (history.log.model ++ publicUdpReadySendItems s.slot s.packet) =
          publicUdpPortHistory history.log.model := by
        rw [publicUdpPortHistory_eq, publicUdpPortHistory_eq, publicUdpLayerItems_append]
        exact congrArg (fun h => ups (projectUdpHistory h)) (List.append_nil _)
      have model : PublicUdpLog.model (.send s :: (publicUdpReadySendItems s.slot s.packet).map .model) =
          publicUdpReadySendItems s.slot s.packet := rfl
      refine ⟨[nativeReadyTake facts₀ c₀ q s.packet], .send s :: (publicUdpReadySendItems s.slot s.packet).map .model,
        .ordinary s.slot es.length s.packet, ⟨rfl, rfl, .inr model, fun below => ?_⟩, rfl, rfl, last, ⟨rfl, rfl, rfl, check, zero⟩,
        nofun, { q with res := udpRunTaken q.res s.packet }, ?_⟩
      · have through := (below.inside (event := .send s) trivial).items (publicUdpReadySendItems s.slot s.packet)
          (by simp [publicUdpReadySendItems])
        simpa [model] using through
      have entries : history.entries ++ (PublicUdpOrdinalPosition.ordinary s.slot es.length s.packet).sourceEntry.toList =
          history.entries := List.append_nil _
      rw [model, entries]
      refine ⟨st.run.snoc step, st.kept.ready_send st.run rfl step,
        ?_,
        fun free none_ x hx => ?_, fun free => st.lookupSound (error.symm.trans free), st.checks.queue_written w.toOneRow⟩
      · rw [ports]
        exact st.body.append_ready inside w p sent (entry.not_bootstrap (.inr (.inl rfl)))
      rcases List.mem_append.mp hx with old | new
      · exact st.slotSound (error.symm.trans free) none_ x old
      · obtain rfl := List.mem_singleton.mp new; rfl

#print axioms PublicSourceState.pushed

end StackGlue.Poll
