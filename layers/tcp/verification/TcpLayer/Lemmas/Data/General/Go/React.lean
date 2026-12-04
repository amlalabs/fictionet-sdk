import TcpLayer.Lemmas.Data.General.Go.Karn
import TcpLayer.Lemmas.Data.General.Go.Slice.Out
import TcpLayer.Lemmas.Data.General.Go.Ack.Arm
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
/-! # The slice's processed arrival with its reaction entries (`TcpLayerTopDataGeneralGoReact`)

`TcpLayerTopDataGeneralGo.goStep_slice_urgent` gives `GoStep`'s conclusion on
the ESTABLISHED, accepted, pre-FIN slice whose SEG.ACK is SND.UNA, with the
record's new last log `inc.log ++ [.received x m] ++ ur` (`ur` the optional
urgent report). The row the run leaves can carry a congestion reaction that
this log does not record: a third duplicate ACK starts fast retransmit
(`.lossDetected`, `.congestion`, and `.wire (.cwndReduced _)` with ECN on).

This module states the same step with a reaction suffix `rs` after the urgent
report, so the record's new last log is `inc.log ++ .received x m :: (ur ++ rs)`
and the host's events after `procEv` are the urgent report's and one
`reactCall` per entry of `rs`.

* `Reaction`: an RTT sample, a congestion step, `cwndReduced` or a loss
  detection (a reaction entry that is not a report). `reactCall` is its host
  event; `toHostLog_reactCalls`, `reactCall_internal`.
* `ReactionStep`: the endpoint rules and the absence of pending obligations
  carry from a log to the log with `rs` appended. This is what the RFC
  reaction theorems give (`TcpLayerTopDataProcBurst.loss_detected_burst_ok`,
  `TcpLayerTopDataGeneralGo.go_slice_third_duplicate_loss`).
* `ackDeadlines_append_burst_at_t`, `go_slice_acks_react`: the ACK deadlines
  of the record's log after the arrival and its reactions.
* `go_slice_reads_react`: the host reads the receive, the urgent report and
  the reactions.
* `goStep_slice_react_reads`, `goStep_slice_react`: `goStep_slice_urgent`'s
  conclusion with the reaction suffix, given the slice's `ReactionStep` for
  `rs` after any urgent prefix.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReact

open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoReads (reactTag)

/-! ## Reaction entries and their host events -/

/-- A reaction entry that is not a report: an RTT sample, a congestion step,
`cwndReduced` or a loss detection. -/
def Reaction (e : Entry Msg) : Prop :=
  (∃ t r, e = .rtt t r) ∨ (∃ t c, e = .congestion t c) ∨
    (∃ t, e = .wire (.cwndReduced t)) ∨ (∃ t y, e = .lossDetected t y)

/-- The host event of a reaction of record `nm`. -/
def reactCall (nm : Nat) (e : Entry Msg) : CallsEv Msg := .host (.conn nm (reactTag e))

theorem reaction_reactEntry {e : Entry Msg} (h : Reaction e) :
    TcpLayerTopDataGeneralGoReads.ReactEntry e := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem reaction_ackObs {e : Entry Msg} (h : Reaction e) :
    TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
  rcases h with h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

/-- An urgent report and reactions: reaction entries. -/
theorem reactEntry_urgent_react (optUrg : Option Nat) (t : Nat) {rs : List (Entry Msg)}
    (h : ∀ e ∈ rs, Reaction e) :
    ∀ e ∈ TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report t (.urgent n)) ++ rs,
      TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact TcpLayerTopDataGeneralGo.reactEntry_optUrgent optUrg t e he
  · exact reaction_ackObs (h e he)

theorem toHostLog_reactCalls (nm : Nat) (rs : List (Entry Msg)) :
    toHostLog (rs.map (reactCall nm)) = rs.map fun e => HostEv.conn nm (reactTag e) := by
  induction rs with
  | nil => rfl
  | cons e rest ih => simp [reactCall, toHostLog, ih]

theorem reactCall_internal {nm t : Nat} {e : Entry Msg} (h : Reaction e) (ht : e.time = t) :
    IsInternalConnEv nm t (reactCall nm e) := by
  refine Or.inl ⟨e, rfl, ht, ?_⟩
  rcases h with ⟨t0, r, rfl⟩ | ⟨t0, c, rfl⟩ | ⟨t0, rfl⟩ | ⟨t0, y, rfl⟩
  · exact Or.inr (Or.inr (Or.inl ⟨t0, r, rfl⟩))
  · exact Or.inr (Or.inl ⟨t0, c, rfl⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨t0, rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨t0, y, rfl⟩)))

theorem reactCall_not_report {nm nm' t : Nat} {e : Entry Msg} {r : Report} :
    reactCall nm e ≠ .queueReport nm' t r := by
  intro h; cases h

/-- The protocol events of reaction entries are `cwndReduced`s at their entries' times. -/
theorem proj_reactions {rs : List (Entry Msg)} {t : Nat}
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = t) :
    ∀ ev ∈ proj rs, (∃ t', ev = .cwndReduced t') ∧ ev.time = t := by
  intro ev hev
  obtain ⟨e, he, hev⟩ := List.mem_filterMap.mp hev
  obtain ⟨hk, ht⟩ := hrs e he
  rcases hk with ⟨t0, r, rfl⟩ | ⟨t0, c, rfl⟩ | ⟨t0, rfl⟩ | ⟨t0, y, rfl⟩
  · cases hev
  · cases hev
  · simp only [Entry.event?, Option.some.injEq] at hev
    subst hev
    exact ⟨⟨t0, rfl⟩, ht⟩
  · cases hev

/-- A reaction justified from a log: the endpoint rules and the absence of
pending endpoint obligations carry from `tr` to `tr ++ rs`. -/
def ReactionStep (rb : Usize) (key : Std.Array U8 32#usize) (net : Network) (a : Agreed)
    (reopened : Bool) (tr rs : List (Entry Msg)) : Prop :=
  EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig a tr reopened →
  NoPendingEndpointObligations tcpEndpointConfig a tr reopened →
  EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig a (tr ++ rs) reopened ∧
    NoPendingEndpointObligations tcpEndpointConfig a (tr ++ rs) reopened

theorem reactionStep_nil (rb : Usize) (key : Std.Array U8 32#usize) (net : Network) (a : Agreed)
    (reopened : Bool) (tr : List (Entry Msg)) : ReactionStep rb key net a reopened tr [] := by
  intro h1 h2
  simpa using And.intro h1 h2

/-- An optional urgent report projects to no protocol event. -/
theorem urgent_proj (t : Nat) (o : Option Nat) :
    proj (TcpLayerTopDataProcBurst.optEntry o (fun n => Entry.report (Message := Msg) t (.urgent n))) =
      [] := by
  cases o <;> rfl

/-! ## ACK deadlines after the arrival and its reactions -/

/-- `ackDeadlines_snoc_rx_at_t` with `cwndReduced` events at the call's
clock after the arrival: they are not arrivals and not sends, so they add no
owed ACK and no deadline that the arrival does not already meet. -/
theorem ackDeadlines_append_burst_at_t
    {l es : List (CallsEv Msg)} {nm : Nat} {a : Agreed} {p q : List Event} {x : Rx} {t : Nat}
    (hack0 : AckDeadlinesOkCalls l nm a p)
    (hfresh : ∀ idx r, p[idx]? = some (.received r) → needsAck a (p.take idx) r = true →
      r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < p.length ∧ p[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a (p.take idx) r tx = true) ∨
      AckDeferredBelow l nm r)
    (hxt : x.t = t)
    (hq : ∀ e ∈ q, (∃ t', e = .cwndReduced t') ∧ e.time = t) :
    AckDeadlinesOkCalls (l ++ es) nm a (p ++ Event.received x :: q) ∧
    ∀ idx r, (p ++ Event.received x :: q)[idx]? = some (.received r) →
      needsAck a ((p ++ Event.received x :: q).take idx) r = true → r.t + ackDelayMs ≤ t →
      (∃ k tx, idx < k ∧ k < (p ++ Event.received x :: q).length ∧
        (p ++ Event.received x :: q)[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a ((p ++ Event.received x :: q).take idx) r tx = true) ∨
      AckDeferredBelow (l ++ es) nm r := by
  have hpos : ackDelayMs > 0 := by decide
  have htake_lt : ∀ i, i < p.length → (p ++ Event.received x :: q).take i = p.take i :=
    fun i hi => by rw [List.take_append_of_le_length (Nat.le_of_lt hi)]
  -- every event at or past the arrival is at time `t`, and the only arrival there is `x`
  have htail : ∀ i e, (p ++ Event.received x :: q)[i]? = some e → p.length ≤ i →
      e.time = t ∧ ∀ r, e = .received r → r = x ∧ i = p.length := by
    intro i e hi hle
    rw [List.getElem?_append_right hle] at hi
    rcases hk : i - p.length with _ | k
    · rw [hk] at hi
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      refine ⟨hxt, fun r hr => ⟨(Event.received.inj hr).symm, by omega⟩⟩
    · rw [hk] at hi
      simp only [List.getElem?_cons_succ] at hi
      obtain ⟨⟨t', rfl⟩, ht⟩ := hq e (List.mem_of_getElem? hi)
      exact ⟨ht, fun r hr => by cases hr⟩
  refine ⟨?_, ?_⟩
  · intro i j r hij hri hna ⟨ej, hej, hge⟩
    by_cases hi_lt : i < p.length
    · rw [List.getElem?_append_left hi_lt] at hri
      rw [htake_lt i hi_lt] at hna ⊢
      by_cases hj_lt : j < p.length
      · rw [List.getElem?_append_left hj_lt] at hej
        rcases hack0 i j r hij hri hna ⟨ej, hej, hge⟩ with
          ⟨k, tx, hik, hkj, hkp, hkt, hacks⟩ | hdef
        · exact Or.inl ⟨k, tx, hik, hkj, by rw [List.getElem?_append_left (by omega)]; exact hkp,
            hkt, hacks⟩
        · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
      · have hge' : r.t + ackDelayMs ≤ t := by
          rw [← (htail j ej hej (by omega)).1]; exact hge
        rcases hfresh i r hri hna hge' with ⟨k, tx, hik, hk_lt, hkp, hkt, hacks⟩ | hdef
        · exact Or.inl ⟨k, tx, hik, by omega, by rw [List.getElem?_append_left hk_lt]; exact hkp,
            hkt, hacks⟩
        · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
    · obtain ⟨-, hrx⟩ := htail i _ hri (by omega)
      obtain ⟨rfl, -⟩ := hrx r rfl
      have hej_t := (htail j ej hej (by omega)).1
      omega
  · intro idx r hri hna hle
    by_cases hi_lt : idx < p.length
    · rw [List.getElem?_append_left hi_lt] at hri
      rw [htake_lt idx hi_lt] at hna ⊢
      rcases hfresh idx r hri hna hle with ⟨k, tx, hik, hk_lt, hkp, hkt, hacks⟩ | hdef
      · exact Or.inl ⟨k, tx, hik, by simp; omega, by rw [List.getElem?_append_left hk_lt]; exact hkp,
          hkt, hacks⟩
      · exact Or.inr (TcpLayerTopRecoverable.ackDeferredBelow_append_right hdef)
    · obtain ⟨-, hrx⟩ := htail idx _ hri (by omega)
      obtain ⟨rfl, -⟩ := hrx r rfl
      omega

#print axioms ackDeadlines_append_burst_at_t

open TcpLayerTopDataGeneralGoLog (procInc) in
/-- `go_slice_acks_urgent` with the reaction entries `rs` after the optional
urgent report: the ACK deadline certificate of the record's log after the
arrival. The reactions add no arrival and no send; their `cwndReduced`s are
at the call's clock. -/
theorem go_slice_acks_react {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    {rs : List (Entry Msg)} (rest : List (CallsEv Msg))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = x.t)
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r) :
    let t := (tcpHostForm config.receive_bytes key).clock l now
    let es : List (Entry Msg) :=
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++ rs
    let inc' := procInc inc (Entry.received x m :: es)
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    (tcpHostForm config.receive_bytes key).Recoverable l t →
      AckDeadlinesOkCalls l' (slotRecordId at_ c) inc'.agreed inc'.proto ∧
      ∀ idx r, inc'.proto[idx]? = some (.received r) →
        needsAck inc'.agreed (inc'.proto.take idx) r = true → r.t + ackDelayMs ≤ t →
        (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
        AckDeferredBelow l' (slotRecordId at_ c) r := by
  intro t es inc' l' hrec
  have ht : s.clock.val ≤ t := by
    rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  obtain ⟨hdl, -, -⟩ := TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
    hrel.clock_inv hR hRows ht hrec
  have hp : inc'.proto = inc.proto ++ Event.received x :: proj rs := by
    rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoTextRecv.procInc_proto, TcpProtoSpec.SendStream.proj_append,
      urgent_proj]
    simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hres := ackDeadlines_append_burst_at_t (es := procEv (slotRecordId at_ c) inc.pair x m :: rest)
    (hdl _ hmatch0.in_names inc hmem) (hfresh hrec) hxt
    (fun e he => by
      obtain ⟨h1, h2⟩ := proj_reactions hrs e he
      exact ⟨h1, h2.trans hxt⟩)
  show AckDeadlinesOkCalls l' (slotRecordId at_ c) inc.agreed inc'.proto ∧ _
  rw [hp]
  exact hres

#print axioms go_slice_acks_react

section SliceReads

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoLog (procInc)

/-- `go_slice_reads_urgent` with the reaction entries `rs` after the optional
urgent report: the host reads the receive, the report and one `reactCall` per
reaction, the record's last log becoming
`procInc inc (.received x m :: (ur ++ rs))`, given that the reaction is
justified after the receive and the report (`hstep`). -/
theorem go_slice_reads_react (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {cs : Nat → List (Inc Msg)} {nm : Nat} {init : List (Inc Msg)}
    {c : conn.Conn B E} {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx} {m : RecvMore}
    {optUrg : Option Nat} {rs : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs : cs nm = init ++ [inc])
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (hcompat : TcpLayerTopDataGeneralGoAdvReact.CrossingAckCompatible inc.agreed inc.proto x)
    (hnet : network inc.pair = some net)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hchallenge : ChallengeArrivalOk (tcpLocalConfigOf rb key) tcpEndpointConfig inc.agreed
      (entries inc.log) x)
    (hurg_ok : ∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hnoadv : lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack = false)
    (hports : ConnectionPortsOk (inc.proto ++ [.received x]))
    (htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t)
    (hlocal : m.localAddress = net.localAddress)
    (hret : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hfits : x.seg.header.dstPort = inc.pair.localSocket.port ∧
      x.seg.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair x.arrival (.tcb inc.pair))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = x.t)
    (hstep : ReactionStep rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) rs) :
    let ur : List (CallsEv Msg) := match optUrg with
      | none => []
      | some n => [.queueReport nm x.t (.urgent n)]
    let es : List (Entry Msg) :=
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++ rs
    HostReads (tcpLocalConfigOf rb) key 0 tcpEndpointConfig
      (toHostLog (l ++ procEv nm inc.pair x m :: (ur ++ rs.map (reactCall nm))))
      (Function.update cs nm (init ++ [procInc inc (Entry.received x m :: es)])) ∧
    NoPendingEndpointObligations tcpEndpointConfig inc.agreed
      (entries inc.log ++ Entry.received x m :: es) inc.start.isReopened := by
  dsimp only
  let ur : List (CallsEv Msg) := match optUrg with
    | none => []
    | some n => [.queueReport nm x.t (.urgent n)]
  let uEs : List (Entry Msg) :=
    TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))
  have hmem : inc ∈ cs nm := by rw [hcs]; exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨net', hnet', -, htr⟩ := (hR.1 nm hm.in_names).2.2.2.2.2.2.2.2 inc hmem
  rw [hnet] at hnet'
  obtain rfl := Option.some.inj hnet'
  have htime : ∀ y ∈ entries inc.log, y.time ≤ x.t :=
    TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hm.in_names inc hmem
  have htr' := go_slice_trace_urgent rb key net lwB lwE env hm hest hcompat htr hrecv hact hsyn hchallenge
    hurg_ok hurg_new hnoadv hports htime hlocal hret
  have hsplit : entries inc.log ++ Entry.received x m :: (uEs ++ rs) =
      (entries inc.log ++ Entry.received x m :: uEs) ++ rs := by simp
  obtain ⟨hT, hN⟩ := hstep htr'.1 htr'.2
  rw [← hsplit] at hT hN
  have hes : ∀ e ∈ uEs ++ rs, TcpLayerTopDataGeneralGoReads.ReactEntry e ∧ e.time = x.t := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · cases optUrg with
      | none => simp [uEs] at he
      | some n =>
        simp only [uEs, TcpLayerTopDataProcBurst.optEntry, List.mem_singleton] at he
        subst e
        exact ⟨Or.inr (Or.inl ⟨x.t, .urgent n, rfl⟩), rfl⟩
    · exact ⟨reaction_reactEntry (hrs e he).1, (hrs e he).2⟩
  have hrest : toHostLog (ur ++ rs.map (reactCall nm)) =
      (uEs ++ rs).map fun e => HostEv.conn nm (reactTag e) := by
    rw [toHostLog_append, toHostLog_reactCalls, List.map_append]
    congr 1
    cases optUrg <;> simp [ur, uEs, toHostLog, reactTag]
  have h := TcpLayerTopDataGeneralGoReads.hostReads_proc_burst
    (rest := ur ++ rs.map (reactCall nm)) (es := uEs ++ rs) hR
    hm.in_names hcs hm.not_ended (by rw [env.phase]; intro hh; cases hh) htimeH hact
    hes hrest hfits hdispatch
    (fun n hn => by rw [hnet] at hn; obtain rfl := Option.some.inj hn; exact hT)
  refine ⟨?_, hN⟩
  cases optUrg <;> simpa only [ur, uEs] using h

#print axioms go_slice_reads_react

end SliceReads

section SliceOut

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

/-- `goStep_slice_urgent_reads` with the reaction entries `rs` after the
optional urgent report: the record's new last log is
`procInc inc (.received x m :: (ur ++ rs))` and the host's events after
`procEv` are the report's and `rs.map (reactCall nm)`. `hrs`: each entry of
`rs` is a reaction at the call's clock; `hstep`: the reaction is justified
after the receive and any urgent prefix. -/
theorem goStep_slice_react_reads {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    -- the reaction after the receive
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs)
    -- the crossed handshake's settlement (`crossingAckCompatible_of_iss_lt` past our SYN,
    -- `crossingAckCompatible_of_row` at SND.UNA = ISS)
    (hcompat : ∀ y : Rx, TcpLayerTopDataGeneralGoAdvReact.CrossingAckCompatible inc.agreed inc.proto y) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧ keptPeerFin c' = keptPeerFin c6 ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
            (keptPeerFin c6).toList) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++ rs;
      let rest : List (CallsEv Msg) := (match optUrg with
        | none => []
        | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)]) ++
        rs.map (reactCall (slotRecordId at_ c));
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
        (toHostLog l') (Function.update cs (slotRecordId at_ c) (init ++ [inc'])) ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (optUrg = none → c'.reports = c.reports ∧
        c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
      (∀ n, optUrg = some n → UrgentSet c c' n) ∧
      RxUrgentAt c' inc.agreed (inc.proto ++ [.received x])
        (receivedStream (entries inc.log)).length ∧
      c'.recv.irs.val + 1 ≤ c'.recv.urgent.val ∧
      (c'.recv_cold.urgent_signaled = false →
        ∀ v, rcvUpOffset inc.agreed (inc.proto ++ [.received x]) = some v →
          v ≤ (receivedStream (entries inc.log)).length) ∧
      TcpLayerTopDataGeneralGo.TextStageFrame (bufLaw laws) (runsLaw laws) c5 c6 ∧
      c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  obtain ⟨c5, c6, h6, hk, -, hx, hcl, hncl⟩ :=
    goStep_slice_recv_tail hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest hkf1
      hrfin hgeometry history hfin hverd hce_back hbytes hdata samp hsamp
  have hframe := TcpLayerTopDataGeneralGo.tail_any_frame hcl hncl
  have hearly : c'.early = c6.early := by rw [hframe]
  have hkept : keptPeerFin c' = keptPeerFin c6 := by rw [hframe]; rfl
  refine ⟨c5, c6, h6, hk, hearly, hkept, ?_⟩
  intro x optUrg es rest inc' l'
  let t := (tcpHostForm config.receive_bytes key).clock l now
  have hrecvx := hx.1
  have hxt : x.t = t := hnow
  -- The host's times are at most the call's clock.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ t := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hxt]; omega
  obtain ⟨hurg_ok, hurg_new, hnone, hsome, hur, hlo, hsignal⟩ :=
    go_slice_text_urgent (bufLaw laws) (runsLaw laws) env hmatch0 hest hrfin hk
      hx.2.2.2.2.2.2.1 hseg hurgp rfl (TcpLayerTopDataGeneralGoTextOpen.phase_after_of_takesText hmatch0 hest env.peer_syn x) rfl (fun _ => hframe)
  obtain ⟨hreads, hnp⟩ := go_slice_reads_react config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs) hR hcs_nm env hmatch0 hest (hcompat _)
    hnet hrecvx rfl hsyn
    (by constructor <;> intro suppressed <;> cases suppressed) hurg_ok hurg_new (by rw [env.snd_una]; exact hnoadv)
    (hports _) htimeH hlocal hret hfits hdispatch hrs (hstep _ optUrg)
  refine ⟨hrecvx, ?_, ?_, hnone, hsome, hur, hlo, hsignal, hx.2.2.2.2.2.2.2, hframe⟩
  · cases optUrg <;> simpa only [es, rest] using hreads
  · rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    exact hnp

#print axioms goStep_slice_react_reads

/-- `goStep_slice_urgent` with the reaction entries `rs` after the optional
urgent report: the run's row `c'` with the record's new last log
`procInc inc (.received x m :: (ur ++ rs))` and the host events
`procEv :: (urgent report ++ rs.map reactCall)` meets every clause of
`ProcOut` given the row's `ProcRowOk`. `hrs` and `hstep` as in
`goStep_slice_react_reads`. -/
theorem goStep_slice_react {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    -- `GoStep`'s hypotheses this slice reads
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hseg : SegRel sg arv.segment)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    -- the slice
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hdata : ∀ i, i < sg.text.val →
      arv.segment.data.getD i 0 = UInt8.ofNat (bytes.val.getD (sg.at.val + i) 0#u8).val)
    (hnet : network inc.pair = some net)
    (m : RecvMore) (hlocal : m.localAddress = net.localAddress)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (samp : Option UInt32)
    (hsamp : ∀ q sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net arv.segment.header.dstPort
          arv.segment.header.srcPort c.now.val - v.2)
    (hports : ∀ q, ConnectionPortsOk
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp)]))
    (hfits : arv.segment.header.dstPort = inc.pair.localSocket.port ∧
      arv.segment.header.srcPort = inc.pair.remoteSocket.port ∧
      m.localAddress = inc.pair.localSocket.address)
    (hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair))
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    -- the reaction after the receive
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs)
    -- the crossed handshake's settlement (`crossingAckCompatible_of_iss_lt` past our SYN,
    -- `crossingAckCompatible_of_row` at SND.UNA = ISS)
    (hcompat : ∀ y : Rx, TcpLayerTopDataGeneralGoAdvReact.CrossingAckCompatible inc.agreed inc.proto y)
    (hsettle : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      ∃ e ∈ rs, (∃ t r, e = .rtt t r) ∨ (∃ t y, e = .lossDetected t y))
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.early = c6.early ∧ keptPeerFin c' = keptPeerFin c6 ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
            (keptPeerFin c6).toList) samp;
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg;
      let es : List (Entry Msg) :=
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++ rs;
      let rest : List (CallsEv Msg) := (match optUrg with
        | none => []
        | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)]) ++
        rs.map (reactCall (slotRecordId at_ c));
      let inc' := procInc inc (Entry.received x m :: es);
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest;
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
        (entries inc'.log) inc'.start.isReopened ∧
      (ProcRowOk mem laws config key s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
        ProcOut mem laws config key s' cs l
          ((tcpHostForm config.receive_bytes key).clock l now)
          at_ c c' init inc x m rest inc' optUrg) := by
  obtain ⟨c5, c6, h6, hk, hearly, hkept, hread⟩ := goStep_slice_react_reads (hcompat := hcompat)
    hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun
    hest hkf1 hrfin hgeometry history hfin hverd hurgp hnoadv hce_back hbytes hdata hnet m hlocal hret samp
    hsamp hports hfits hdispatch rs hrs hstep
  refine ⟨c5, c6, h6, hk, hearly, hkept, ?_⟩
  intro x optUrg es rest inc' l'
  obtain ⟨hrecvx, hreads, hnp, hnone, hsome, _, _, _, hpost, hfinal⟩ := hread
  have hst6 : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by rw [hpost.1]; exact hk.2.2.2.1
  have gen : c'.generation = c.generation := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.1
  have ends : c'.ends = c.ends := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.1
  have state : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c'.state := hst6.trans_eq (by rw [hfinal])
  have clk : c'.now = c.now := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.2.1
  have adv : c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
    rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.2.2.2.2.1
  have defbit : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    have postmask := hpost.2.1
    rw [hfinal]
    exact postmask.trans hk.2.2.2.2.2.2.2.2.2.1
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hrsx : ∀ e ∈ rs, Reaction e ∧ e.time = x.t := hrs
  have proto : inc'.proto = inc.proto ++ Event.received x :: proj rs := by
    rw [show inc' = procInc inc (Entry.received x m :: es) from rfl,
      TcpLayerTopDataGeneralGoTextRecv.procInc_proto, TcpProtoSpec.SendStream.proj_append,
      urgent_proj]
    simp
  have hurRest : ∀ e ∈ (match optUrg with
      | none => []
      | some n => [CallsEv.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)),
      ∃ n, optUrg = some n ∧ e = .queueReport (slotRecordId at_ c) x.t (.urgent n) := by
    intro e he
    cases hopt : optUrg with
    | none => rw [hopt] at he; cases he
    | some n =>
      rw [hopt] at he
      rw [List.mem_singleton] at he
      exact ⟨n, rfl, he⟩
  have hmapRest : ∀ e ∈ rs.map (reactCall (slotRecordId at_ c)),
      ∃ en, Reaction en ∧ en.time = x.t ∧ e = reactCall (slotRecordId at_ c) en := by
    intro e he
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp he
    exact ⟨en, (hrsx en hen).1, (hrsx en hen).2, rfl⟩
  refine ⟨hrecvx, hnp, fun hok est => ?_⟩
  refine
    { time := hnow
      rest_internal := ?_
      rest_reports := ?_
      rest_urgent := ?_
      reads := hreads
      carried := rfl
      syns := ?_
      acks := go_slice_acks_react (x := x) (m := m) (optUrg := optUrg) rest hrsx
          hrel hR hRows hcs_nm hmatch0 hnow hfresh
      gen := gen
      ends := ends
      not_closed := (state.takesText hest).ne_closed
      not_listen := (state.takesText hest).ne_listen
      now_le := by rw [clk]; exact Nat.le_of_eq hnow
      deferred := defbit
      reports_none := fun hn => (hnone hn).2
      reports_some := hsome
      advice := adv
      ok := hok
      agreed := fun _ => rfl
      burst := TcpLayerTopDataGeneralGo.burst_of_procInc inc x m
        (reactEntry_urgent_react optUrg x.t fun e he => (hrsx e he).1)
      rto_est := est
      karn_settle := fun off cleared act _ _ => TcpLayerTopDataGeneralGo.karn_settle_of_procInc (by
        obtain ⟨e, he, hsettled⟩ := hsettle off cleared act
        exact ⟨e, List.mem_append_right _ he, hsettled⟩)
      loss_una := TcpLayerTopDataGeneralGo.loss_una_of_procInc (fun t y h => by
        rcases List.mem_append.mp h with h | h
        · exfalso
          change _ ∈ TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) at h
          cases hopt : optUrg <;> simp [hopt, TcpLayerTopDataProcBurst.optEntry] at h
        · exact hloss t y h) }
  · intro e he
    rcases List.mem_append.mp he with he | he
    · obtain ⟨n, -, rfl⟩ := hurRest e he
      exact Or.inr (Or.inl ⟨.urgent n, rfl⟩)
    · obtain ⟨en, hen, ht, rfl⟩ := hmapRest e he
      exact reactCall_internal hen ht
  · intro e he r hr
    rcases List.mem_append.mp he with he | he
    · obtain ⟨n, hn, rfl⟩ := hurRest e he
      cases hr
      exact ⟨n, hn, rfl⟩
    · obtain ⟨en, -, -, rfl⟩ := hmapRest e he
      exact absurd hr reactCall_not_report
  · intro n hn
    have hmapf : (rs.map (reactCall (slotRecordId at_ c))).filter
        (fun e => match e with | .queueReport .. => true | _ => false) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e he
      obtain ⟨en, -, -, rfl⟩ := hmapRest e he
      simp [reactCall]
    simp only [rest, List.filter_append, hmapf, List.append_nil]
    cases hopt : optUrg with
    | none => rw [hopt] at hn; cases hn
    | some k =>
      rw [hopt] at hn
      obtain rfl := Option.some.inj hn
      simp [reactCall]
  · rw [proto]
    exact TcpLayerTopDataGeneralGoSyns.syns_agree_append_quiet _ _
      (fun e he => by
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨rfl, fun r hr => by cases hr; exact hsyn⟩
        · obtain ⟨⟨t', rfl⟩, -⟩ := proj_reactions hrsx e he
          exact ⟨rfl, fun r hr => by cases hr⟩)
      (hRows.all_syns_ws _ hmatch0.in_names inc hmem)

#print axioms goStep_slice_react

end SliceOut

/-! ## The third duplicate ACK's reaction -/

section ThirdDuplicate

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The reaction the row's fast retransmit records at `t`: the loss of the
octet at SND.UNA, the congestion values the ACK check left in `after`, and
`cwndReduced` when `reduced`. -/
def lossSuffix (before after : conn.Conn B E) (t : Nat) (reduced : Bool) : List (Entry Msg) :=
  Entry.lossDetected t (UInt32.ofNat before.send.una.val) ::
    TcpLayerTopDataProcBurst.optEntry
      (some (⟨after.congestion.cwnd.val, after.congestion.ssthresh.val,
        after.congestion.mss.val⟩ : CongestionVars)) (Entry.congestion t) ++
    TcpLayerTopDataProcBurst.optCwnd reduced t

theorem lossSuffix_loss_una (before after : conn.Conn B E) (time : Nat) (reduced : Bool)
    {t : Nat} {y : UInt32} (member : Entry.lossDetected t y ∈ lossSuffix before after time reduced) :
    y = UInt32.ofNat before.send.una.val := by
  have equal : t = time ∧ y = UInt32.ofNat before.send.una.val := by
    cases reduced <;> simpa [lossSuffix, TcpLayerTopDataProcBurst.optEntry,
      TcpLayerTopDataProcBurst.optCwnd] using member
  exact equal.2

theorem lossSuffix_reaction (before after : conn.Conn B E) (t : Nat) (reduced : Bool) :
    ∀ e ∈ lossSuffix before after t reduced, Reaction e ∧ e.time = t := by
  intro e he
  unfold lossSuffix at he
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)), rfl⟩
  rcases List.mem_append.mp he with he | he
  · rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
    rw [he]
    exact ⟨Or.inr (Or.inl ⟨_, _, rfl⟩), rfl⟩
  · cases reduced
    · rw [TcpLayerTopDataProcBurst.optCwnd_false] at he; cases he
    · rw [TcpLayerTopDataProcBurst.optCwnd_true, List.mem_singleton] at he
      rw [he]
      exact ⟨Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)), rfl⟩

/-- The loss reaction holds no RTT sample. -/
theorem lossSuffix_nortt (c c2 : conn.Conn B E) (t : Nat) (reduced : Bool) :
    ∀ e ∈ lossSuffix c c2 t reduced, e.isRtt = false := by
  intro e he
  unfold lossSuffix at he
  rcases List.mem_cons.mp he with rfl | he
  · rfl
  rcases List.mem_append.mp he with he | he
  · rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
    rw [he]
    rfl
  · cases reduced
    · rw [TcpLayerTopDataProcBurst.optCwnd_false] at he; cases he
    · rw [TcpLayerTopDataProcBurst.optCwnd_true, List.mem_singleton] at he
      rw [he]
      rfl

/-- An ACK that advances no data lifts at or below SND.UNA. The wire
value of SND.UNA lifts to SND.UNA itself. -/
theorem same_ack_lift (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {seg : arrive.Seg} {s : Segment}
    (env : OpenEnv lwB lwE c a p rs) (hseg : SegRel seg s)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) s.header.ack = false) :
    ∃ ack, seq.lift_seq c.send.una seg.ack = ok ack ∧ ack.val ≤ c.send.una.val ∧
      (s.header.ack = UInt32.ofNat c.send.una.val ↔ ack = c.send.una) := by
  have hge : 4294967296 ≤ c.send.una.val := by
    rw [← show seq.CYCLE.val = 4294967296 by unfold seq.CYCLE; rfl]
    exact Nat.le_trans env.iss_lo env.iss_le_una
  have hlt : c.send.una.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide]
    exact Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨ack, lifted, value⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una seg.ack hlt)
  refine ⟨ack, lifted,
    TcpLayerTopDataGeneralGo.lift_le_una_of_not_lt32 hseg.ack hnoadv hge hlt lifted, ?_⟩
  have hb : seg.ack.val < 4294967296 := by have := seg.ack.hBounds; scalar_tac
  have wire : s.header.ack = UInt32.ofNat c.send.una.val ↔
      seg.ack.val = c.send.una.val % 4294967296 := by
    rw [hseg.ack, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hb]
  rw [wire, ← TcpLayerAcceptable.at_next _ _ hge hb, ← value]
  exact ⟨UScalar.eq_of_val_eq, congrArg UScalar.val⟩

open TcpLayerTopCloseArriveAckSpec in
/-- The SACK and ECE steps before the duplicate decision keep the last
window the row heard. -/
theorem prepared_window (lwE : PoolProofs.Lawful eR eM)
    {c before : conn.Conn B E} {mw : U64} {seg : arrive.Seg} {inspect : Bool}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hmss : c.congestion.mss.val ≤ 65535)
    (hrun : (do
        let initial := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
        let (prepared, _) ← if (sack_len > 0#u8) &&
            (match c.agreed.sack with | .Off => false | .On => true) then
          do
            let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initial sack sack_len inspect
            ok (next, found)
          else ok (initial, false)
        if (match c.agreed.ecn with | .Off => false | .On => true) &&
            ((seg.flags &&& arrive.ECE) != 0#u8) then
          arrive.Conn.handle_ece iR iM eR eM prepared
          else ok prepared) = ok before) :
    before.has_rx_ack_window = c.has_rx_ack_window ∧
      before.last_rx_ack_window = c.last_rx_ack_window := by
  obtain ⟨⟨prepared, checked⟩, hp, hf⟩ := TcpLayerArrive.bind_ok_inv hrun
  simp only [uncurry_apply_pair] at hf
  have hprep : prepared.has_rx_ack_window = c.has_rx_ack_window ∧
      prepared.last_rx_ack_window = c.last_rx_ack_window ∧
      prepared.congestion = c.congestion := by
    by_cases hA : (decide (sack_len > 0#u8) &&
        (match c.agreed.sack with | .Off => false | .On => true)) = true
    · simp only [hA, ↓reduceIte] at hp
      obtain ⟨found, sk, segments, cm, h, -⟩ := ingest_sack_blocks_total_spec iR iM eR eM lwE
        ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
        sack sack_len inspect hsacked hlim
      rw [h, bind_ok] at hp
      simp only [uncurry_apply_pair] at hp
      have same := (Prod.mk.inj (TcpLayerArrive.ok_inj hp)).1
      subst prepared
      exact ⟨rfl, rfl, rfl⟩
    · simp only [Bool.eq_false_iff.mpr hA, Bool.false_eq_true, ↓reduceIte] at hp
      have same := (Prod.mk.inj (TcpLayerArrive.ok_inj hp)).1
      subst prepared
      exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hw1, hw2, hcg⟩ := hprep
  by_cases hE : ((match c.agreed.ecn with | .Off => false | .On => true) &&
      ((seg.flags &&& arrive.ECE) != 0#u8)) = true
  · simp only [hE, ↓reduceIte] at hf
    obtain ⟨c', he, hshape, -⟩ := TcpLayerTopDataCong.arrive_handle_ece_spec iR iM eR eM prepared
      (by change prepared.congestion.mss.val ≤ 65535; rw [hcg]; exact hmss)
    rw [he] at hf
    obtain rfl := TcpLayerArrive.ok_inj hf
    rw [hshape]
    exact ⟨hw1, hw2⟩
  · simp only [Bool.eq_false_iff.mpr hE, Bool.false_eq_true, ↓reduceIte] at hf
    obtain rfl := TcpLayerArrive.ok_inj hf
    exact ⟨hw1, hw2⟩

/-- A received segment without FIN, after a log whose receive state holds no
peer FIN, leaves no peer FIN. -/
theorem peerFinSeq_snoc_received_nofin (a : Agreed) (p : List Event) (x : Rx)
    {rs : ReceiveState} (hrs : receiveState a p = some rs) (hnf : rs.fin = none)
    (hnd : rs.finDone = false) (hxf : x.seg.header.flags.fin = false) :
    peerFinSeq a (p ++ [.received x]) = none := by
  unfold peerFinSeq receiveState
  rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (receiveStep a (receiveState a p) (p, .received x)).bind _ = none
  rw [hrs]
  cases rs with
  | mk next queued fin finDone =>
    simp only at hnf hnd
    subst hnf hnd
    cases ht : x.taken <;>
      simp [receiveStep, receiveArrival, ht, hxf]

/-- An empty arrival at a gap cannot consume a pending FIN ahead of RCV.NXT. -/
private theorem peerFinSeq_snoc_received_at_gap (a : Agreed) (p : List Event) (x : Rx)
    {rs : ReceiveState} (read : receiveState a p = some rs) (pending : rs.finDone = false)
    (noFin : x.seg.header.flags.fin = false) (nothing : receivePositions a p x = [])
    (gap : rs.next ∉ rs.queued) (ahead : rs.fin.any (fun f => lt32 f rs.next) = false) :
    peerFinSeq a (p ++ [.received x]) = none := by
  unfold peerFinSeq receiveState
  rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (receiveStep a (receiveState a p) (p, .received x)).bind _ = none
  rw [read]
  cases taken : x.taken with
  | false => simp [receiveStep, receiveArrival, taken, pending]
  | true =>
    let queue := rs.queued.filter fun y => le32 rs.next y &&
      match rs.fin with | none => true | some f => le32 y f
    have absent : queue.contains rs.next = false := by
      have missing : rs.next ∉ queue := fun found => gap (List.mem_filter.mp found).1
      simpa using missing
    have consumes : consumePositions queue.length rs.next queue = rs.next := by
      cases queue.length <;> simp only [consumePositions, absent, Bool.false_eq_true, ↓reduceIte]
    have arrival : receiveArrival a p (some rs) x =
        some { next := rs.next, queued := queue.filter (le32 rs.next), fin := rs.fin, finDone := false } := by
      unfold receiveArrival
      simp only [taken, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.getD_some,
        pending, noFin, Bool.false_and, nothing, List.append_nil]
      let next := if (established a (p ++ [.received x]) ||
          ((peerSyn p).isSome && (ourFinSeq p).isSome)) then
        consumePositions queue.length rs.next queue else rs.next
      change some ({
        next := next, queued := queue.filter (le32 next), fin := rs.fin,
        finDone := rs.fin.any (fun f => lt32 f next) } : ReceiveState) = _
      have same : next = rs.next := by simp only [next, consumes, ite_self]
      rw [same, ahead]
    simp [receiveStep, arrival]

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveUnaSpec in
/-- The row `before` the SACK and ECE steps prepare passes the duplicate
test's `DuplicateFirstGuard` exactly when the old row does: those steps keep
the window heard (`prepared_window`), SND.UNA, the recovery state, the
recovery point and the duplicate count (`EceAckFrame`). On any state. -/
theorem dupGuard_prepared_iff (lwE : PoolProofs.Lawful eR eM)
    {c before : conn.Conn B E} {mw : U64} {seg : arrive.Seg} {inspect : Bool}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val) (hmss : c.congestion.mss.val ≤ 65535)
    (hprep : (do
        let initial := { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
        let (prepared, _) ← if (sack_len > 0#u8) &&
            (match c.agreed.sack with | .Off => false | .On => true) then
          do
            let (found, next) ← arrive.Conn.ingest_sack_blocks iR iM eR eM initial sack sack_len inspect
            ok (next, found)
          else ok (initial, false)
        if (match c.agreed.ecn with | .Off => false | .On => true) &&
            ((seg.flags &&& arrive.ECE) != 0#u8) then
          arrive.Conn.handle_ece iR iM eR eM prepared
          else ok prepared) = ok before)
    (hbu : before.send.una = c.send.una)
    (hframe : EceAckFrame c.congestion before.congestion) :
    DuplicateFirstGuard before seg.window ↔ DuplicateFirstGuard c seg.window := by
  obtain ⟨hw1, hw2⟩ := prepared_window lwE hsacked hlim hmss hprep
  obtain ⟨-, hrecover, hrecovery, hcount, -, -, -⟩ := hframe
  constructor
  · rintro ⟨g1, g2, g3, g4, g5⟩
    refine ⟨hw1.symm.trans g1, hw2.symm.trans g2, ?_, ?_, ?_⟩
    · rw [← hrecovery]; exact g3
    · rw [← hcount]; exact g4
    · rw [← hrecover, ← hbu]; exact g5
  · rintro ⟨g1, g2, g3, g4, g5⟩
    refine ⟨hw1.trans g1, hw2.trans g2, ?_, ?_, ?_⟩
    · rw [hrecovery]; exact g3
    · rw [hcount]; exact g4
    · rw [hrecover, hbu]; exact g5

#print axioms dupGuard_prepared_iff

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveAckSyncSpec
  TcpLayerTopCloseArriveUnaSpec in
/-- The duplicate decision of the ACK check when the ACK advances no data, read from
`go_slice_duplicate_ack_outcome`: the row `before` after the SACK and ECE
steps keeps SND.UNA, SND.MAX, the Karn marker, the algorithm and the cold
send state; its congestion changes only as `EceAckFrame` allows; it passes
`DuplicateFirstGuard` exactly when the old row does; and the returned row
`c2` is its duplicate outcome. -/
theorem same_ack_decision (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs0 : ReceiveState}
    {seg : arrive.Seg} {s : Segment}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c a p rs0) (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c seg)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hseg : SegRel seg s) (hnoadv : lt32 (UInt32.ofNat c.send.una.val) s.header.ack = false) :
    ∃ (ack : U64) (before : conn.Conn B E),
      (s.header.ack = UInt32.ofNat c.send.una.val ↔ ack = c.send.una) ∧
      before.send.una = c.send.una ∧ before.send.max = c.send.max ∧ before.send.iss = c.send.iss ∧
      before.karn = c.karn ∧
      before.settings.algorithm = c.settings.algorithm ∧
      before.send_cold = { c.send_cold with ep_seg_sent := before.send_cold.ep_seg_sent } ∧
      EceAckFrame c.congestion before.congestion ∧
      (DuplicateFirstGuard before seg.window ↔ DuplicateFirstGuard c seg.window) ∧
      AckDuplicateOutcome before c2 seg ack
        ((match c.agreed.ecn with | .Off => false | .On => true) &&
          ((seg.flags &&& arrive.ECE) != 0#u8)) := by
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨ack, lifted, unadvanced, same⟩ := same_ack_lift lwB lwE env hseg hnoadv
  obtain ⟨mw, before, -, hprep, hbu, hbm, hbi, hbk, hba, hbs, hframe, hout⟩ :=
    TcpLayerTopDataGeneralGo.go_slice_duplicate_ack_outcome lwB lwE env hest hkf1 hgo lifted
      unadvanced
  exact ⟨ack, before, same, hbu, hbm, hbi, hbk, hba, hbs, hframe,
    dupGuard_prepared_iff lwE env.sacked hlim env.cong.1 hprep hbu hframe, hout⟩

/-- The duplicate test of `arrive_ack_with` on the slice: SEG.ACK is SND.UNA,
the segment has no text and no FIN, and data is in flight after the SYN was acknowledged. -/
theorem same_ack_duplicate_test {c before : conn.Conn B E} {seg : arrive.Seg} {s : Segment}
    (hseg : SegRel seg s) (hfin : s.header.flags.fin = false)
    (hbu : before.send.una = c.send.una) (hbm : before.send.max = c.send.max)
    (hbi : before.send.iss = c.send.iss) (hiu : c.send.iss.val < c.send.una.val)
    (hempty : seg.text = 0#usize) (hflight : c.send.una.val < c.send.max.val) :
    (((((c.send.una = before.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) = true := by
  have hfl : s.header.flags = Flags.ofNat seg.flags.val := hseg.flags
  have hfin0 : (seg.flags &&& arrive.FIN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin seg.flags)
      (by rw [← hfl]; exact hfin)
  simp [hbu, hbm, hbi, hiu, hempty, hfin0, hflight]

/-- A segment whose FIN flag is clear has the FIN bit of its flags byte clear. -/
theorem fin_bne_false {seg : arrive.Seg} {s : Segment} (hseg : SegRel seg s)
    (hfin : s.header.flags.fin = false) : ((seg.flags &&& arrive.FIN) != 0#u8) = false := by
  have hfl : s.header.flags = Flags.ofNat seg.flags.val := hseg.flags
  have hfin0 : (seg.flags &&& arrive.FIN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin seg.flags)
      (by rw [← hfl]; exact hfin)
  simp [hfin0]

/-- A segment whose flags byte has the FIN bit clear has its FIN flag clear. -/
theorem fin_false_of_bne {seg : arrive.Seg} {s : Segment} (hseg : SegRel seg s)
    (h : ((seg.flags &&& arrive.FIN) != 0#u8) = false) : s.header.flags.fin = false := by
  have hfl : s.header.flags = Flags.ofNat seg.flags.val := hseg.flags
  cases hf : s.header.flags.fin
  · rfl
  · have h1 := TcpLayerTopDataGeneralGoTextSpec.ne_zero_of_flag (TcpLayerArrive.has_fin seg.flags)
      (by rw [← hfl]; exact hf)
    rw [h1] at h; cases h

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveAckSyncSpec
  TcpLayerTopCloseArriveUnaSpec in
/-- An empty arrival without SYN or FIN on an ESTABLISHED row before the
peer's FIN leaves no peer FIN in the log, whether or not the row keeps an
early FIN ahead of RCV.NXT. -/
theorem empty_ack_peerFinSeq_none (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx} {seg : arrive.Seg}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hrfin : c.recv.fin = false)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hseg : SegRel seg x.seg) (hsyn : x.seg.header.flags.syn = false)
    (hfin : x.seg.header.flags.fin = false) (hempty : seg.text = 0#usize) :
    peerFinSeq inc.agreed (inc.proto ++ [.received x]) = none := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  obtain ⟨rsN, hrsN, next, hdoneN, hfinN, _, _, _, inQueue⟩ :=
    hm.rcv_sync hft (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
  have pending := hdoneN.trans hrfin
  have hpf : peerFinSeq inc.agreed (inc.proto ++ [.received x]) = none := by
    by_cases kept : TcpLayerArrive.KeptFin c
    · have bounds : c.recv.next.val ≤ c.recv_cold.early_fin.val ∧
          c.recv_cold.early_fin.val < c.recv.edge.val := kept
      have marker : keptPeerFin c = some (UInt32.ofNat c.recv_cold.early_fin.val) := by
        rw [keptPeerFin, ite_eq_left ⟨hrfin, bounds.1, bounds.2⟩]
      have pendingFin := (hfinN hrfin).trans marker
      obtain ⟨run, member, finish⟩ := hm.kept_fin_backed hft (by rw [marker]; rfl)
      have above : c.recv.next.val < c.recv_cold.early_fin.val := by
        rw [← finish]
        exact (hm.early_above_next hft run member).trans
          (TcpLayerTopDataEarlyAbove.apart_lt _ runs.apart run member)
      have serialBack {q : Nat} (after : c.recv.next.val < q) (inside : q < c.recv.edge.val) :
          le32 (UInt32.ofNat q) (UInt32.ofNat c.recv.next.val) = false :=
        TcpLayerTopDataProcPos.le32_ofNat_false after (by have := env.wnd_le; omega)
      have gap : rsN.next ∉ rsN.queued := by
        intro queued
        rcases inQueue rsN.next queued with ⟨held, found, q, lo, hi, same⟩ | fin
        · have late := hm.early_above_next hft held found
          have upper := (runs.within held found).2.trans (Nat.min_le_left _ _)
          have backward := serialBack (q := q) (by omega) (hi.trans_le upper)
          rw [← same, ← next] at backward
          simp [le32] at backward
        · rw [pendingFin, Option.some.injEq, next] at fin
          have backward := serialBack above bounds.2
          rw [fin] at backward
          simp [le32] at backward
      have ahead : rsN.fin.any (fun f => lt32 f rsN.next) = false := by
        have backward := serialBack above bounds.2
        rw [pendingFin, next]
        apply Bool.eq_false_of_not_eq_true
        intro behind
        change lt32 (UInt32.ofNat c.recv_cold.early_fin.val) (UInt32.ofNat c.recv.next.val) = true at behind
        simp [le32, behind] at backward
      have length : x.seg.segLen = 0 := by
        have text : x.seg.data.length = 0 := by rw [← hseg.text, hempty]; rfl
        simp [Segment.segLen, hsyn, hfin, text]
      have noPositions : receivePositions inc.agreed inc.proto x = [] := by simp [receivePositions, length]
      exact peerFinSeq_snoc_received_at_gap inc.agreed inc.proto x hrsN pending hfin noPositions gap ahead
    · have marker : keptPeerFin c = none := (keptPeerFin_none_iff c).mpr
        (fun facts => kept ⟨facts.2.1, facts.2.2⟩)
      exact peerFinSeq_snoc_received_nofin inc.agreed inc.proto x hrsN ((hfinN hrfin).trans marker) pending hfin
  exact hpf

#print axioms empty_ack_peerFinSeq_none

open TcpLayerTopCloseArriveAckSpec TcpLayerTopCloseArriveAckSyncSpec
  TcpLayerTopCloseArriveUnaSpec in
/-- The reaction of a third duplicate ACK that starts fast retransmit, read
from the actual ACK check: after the receive and any urgent report, the log
with `lossSuffix c c2 x.t reduced` appended still meets the endpoint rules
and owes nothing pending. `c2` is the row `arrive_ack_with` returned; the
branch is a segment without text or FIN acknowledging SND.UNA with data in
flight, on a row whose last heard window is the segment's and whose
congestion state passes `DupFirstGuard` (`DuplicateFirstGuard c`). -/
theorem go_slice_third_duplicate_step (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {x : Rx} {m : RecvMore} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c seg) (hiu : c.send.iss.val < c.send.una.val)
    (hrfin : c.recv.fin = false)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hseg : SegRel seg x.seg)
    (hact : x.d.action = .process)
    (hverd : x.d.verdict = .accept ∨ x.d.verdict = .outsideWindow)
    (hack : x.seg.header.flags.ack = true) (hsyn : x.seg.header.flags.syn = false)
    (hfin : x.seg.header.flags.fin = false)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hempty : seg.text = 0#usize)
    (hflight : c.send.una.val < c.send.max.val)
    (hguard : DuplicateFirstGuard c seg.window)
    (htime : ∀ y ∈ entries inc.log, y.time ≤ x.t)
    (reduced : Bool) (optUrg : Option Nat)
    (hnewreno : ∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      c.send.una.val ≤ c.congestion.recover.val + 1)
    (hlimited : limitedSent inc.agreed (entries inc.log) ≤ c.send_cold.limited_sent.val)
    (hsmssCap : c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log ++ [Entry.received x m])) :
    ReactionStep rb key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)))
      (lossSuffix c c2 x.t reduced) := by
  intro htr hnp
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  -- the duplicate decision the ACK check took, on the row after its SACK and ECE steps
  obtain ⟨_, before, same, hbu, hbm, hbi, -, hba, hbs, hframe, hiff, hout⟩ :=
    same_ack_decision lwB lwE env hest hkf1 hgo hseg (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  rw [same.mp hak] at hout
  have hdup := same_ack_duplicate_test hseg hfin hbu hbm hbi hiu hempty hflight
  -- the log after the receive and the optional report
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  have hproj : proj (entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n))) =
      inc.proto ++ [.received x] := by
    rw [show entries inc.log ++ Entry.received x m ::
        TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) =
        (entries inc.log ++ [Entry.received x m]) ++
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) by simp,
      TcpProtoSpec.SendStream.proj_append, urgent_proj, List.append_nil,
      TcpProtoSpec.SendStream.proj_append]
    rfl
  obtain ⟨hended, hawait, habort⟩ : ended (inc.proto ++ [.received x]) = false ∧
      awaitingRstClose (inc.proto ++ [.received x]) = false ∧
      pendingAbort inc.agreed (inc.proto ++ [.received x]) = false := by
    rcases hverd with hv | hv
    · obtain ⟨a1, a2, a3, -⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open
        inc.agreed inc.proto x hact hv env.phase hm.not_ended
      exact ⟨a1, a2, a3⟩
    · obtain ⟨a1, a2, a3, -⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside
        inc.agreed inc.proto x hact hv env.phase hm.not_ended
      exact ⟨a1, a2, a3⟩
  have hpf : peerFinSeq inc.agreed (inc.proto ++ [.received x]) = none :=
    empty_ack_peerFinSeq_none lwB lwE env hm hest hrfin runs hseg hsyn hfin hempty
  have hla : lastAck inc.agreed (inc.proto ++ [.received x]) = false := by
    unfold lastAck; simp [hpf]
  have htw : timeWait inc.agreed (inc.proto ++ [.received x]) = false := by
    unfold timeWait; simp [hpf]
  have htime' : ∀ y ∈ entries inc.log ++ Entry.received x m ::
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)),
      y.time ≤ x.t := by
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact htime y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Nat.le_refl _
    cases optUrg with
    | none => cases hy
    | some n =>
      rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at hy
      rw [hy]; exact Nat.le_refl _
  have hempty_x : x.seg.data.isEmpty = true := by
    have h := hseg.text
    rw [hempty] at h
    simp only [List.isEmpty_iff]
    exact List.eq_nil_of_length_eq_zero h.symm
  have hwindow : x.seg.header.window = UInt16.ofNat c.last_rx_ack_window.val := by
    rw [hseg.window]
    exact congrArg (fun w : U16 => UInt16.ofNat w.val) hguard.2.1.symm
  have h := TcpLayerTopDataGeneralGo.go_slice_third_duplicate_loss rb key net lwB lwE
    (m := m) (optUrg := optUrg) (reduced := reduced) env hm hft hestL hact hack hsyn hfin
    hempty_x hak hguard.1 hwindow hbu hbm hbs hba hframe hdup (hiff.mpr hguard) hout
    hnewreno hlimited hsmssCap htr hnp htime'
    (by rw [hproj]; exact hended) (by rw [hproj]; exact hawait) (by rw [hproj]; exact habort)
    (by rw [hproj]; exact fun h => by rw [hla] at h; cases h) (by rw [hproj]; exact htw)
  exact h

#print axioms go_slice_third_duplicate_step

end ThirdDuplicate

/-! ## Karn's field of the processed row -/

section Karn

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopFrame
open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopCloseArriveUnaSpec

open TcpLayerTopDataGeneralGoAckObs in
private theorem reaction_not_sent {e : Entry Msg} (reaction : ReactEntry e) (sent : Tx)
    (more : SendMore) : e ≠ .sent sent more := by
  intro selected
  rcases reaction with ⟨_, _, same⟩ | ⟨_, _, same⟩ | ⟨_, _, same⟩ |
    ⟨_, same⟩ | ⟨_, _, same⟩ <;> rw [same] at selected <;> cases selected

open TcpLayerTopDataGeneralGoAckObs in
/-- Reaction entries add no send, so they keep Karn's field. -/
theorem karn_reaction_append_any (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn B E} {inc : Inc Msg}
    {es : List (Entry Msg)} (reaction : ∀ e ∈ es, ReactEntry e)
    (prior : Fld.karn_sync.holds lwB lwE l nm row inc) :
    Fld.karn_sync.holds lwB lwE l nm row (procInc inc es) := by
  induction es generalizing inc with
  | nil =>
    simpa only [procInc, List.map_nil, List.append_nil] using prior
  | cons e es ih =>
    have frame : FieldKept .karn_sync nm l l inc (Inc.appendOwn inc [.entry e]) :=
      karn_kept_snoc (fun sent more selected =>
        (reaction_not_sent (reaction e List.mem_cons_self) sent more selected).elim)
    have next := frame B E iR iM eR eM lwB lwE row prior
    have result := ih (inc := Inc.appendOwn inc [.entry e])
      (fun elt inTail => reaction elt (List.mem_cons_of_mem _ inTail)) next
    simpa only [procInc, Inc.appendOwn, List.map_cons, List.append_assoc,
      List.singleton_append] using result

/-- The run's Karn marker, SND.UNA, SND.MAX and Timestamps agreement on the
same-ACK slice, from the actual ACK check and the receive tail. -/
private theorem same_ack_tail_karn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.karn = c2.karn ∧ c'.send = c2.send ∧ c'.agreed.stamps = c2.agreed.stamps := by
  obtain ⟨view, _, _, _, _, karn, stamps, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns
      hroom hle hedge hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
  exact ⟨karn, view.2.1, stamps⟩

/-- `RowMatchesInc.karn_sync` of the processed row on the same-ACK slice when
the arrival starts no fast retransmit (`hquiet`: SND.UNA = ISS, or the duplicate test or
`DuplicateFirstGuard` fails): the ACK check leaves the Karn marker, and the
log gains only the arrival (and the optional urgent report). `hsame` (SND.UNA
and SND.MAX of the processed row, `go_slice_tail_owes`) and `hstamps` (the
Timestamps agreement, `go_slice_tail_owes`) are the receive tail's. -/
theorem same_ack_karn_quiet (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hquiet : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      c.send.iss.val < c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hsame : c'.send.una = c.send.una ∧ c'.send.max = c.send.max)
    (hstamps : c'.agreed.stamps = c.agreed.stamps)
    {rs : List (Entry Msg)} (hrs : ∀ e ∈ rs, Reaction e) :
    Fld.karn_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m ::
      (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
        rs))) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  obtain ⟨hk', -, -⟩ := same_ack_tail_karn lwB lwE env hm hwf hruns hroom hle hedge hseg hrst
    hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨ack, before, same, hbu, hbm, hbi, hbk, -, -, -, hiff, hout⟩ :=
    same_ack_decision lwB lwE env hest hkf1 hgo hseg hnoadv
  have hnot : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
      (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) ≠ true ∨
      ¬ DuplicateFirstGuard before sg.window := by
    by_cases guard : DuplicateFirstGuard before sg.window
    · left
      intro checks
      simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
      obtain ⟨⟨⟨⟨ackEq, empty⟩, nofin⟩, flight⟩, past⟩ := checks
      rw [hbu] at ackEq
      rw [hbu, hbm] at flight
      rw [hbu, hbi] at past
      exact hquiet (same.mpr ackEq) past ⟨empty, flight, hiff.mp guard,
        by revert nofin; cases ((sg.flags &&& arrive.FIN) != 0#u8) <;> simp⟩
    · exact Or.inr guard
  obtain ⟨hseq, hsent, hactive, -, -⟩ := hout
  have hka : c'.karn.active = c.karn.active := by rw [hk', hactive hnot, hbk]
  have hks : c'.karn.seq = c.karn.seq := by rw [hk', hseq, hbk]
  have hkt : c'.karn.sent_at = c.karn.sent_at := by rw [hk', hsent, hbk]
  have before_holds : Fld.karn_sync.holds lwB lwE l nm c' inc := by
    dsimp only [Fld.holds]
    intro _
    obtain ⟨activeBefore, inactiveBefore⟩ := hm.karn_sync hft
    rw [hka, hks, hkt, hsame.1, hsame.2, hstamps]
    exact ⟨activeBefore, inactiveBefore⟩
  have hreact : ∀ e ∈ TcpLayerTopDataProcBurst.optEntry optUrg
      (fun n => Entry.report (Message := Msg) x.t (.urgent n)) ++ rs,
      TcpLayerTopDataGeneralGoAckObs.ReactEntry e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    swap
    · exact reaction_ackObs (hrs e he)
    cases optUrg with
    | none => cases he
    | some n =>
      rw [TcpLayerTopDataProcBurst.optEntry_some, List.mem_singleton] at he
      rw [he]
      exact Or.inr (Or.inl ⟨_, _, rfl⟩)
  have kept : FieldKept .karn_sync nm l l' inc (procInc inc [.received x m]) :=
    rxQuiet_karn (nm := nm) (l := l) (l' := l') (inc := inc) (x := x) (m := m)
  have received := kept B E iR iM eR eM lwB lwE c' before_holds
  have result := karn_reaction_append_any lwB lwE hreact received
  simp only [procInc, List.map_cons, List.map_nil, List.nil_append, List.append_assoc,
    List.singleton_append] at result ⊢
  exact result

/-- The Karn marker's activity on the same-ACK slice when the arrival starts no fast
retransmit (`same_ack_karn_quiet`'s first step): the ACK check and the receive tail keep it. -/
theorem same_ack_karn_active_quiet (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hquiet : arv.segment.header.ack = UInt32.ofNat c.send.una.val →
      c.send.iss.val < c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        DuplicateFirstGuard c sg.window ∧ (sg.flags &&& arrive.FIN != 0#u8) = false))
    : c'.karn.active = c.karn.active := by
  obtain ⟨hk', -, -⟩ := same_ack_tail_karn lwB lwE env hm hwf hruns hroom hle hedge hseg hrst
    hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨ack, before, same, hbu, hbm, hbi, hbk, -, -, -, hiff, hout⟩ :=
    same_ack_decision lwB lwE env hest hkf1 hgo hseg hnoadv
  have hnot : (((((ack = before.send.una) && (sg.text = 0#usize)) &&
      (¬ ((sg.flags &&& arrive.FIN) != 0#u8))) && (before.send.max > before.send.una)) &&
      (before.send.una > before.send.iss)) ≠ true ∨
      ¬ DuplicateFirstGuard before sg.window := by
    by_cases guard : DuplicateFirstGuard before sg.window
    · left
      intro checks
      simp only [Bool.and_eq_true, decide_eq_true_eq] at checks
      obtain ⟨⟨⟨⟨ackEq, empty⟩, nofin⟩, flight⟩, issLt⟩ := checks
      rw [hbu] at ackEq
      rw [hbu, hbm] at flight
      rw [hbu, hbi] at issLt
      exact hquiet (same.mpr ackEq) issLt ⟨empty, flight, hiff.mp guard, by
        revert nofin; cases (sg.flags &&& arrive.FIN != 0#u8) <;> simp⟩
    · exact Or.inr guard
  obtain ⟨-, -, hactive, -, -⟩ := hout
  have hka : c'.karn.active = c.karn.active := by rw [hk', hactive hnot, hbk]
  exact hka

/-- `RowMatchesInc.karn_sync` of the processed row on the same-ACK slice when
the arrival starts fast retransmit (a third duplicate ACK: no text, data in
flight, `DuplicateFirstGuard`): the ACK check clears the marker, and every
earlier send is followed by the `.lossDetected` entry of `lossSuffix`. -/
theorem same_ack_karn_third (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {x : Rx} {m : RecvMore} {optUrg : Option Nat} (reduced : Bool)
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin0 : arv.segment.header.flags.fin = false) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    (hiu : c.send.iss.val < c.send.una.val)
    (hempty : sg.text = 0#usize) (hflight : c.send.una.val < c.send.max.val)
    (hguard : DuplicateFirstGuard c sg.window) :
    Fld.karn_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m ::
      (TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
        lossSuffix c c2 x.t reduced))) := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  obtain ⟨hk', -, -⟩ := same_ack_tail_karn lwB lwE env hm hwf hruns hroom hle hedge hseg hrst
    hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨_, before, same, hbu, hbm, hbi, -, -, -, -, hiff, hout⟩ :=
    same_ack_decision lwB lwE env hest hkf1 hgo hseg (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  rw [same.mp hak] at hout
  have hdup := same_ack_duplicate_test hseg hfin0 hbu hbm hbi hiu hempty hflight
  have h := TcpLayerTopDataGeneralGo.go_slice_third_duplicate_karn_field (l := l') (nm := nm') (inc := inc)
    (x := x) (m := m) (urgent := optUrg) (reduced := reduced) lwB lwE hdup (hiff.mpr hguard) hout hk'
  simp only [hbu] at h
  simpa only [lossSuffix, List.cons_append, List.append_assoc] using h

end Karn

end TcpLayerTopDataGeneralGoReact
