import TcpLayerTopDataGeneralGo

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
      ∃ k tx, idx < k ∧ k < p.length ∧ p[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a (p.take idx) r tx = true)
    (hxt : x.t = t)
    (hq : ∀ e ∈ q, (∃ t', e = .cwndReduced t') ∧ e.time = t) :
    AckDeadlinesOkCalls (l ++ es) nm a (p ++ Event.received x :: q) ∧
    ∀ idx r, (p ++ Event.received x :: q)[idx]? = some (.received r) →
      needsAck a ((p ++ Event.received x :: q).take idx) r = true → r.t + ackDelayMs ≤ t →
      ∃ k tx, idx < k ∧ k < (p ++ Event.received x :: q).length ∧
        (p ++ Event.received x :: q)[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx a ((p ++ Event.received x :: q).take idx) r tx = true := by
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
        obtain ⟨k, tx, hik, hk_lt, hkp, hkt, hacks⟩ := hfresh i r hri hna hge'
        exact Or.inl ⟨k, tx, hik, by omega, by rw [List.getElem?_append_left hk_lt]; exact hkp,
          hkt, hacks⟩
    · obtain ⟨-, hrx⟩ := htail i _ hri (by omega)
      obtain ⟨rfl, -⟩ := hrx r rfl
      have hej_t := (htail j ej hej (by omega)).1
      omega
  · intro idx r hri hna hle
    by_cases hi_lt : idx < p.length
    · rw [List.getElem?_append_left hi_lt] at hri
      rw [htake_lt idx hi_lt] at hna ⊢
      obtain ⟨k, tx, hik, hk_lt, hkp, hkt, hacks⟩ := hfresh idx r hri hna hle
      exact ⟨k, tx, hik, by simp; omega, by rw [List.getElem?_append_left hk_lt]; exact hkp,
        hkt, hacks⟩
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
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) :
    let t := (tcpHostForm config.receive_bytes key).clock l now
    let es : List (Entry Msg) :=
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++ rs
    let inc' := procInc inc (Entry.received x m :: es)
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    (tcpHostForm config.receive_bytes key).Recoverable l t →
      AckDeadlinesOkCalls l' (slotRecordId at_ c) inc'.agreed inc'.proto ∧
      ∀ idx r, inc'.proto[idx]? = some (.received r) →
        needsAck inc'.agreed (inc'.proto.take idx) r = true → r.t + ackDelayMs ≤ t →
        ∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true := by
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
    (hest : c.state = .Established) (hiu : c.send.iss.val < c.send.una.val)
    (hnet : network inc.pair = some net)
    (hrecv : RecvOk net (tcpLocalConfigOf rb key) inc.agreed inc.proto x)
    (hact : x.d.action = .process) (hsyn : x.seg.header.flags.syn = false)
    (hurg_ok : ∀ n, optUrg = some n →
      established inc.agreed (inc.proto ++ [.received x]) = true ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length)
    (hurg_new : established inc.agreed (inc.proto ++ [.received x]) = true →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length)
    (hak : x.seg.header.ack = (sndState inc.agreed inc.proto).una)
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
  have htr' := go_slice_trace_urgent rb key net lwB lwE env hm hest hiu htr hrecv hact hsyn
    hurg_ok hurg_new hak hports htime hlocal hret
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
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
        rs) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.recv.early = c6.recv.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.recv.early.rows) c6.recv.early.len)) samp;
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
      ArriveTextOpenPost (bufLaw laws) (runsLaw laws) c5 c6 sg bytes ∧
      (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c6 = ok u ∧
        c' = { c6 with owes := c6.owes || tailOwes c6 u }) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hsui := (hRows.syn_una_iss_sync at_ c hslot hft).2
  obtain ⟨c5, c6, h6, hk, -, hx, hcl, hncl⟩ :=
    goStep_slice_recv hRows hslot hmatch0 env hrecv hseg hdisc hce hrst hsyn hack hgo hrun hest
      hrfin hfin hverd hce_back hbytes hdata samp hsamp
  have hearly : c'.recv.early = c6.recv.early := by
    by_cases h6c : c6.state = .Closed
    · rw [hcl h6c]
    · obtain ⟨u, -, hu⟩ := hncl h6c; rw [hu]
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x optUrg es rest inc' l'
  let t := (tcpHostForm config.receive_bytes key).clock l now
  have hrecvx := hx.1
  have hxt : x.t = t := hnow
  -- `SND.ISS < SND.UNA` on an ESTABLISHED row.
  have hiu : c.send.iss.val < c.send.una.val := by
    have h1 := env.iss_le_una
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with hlt | hge
    · exact hlt
    · have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by omega)
      rcases hsui heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  -- The host's times are at most the call's clock.
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ t := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    rw [hxt]; omega
  obtain ⟨hurg_ok, hurg_new, hnone, hsome, hur, hlo, hsignal⟩ :=
    go_slice_text_urgent (bufLaw laws) (runsLaw laws) env hmatch0 hest hrfin hk
      hx.2.2.2.2.2 hseg hurgp rfl hx.2.2.2.2.1 rfl hncl
  obtain ⟨hreads, hnp⟩ := go_slice_reads_react config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs) hR hcs_nm env hmatch0 hest hiu
    hnet hrecvx rfl hsyn
    hurg_ok hurg_new (by show arv.segment.header.ack = _; rw [hak, env.snd_una])
    (hports _) htimeH hlocal hret hfits hdispatch hrs (hstep _ optUrg)
  refine ⟨hrecvx, ?_, ?_, hnone, hsome, hur, hlo, hsignal, hx.2.2.2.2.2, hncl⟩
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
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hurgp : arv.segment.header.urgent.toNat = sg.urgent.val)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    -- what `Tcp.take` furnishes and `GoStep` does not carry
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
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
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true)
    -- the reaction after the receive
    (rs : List (Entry Msg)) (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process (ce && ecnOn c) q samp) m ::
          TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs) :
    ∃ c5 c6, arrive.Conn.arrive_text mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 sg bytes = ok c6 ∧
      StageKeep c c5 ∧ c'.recv.early = c6.recv.early ∧
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c6.recv.early.rows) c6.recv.early.len)) samp;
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
      (ProcRowOk mem laws config key s' l' at_ c' inc' →
        ProcOut mem laws config key s' cs l
          ((tcpHostForm config.receive_bytes key).clock l now)
          at_ c c' init inc x m rest inc' optUrg) := by
  obtain ⟨c5, c6, h6, hk, hearly, hread⟩ := goStep_slice_react_reads
    hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun
    hest hrfin hfin hverd hurgp hak hce_back hbytes hdata hnet m hlocal hret samp hsamp
    hports hfits hdispatch rs hrs hstep
  refine ⟨c5, c6, h6, hk, hearly, ?_⟩
  intro x optUrg es rest inc' l'
  obtain ⟨hrecvx, hreads, hnp, hnone, hsome, _, _, _, hpost, htail⟩ := hread
  have hst6 : c6.state = .Established := by rw [hpost.1]; exact hk.2.2.2.1
  obtain ⟨u, _, hfinal⟩ := htail (by rw [hst6]; intro h; cases h)
  have gen : c'.generation = c.generation := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.1
  have ends : c'.ends = c.ends := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.1
  have state : c'.state = .Established := by rw [hfinal]; exact hst6
  have clk : c'.now = c.now := by rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.2.1
  have adv : c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
    rw [hfinal, hpost.1]; exact hk.2.2.2.2.2.2.2.2.2.2.1
  have defbit : (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) := by
    have takepost := hpost.2.2.2.2.2.2.2
    dsimp only [TakeTextBytesPost] at takepost
    have postmask := takepost.2.2.2.2.2.2.2.2.2.1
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
  refine ⟨hrecvx, hnp, fun hok => ?_⟩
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
      not_closed := by rw [state]; intro h; cases h
      not_listen := by rw [state]; intro h; cases h
      now_le := by rw [clk]; exact Nat.le_of_eq hnow
      deferred := defbit
      reports_none := fun hn => (hnone hn).2
      reports_some := hsome
      advice := adv
      ok := hok }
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

end TcpLayerTopDataGeneralGoReact
