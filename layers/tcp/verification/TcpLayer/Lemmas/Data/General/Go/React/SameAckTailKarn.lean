import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.EarlyAbove
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Duplicate
import TcpLayer.Lemmas.Data.General.Go.Host.Ack.View
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.HostBurst.InternalConnEvFlatMapEmpty
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Frame.Events
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Recoverable.EndpointFinish.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Recoverable.OnTime.OnTimeOfRelSameHost
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoReact

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataGeneralGo
open TcpLayerTopDataGeneralGoReads (reactTag)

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
def ReactionStep (deviceMtu : Aeneas.Std.U32) (rb : Usize) (key : Std.Array U8 32#usize) (net : Network) (a : Agreed)
    (reopened : Bool) (tr rs : List (Entry Msg)) : Prop :=
  ∀ {offer : Nat → List (Option Bool)} {handed cookie : Bool},
  EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig a tr reopened offer handed cookie →
  NoPendingEndpointObligations tcpEndpointConfig a tr reopened cookie →
  EndpointTraceUntimed (tcpLocalConfigOf rb deviceMtu) key net 0 tcpEndpointConfig a (tr ++ rs) reopened offer handed
    cookie ∧
    NoPendingEndpointObligations tcpEndpointConfig a (tr ++ rs) reopened cookie

theorem reactionStep_nil (rb : Usize) (key : Std.Array U8 32#usize) (net : Network) (a : Agreed)
    (reopened : Bool) (tr : List (Entry Msg)) : ReactionStep deviceMtu rb key net a reopened tr [] := by
  intro offer handed cookie h1 h2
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

variable {M Bf Rn Rw Ow : Type}

open TcpLayerTopDataGeneralGoLog (procInc) in
/-- `go_slice_acks_urgent` with the reaction entries `rs` after the optional
urgent report: the ACK deadline certificate of the record's log after the
arrival. The reactions add no arrival and no send; their `cwndReduced`s are
at the call's clock. -/
theorem go_slice_acks_react {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {x : Rx} {m : RecvMore} {optUrg : Option Nat}
    {rs : List (Entry Msg)} (rest : List (CallsEv Msg))
    (hrs : ∀ e ∈ rs, Reaction e ∧ e.time = x.t)
    (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hxt : x.t = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now)
    (hfresh : (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r) :
    let t := (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now
    let es : List (Entry Msg) :=
      TcpLayerTopDataProcBurst.optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++ rs
    let inc' := procInc inc (Entry.received x m :: es)
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).Recoverable l t →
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

section ThirdDuplicate

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## The third duplicate ACK's reaction -/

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
    (env : OpenEnv deviceMtu lwB lwE c a p rs) (hseg : SegRel seg s)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) s.header.ack = false) :
    ∃ ack, seq.lift_seq c.send.una seg.ack = ok ack ∧ ack.val ≤ c.send.una.val ∧
      (s.header.ack = UInt32.ofNat c.send.una.val ↔ ack = c.send.una) := by
  have hge : 4294967296 ≤ c.send.una.val := by
    rw [← show seq.CYCLE.val = 4294967296 by rewrite [seq.CYCLE_eq]; rfl]
    exact Nat.le_trans env.iss_lo env.iss_le_una
  have hlt : c.send.una.val < 2 ^ 62 := by
    rw [← show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide]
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
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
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

end ThirdDuplicate

section Karn

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopFrame
open TcpLayerTopCloseArriveAckSyncSpec TcpLayerTopCloseArriveUnaSpec

/-! ## Karn's field of the processed row -/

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
    (prior : Fld.karn_sync.holds deviceMtu lwB lwE l nm row inc) :
    Fld.karn_sync.holds deviceMtu lwB lwE l nm row (procInc inc es) := by
  induction es generalizing inc with
  | nil =>
    simpa only [procInc, List.map_nil, List.append_nil] using prior
  | cons e es ih =>
    have frame : FieldKept deviceMtu .karn_sync nm l l inc (Inc.appendOwn inc [.entry e]) :=
      karn_kept_snoc (fun sent more selected =>
        (reaction_not_sent (reaction e List.mem_cons_self) sent more selected).elim)
    have next := frame B E iR iM eR eM lwB lwE row prior
    have result := ih (inc := Inc.appendOwn inc [.entry e])
      (fun elt inTail => reaction elt (List.mem_cons_of_mem _ inTail)) next
    simpa only [procInc, Inc.appendOwn, List.map_cons, List.append_assoc,
      List.singleton_append] using result

/-- The run's Karn marker, SND.UNA, SND.MAX and Timestamps agreement on the
same-ACK slice, from the actual ACK check and the receive tail. -/
theorem same_ack_tail_karn (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv deviceMtu lwB lwE c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc deviceMtu lwB lwE l nm c inc)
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

end Karn
end TcpLayerTopDataGeneralGoReact
