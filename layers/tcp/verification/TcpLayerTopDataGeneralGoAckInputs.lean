import TcpLayerTopRecoverable
import TcpLayerTopDataKept

/-! # The old log's ACK deadlines for the Go inputs (`TcpLayerTopDataGeneralGoAckInputs`)

`TcpLayerTopDataGeneralGoAdvReact.goStep_adv` (ESTABLISHED, its `hfresh`),
`TcpLayerTopCloseArriveClosingGoStep.CloseGoInputs` (CLOSING, LAST-ACK, its
third conjunct) and `TcpLayerTopHandshakeSynRecvGoStep.SynRecvGoInputs`
(SYN-RECEIVED, "the ACK deadlines of the old log") all name the ACK deadlines
of the selected row's last log before the arrival. RFC 9293 section 3.8.6.3
(MUST-40): "the delay MUST be less than 0.5 seconds"; RFC 1122 section
4.2.3.2 is the same rule.

* `old_ack_deadlines`: from `Recoverable` before the call, every owed ACK of
  the selected row's last log whose deadline has passed at the call's clock
  was sent before its deadline, or the layer below deferred the record inside
  the ACK's window (`AckDeferredBelow`, RFC 1122 section 2.3.2.2: the ACK
  stays owed and `FinishedAckOkCalls` still requires it).
* `old_ack_deadlines_strict`: the exact form the three users take, when no
  owed ACK of the record was deferred below. Without that premise the strict
  form is false for the code: a row whose ACK the link layer held
  (`Sending::Later`, `Tcp::deferred_chosen`) keeps processing arrivals
  (`arrive` keeps `COLD_DEFERRED`), and an arrival 500 ms after the owed
  segment finds no ACK sent before the deadline while the log is still
  `Recoverable`.
* `ackDeadlines_append_burst_deferred`: the deadlines carried across one
  arrival at the call's clock followed by `cwndReduced` events at that clock,
  from the deferral form (the deferral form of
  `TcpLayerTopDataGeneralGoReact.ackDeadlines_append_burst_at_t`).
* `old_ack_deadlines_step`: both together for the selected row: the
  record's log after the step meets `AckDeadlinesOkCalls` and every owed ACK
  past its deadline was sent in time or deferred below, with no `hfresh`
  premise. This is the live-row case of
  `TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step`'s `hmod_live`,
  the only reader of `ProcOut.acks` (through
  `TcpLayerTopDataGeneralProcHost`'s `hack'`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoAckInputs

/-- **The old log's ACK deadlines** (RFC 9293 section 3.8.6.3 MUST-40, RFC
1122 section 4.2.3.2), for a live row: from `Recoverable` at the call's clock,
every arrival of the row's last log that owes an ACK whose 500 ms deadline
has passed at the call's clock was acknowledged by a send before the
deadline, or the layer below deferred the record inside the ACK's window
(`AckDeferredBelow`). -/
theorem old_ack_deadlines {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c) (hcl : c.state ≠ .Closed)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc) :
    (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r := by
  intro hrec idx r hi hn hle
  have ht : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
    rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  obtain ⟨-, -, hlive⟩ := TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
    hrel.clock_inv hR hRows ht hrec
  have hact : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, hcl, by rw [hcs_nm]; simp, hmatch0⟩
  rcases hlive at_ c inc hact idx r hi hn with ⟨k, tx, hik, hk, htx, hacks⟩ | hlt | hdef
  · rcases htx with htx | hdef
    · exact Or.inl ⟨k, tx, hik, (List.getElem?_eq_some_iff.mp hk).1, hk, htx, hacks⟩
    · exact Or.inr hdef
  · omega
  · exact Or.inr hdef

#print axioms old_ack_deadlines

/-- **The `hfresh` input** of `goStep_adv`, `CloseGoInputs` and
`SynRecvGoInputs`, exactly as they state it, from `old_ack_deadlines` when the
layer below deferred none of the record's owed ACKs inside their windows. -/
theorem old_ack_deadlines_strict {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c) (hcl : c.state ≠ .Closed)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hnodef : ∀ r, ¬ AckDeferredBelow l (slotRecordId at_ c) r) :
    (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        ∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true := by
  intro hrec idx r hi hn hle
  rcases old_ack_deadlines hrel hR hRows hslot hcl hcs_nm hmatch0 hrec idx r hi hn hle with
    h1 | hdef
  · exact h1
  · exact absurd hdef (hnodef r)

#print axioms old_ack_deadlines_strict

/-- The deadlines carried across one arrival `x` at the call's clock `t` and
`cwndReduced` events at that clock, from the deferral form of the old log's
deadlines: the log after them meets `AckDeadlinesOkCalls`, and every owed ACK
of it past its deadline was sent in time or deferred below. The new arrival's
own deadline is still ahead. -/
theorem ackDeadlines_append_burst_deferred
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

#print axioms ackDeadlines_append_burst_deferred

/-- **The ACK deadlines carried across the step** for the selected live row,
from the run's invariants alone (no `hfresh` premise): when the record's new
last log `inc'` has the old log's events, the arrival `x` at the call's clock
and `cwndReduced` events at that clock (`hp`, `hq`; for the Go step's
`procInc inc (.received x m :: es)` these are
`TcpLayerTopDataGeneralGoTextRecv.procInc_proto` and
`TcpLayerTopDataGeneralGoReact.proj_reactions`), the host log after any
events `es` meets `AckDeadlinesOkCalls` for it, and every owed ACK of it past
its deadline was sent in time or deferred below. -/
theorem old_ack_deadlines_step {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg} {x : Rx} {q : List Event}
    (es : List (CallsEv Msg))
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c) (hcl : c.state ≠ .Closed)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hagreed : inc'.agreed = inc.agreed)
    (hp : inc'.proto = inc.proto ++ Event.received x :: q)
    (hxt : x.t = (tcpHostForm config.receive_bytes key).clock l now)
    (hq : ∀ e ∈ q, (∃ t', e = .cwndReduced t') ∧
      e.time = (tcpHostForm config.receive_bytes key).clock l now) :
    let t := (tcpHostForm config.receive_bytes key).clock l now
    (tcpHostForm config.receive_bytes key).Recoverable l t →
      AckDeadlinesOkCalls (l ++ es) (slotRecordId at_ c) inc'.agreed inc'.proto ∧
      ∀ idx r, inc'.proto[idx]? = some (.received r) →
        needsAck inc'.agreed (inc'.proto.take idx) r = true → r.t + ackDelayMs ≤ t →
        (∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true) ∨
        AckDeferredBelow (l ++ es) (slotRecordId at_ c) r := by
  intro t hrec
  have ht : s.clock.val ≤ t := by
    rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
  obtain ⟨hdl, -, -⟩ := TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
    hrel.clock_inv hR hRows ht hrec
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  rw [hagreed, hp]
  exact ackDeadlines_append_burst_deferred (es := es) (hdl _ hmatch0.in_names inc hmem)
    (old_ack_deadlines hrel hR hRows hslot hcl hcs_nm hmatch0 hrec) hxt hq

#print axioms old_ack_deadlines_step

end TcpLayerTopDataGeneralGoAckInputs
