import TcpLayerTopCloseArriveTwRfc
import TcpLayerTopCloseHelpers
import TcpLayerTopDataRfcReact

/-! # Phase 3 (close): the log of a LAST-ACK arrival that acknowledges our FIN

RFC 9293 §3.10.7.4, fifth check:

      o  LAST-ACK STATE

         +  The only thing that can arrive in this state is an
            acknowledgment of our FIN.  If our FIN is now
            acknowledged, delete the TCB, enter the CLOSED state, and
            return.

The record of such an arrival gains, in order: `.received x m`, the
reaction entries of its ACK processing (`.rtt` and `.congestion`, the list
`rs`), `.wire (.closed t .finished)` (`CloseOk .finished`: LAST-ACK and our
FIN acknowledged) and `.report t .closedNormally` (MUST-12). This file holds
the host-reading and endpoint-log steps of that burst; the relational
finisher is `TcpLayerTopCloseArriveLastAckFinish`.

* `reactExtend`: a connection log with reaction entries appended;
* `hostReads_reacts`: `HostReads` across the reaction entries;
* `lastAck_close_endpoint`: the two closing entries keep
  `EndpointTraceUntimed` and leave no obligation pending;
* `lastAck_ack_and_fin`: `AckDeadlinesOkCalls` and `FinishedAckOkCalls` of
  the finished protocol log.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataRfcReact

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveLastAckLog

/-! ## Reaction entries appended to a connection log -/

/-- The ACK reaction entries a LAST-ACK arrival may log: an RTT sample or a
congestion record. -/
def IsAckReact {M : Type} (e : Entry M) : Prop :=
  (∃ t r, e = .rtt t r) ∨ (∃ t c, e = .congestion t c)

theorem isAckReact_nonWire {M : Type} {e : Entry M} (h : IsAckReact e) : IsNonWireReactEntry e := by
  rcases h with ⟨t, r, rfl⟩ | ⟨t, c, rfl⟩
  · exact Or.inl ⟨t, r, rfl⟩
  · exact Or.inr (Or.inl ⟨t, c, rfl⟩)

/-- The connection log `c` with the entries `rs` appended. -/
def reactExtend {M : Type} (c : Inc M) (rs : List (Entry M)) : Inc M :=
  { c with own := c.own ++ rs.map Ev.entry }

/-- The host event of one reaction entry of record `nm`. -/
def reactTag {M : Type} (e : Entry M) : Tagged M := ⟨none, none, .entry e⟩

theorem reactExtend_nil {M : Type} (c : Inc M) : reactExtend c [] = c := by
  unfold reactExtend
  simp

theorem reactExtend_snoc {M : Type} (c : Inc M) (rs : List (Entry M)) (e : Entry M) :
    reactExtend c (rs ++ [e]) =
      { reactExtend c rs with own := (reactExtend c rs).own ++ [.entry e] } := by
  unfold reactExtend
  simp [List.map_append, List.append_assoc]

private theorem entries_map_entry {M : Type} (rs : List (Entry M)) :
    entries (rs.map Ev.entry) = rs := by
  induction rs with
  | nil => rfl
  | cons e rest ih => simp [entries, ih]

private theorem entries_append_map {M : Type} (xs : List (Ev M)) (rs : List (Entry M)) :
    entries (xs ++ rs.map Ev.entry) = entries xs ++ rs := by
  induction xs with
  | nil => simpa using entries_map_entry rs
  | cons x rest ih => cases x <;> simp [entries, ih]

theorem entries_reactExtend {M : Type} (c : Inc M) (rs : List (Entry M)) :
    entries (reactExtend c rs).log = entries c.log ++ rs := by
  show entries (c.carried ++ (c.own ++ rs.map Ev.entry)) = entries (c.carried ++ c.own) ++ rs
  rw [← List.append_assoc]
  exact entries_append_map _ rs

theorem proj_reacts {M : Type} (tr rs : List (Entry M)) (hrs : ∀ e ∈ rs, IsAckReact e) :
    proj (tr ++ rs) = proj tr := by
  have hnil : rs.filterMap Entry.event? = [] :=
    List.filterMap_eq_nil_iff.mpr (fun e he => by rcases hrs e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl)
  simp [proj, List.filterMap_append, hnil]

theorem proto_reactExtend {M : Type} (c : Inc M) (rs : List (Entry M)) (hrs : ∀ e ∈ rs, IsAckReact e) :
    (reactExtend c rs).proto = c.proto := by
  show proj (entries (reactExtend c rs).log) = proj (entries c.log)
  rw [entries_reactExtend]
  exact proj_reacts _ rs hrs

theorem reactExtend_ok {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {c : Inc M} {rs : List (Entry M)}
    (hc : c.Ok cfgOf secret tolPpm cfg)
    (htr : ∀ net, network c.pair = some net →
      EndpointTraceUntimed cfgOf secret net tolPpm cfg c.agreed (entries c.log ++ rs) (c.start == .reopened))
    (hrs : ∀ e ∈ rs, IsAckReact e) :
    (reactExtend c rs).Ok cfgOf secret tolPpm cfg := by
  obtain ⟨net, hnet, hown, -⟩ := hc
  refine ⟨net, hnet, ?_, ?_⟩
  · intro ev hev
    simp only [reactExtend, List.mem_append, List.mem_map] at hev
    rcases hev with h0 | ⟨e, he, rfl⟩
    · exact hown ev h0
    · rcases hrs e he with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> trivial
  · rw [entries_reactExtend]
    exact htr net hnet

/-! ## `HostReads` across the reaction entries -/

/-- Appending the reaction entries `rs` of record `nm`, each at time `t`, to
its last connection log keeps the host reading, given that every prefix of
the extended log is a correct endpoint log. -/
theorem hostReads_reacts {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {nm : Nat} {pre : List (Inc M)} {t : Nat} :
    ∀ (rs : List (Entry M)) {L : List (HostEv M)} {cs : Nat → List (Inc M)} {c : Inc M},
    HostReads cfgOf secret tolPpm cfg L cs → nm ∈ names L → cs nm = pre ++ [c] →
    (∀ ev ∈ L, ∀ te, ev.time = some te → te ≤ t) →
    (∀ e ∈ rs, IsAckReact e ∧ e.time = t) →
    (∀ k, k ≤ rs.length → (reactExtend c (rs.take k)).Ok cfgOf secret tolPpm cfg) →
    HostReads cfgOf secret tolPpm cfg (L ++ rs.map (fun e => HostEv.conn nm (reactTag e)))
      (fun n => if n = nm then pre ++ [reactExtend c rs] else cs n) := by
  intro rs
  induction rs using List.reverseRecOn with
  | nil =>
    intro L cs c hR _ hcs _ _ _
    have hfun : (fun n => if n = nm then pre ++ [reactExtend c ([] : List (Entry M))] else cs n) = cs := by
      funext n
      by_cases hn : n = nm
      · subst hn; rw [if_pos rfl, reactExtend_nil, hcs]
      · rw [if_neg hn]
    rw [hfun]; simpa using hR
  | append_singleton rest e ih =>
    intro L cs c hR hnm hcs hL hrs hok
    have hrs' : ∀ e' ∈ rest, IsAckReact e' ∧ e'.time = t := fun e' he' => hrs e' (List.mem_append_left _ he')
    have hok' : ∀ k, k ≤ rest.length → (reactExtend c (rest.take k)).Ok cfgOf secret tolPpm cfg := by
      intro k hk
      have := hok k (by simp; omega)
      rwa [List.take_append_of_le_length hk] at this
    have hR1 := ih hR hnm hcs hL hrs' hok'
    have he := hrs e (by simp)
    have hnm1 : nm ∈ names (L ++ rest.map (fun e => HostEv.conn nm (reactTag e))) := by
      rw [TcpLayerTopRecoverable.names_append]; exact List.mem_append_left _ hnm
    have hcs1 : (fun n => if n = nm then pre ++ [reactExtend c rest] else cs n) nm =
        pre ++ [reactExtend c rest] := by simp
    have htime1 : ∀ ev ∈ L ++ rest.map (fun e => HostEv.conn nm (reactTag e)), ∀ te,
        ev.time = some te → te ≤ e.time := by
      intro ev hev te hte
      rw [he.2]
      rcases List.mem_append.mp hev with h0 | h0
      · exact hL ev h0 te hte
      · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h0
        simp [reactTag, HostEv.time, Ev.time] at hte
        rw [← hte, (hrs' e' he').2]
    have hlast : ({ reactExtend c rest with own := (reactExtend c rest).own ++ [.entry e] } : Inc M).Ok
        cfgOf secret tolPpm cfg := by
      rw [← reactExtend_snoc]
      have := hok (rest.length + 1) (by simp)
      rwa [List.take_of_length_le (by simp)] at this
    have hstep := hostReads_snoc_conn_nonWireReact (isAckReact_nonWire he.1) hR1 hnm1 hcs1 htime1 hlast
    have hfun : (fun n => if n = nm then pre ++ [{ reactExtend c rest with
          own := (reactExtend c rest).own ++ [.entry e] }] else
          (fun n => if n = nm then pre ++ [reactExtend c rest] else cs n) n) =
        (fun n => if n = nm then pre ++ [reactExtend c (rest ++ [e])] else cs n) := by
      funext n
      by_cases hn : n = nm
      · rw [if_pos hn, if_pos hn, reactExtend_snoc]
      · rw [if_neg hn, if_neg hn, if_neg hn]
    have hL' : L ++ (rest ++ [e]).map (fun e => HostEv.conn nm (reactTag e)) =
        (L ++ rest.map (fun e => HostEv.conn nm (reactTag e))) ++ [HostEv.conn nm ⟨none, none, .entry e⟩] := by
      simp [reactTag]
    rw [hL', ← hfun]
    exact hstep

/-! ## The two closing entries -/

/-- After the ACK of our FIN in LAST-ACK (`lastAck` and `ourFinAcked` on the
log), `.wire (.closed t .finished)` and `.report t .closedNormally` keep the
endpoint log correct and leave no obligation pending. -/
theorem lastAck_close_endpoint {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {net : Network} {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry M)} {reopened : Bool} {t : Nat}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (hno_abort : tr.any Entry.abortCall = false)
    (ht : ∀ x ∈ tr, x.time ≤ t)
    (hend : ended (proj tr) = false)
    (hnrst : awaitingRstClose (proj tr) = false)
    (hpa : pendingAbort a (proj tr) = false)
    (hla : lastAck a (proj tr) = true)
    (hfa : ourFinAcked a (proj tr) = true)
    (htw : timeWait a (proj tr) = false) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.wire (.closed t .finished)]) reopened ∧
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a
      (tr ++ [.wire (.closed t .finished)] ++ [.report t .closedNormally]) reopened ∧
    NoPendingEndpointObligations cfg a
      (tr ++ [.wire (.closed t .finished)] ++ [.report t .closedNormally]) reopened := by
  have hvalid : ValidTraceUntimed cfgOf secret net tolPpm a (proj (tr ++ [.wire (.closed t .finished)])) := by
    rw [TcpLayerTopHandshakeReclaim.proj_snoc_closed]
    apply TcpLayerTopRecoverable.validTraceUntimed_snoc_closed net a (proj tr) t .finished htr.2.2.2.2.1
      (fun e he => by
        obtain ⟨en, hen, hpr⟩ := List.mem_filterMap.mp he
        have := ht en hen
        cases en <;> simp [Entry.event?] at hpr <;> (subst hpr; simpa [Entry.time, Event.time] using this))
      hend hnrst
      (fun h => by rw [hpa] at h; cases h)
      (fun _ _ => rfl)
      (fun h => by rw [htw] at h; cases h)
      ⟨hla, hfa⟩
  have h1 := TcpLayerTopRecoverable.endpointTraceUntimed_snoc_closed_normal net a tr reopened t .finished
    (Or.inl rfl) htr hno hno_abort ht hvalid
  obtain ⟨h2, h3⟩ := TcpLayerTopRecoverable.endpointTraceUntimed_and_noPending_snoc_report_closedNormally
    net a tr reopened t .finished (Or.inl rfl) h1 hno ht
  exact ⟨h1, h2, h3⟩

/-! ## ACK deadlines of the finished protocol log -/

/-- The protocol log of a LAST-ACK record that processes the ACK of our FIN
and then deletes the connection: `p ++ [.received x, .closed t .finished]`.
The peer's FIN is already received (`finDone`), so the arrival owes no ACK
(`needsAck` is false), and the log ends. -/
theorem lastAck_ack_and_fin
    {l es : List (CallsEv Msg)} {nm : Nat} {a : Agreed} {p : List Event}
    {rs : ReceiveState} {x : Rx} {t : Nat}
    (hack : AckDeadlinesOkCalls l nm a p)
    (hlive : ∀ idx rx, p[idx]? = some (Event.received rx) →
      needsAck a (p.take idx) rx = true →
      (∃ k tx, idx < k ∧ p[k]? = some (Event.sent tx) ∧
        (tx.t < rx.t + ackDelayMs ∨ AckDeferredBelow l nm rx) ∧
        acksRx a (p.take idx) rx tx = true) ∨
      t < rx.t + ackDelayMs ∨ AckDeferredBelow l nm rx)
    (hrs : receiveState a p = some rs) (hdone : rs.finDone = true)
    (hxt : x.t = t) :
    AckDeadlinesOkCalls (l ++ es) nm a ((p ++ [Event.received x]) ++ [.closed t .finished]) ∧
    FinishedAckOkCalls (l ++ es) nm a ((p ++ [Event.received x]) ++ [.closed t .finished]) := by
  obtain ⟨h1, hlive1⟩ := TcpLayerTopCloseArriveTwRfc.ack_and_fin_snoc_tw_stay (es := es) (x := x)
    hack hlive hrs hdone hxt
  have h2 := TcpLayerTopCloseHelpers.ack_and_fin_snoc_close_at_t (l := l ++ es) (es := [])
    (p := p ++ [Event.received x]) (ext := [.closed t .finished]) h1 hlive1
    (fun e he r h0 => by rw [List.mem_singleton] at he; subst he; cases h0)
    (fun e he => by rw [List.mem_singleton] at he; subst he; rfl)
    (List.cons_ne_nil _ _)
    (TcpLayerTopHandshakeReclaim.ended_snoc_closed _ t .finished)
  simpa only [List.append_nil] using h2

end TcpLayerTopCloseArriveLastAckLog
