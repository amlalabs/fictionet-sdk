import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import RfcFormTcpUniq
import TcpProtoSpec.ResetProgress
import TcpProtoSpec.WireRoundTrip
import TcpProtoSpec.Progress
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core

/-! # Recoverability of a TCP host log: the delete step through `HostReads`

The shared recoverability lemma (board 18:06, owned by the `tcp-p4-timers`
unit) finishes a host log by draining the owed resets and reports and then
deleting every live connection (`rfc/tcp` `Progress.never_stuck`). This
module proves the host half of one deletion: appending the deletion entry
`.wire (.closed t cause)` to the last connection log of a record keeps the
host reading (`HostReads`), given what the connection's own rules say of the
extended log (`Inc.Ok`, `IncReopens`), which the endpoint half supplies.

* `hostReads_close`: one record's live connection log, extended by its
  deletion at a time `t` no earlier than any event of the log, is read by
  the same `cs` with that log extended.
-/

/-! The parts, each its own module:

- `TcpLayerTopRecoverableEntry`: the deletion entry: closeEv, extendLast and total
- `TcpLayerTopRecoverableHostLists`: lists of host events: names, subLog and the close origin
- `TcpLayerTopRecoverableConnLogs`: connection logs: entries, incAt, the current key, and EvOk reading cs only through the records held
- `TcpLayerTopRecoverableStep`: the delete step through HostReads
- `TcpLayerTopRecoverableExtend`: IncReopens, ports and the local address for extending the last incarnation
- `TcpLayerTopRecoverablePorts`: HostReads of entries, ports and local address
- `TcpLayerTopRecoverableAbortSeg`: the synchronized-state abort RST: construction and the observers it keeps
- `TcpLayerTopRecoverableEndpointFinish`: endpoint finishing: EndpointTraceUntimed and no pending obligations after a normal close, a report or an abort RST (one module: they share private helpers)
- `TcpLayerTopRecoverableTags`: the reclaim, report and sent tags and entry times from HostReads
- `TcpLayerTopRecoverableHostReadsFinish`: HostReads after a reclaimed, abort RST or closed-normally report entry
- `TcpLayerTopRecoverableFinishOne`: finishing one live record
- `TcpLayerTopRecoverableRecoverable`: the master Recoverable theorem from the relation
- `TcpLayerTopRecoverableOnTime`: OnTime and Recoverable step lemmas for phases 1 to 4
-/

/-! # TcpLayerTopRecoverable: the deletion entry: closeEv, extendLast and total -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace TcpLayerTopRecoverable

variable {cookies : Option TcpProtoSpec.Cookie.Tag}

variable {Message : Type}

/-! ## The deletion entry -/

/-- The deletion of a connection at `t` with `cause`, as a connection event. -/
def closeEv (t : Nat) (cause : CloseCause) : Ev Message := .entry (.wire (.closed t cause))

/-- The deletion as a record's event: it names no pair and opens nothing. -/
def closeTag (t : Nat) (cause : CloseCause) : Tagged Message :=
  { pair := none, opens := none, ev := closeEv t cause }

/-- A connection log with one more event of its own. -/
def extendLast (c : Inc Message) (e : Ev Message) : Inc Message :=
  { c with own := c.own ++ [e] }

/-- How many of the record's own events the logs `cs` hold. -/
def total (cs : List (Inc Message)) : Nat := ((cs.map fun c => c.own).flatten).length

theorem total_nil : total ([] : List (Inc Message)) = 0 := rfl

theorem total_cons (a : Inc Message) (cs : List (Inc Message)) :
    total (a :: cs) = a.own.length + total cs := by
  simp [total]

theorem total_append (xs ys : List (Inc Message)) : total (xs ++ ys) = total xs + total ys := by
  simp [total]

theorem ev_time_le_of_recReads {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {log : List (Tagged Message)} {cs : List (Inc Message)} {t : Nat}
    {staleOffer : Inc Message → Nat → List (Option Bool)}
    {handedOff : Inc Message → Bool}
    (hrec : RecReads cfgOf secret tolPpm cfg log cs staleOffer handedOff)
    (ht : ∀ x ∈ log, ∀ ta, x.ev.time = some ta → ta ≤ t) :
    ∀ d ∈ cs, ∀ ev ∈ d.log, ∀ ta, ev.time = some ta → ta ≤ t := by
  obtain ⟨⟨c0, rest0, hcs0, _, hcar0⟩, hlk, _, hre, _, hflat, _, _, hok⟩ := hrec
  have hown_le : ∀ d ∈ cs, ∀ ev ∈ d.own, ∀ ta, ev.time = some ta → ta ≤ t := by
    intro d hd ev hev ta hta
    have hmem_flat : ev ∈ (cs.map fun c => c.own).flatten :=
      List.mem_flatten.mpr ⟨d.own, List.mem_map.mpr ⟨d, hd, rfl⟩, hev⟩
    rw [← hflat] at hmem_flat
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem_flat
    exact ht x hx ta hta
  have networks : ∀ d ∈ cs, ∃ net, network d.pair = some net := by
    intro d member
    obtain ⟨net, read, -, -⟩ := hok d member
    exact ⟨net, read⟩
  have hstep : ∀ (prev : Option (Inc Message)) (xs : List (Inc Message)),
      Linked (prev.map Inc.toConn) (xs.map Inc.toConn) →
      IncReopens cfgOf secret tolPpm xs →
      (∀ d ∈ xs, ∃ net, network d.pair = some net) →
      (∀ d ∈ xs, ∀ ev ∈ d.own, ∀ ta, ev.time = some ta → ta ≤ t) →
      (∀ c1 rest1, xs = c1 :: rest1 → ∀ ev ∈ c1.carried, ∀ ta, ev.time = some ta → ta ≤ t) →
      ∀ d ∈ xs, ∀ ev ∈ d.log, ∀ ta, ev.time = some ta → ta ≤ t := by
    intro prev xs
    induction xs generalizing prev with
    | nil => intro _ _ _ _ _ d hd; cases hd
    | cons a rest ih =>
      intro hlk_x hre_x hok_x hown_x hcar_a
      have ha_log : ∀ ev ∈ a.log, ∀ ta, ev.time = some ta → ta ≤ t := by
        intro ev hev ta hta
        rw [Conn.log, List.mem_append] at hev
        rcases hev with hc | ho
        · exact hcar_a a rest rfl ev hc ta hta
        · exact hown_x a List.mem_cons_self ev ho ta hta
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hrest
      · exact ha_log
      · cases rest with
        | nil => cases hrest
        | cons b rest' =>
          simp only [List.map_cons, Linked] at hlk_x
          simp only [IncReopens] at hre_x
          have hcar_b : ∀ ev ∈ b.carried, ∀ ta, ev.time = some ta → ta ≤ t := by
            intro ev hev ta hta
            have hfol := hlk_x.1
            cases hst : b.start with
            | fresh =>
              have hc := hfol.2.2; rw [hst] at hc; rw [hc] at hev; cases hev
            | listen =>
              have hc := hfol.2.2; rw [hst] at hc; rw [hc] at hev
              exact ha_log ev (Uniq.mem_listenCarried hev) ta hta
            | reopened =>
              have hc := hfol.2.2; rw [hst] at hc
              obtain ⟨x, y, m, hlast, ⟨_, hcb⟩⟩ := hc
              rw [hcb, reopenCarried, List.mem_append] at hev
              rcases hev with hsetting | hreceived
              · exact ha_log ev (List.mem_of_mem_filter hsetting) ta hta
              rw [List.mem_singleton] at hreceived
              subst ev
              obtain ⟨net, hnet⟩ := hok_x a List.mem_cons_self
              have hro := hre_x.1 hst net hnet
              obtain ⟨_, _, ⟨x', y', _, hx', _, hopen', hyt, _, _⟩, _, _⟩ := hro
              have ha_mem : Ev.entry (Entry.received x m) ∈ a.log := List.mem_of_getLast? hlast
              obtain ⟨init, hsplit⟩ := List.getLast?_eq_some_iff.mp hlast
              have hx_eq : x' = x := by
                have hp_last : a.proto.getLast? = some (.received x) := by
                  rw [Conn.proto_eq, hsplit, Uniq.entries_append, Uniq.proj_append,
                    show proj (entries [.entry (.received x m)]) = [.received x] by rfl,
                    List.getLast?_concat]
                rw [hp_last] at hx'
                exact Event.received.inj (Option.some.inj hx').symm
              have hy_eq : y' = y := by
                have hp_b : b.proto = .received y :: proj (entries b.own) := by
                  rw [Conn.proto_eq, Conn.log_eq, hcb, Uniq.entries_append, Uniq.proj_append,
                    reopenCarried_proj]
                  rfl
                rw [hp_b] at hopen'
                exact Event.received.inj (List.cons.inj hopen').1.symm
              have hta_eq : ta = y.t := by
                simp [Ev.time, Entry.time] at hta; exact hta.symm
              rw [hta_eq, ← hy_eq, hyt, hx_eq]
              exact ha_log (.entry (.received x m)) ha_mem x.t rfl
            | resumed _ =>
              have impossible := hfol.2.2
              rw [hst] at impossible
              exact impossible.elim
          exact ih (some a) (by simpa using hlk_x.2) hre_x.2
            (fun u hu => hok_x u (List.mem_cons_of_mem a hu))
            (fun u hu => hown_x u (List.mem_cons_of_mem a hu))
            (fun c1 rest1 h => by cases h; exact hcar_b)
            d hrest
  exact hstep none cs hlk hre networks hown_le
    (fun c1 rest1 h => by
      rw [hcs0] at h; cases h; intro ev hev; rw [hcar0] at hev; cases hev)

private theorem mem_entries_time {M : Type} : ∀ (xs : List (Ev M)) (e : Entry M),
    e ∈ entries xs → ∃ x ∈ xs, x.time = some e.time
  | [], _, h => by simp [entries] at h
  | .entry ent :: rest, e, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | hr
    · exact ⟨.entry e, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, hxt⟩ := mem_entries_time rest e hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
  | .dropped _ _ _ :: rest, e, h => by
    simp only [entries] at h
    obtain ⟨x, hx, hxt⟩ := mem_entries_time rest e h
    exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
  | .reset t0 s0 e0 :: rest, e, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | hr
    · exact ⟨.reset t0 s0 e0, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, hxt⟩ := mem_entries_time rest e hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩
  | .rebuilt ent :: rest, e, h => by
    simp only [entries, List.mem_cons] at h
    rcases h with rfl | hr
    · exact ⟨.rebuilt e, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, hxt⟩ := mem_entries_time rest e hr
      exact ⟨x, List.mem_cons_of_mem _ hx, hxt⟩

theorem entries_time_le_of_hostReads {Secret : Type} {cfgOf : Secret → NamedConfig}
    {secret : Secret} {tolPpm : Nat} {cfg : EndpointConfig}
    {L : List (HostEv Message)} {cs : Nat → List (Inc Message)}
    (hR : HostReads cfgOf secret tolPpm cfg L cs cookies)
    {t : Nat} (ht : ∀ e ∈ L, ∀ ta, e.time = some ta → ta ≤ t)
    {nm : Nat} (hnm : nm ∈ names L) :
    ∀ c ∈ cs nm, ∀ x ∈ entries c.log, x.time ≤ t := by
  intro c hmem e member
  obtain ⟨x, logged, time⟩ := mem_entries_time c.log e member
  exact ev_time_le_of_recReads (hR.1 nm hnm)
    (fun x found tx xt => ht _ (Uniq.mem_subLog found) tx xt)
    c hmem x logged e.time time

end TcpLayerTopRecoverable
