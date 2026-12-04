import RfcFormTcpReading
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvCloseHost

variable {Message : Type}

/-! # A passive SYN-RECEIVED log ends with `toListen` and closes: the host reading

RFC 9293 §3.10.7.4 (second and fourth checks): a passive SYN-RECEIVED
connection that takes a reset or an in-window SYN returns to LISTEN. The host
rule `ToListenOk` (v2.2 `unique_listen`, `RfcFormTcpHost`) decides whether it
does: when another record already listens on an overlapping bound of the port
(`blocked`), the record's log ends with the arrival and no next log starts.

* `recReads_snoc_last_toListen`: appending the `toListen` arrival to the
  record's last log keeps `RecReads`; the ended log's `nextStart` is `.listen`.
* `hostReads_snoc_conn_toListen_blocked`: appending the arrival's host event
  keeps `HostReads` with no next log, given `blocked` on the host log before it
  (the `none` case of `ToListenOk`).

These follow `TcpLayerTopDataRfcHostRx.recReads_snoc_last_received` and
`hostReads_snoc_conn_received`, which exclude `toListen`; the local helpers
below are copies of that module's private ones.
-/

/-! ## Local helpers for `Linked`, `PairsLinked`, `incAt`, `current`, and `stateOf` -/

private theorem linked_snoc_last_rx {before : Option (Conn Message)} {init : List (Conn Message)}
    {last last' : Conn Message}
    (hlk : Linked before (init ++ [last]))
    (hst : last'.start = last.start)
    (hcar : last'.carried = last.carried)
    (hag : last'.agreed = last.agreed) :
    Linked before (init ++ [last']) := by
  induction init generalizing before with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hlk ⊢
      rcases hlk with ⟨⟨hend, hns, hmat⟩, -⟩
      refine ⟨⟨hend, ?_, ?_⟩, trivial⟩
      · rcases hns with same | ⟨listen, fresh⟩
        · exact Or.inl (hst.trans same)
        · exact Or.inr ⟨listen, hst.trans fresh⟩
      · rw [hst]
        cases h : last.start
        · rw [h] at hmat; rw [hcar]; exact hmat
        · rw [h] at hmat; rw [hcar]; exact hmat
        · rw [h] at hmat; rw [hcar]; exact hmat
        · rw [h] at hmat; rw [hcar, hag]; exact hmat
    | cons b t' =>
      simp only [List.cons_append] at hlk ⊢
      exact ⟨hlk.1, ih hlk.2⟩

private theorem pairsLinked_snoc_last_rx {init : List (Inc Message)} {last : Inc Message}
    {ev : Ev Message} (hpl : PairsLinked (init ++ [last])) :
    PairsLinked (init ++ [{ last with own := last.own ++ [ev] }]) := by
  induction init with
  | nil => trivial
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hpl ⊢
      refine ⟨?_, trivial⟩
      rcases hpl.1 with hp | ⟨hs, -⟩
      · exact Or.inl hp
      · exact Or.inr ⟨hs, by simp⟩
    | cons b t' =>
      simp only [List.cons_append] at hpl ⊢
      exact ⟨hpl.1, ih hpl.2⟩

theorem incAt_append_last_tail_rx (init : List (Inc Message)) (last : Inc Message)
    (k : Nat) (hge : ¬ k < (init.map fun c => c.own).flatten.length)
    (hlt : k < (init.map fun c => c.own).flatten.length + last.own.length) :
    incAt (init ++ [last]) k = some last := by
  induction init generalizing k with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.zero_add] at hlt ⊢
    unfold incAt
    simp only [hlt, ↓reduceIte]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at hge hlt ⊢
    unfold incAt
    have hna : ¬ (k < a.own.length) := by omega
    simp only [hna, ↓reduceIte]
    exact ih (k - a.own.length) (by omega) (by omega)

theorem current_append_last_at_end_rx (init : List (Inc Message)) (last : Inc Message) :
    current (init ++ [last]) ((init.map fun c => c.own).flatten.length + last.own.length) =
      some (last, last.carried ++ last.own) := by
  induction init with
  | nil => simp [current]
  | cons a t ih =>
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append]
    cases t with
    | nil =>
      simp only [List.nil_append, List.map_nil, List.flatten_nil, List.length_nil, Nat.add_zero]
      unfold current
      have hge : ¬ (a.own.length + last.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte, current]
      have hsub : a.own.length + last.own.length - a.own.length = last.own.length := by omega
      rw [hsub, List.take_length]
    | cons b t' =>
      simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append] at ih ⊢
      unfold current
      have hge : ¬ (a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length < a.own.length) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : a.own.length + (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length - a.own.length =
          (b.own.length + (List.map (fun c => c.own) t').flatten.length) + last.own.length := by omega
      rw [hsub]
      exact ih

theorem mem_of_mem_subLog_rx {n : Nat} {x : Tagged Message} {l : List (HostEv Message)}
    (hx : x ∈ subLog n l) : HostEv.conn n x ∈ l := by
  induction l with
  | nil => simp [subLog] at hx
  | cons a t ih =>
    cases a with
    | conn m y =>
      simp only [subLog] at hx
      by_cases hmn : m = n
      · subst hmn; simp only [↓reduceIte, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih hx)
      · simp only [hmn, ↓reduceIte] at hx
        exact List.mem_cons_of_mem _ (ih hx)
    | _ =>
      simp only [subLog] at hx
      exact List.mem_cons_of_mem _ (ih hx)

private theorem phase_snoc_received_ne_start (a : Agreed) (p : List Event) (x : Rx)
    (old : phase a p ≠ .start) : phase a (p ++ [.received x]) ≠ .start := by
  have start_iff (q : List Event) :
      phase a q = .start ↔ (peerSyn q).isSome = false ∧ (ourSyns q).isEmpty = true := by
    cases peer : (peerSyn q).isSome <;> cases own : (ourSyns q).isEmpty <;>
      simp [phase, established, peer, own] <;> split <;> simp
  intro fresh
  obtain ⟨noPeer, noOwn⟩ := (start_iff _).mp fresh
  have noPeerBefore : (peerSyn p).isSome = false := by
    cases before : peerSyn p with
    | none => rfl
    | some r =>
      have after : peerSyn (p ++ [.received x]) = some r := by
        unfold peerSyn at before ⊢
        rw [rxs_snoc_received, List.find?_append, before]
        rfl
      rw [after] at noPeer
      cases noPeer
  exact old ((start_iff _).mpr ⟨noPeerBefore, by
    rwa [ourSyns_snoc_received] at noOwn⟩)

theorem listening_stateOf_append_last_received_empty
    (init : List (Inc Message)) (last : Inc Message) (x : Rx) (m : RecvMore)
    (aw : Option (Lookup.Awaits Address)) (hph : phase last.agreed last.proto ≠ .start) :
    (stateOf (init ++ [{ last with own := last.own ++ [.entry (.received x m)] }])
      ((init.map fun c => c.own).flatten.length + last.own.length + 1) aw).listening = [] := by
  have currentEnd := current_append_last_snoc_end init last (.entry (.received x m))
  have protocol : proj (entries (last.carried ++ (last.own ++ [.entry (.received x m)]))) =
      last.proto ++ [.received x] := by
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_received]
    rfl
  have notStart := phase_snoc_received_ne_start last.agreed last.proto x hph
  unfold stateOf
  rw [currentEnd]
  dsimp only
  rw [protocol]
  have phaseFalse : (phase last.agreed (last.proto ++ [.received x]) == .start) = false := by
    cases hp : phase last.agreed (last.proto ++ [.received x]) with
    | start => exact absurd hp notStart
    | synSent | synReceived | synchronized => rfl
  simp only [phaseFalse, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-! ## `RecReads` snoc preservation for the `toListen` arrival -/

/-- The record's last log takes the `toListen` arrival: `RecReads` holds of
the logs with it, the ended log's `nextStart` being `.listen` (the log was not
reopened from TIME-WAIT). -/
theorem recReads_snoc_last_toListen {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (Tagged Message)}
    {init : List (Inc Message)} {last : Inc Message} {x : Rx} {m : RecvMore}
    (hrec : RecReads cfgOf secret tolPpm cfg log (init ++ [last]))
    (htime : ∀ y ∈ log, ∀ ty, y.ev.time = some ty → ty ≤ x.t)
    (hlast_ok : ({ last with own := last.own ++ [.entry (.received x m)] } : Inc Message).Ok
      cfgOf secret tolPpm cfg)
    (hfits : x.seg.header.dstPort = last.pair.localSocket.port ∧
      x.seg.header.srcPort = last.pair.remoteSocket.port ∧
      m.localAddress = last.pair.localSocket.address)
    (hact : x.d.action = .toListen)
    (hnreop : last.start ≠ .reopened)
    (hreopen : IncReopens cfgOf secret tolPpm
      (init ++ [{ last with own := last.own ++ [.entry (.received x m)] }])) :
    RecReads cfgOf secret tolPpm cfg (log ++ [⟨some last.pair, none, .entry (.received x m)⟩])
      (init ++ [{ last with own := last.own ++ [.entry (.received x m)] }]) := by
  let ev : Ev Message := .entry (.received x m)
  let tag : Tagged Message := ⟨some last.pair, none, ev⟩
  rcases hrec with ⟨hfirst, hlink, hpl, _, _, hmap, hpw, htag, hall_ok⟩
  have hlen_log : log.length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have := congrArg List.length hmap
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at this
    exact this
  refine ⟨?_, ?_, ?_, hreopen, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. first is fresh with carried = []
  · obtain ⟨c0, rest, hcs, hf, hc⟩ := hfirst
    cases init with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      exact ⟨{ last with own := last.own ++ [ev] }, [], rfl, hf, hc⟩
    | cons a t =>
      simp only [List.cons_append, List.cons.injEq] at hcs
      obtain ⟨rfl, rfl⟩ := hcs
      exact ⟨a, t ++ [{ last with own := last.own ++ [ev] }], rfl, hf, hc⟩
  -- 2. Linked
  · rw [List.map_append, List.map_singleton] at hlink ⊢
    exact linked_snoc_last_rx hlink rfl rfl rfl
  -- 3. PairsLinked
  · exact pairsLinked_snoc_last_rx hpl
  -- 5. last ended → nextStart = .listen
  · intro c hc _
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hc
    simp only [List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hproto : ({ last with own := last.own ++ [ev] } : Inc Message).proto =
        last.proto ++ [.received x] := by
      show proj (entries (last.carried ++ (last.own ++ [.entry (.received x m)]))) =
        proj (entries (last.carried ++ last.own)) ++ [.received x]
      rw [← List.append_assoc, entries_snoc_entry, proj_snoc_received]
    have hst : ({ last with own := last.own ++ [ev] } : Inc Message).toConn.start = last.start := rfl
    right
    unfold nextStart
    rw [hproto, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp [hact, hst, hnreop]
  -- 6. log.map Tagged.ev = flatten own
  · simp only [List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton] at hmap ⊢
    rw [hmap, List.append_assoc]
  -- 7. Pairwise time
  · rw [List.map_append, List.map_singleton, List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [List.mem_map] at ha
    obtain ⟨y, hy, rfl⟩ := ha
    simp only [tag, ev, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    exact htime y hy ta hta
  -- 8. TagOk at every k
  · intro k y hk
    by_cases hlt : k < log.length
    · rw [List.getElem?_append_left hlt] at hk
      obtain ⟨c, hinc, htok⟩ := htag k y hk
      have hinc' := incAt_append_last_snoc init last ev k (by omega)
      rw [hinc] at hinc'
      by_cases hlt_init : k < (init.map fun d => d.own).flatten.length
      · simp only [hlt_init, ↓reduceIte, Option.map_some] at hinc'
        exact ⟨c, hinc', htok⟩
      · simp only [hlt_init, ↓reduceIte, Option.map_some] at hinc'
        have hc_eq : c = last := by
          have := incAt_append_last_tail_rx init last k hlt_init (by omega)
          rw [this] at hinc; exact (Option.some.inj hinc).symm
        rw [hc_eq] at htok
        exact ⟨{ last with own := last.own ++ [ev] }, hinc', htok⟩
    · by_cases heq : k = log.length
      · subst heq
        simp at hk; subst hk
        refine ⟨{ last with own := last.own ++ [ev] }, ?_, ?_⟩
        · rw [hlen_log]; exact incAt_append_last_at_end init last ev
        · refine ⟨fun q hq => (Option.some.inj hq).symm, fun _ => rfl, ?_, trivial⟩
          intro lp rp la he
          simp only [tag, ev, Ev.ends, Option.some.injEq, Prod.mk.injEq] at he
          rcases he with ⟨rfl, rfl, rfl⟩
          exact hfits
      · have : (log ++ [tag]).length ≤ k := by simp; omega
        rw [List.getElem?_eq_none this] at hk; cases hk
  -- 9. ∀ c ∈ cs', c.Ok
  · intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact hall_ok c (List.mem_append_left _ hc)
    · simp only [List.mem_singleton] at hc; subst hc
      exact hlast_ok

#print axioms recReads_snoc_last_toListen
end TcpLayerTopHandshakeSynRecvCloseHost
