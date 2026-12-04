import TcpLayer.Lemmas.Data.Rfc.Rx
import TcpLayer.Lemmas.Handshake.Host.Log
/-! # Frozen `RecReads` and `HostReads` snoc preservation for incoming `.received x m`

Invariant-independent host-log lemmas lifting `TcpLayerTopDataRfcRx` to
`RfcFormTcpHost`:
* `recReads_snoc_last_received`: appending `⟨some last.pair, none, .entry (.received x m)⟩`
  to a record's log and `.entry (.received x m)` to its last incarnation preserves
  `RecReads`.
* `hostReads_snoc_conn_received`: appending `.conn nm ⟨some last.pair, none, .entry (.received x m)⟩`
  for a live non-`Start` record preserves `HostReads` (including `EvOk` via
  `Lookup.Dispatch ... (.tcb last.pair)`, `IncHostOpenOk`, 4-tuple uniqueness,
  active-OPEN collision checks, and host-wide timestamp monotonicity).
-/

open TcpProtoSpec TcpProtoSpec.HostForm
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRfcHostRx

variable {Message : Type}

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

private theorem incAt_append_last_tail_rx (init : List (Inc Message)) (last : Inc Message)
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

private theorem current_append_last_at_end_rx (init : List (Inc Message)) (last : Inc Message) :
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

private theorem mem_of_mem_subLog_rx {n : Nat} {x : Tagged Message} {l : List (HostEv Message)}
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

private theorem tcb_stateOf_last (init : List (Inc Message)) (last : Inc Message)
    (aw : Option (Lookup.Awaits Address)) (hend : ended last.proto = false)
    (hopen : phase last.agreed last.proto ≠ .start ∨
      listens last.log = false ∧ activeOpen last.log = true) :
    (stateOf (init ++ [last])
      ((init.map fun c => c.own).flatten.length + last.own.length) aw).tcbs = [last.pair] := by
  unfold stateOf
  rw [current_append_last_at_end_rx]
  change Lookup.Records.tcbs (if ended last.proto then { tcbs := [], listening := [] }
    else if phase last.agreed last.proto == .start then
      if listens last.log then _ else if activeOpen last.log then _ else _
    else _) = [last.pair]
  rcases hopen with hphase | ⟨hlisten, hactive⟩
  · simp [hend, hphase]
  · cases hp : phase last.agreed last.proto <;> simp [hend, hp, hlisten, hactive]

private theorem tcbs_stateOf_append_last_snoc_sub_of_tcb
    (init : List (Inc Message)) (last : Inc Message)
    (ev : Ev Message) (aw : Option (Lookup.Awaits Address))
    (hopen : (stateOf (init ++ [last])
      ((init.map fun c => c.own).flatten.length + last.own.length) aw).tcbs = [last.pair]) :
    let n := (init.map fun c => c.own).flatten.length + last.own.length
    ∀ p, p ∈ (stateOf (init ++ [{ last with own := last.own ++ [ev] }]) (n + 1) aw).tcbs →
         p ∈ (stateOf (init ++ [last]) n aw).tcbs := by
  intro n p hp
  unfold stateOf at hp
  rw [current_append_last_snoc_end] at hp
  dsimp only at hp
  rw [hopen]
  split at hp
  · simp at hp
  · split at hp
    · split at hp
      · cases aw <;> simp at hp
      · split at hp
        · exact hp
        · simp at hp
    · exact hp

theorem tcbs_stateOf_append_last_snoc_sub (init : List (Inc Message)) (last : Inc Message)
    (ev : Ev Message) (aw : Option (Lookup.Awaits Address))
    (hend : ended last.proto = false) (hph : phase last.agreed last.proto ≠ .start) :
    let n := (init.map fun c => c.own).flatten.length + last.own.length
    ∀ p, p ∈ (stateOf (init ++ [{ last with own := last.own ++ [ev] }]) (n + 1) aw).tcbs →
         p ∈ (stateOf (init ++ [last]) n aw).tcbs := by
  exact tcbs_stateOf_append_last_snoc_sub_of_tcb init last ev aw
    (tcb_stateOf_last init last aw hend (.inl hph))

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

private theorem listening_stateOf_append_last_received_empty
    (init : List (Inc Message)) (last : Inc Message) (x : Rx) (m : RecvMore)
    (aw : Option (Lookup.Awaits Address))
    (hopen : phase last.agreed last.proto ≠ .start ∨ listens last.log = false) :
    (stateOf (init ++ [{ last with own := last.own ++ [.entry (.received x m)] }])
      ((init.map fun c => c.own).flatten.length + last.own.length + 1) aw).listening = [] := by
  have currentEnd := current_append_last_snoc_end init last (.entry (.received x m))
  have protocol : proj (entries (last.carried ++ (last.own ++ [.entry (.received x m)]))) =
      last.proto ++ [.received x] := by
    rw [← List.append_assoc, entries_snoc_entry, proj_snoc_received]
    rfl
  unfold stateOf
  rw [currentEnd]
  dsimp only
  rw [protocol]
  rcases hopen with hph | hlisten
  · have notStart := phase_snoc_received_ne_start last.agreed last.proto x hph
    simp only [notStart, beq_iff_eq, ↓reduceIte]
    split <;> rfl
  · have hlisten' : listens (last.carried ++ (last.own ++ [.entry (.received x m)])) = false := by
      rw [← List.append_assoc, listens, entries_snoc_entry]
      change listens (last.carried ++ last.own) = false at hlisten
      simpa [lastCall, List.reverse_append, List.filterMap_cons, listens] using hlisten
    simp [hlisten']
    repeat first | split | rfl

/-! ## `RecReads` snoc preservation for `.entry (.received x m)` -/

theorem recReads_snoc_last_received {Secret : Type}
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
    (hno_reopen_act : x.d.action ≠ .toListen ∧ x.d.action ≠ .reopen)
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
  -- 5. last ended → nextStart = .fresh
  · intro c hc _
    rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hc
    simp only [List.getLast?_singleton, Option.some.injEq] at hc
    subst hc
    have hproto : ({ last with own := last.own ++ [ev] } : Inc Message).proto =
        last.proto ++ [.received x] := by
      show proj (entries (last.carried ++ (last.own ++ [.entry (.received x m)]))) =
        proj (entries (last.carried ++ last.own)) ++ [.received x]
      rw [← List.append_assoc, entries_snoc_entry, proj_snoc_received]
    unfold nextStart
    rw [hproto, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    simp only [List.getLast?_singleton, hno_reopen_act.1, hno_reopen_act.2, ↓reduceIte]
    exact Or.inl trivial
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

/-! ## `HostReads` snoc preservation for `.conn nm ⟨some last.pair, none, .entry (.received x m)⟩` -/

theorem hostReads_snoc_conn_received_of_tcb {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {x : Rx} {m : RecvMore}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (hend : ended last.proto = false)
    (hopen : phase last.agreed last.proto ≠ .start ∨
      listens last.log = false ∧ activeOpen last.log = true)
    (htime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ x.t)
    (hlast_ok : ({ last with own := last.own ++ [.entry (.received x m)] } : Inc Message).Ok
      cfgOf secret tolPpm cfg)
    (hfits : x.seg.header.dstPort = last.pair.localSocket.port ∧
      x.seg.header.srcPort = last.pair.remoteSocket.port ∧
      m.localAddress = last.pair.localSocket.address)
    (hno_reopen_act : x.d.action ≠ .toListen ∧ x.d.action ≠ .reopen)
    (hreopen : IncReopens cfgOf secret tolPpm
      (init ++ [{ last with own := last.own ++ [.entry (.received x m)] }]))
    (hdispatch : Lookup.Dispatch (held cs log) last.pair x.arrival (.tcb last.pair)) :
    let ev : HostEv Message := .conn nm ⟨some last.pair, none, .entry (.received x m)⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.received x m)] }] else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' := by
  intro ev cs'
  let e : Ev Message := .entry (.received x m)
  let tag : Tagged Message := ⟨some last.pair, none, e⟩
  rcases hreads with ⟨hrecs, hevok, ⟨hopen1, hopen2⟩, huniq, hact, hlistUniq, htoListen, hpw⟩
  have hno : e.isOpen = false := rfl
  have hrec_nm := hrecs nm hmem
  rw [hcs_nm] at hrec_nm
  have hsub_len : (subLog nm log).length = (init.map fun c => c.own).flatten.length + last.own.length := by
    have hm := congrArg List.length hrec_nm.2.2.2.2.2.1
    simp only [List.length_map, List.map_append, List.map_singleton, List.flatten_append,
      List.flatten_singleton, List.length_append] at hm
    exact hm
  have hsub_le : ∀ i, i ≤ log.length → (subLog nm (log.take i)).length ≤ (subLog nm log).length := by
    intro i hi
    have hsplit : log = log.take i ++ log.drop i := (List.take_append_drop i log).symm
    conv_rhs => rw [hsplit, subLog_append, List.length_append]
    omega
  have hrecAt_le : ∀ i n, i ≤ log.length →
      recordAt cs' ((log ++ [ev]).take i) n = recordAt cs (log.take i) n := by
    intro i n hi
    rw [take_snoc_of_le hi]
    unfold recordAt
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm]
      exact stateOf_append_last_snoc_le init last e (subLog n (log.take i)).length
        (awaitsAt n (log.take i)) (by have := hsub_le i hi; omega)
    · simp only [cs', hn, ↓reduceIte]
  have htsAt_le : ∀ i n, i ≤ log.length →
      tsForNewAt cs' ((log ++ [ev]).take i) n = tsForNewAt cs (log.take i) n := by
    intro i n hi
    rw [take_snoc_of_le hi]
    unfold tsForNewAt
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte]
      rw [hcs_nm]
      have hcur := current_append_last_snoc_le init last e (subLog n (log.take i)).length
        (by have := hsub_le i hi; omega)
      dsimp only at hcur
      cases h1 : current (init ++ [{ last with own := last.own ++ [e] }])
          (subLog n (log.take i)).length with
      | none =>
        cases h2 : current (init ++ [last]) (subLog n (log.take i)).length with
        | none => rfl
        | some q => rw [h1, h2] at hcur; simp at hcur
      | some p =>
        cases h2 : current (init ++ [last]) (subLog n (log.take i)).length with
        | none => rw [h1, h2] at hcur; simp at hcur
        | some q =>
          rw [h1, h2] at hcur
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcur
          obtain ⟨-, ha, hPrefix⟩ := hcur
          change timestampOfferNow p.1.agreed (entries p.2) =
            timestampOfferNow q.1.agreed (entries q.2)
          rw [ha, hPrefix]
    · simp only [cs', hn, ↓reduceIte]
  have hrecAt_end_sub : ∀ n p, p ∈ (recordAt cs' (log ++ [ev]) n).tcbs →
      p ∈ (recordAt cs log n).tcbs := by
    intro n p hp
    unfold recordAt at hp ⊢
    rw [awaitsAt_snoc_nonOpen n nm log tag hno] at hp
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte] at hp
      rw [hcs_nm]
      rw [subLog_append] at hp
      simp only [ev, subLog, ↓reduceIte, List.length_append, List.length_singleton, hsub_len] at hp
      rw [hsub_len]
      exact tcbs_stateOf_append_last_snoc_sub_of_tcb init last e (awaitsAt n log)
        (tcb_stateOf_last init last _ hend hopen) p hp
    · simp only [cs', hn, ↓reduceIte] at hp
      rw [subLog_append] at hp
      have hne : nm ≠ n := Ne.symm hn
      simp only [ev, subLog, hne, ↓reduceIte, List.append_nil] at hp
      exact hp
  have hrecAt_end_listening_sub : ∀ n aw,
      aw ∈ (recordAt cs' (log ++ [ev]) n).listening →
      aw ∈ (recordAt cs log n).listening := by
    intro n aw haw
    unfold recordAt at haw ⊢
    rw [awaitsAt_snoc_nonOpen n nm log tag hno] at haw
    by_cases hn : n = nm
    · subst hn
      simp only [cs', ↓reduceIte] at haw
      rw [subLog_append] at haw
      simp only [ev, subLog, ↓reduceIte, List.length_append, List.length_singleton, hsub_len] at haw
      rw [listening_stateOf_append_last_received_empty init last x m _
        (hopen.imp_right And.left)] at haw
      cases haw
    · simp only [cs', hn, ↓reduceIte] at haw
      rw [subLog_append] at haw
      have hne : nm ≠ n := Ne.symm hn
      simp only [ev, subLog, hne, ↓reduceIte, List.append_nil] at haw
      exact haw
  have hheld_le : ∀ i, i ≤ log.length → held cs' ((log ++ [ev]).take i) = held cs (log.take i) := by
    intro i hi
    unfold held
    have htk : (log ++ [ev]).take i = log.take i := take_snoc_of_le hi
    have hrec_eq : ∀ n, recordAt cs' (log.take i) n = recordAt cs (log.take i) n := fun n => by
      have h := hrecAt_le i n hi
      rwa [htk] at h
    rw [htk]
    congr 1
    · apply List.flatMap_congr; intro n _; rw [hrec_eq n]
    · apply List.flatMap_congr; intro n _; rw [hrec_eq n]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- 1. ∀ n ∈ names (log ++ [ev]), RecReads
  · intro n hn
    rw [names_append] at hn
    simp only [ev, names, List.mem_append, List.mem_singleton] at hn
    by_cases heq : n = nm
    · subst heq
      simp only [cs', ↓reduceIte]
      rw [subLog_append]
      simp only [ev, subLog, ↓reduceIte]
      refine recReads_snoc_last_received hrec_nm ?_ hlast_ok hfits hno_reopen_act hreopen
      intro y hy ty hty
      exact htime (.conn n y) (mem_of_mem_subLog_rx hy) ty hty
    · have hn_log : n ∈ names log := by rcases hn with h | h; exact h; exact absurd h heq
      simp only [cs', heq, ↓reduceIte]
      rw [subLog_append]
      have hne : nm ≠ n := Ne.symm heq
      simp only [ev, subLog, hne, ↓reduceIte, List.append_nil]
      exact hrecs n hn_log
  -- 2. EvOk
  · intro i e0 hi
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      have hi_le := Nat.le_of_lt hlt
      have prefixEq : (log ++ [ev]).take i = log.take i := take_snoc_of_le hi_le
      rw [prefixEq]
      have hrec (n : Nat) : recordAt cs (log.take i) n = recordAt cs' (log.take i) n := by
        simpa only [prefixEq] using (hrecAt_le i n hi_le).symm
      have hts (n : Nat) : tsForNewAt cs (log.take i) n = tsForNewAt cs' (log.take i) n := by
        simpa only [prefixEq] using (htsAt_le i n hi_le).symm
      refine TcpLayerTopHandshakeHostLog.evOk_congr
        (by simpa only [prefixEq] using (hheld_le i hi_le).symm)
        (fun n _ => hrec n) (fun n _ _ => hrec n)
        (fun n _ => hts n) (fun n _ _ => hts n) ?_ (hevok i e0 hi)
      intro n _ _
      by_cases hn : n = nm
      · subst n
        simp only [cs', ↓reduceIte, hcs_nm]
        have hle : (subLog nm (log.take i)).length ≤
            TcpLayerTopHandshakeHostLog.totalOwn (init ++ [last]) := by
          have hp := hsub_le i hi_le
          rw [hsub_len] at hp
          simpa [TcpLayerTopHandshakeHostLog.totalOwn, List.map_append, List.flatten_append,
            List.flatten_singleton] using hp
        exact (TcpLayerTopHandshakeHostLog.hardIcmpKey_current_snoc_own_extend_le
          init last e hle).symm
      · simp [cs', hn]
    · by_cases heq : i = log.length
      · subst heq; simp at hi; subst hi
        simp only [ev, EvOk]
        have hh : held cs' ((log ++ [ev]).take log.length) = held cs log := by
          have := hheld_le log.length (Nat.le_refl _)
          rwa [List.take_length] at this
        have hpair : pairOf last.pair x = last.pair := by
          unfold pairOf
          cases hp_eq : last.pair with
          | mk ls rs =>
            cases ls with
            | mk la lp =>
              cases rs with
              | mk ra rp =>
                simp only [hp_eq] at hfits ⊢
                rw [hfits.1, hfits.2.1]
        have hholds_nm : Holds cs' ((log ++ [ev]).take log.length) nm (.tcb last.pair) := by
          unfold Holds
          rw [hrecAt_le log.length nm (Nat.le_refl _), List.take_length]
          unfold recordAt
          rw [hcs_nm, hsub_len]
          exact tcb_stateOf_last init last _ hend hopen
        refine ⟨.tcb last.pair, ?_, hholds_nm, fun _ h => by cases h⟩
        rw [hh, hpair]
        exact hdispatch
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  -- 3a. IncHostOpenOk part 1 (passive OPEN)
  · intro i n y hi hpass j hji y' hj
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      rw [getElem?_snoc_lt (by omega)] at hj
      exact hopen1 i n y hi hpass j hji y' hj
    · by_cases heq : i = log.length
      · subst heq; simp at hi; dsimp only [ev] at hi; cases hi
        obtain ⟨t, la, h0⟩ := hpass; cases h0
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  -- 3b. IncHostOpenOk part 2 (portInUse refusal)
  · intro i t l la hi
    have hlt : i < log.length := by
      by_contra hge
      by_cases heq : i = log.length
      · subst heq; simp at hi
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
    rw [getElem?_snoc_lt hlt] at hi
    rw [take_snoc_of_le (Nat.le_of_lt hlt)]
    obtain ⟨n, hn, c, evs, hcur, hend', hp1, hp2, hdisj⟩ := hopen2 i t l la hi
    by_cases heqn : n = nm
    · subst heqn
      have hcur_eq := current_append_last_snoc_le init last e
        (subLog n (log.take i)).length (by have := hsub_le i (Nat.le_of_lt hlt); omega)
      dsimp only at hcur_eq
      rw [hcs_nm] at hcur
      rw [hcur] at hcur_eq
      cases hcur' : current (init ++ [{ last with own := last.own ++ [e] }]) (subLog n (log.take i)).length with
      | none => rw [hcur'] at hcur_eq; simp at hcur_eq
      | some p =>
        rw [hcur'] at hcur_eq
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcur_eq
        rcases hcur_eq with ⟨hp_eq, ha_eq, hevs_eq⟩
        refine ⟨n, hn, p.1, p.2, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [cs', ↓reduceIte]; exact hcur'
        · rw [hevs_eq]; exact hend'
        · rw [ha_eq, hevs_eq]; exact hp1
        · rw [ha_eq, hevs_eq]; exact hp2
        · rw [ha_eq, hevs_eq, hp_eq]; exact hdisj
    · exact ⟨n, hn, c, evs, by simp only [cs', heqn, ↓reduceIte]; exact hcur, hend', hp1, hp2, hdisj⟩
  -- 4. 4-tuple uniqueness
  · intro i n1 n2 p hne h1 h2
    by_cases hi : i ≤ log.length
    · rw [hrecAt_le i n1 hi] at h1
      rw [hrecAt_le i n2 hi] at h2
      exact huniq i n1 n2 p hne h1 h2
    · have hge : (log ++ [ev]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge] at h1 h2
      have h1' : p ∈ (recordAt cs (log.take log.length) n1).tcbs := by
        rw [List.take_length]; exact hrecAt_end_sub n1 p h1
      have h2' : p ∈ (recordAt cs (log.take log.length) n2).tcbs := by
        rw [List.take_length]; exact hrecAt_end_sub n2 p h2
      exact huniq log.length n1 n2 p hne h1' h2'
  -- 5. Active OPEN collision check
  · intro i n y t l b r p hi hy hp n' hne
    by_cases hlt : i < log.length
    · rw [getElem?_snoc_lt hlt] at hi
      rw [hrecAt_le i n' (Nat.le_of_lt hlt)]
      apply hact i n y t l b r p hi hy _ n' hne
      rcases hp with hp | ⟨c, hinc, hcp⟩
      · exact Or.inl hp
      · rw [take_snoc_of_le (Nat.le_of_lt hlt)] at hinc
        by_cases heqn : n = nm
        · subst heqn
          simp only [cs', ↓reduceIte] at hinc
          have hsub_lt : (subLog n (log.take i)).length < (subLog n log).length := by
            have hsplit : log = log.take i ++ log[i]'(hlt) :: log.drop (i + 1) := by
              conv_lhs => rw [← List.take_append_drop i log]
              congr 1
              exact (List.getElem_cons_drop hlt).symm
            have hhi : log[i]'(hlt) = HostEv.conn n y := by
              have := List.getElem?_eq_getElem hlt; rw [hi] at this; exact (Option.some.inj this).symm
            conv_rhs => rw [hsplit, hhi, subLog_append]
            simp [subLog]
          have hinc_eq := incAt_append_last_snoc init last e
            (subLog n (log.take i)).length (by omega)
          rw [hinc] at hinc_eq
          cases hinc0 : incAt (init ++ [last]) (subLog n (log.take i)).length with
          | none => rw [hinc0] at hinc_eq; simp at hinc_eq
          | some c0 =>
            rw [hinc0] at hinc_eq
            simp only [Option.map_some, Option.some.injEq] at hinc_eq
            refine Or.inr ⟨c0, by rw [hcs_nm]; exact hinc0, ?_⟩
            by_cases hlt_i : (subLog n (log.take i)).length < (init.map fun d => d.own).flatten.length
            · simp only [hlt_i, ↓reduceIte] at hinc_eq; rw [← hinc_eq]; exact hcp
            · simp only [hlt_i, ↓reduceIte] at hinc_eq
              have hc0_eq : c0 = last := by
                have := incAt_append_last_tail_rx init last (subLog n (log.take i)).length hlt_i (by omega)
                rw [this] at hinc0; exact (Option.some.inj hinc0).symm
              rw [hc0_eq]; rw [hinc_eq] at hcp; exact hcp
        · simp only [cs', heqn, ↓reduceIte] at hinc
          exact Or.inr ⟨c, hinc, hcp⟩
    · by_cases heq : i = log.length
      · subst heq; simp at hi; dsimp only [ev] at hi; cases hi; cases hy
      · have : (log ++ [ev]).length ≤ i := by simp; omega
        rw [List.getElem?_eq_none this] at hi; cases hi
  -- 6. Listener uniqueness
  · intro i n1 n2 aw1 aw2 hne h1 h2
    by_cases hi : i ≤ log.length
    · rw [hrecAt_le i n1 hi] at h1
      rw [hrecAt_le i n2 hi] at h2
      exact hlistUniq i n1 n2 aw1 aw2 hne h1 h2
    · have hge : (log ++ [ev]).length ≤ i := by simp; omega
      rw [List.take_of_length_le hge] at h1
      have old1 := hrecAt_end_listening_sub n1 aw1 h1
      rw [List.take_of_length_le hge] at h2
      have old2 := hrecAt_end_listening_sub n2 aw2 h2
      have h1' : aw1 ∈ (recordAt cs (log.take log.length) n1).listening := by simpa [List.take_length] using old1
      have h2' : aw2 ∈ (recordAt cs (log.take log.length) n2).listening := by simpa [List.take_length] using old2
      exact hlistUniq log.length n1 n2 aw1 aw2 hne h1' h2'
  -- 7. ToListenOk
  · intro n hn idx c hget hend hns
    have hn_log : n ∈ names log := by
      rw [names_append] at hn
      simp only [ev, names, List.mem_append, List.mem_singleton] at hn
      rcases hn with h | rfl
      · exact h
      · exact hmem
    have hrec_n := hrecs n hn_log
    have hblocked_eq : ∀ (k : Nat), 1 ≤ k → k ≤ (subLog n log).length →
        ((∃ aw, awaitsAt n (hostPrefixAt n (log ++ [ev]) k) = some aw ∧
          otherListenerAt cs' (hostPrefixAt n (log ++ [ev]) k) n aw) ↔
        (∃ aw, awaitsAt n (hostPrefixAt n log k) = some aw ∧
          otherListenerAt cs (hostPrefixAt n log k) n aw)) := by
      intro k hk1 hkle
      rw [hostPrefixAt_append_left n log [ev] k hk1 hkle]
      obtain ⟨m, hm, htk⟩ := hostPrefixAt_eq_take n log k
      have hrec_m : ∀ n', recordAt cs' (log.take m) n' = recordAt cs (log.take m) n' := fun n' => by
        have h := hrecAt_le m n' hm
        rwa [take_snoc_of_le hm] at h
      rw [htk]
      constructor
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [← hrec_m nm'], hov⟩
      · rintro ⟨aw, haw, nm', hnm', hne', aw', hmem', hov⟩
        exact ⟨aw, haw, nm', hnm', hne', aw', by rwa [hrec_m nm'], hov⟩
    by_cases heqn : n = nm
    · subst heqn
      simp only [cs', ↓reduceIte] at hget ⊢
      by_cases hidx : idx < init.length
      · have hget_old : (cs n)[idx]? = some c := by
          rw [hcs_nm, List.getElem?_append_left hidx]
          rwa [List.getElem?_append_left hidx] at hget
        have htake_eq : (init ++ [{ last with own := last.own ++ [e] }]).take (idx + 1) =
            (cs n).take (idx + 1) := by
          rw [hcs_nm, List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
        have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
          foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget_old hend
        have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤ (subLog n log).length := by
          rw [foldl_own_length_eq, Nat.zero_add, hsub_len, hcs_nm,
            List.take_append_of_le_length (by omega)]
          have : ((init.take (idx + 1)).map fun x => x.own).flatten.length ≤
              (init.map fun x => x.own).flatten.length := by
            conv_rhs => rw [← List.take_append_drop (idx + 1) init]
            simp only [List.map_append, List.flatten_append, List.length_append]
            omega
          omega
        have h0 := htoListen n hn_log idx c hget_old hend hns
        have hbe := hblocked_eq _ hk1 hkle
        rw [htake_eq]
        by_cases hnext_lt : idx + 1 < init.length
        · have h1 : (init ++ [{ last with own := last.own ++ [e] }])[idx + 1]? = (cs n)[idx + 1]? := by
            rw [hcs_nm, List.getElem?_append_left hnext_lt, List.getElem?_append_left hnext_lt]
          rw [h1]
          cases h2 : (cs n)[idx + 1]? with
          | none => rw [h2] at h0; exact hbe.mpr h0
          | some d =>
            rw [h2] at h0
            exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
        · have hidx_eq : idx + 1 = init.length := by omega
          have h1 : (init ++ [{ last with own := last.own ++ [e] }])[idx + 1]? =
              some { last with own := last.own ++ [e] } := by
            rw [hidx_eq, List.getElem?_append_right (le_refl _)]; simp
          have h2 : (cs n)[idx + 1]? = some last := by
            rw [hcs_nm, hidx_eq, List.getElem?_append_right (le_refl _)]; simp
          rw [h1]; rw [h2] at h0
          exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
      · have hidx_eq : idx = init.length := by
          have hlt := (List.getElem?_eq_some_iff.mp hget).1
          simp only [List.length_append, List.length_singleton] at hlt
          omega
        subst hidx_eq
        rw [List.getElem?_append_right (le_refl _), Nat.sub_self] at hget
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget
        have hproto_eq : ({ last with own := last.own ++ [e] } : Inc Message).toConn.proto =
            last.proto ++ [.received x] := by
          show proj (entries (last.carried ++ (last.own ++ [.entry (.received x m)]))) =
            last.proto ++ [.received x]
          rw [← List.append_assoc, entries_snoc_entry, proj_snoc_received]
          rfl
        unfold nextStart at hns
        rw [hproto_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hns
        simp only [List.getLast?_singleton, hno_reopen_act.1, hno_reopen_act.2, ↓reduceIte] at hns
        cases hns
    · simp only [cs', heqn, ↓reduceIte] at hget ⊢
      have hk1 : 1 ≤ ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 :=
        foldl_own_length_pos_of_ended hrec_n.1 hrec_n.2.1 hget hend
      have hkle : ((cs n).take (idx + 1)).foldl (fun acc x => acc + x.own.length) 0 ≤ (subLog n log).length := by
        rw [foldl_own_length_eq, Nat.zero_add]
        have hm := congrArg List.length hrec_n.2.2.2.2.2.1
        simp only [List.length_map] at hm
        rw [hm]
        conv_rhs => rw [← List.take_append_drop (idx + 1) (cs n)]
        simp only [List.map_append, List.flatten_append, List.length_append]
        omega
      have h0 := htoListen n hn_log idx c hget hend hns
      have hbe := hblocked_eq _ hk1 hkle
      cases h2 : (cs n)[idx + 1]? with
      | none => rw [h2] at h0; exact hbe.mpr h0
      | some d =>
        rw [h2] at h0
        exact ⟨h0.1.trans hbe.symm, h0.2.trans (not_congr hbe.symm)⟩
  -- 8. Host-wide timestamp monotonicity
  · rw [List.pairwise_append]
    refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb ta tb hta htb
    simp only [List.mem_singleton] at hb; subst hb
    simp only [ev, HostEv.time, Ev.time, Entry.time, Option.some.injEq] at htb; subst htb
    exact htime a ha ta hta

theorem hostReads_snoc_conn_received {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : EndpointConfig} {log : List (HostEv Message)}
    {cs : Nat → List (Inc Message)} {nm : Nat}
    {init : List (Inc Message)} {last : Inc Message} {x : Rx} {m : RecvMore}
    (hreads : HostReads cfgOf secret tolPpm cfg log cs)
    (hmem : nm ∈ names log)
    (hcs_nm : cs nm = init ++ [last])
    (hend : ended last.proto = false)
    (hph : phase last.agreed last.proto ≠ .start)
    (htime : ∀ ev ∈ log, ∀ te, ev.time = some te → te ≤ x.t)
    (hlast_ok : ({ last with own := last.own ++ [.entry (.received x m)] } : Inc Message).Ok
      cfgOf secret tolPpm cfg)
    (hfits : x.seg.header.dstPort = last.pair.localSocket.port ∧
      x.seg.header.srcPort = last.pair.remoteSocket.port ∧
      m.localAddress = last.pair.localSocket.address)
    (hno_reopen_act : x.d.action ≠ .toListen ∧ x.d.action ≠ .reopen)
    (hreopen : IncReopens cfgOf secret tolPpm
      (init ++ [{ last with own := last.own ++ [.entry (.received x m)] }]))
    (hdispatch : Lookup.Dispatch (held cs log) last.pair x.arrival (.tcb last.pair)) :
    let ev : HostEv Message := .conn nm ⟨some last.pair, none, .entry (.received x m)⟩
    let cs' : Nat → List (Inc Message) := fun n =>
      if n = nm then init ++ [{ last with own := last.own ++ [.entry (.received x m)] }] else cs n
    HostReads cfgOf secret tolPpm cfg (log ++ [ev]) cs' := by
  exact hostReads_snoc_conn_received_of_tcb hreads hmem hcs_nm hend (.inl hph) htime
    hlast_ok hfits hno_reopen_act hreopen hdispatch

#print axioms recReads_snoc_last_received
#print axioms hostReads_snoc_conn_received

end TcpLayerTopDataRfcHostRx
