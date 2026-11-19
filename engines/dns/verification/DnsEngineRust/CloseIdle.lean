import DnsEngineRust.ServiceOne
import DnsEngineRust.ConnectionKeys

/-! # Tick, part 4: idle closing

`close_if_idle_spec`: `tick::Dns::close_if_idle` on table position `at`
decides the spec's `idleDue` of that connection exactly, and when it holds
closes it as `closeOne` (`loseConnection`, then the `.close` output). With no
outstanding work on the connection, `loseConnection` changes only the
connection list (`loseConnection_quiet`), which is what the Rust removes.

`close_idle_spec`: the loop is the spec's `closeIdle`. The spec computes the
due set once; the Rust tests each connection in the current state. They
agree because closing one connection leaves `idleDue` of every other
connection unchanged (`idleDue_close`) and keys are distinct
(`reachable_keysNodup`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns
open DnsEngine.Interface (closeOne closeIdleList KeysNodup)

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-- `OnTcp` on a lookup row: one of its transmissions is on connection `key`. -/
theorem onTcp_pending_test (key : U64) (q : Pending S A) :
    table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending.test key q =
      ok ((rowAttempts q).any fun row => decide (routeView row.route = .tcp key.val)) := by
  unfold table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending.test
  exact any_all _ _ _ (onTcp_test key) _ _

/-- The lookups half of `outstanding`: a live lookup has a transmission on
the connection. -/
theorem lookups_onTcp_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (key : U64) :
    slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
        (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending S A) st.lookups key =
      ok (s.lookups.any fun p => p.attempts.any fun a => a.route == .tcp key.val) := by
  rw [any_slots_spec _ _ _ _ (onTcp_pending_test key) _ h.lookupsOk, h.lookups, List.any_map]
  congr 1
  apply List.any_congr rfl
  intro q
  simp only [Function.comp]
  rw [pendView_attempts]
  exact (attempts_any q key (currentView q)).symm

/-- The idle time `close_if_idle` uses, in milliseconds: none for a client
connection (the spec admits no negotiated one), the override or the
configured time for a server connection. -/
def idleOf (st : Dns B L S A C Q P X) (row : Connection) : U64 :=
  if row.client then 0#u64
  else match st.server_idle with
    | none => st.config.server_idle
    | some m => m

theorem idleOf_val {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (row : Connection) :
    (if (connView row).client then (connView row).negotiatedIdle.getD 0
      else s.serverIdleOverride.getD cfg.serverIdle) = (idleOf st row).val := by
  rw [h.idle]
  unfold idleOf
  cases hc : row.client
  · cases hs : st.server_idle with
    | none => simp [connView, hc, hs, h.agrees.serverIdle]
    | some m => simp [connView, hc, hs]
  · simp [connView, hc]

/-- The branch at the top of `close_if_idle`, folded into `idleOf`. -/
theorem close_if_idle_unfold (st : Dns B L S A C Q P X) (at' : Usize) (hat : at'.val < C.val) :
    tick.Dns.close_if_idle st at' =
      (let row := st.connections.val[at'.val]'(by rw [array_length]; exact hat)
       if idleOf st row > st.now then ok (false, st)
       else do
        let i ← st.now - idleOf st row
        if row.activity > i then ok (false, st)
        else do
          let (b0, qa) ← table.queue_any
            (table.Uses.Insts.Fictionet_engine_dnsTableTestAsked B) st.asked row.key
          if b0 then ok (false, { st with asked := qa })
          else
          let b ← slots.Slots.any (Pending.Insts.CoreMarkerCopy S A)
            (table.OnTcp.Insts.Fictionet_engine_dnsTableTestPending S A) st.lookups row.key
          if b then ok (false, { st with asked := qa })
          else
            let (b1, q) ← table.queue_any
              (table.Uses.Insts.Fictionet_engine_dnsTableTestQueued B) st.output row.key
            if b1 then ok (false, { st with output := q, asked := qa })
            else
              let (i1, a) ← table.remove Connection.Insts.CoreMarkerCopy
                table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection
                st.connections st.connection_count row.key
              let st1 ← Dns.enqueue
                { st with connection_count := i1, output := q, asked := qa, connections := a }
                (Queued.Close row.key)
              ok (true, st1)) := by
  have hnot : ¬ (at' >= C) := by scalar_tac
  rcases st with ⟨now, cc, oc, cr, draw, si, out, asked, nh, config, lookups, rtts, conns, opening⟩
  simp only [tick.Dns.close_if_idle, hnot, ↓reduceIte, index_ok conns at' hat, bind_ok]
  unfold idleOf
  cases hc : (conns.val[at'.val]'(by rw [array_length]; exact hat)).client
  · cases si <;> simp [hc]
  · simp [hc]

/-- The spec's `idleDue` of a connection row, in the engine's terms: no
question is held on it, no lookup has a transmission on it, no queued
output uses it, and its idle time has run out. -/
theorem idleDue_view {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (row : Connection) :
    DnsEngine.idleDue cfg s (connView row) =
      (!((s.asked.any fun a => a.route == .tcp row.key.val) ||
          (s.lookups.any fun p => p.attempts.any fun a => a.route == .tcp row.key.val) ||
          s.output.any (DnsEngine.Output.uses row.key.val)) &&
        decide (row.activity.val + (idleOf st row).val ≤ st.now.val)) := by
  unfold DnsEngine.idleDue
  rw [idleOf_val h row, h.now]
  rfl

/-- The connection row at table position `at` is the spec's connection
there. -/
theorem connection_at {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (at' : Usize) (hat : at'.val < st.connection_count.val) (hC : at'.val < C.val) :
    s.connections[at'.val]? =
      some (connView (st.connections.val[at'.val]'(by rw [array_length]; exact hC))) := by
  rw [h.connections, List.getElem?_map, List.getElem?_take]
  simp only [hat, ↓reduceIte, Option.map_eq_some_iff]
  exact ⟨_, List.getElem?_eq_getElem (by rw [array_length]; exact hC), rfl⟩

/-- Closing a connection with no outstanding work: the engine removes its
row; the spec's `loseConnection` changes only the connection list. -/
theorem quiet_close_rel {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (row : Connection) (hout : DnsEngine.outstanding s (connView row) = false)
    (k : Usize) (rows' : Array Connection C) (hk : k.val ≤ st.connection_count.val)
    (htc : rows'.val.take k.val =
      (st.connections.val.take st.connection_count.val).filter
        (fun x => !decide (x.key = row.key))) :
    Rel cfg { st with connection_count := k, connections := rows' }
      (DnsEngine.loseConnection s row.key.val) := by
  rw [show row.key.val = (connView row).key from rfl, DnsEngine.Interface.loseConnection_quiet s _ hout]
  refine { h with
    connectionCount := hk.trans h.connectionCount
    connections := ?_ }
  show s.connections.filter (fun c => c.key != row.key.val) = (rows'.val.take k.val).map connView
  rw [htc, h.connections, List.filter_map]
  congr 1
  apply List.filter_congr
  intro x _
  simp only [Function.comp, connView]
  by_cases e : x.key = row.key
  · simp [e]
  · have hv : x.key.val ≠ row.key.val := fun v => e (UScalar.eq_of_val_eq v)
    simp [e, hv]

/-- `close_if_idle` at table position `at`: the result is the spec's
`idleDue` of the connection there, and the state is the spec's `closeOne`
of it when that holds and unchanged otherwise. -/
theorem close_if_idle_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained)
    (at' : Usize) (hat : at'.val < st.connection_count.val) :
    ∃ (c : DnsEngine.Connection) (b : Bool) (st' : Dns B L S A C Q P X),
      s.connections[at'.val]? = some c ∧
      tick.Dns.close_if_idle st at' = ok (b, st') ∧
      b = DnsEngine.idleDue cfg s c ∧
      (b = true → Rel cfg st' (closeOne s c.key)) ∧
      (b = false → Rel cfg st' s) := by
  have hC : at'.val < C.val := Nat.lt_of_lt_of_le hat h.connectionCount
  have hget := connection_at h at' hat hC
  have hdue := idleDue_view h (st.connections.val[at'.val]'(by rw [array_length]; exact hC))
  have hlook := lookups_onTcp_spec h (st.connections.val[at'.val]'(by rw [array_length]; exact hC)).key
  rw [close_if_idle_unfold st at' hC]
  generalize hrow : st.connections.val[at'.val]'(by rw [array_length]; exact hC) = row at hget hdue hlook
  simp only []
  obtain ⟨xs, hx, hs, hl⟩ := h.output
  have hxs : xs.any (fun o => (outView cfg st.lookups.rows o).uses row.key.val) =
      s.output.any (DnsEngine.Output.uses row.key.val) := by
    rw [hs, List.any_map]; rfl
  obtain ⟨q', runq, hq'⟩ := queue_any_spec (table.Uses.Insts.Fictionet_engine_dnsTableTestQueued B)
    row.key st.output (fun o => (outView cfg st.lookups.rows o).uses row.key.val)
    (uses_test st.lookups.rows row.key) xs hx
  have nope : false ≠ true := by decide
  refine ⟨connView row, ?_⟩
  by_cases hgt : st.now.val < (idleOf st row).val
  · have hgt' : idleOf st row > st.now := by scalar_tac
    have hn : ¬ (row.activity.val + (idleOf st row).val ≤ st.now.val) := by omega
    refine ⟨false, st, hget, ?_, ?_, fun e => absurd e nope, fun _ => h⟩
    · simp [hgt']
    · simp [hdue, hn]
  have hgt' : ¬ idleOf st row > st.now := by scalar_tac
  obtain ⟨i, hi, hiv⟩ := TableProofs.ok_of_spec
    (U64.sub_spec (x := st.now) (y := idleOf st row) (by scalar_tac))
  by_cases hact : i.val < row.activity.val
  · have hact' : row.activity > i := by scalar_tac
    have hn : ¬ (row.activity.val + (idleOf st row).val ≤ st.now.val) := by omega
    refine ⟨false, st, hget, ?_, ?_, fun e => absurd e nope, fun _ => h⟩
    · simp [hgt', hi, hact, hact']
    · simp [hdue, hn]
  have hact' : ¬ row.activity > i := by scalar_tac
  have hle : row.activity.val + (idleOf st row).val ≤ st.now.val := by omega
  obtain ⟨zs, hz, hask⟩ := h.asked
  have hzs : zs.any (fun a => (askedView a).route == .tcp row.key.val) =
      s.asked.any (fun a => a.route == .tcp row.key.val) := by
    rw [hask, List.any_map]; rfl
  obtain ⟨qa, runa, hqa⟩ := queue_any_spec (table.Uses.Insts.Fictionet_engine_dnsTableTestAsked B)
    row.key st.asked (fun a => (askedView a).route == .tcp row.key.val) (uses_asked_test row.key)
    zs hz
  have ha : Rel cfg { st with asked := qa } s := { h with asked := ⟨zs, hqa, hask⟩ }
  cases hb0 : s.asked.any (fun a => a.route == .tcp row.key.val) with
  | true =>
    refine ⟨false, { st with asked := qa }, hget, ?_, ?_, fun e => absurd e nope, fun _ => ha⟩
    · simp [hgt', hi, hact, hact', runa, hzs, hb0]
    · simp [hdue, hb0]
  | false =>
  cases hb : (s.lookups.any fun p => p.attempts.any fun a => a.route == .tcp row.key.val) with
  | true =>
    refine ⟨false, { st with asked := qa }, hget, ?_, ?_, fun e => absurd e nope, fun _ => ha⟩
    · simp [hgt', hi, hact, hact', runa, hzs, hb0, hlook, hb]
    · simp [hdue, hb0, hb]
  | false =>
  have hao : Rel cfg { st with output := q', asked := qa } s :=
    { ha with output := ⟨xs, hq', hs, hl⟩ }
  cases hb1 : s.output.any (DnsEngine.Output.uses row.key.val) with
  | true =>
    refine ⟨false, { st with output := q', asked := qa }, hget, ?_, ?_, fun e => absurd e nope,
      fun _ => hao⟩
    · simp [hgt', hi, hact, hact', runa, hzs, hb0, hlook, hb, runq, hxs, hb1]
    · simp [hdue, hb0, hb, hb1]
  | false =>
  have hout : DnsEngine.outstanding s (connView row) = false := by
    simp [DnsEngine.outstanding, connView, hb0, hb, hb1]
  obtain ⟨k, rows', runr, hk, htc⟩ := remove_spec Connection.Insts.CoreMarkerCopy
    table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection row.key
    (fun x => decide (x.key = row.key)) (keyIs_test row.key) st.connections st.connection_count
    h.connectionCount
  have h2 : Rel cfg { st with connection_count := k, output := q', asked := qa, connections := rows' }
      (DnsEngine.loseConnection s row.key.val) :=
    quiet_close_rel hao row hout k rows' hk htc
  have room : ∀ ys, QueueProofs.Holds q' ys → ys.length < Q.val := by
    intro ys hy
    have := QueueProofs.holds_unique q' ys xs hy hq'
    subst this
    have hr := retained_eq h ys hx
    have := h.capQ
    omega
  obtain ⟨q'', runq', hq''⟩ := enqueue_spec h2 (.Close row.key) trivial room
  refine ⟨true, { st with connection_count := k, output := q'', asked := qa, connections := rows' },
    hget, ?_, ?_, fun _ => ?_, fun e => absurd e.symm nope⟩
  · simp [hgt', hi, hact, hact', runa, hzs, hb0, hlook, hb, runq, hxs, hb1, runr, runq']
  · simp [hdue, hb0, hb, hb1, hle]
  · simpa [closeOne, outView, connView] using hq''

/-- The live connections are the spec's. -/
theorem Rel.connections_length {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) :
    s.connections.length = st.connection_count.val := by
  rw [h.connections, List.length_map, take_length_le _ _ h.connectionCount]

/-- The engine state a `close_idle_loop` result is the parts of. -/
def loopParts (st : Dns B L S A C Q P X) :
    Std.U64 × Std.Usize × Std.Usize × Std.U64 × (Option (Std.U16 × Std.U16)) ×
      (Option Std.U64) × (fictionet_core.queue.Queue (Queued B) Q) ×
      (fictionet_core.queue.Queue (Asked B) Q) × Std.U64 × (Config P X) ×
      (slots.Slots (Pending S A) L) × (slots.Slots Rtt 1024#usize) × (Array Connection C) ×
      (Array Open C) :=
  (st.now, st.connection_count, st.opening_count, st.client_credits, st.draw, st.server_idle,
    st.output, st.asked, st.next_handle, st.config, st.lookups, st.rtts, st.connections, st.opening)

/-- The loop of `close_idle` from table position `at`: the spec's
`closeIdle` over the connections from `at` on, each tested in the state
before the first close. -/
theorem close_idle_loop_spec :
    ∀ (n : Nat) (st : Dns B L S A C Q P X) (s : DnsEngine.State) (at' : Usize),
      Rel cfg st s → KeysNodup s → DnsEngine.retainedCredits s ≤ cfg.maxRetained →
      at'.val ≤ st.connection_count.val → st.connection_count.val - at'.val = n →
      ∃ st', tick.Dns.close_idle_loop st at' = ok (loopParts st') ∧
        Rel cfg st' (closeIdleList cfg s (s.connections.drop at'.val)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro st s at' h hn bound hle hcount
  have hlen := h.connections_length
  by_cases hlt : at'.val < st.connection_count.val
  · have hlt' : at' < st.connection_count := by scalar_tac
    obtain ⟨c, b, st1, hget, run, hb, htrue, hfalse⟩ := close_if_idle_spec h bound at' hlt
    have hat : at'.val < s.connections.length := by omega
    have hc : s.connections[at'.val] = c := by
      rw [List.getElem?_eq_getElem hat] at hget
      exact Option.some.inj hget
    have hdrop : s.connections.drop at'.val = c :: s.connections.drop (at'.val + 1) := by
      rw [List.drop_eq_getElem_cons hat, hc]
    cases b with
    | false =>
      have h1 := hfalse rfl
      have hlen1 := h1.connections_length
      obtain ⟨at1, hadd, hv⟩ := add_one_ok at' (by scalar_tac)
      obtain ⟨st', run', hrel⟩ := ih (st1.connection_count.val - at1.val) (by omega) st1 s at1 h1 hn
        bound (by omega) rfl
      refine ⟨st', ?_, ?_⟩
      · rw [tick.Dns.close_idle_loop]
        simp [hlt', run, hadd, run']
      · rw [hdrop, DnsEngine.Interface.closeIdleList_cons_keep cfg s c _ hb.symm, ← hv]
        exact hrel
    | true =>
      have h1 := htrue rfl
      have hdue : DnsEngine.idleDue cfg s c = true := hb.symm
      have hmem : c ∈ s.connections := hc ▸ List.getElem_mem hat
      have hquiet : DnsEngine.outstanding s c = false := by
        unfold DnsEngine.idleDue at hdue
        cases ho : DnsEngine.outstanding s c
        · rfl
        · simp [ho] at hdue
      have hconn1 : (closeOne s c.key).connections = s.connections.eraseIdx at'.val := by
        show s.connections.filter (fun x => x.key != c.key) = _
        have := filter_key_eraseIdx (fun x : DnsEngine.Connection => x.key) s.connections at'.val hat hn
        rw [hc] at this
        exact this
      have hlen1 := h1.connections_length
      have hlen1' : (closeOne s c.key).connections.length + 1 = s.connections.length := by
        rw [hconn1, List.length_eraseIdx_of_lt hat]
        omega
      have hn1 : KeysNodup (closeOne s c.key) :=
        (DnsEngine.Interface.keysSub_lose s c.key).nodup hn
      have bound1 : DnsEngine.retainedCredits (closeOne s c.key) ≤ cfg.maxRetained := by
        rw [DnsEngine.Interface.retainedCredits_closeOne s c hmem hn hquiet]
        exact bound
      obtain ⟨st', run', hrel⟩ := ih (st1.connection_count.val - at'.val) (by omega) st1
        (closeOne s c.key) at' h1 hn1 bound1 (by omega) rfl
      refine ⟨st', ?_, ?_⟩
      · rw [tick.Dns.close_idle_loop]
        simp [hlt', run, run']
      · have hkeys : ∀ x ∈ s.connections.drop (at'.val + 1), x.key ≠ c.key := by
          intro x hx e
          have hnd := hn
          unfold KeysNodup at hnd
          rw [← List.take_append_drop at'.val s.connections, hdrop] at hnd
          simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons,
            List.mem_map] at hnd
          exact hnd.2.1.1 ⟨x, hx, e⟩
        rw [hdrop, DnsEngine.Interface.closeIdleList_cons_close cfg s c _ hdue hkeys]
        rw [hconn1, List.eraseIdx_eq_take_drop_succ,
          List.drop_left' (List.length_take_of_le (Nat.le_of_lt hat))] at hrel
        exact hrel
  · have heq : at'.val = st.connection_count.val := by omega
    refine ⟨st, ?_, ?_⟩
    · have hnot : ¬ at' < st.connection_count := by scalar_tac
      rw [tick.Dns.close_idle_loop]
      simp [hnot, loopParts]
    · rw [heq, ← hlen, List.drop_length]
      exact h

/-- `close_idle` is the spec's `closeIdle`. -/
theorem close_idle_spec {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (hn : KeysNodup s) (bound : DnsEngine.retainedCredits s ≤ cfg.maxRetained) :
    ∃ st', tick.Dns.close_idle st = ok st' ∧ Rel cfg st' (DnsEngine.closeIdle cfg s) := by
  obtain ⟨st', run, hrel⟩ := close_idle_loop_spec _ st s 0#usize h hn bound (by simp) rfl
  refine ⟨st', ?_, ?_⟩
  · simp only [tick.Dns.close_idle, run, loopParts, bind_ok]
    rfl
  · rw [DnsEngine.Interface.closeIdle_eq]
    simpa using hrel

#print axioms close_if_idle_spec
#print axioms close_idle_loop_spec
#print axioms close_idle_spec
#print axioms DnsEngine.Interface.reachable_keysNodup
#print axioms DnsEngine.Interface.idleDue_close

end DnsEngineRust
