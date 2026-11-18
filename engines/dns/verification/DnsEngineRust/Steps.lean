import DnsEngineRust.Rel

/-! # One translated step is one spec transition

For each input the engine takes, from a state related to a reachable spec
state, `Dns.step` returns normally, its output is the spec transition's
output, and the new state is related to the transition's target. The
reachability premise supplies the spec's own memory bound
(`DnsEngine.Interface.reachable_memory`), which is what makes room in the
fixed tables. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dns

set_option linter.unusedSimpArgs false

namespace DnsEngineRust

variable {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-! ## Inputs that change one field -/

theorem partialRead_step {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) (key : U64) :
    Dns.step st (.PartialRead key) = ok (none, st) ∧
      DnsEngine.Transition cfg s (.partialRead key.val) none s ∧ Rel cfg st s :=
  ⟨rfl, .partialRead s _, h⟩

theorem serverIdle_step {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) (ms : U64) :
    Dns.step st (.ServerIdlePolicy ms) = ok (none, { st with server_idle := some ms }) ∧
      DnsEngine.Transition cfg s (.serverIdlePolicy ms.val) none
        { s with serverIdleOverride := some ms.val } ∧
      Rel cfg { st with server_idle := some ms } { s with serverIdleOverride := some ms.val } :=
  ⟨rfl, .serverIdlePolicy s _, { h with idle := rfl }⟩

theorem entropy_step {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (below : s.draws = []) (id port : U16) :
    Dns.step st (.Entropy id port) = ok (none, { st with draw := some (id, port) }) ∧
      DnsEngine.Transition cfg s (.entropy (fin16 id) (fin16 port)) none
        { s with draws := s.draws ++ [(fin16 id, fin16 port)] } ∧
      Rel cfg { st with draw := some (id, port) }
        { s with draws := s.draws ++ [(fin16 id, fin16 port)] } := by
  have hnone : st.draw = none := by
    have hd := h.draws
    rw [below] at hd
    cases hdraw : st.draw with
    | none => rfl
    | some d => rw [hdraw] at hd; simp at hd
  refine ⟨?_, .entropy s _ _, { h with draws := ?_ }⟩
  · simp [Dns.step, Dns.entropy, hnone]
  · simp [below, drawView]

/-- A drain pops the queue's head; the lookups stay, so a drained query
still names a live lookup's slot. -/
theorem drain_step {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) :
    ∃ o st' s', Dns.step st .Drain = ok (o, st') ∧
      DnsEngine.Transition cfg s .drain (o.map (outView st'.lookups.rows)) s' ∧ Rel cfg st' s' ∧
      st'.lookups = st.lookups ∧ ∀ x, o = some x → QueryLive st'.lookups x := by
  obtain ⟨xs, hx, hs, hlive⟩ := h.output
  obtain ⟨q', hpop, hq'⟩ := QueueProofs.pop_spec st.output xs hx
  let v := outView st.lookups.rows
  refine ⟨xs.head?, { st with output := q' }, { s with output := xs.tail.map v }, ?_, ?_, ?_, rfl,
    fun x hx' => hlive x (List.mem_of_mem_head? hx')⟩
  · simp [Dns.step, hpop]
  · cases xs with
    | nil =>
      have : { s with output := ([] : List Output).tail.map v } = s := by
        cases s; simp_all
      rw [this]
      exact .drainEmpty s (by simpa using hs)
    | cons x rest => exact .drain s (v x) (rest.map v) (by simpa using hs)
  · exact { h with output := ⟨xs.tail, hq', rfl, fun o ho => hlive o (List.mem_of_mem_tail ho)⟩ }

/-! ## Pending opens -/

theorem between_test (l r : Endpoint) (row : Open) :
    table.Between.Insts.Fictionet_engine_dnsTableTestOpen.test { «local» := l, remote := r } row =
      ok (decide (epView row.local = epView l) && decide (epView row.remote = epView r)) := by
  unfold table.Between.Insts.Fictionet_engine_dnsTableTestOpen.test
  rw [same_spec]
  by_cases h1 : epView row.local = epView l
  · simp [h1, same_spec]
  · simp [h1]

/-- The opens kept by `remove_opening`, as the spec's filter. -/
theorem remove_opening_spec (st : Dns L S A C Q P X) (l r : Endpoint)
    (hc : st.opening_count.val ≤ C.val) :
    ∃ (i : Usize) (a : Array Open C),
      Dns.remove_opening st l r = ok { st with opening_count := i, opening := a } ∧
      i.val ≤ C.val ∧
      (a.val.take i.val).map openView =
        ((st.opening.val.take st.opening_count.val).map openView).filter
          (fun (x, y, _) => x != epView l || y != epView r) := by
  obtain ⟨k, rows', run, hk, ht⟩ := remove_spec Open.Insts.CoreMarkerCopy
    table.Between.Insts.Fictionet_engine_dnsTableTestOpen { «local» := l, remote := r }
    (fun row => decide (epView row.local = epView l) && decide (epView row.remote = epView r))
    (between_test l r) st.opening st.opening_count hc
  refine ⟨k, rows', ?_, by omega, ?_⟩
  · simp [Dns.remove_opening, run]
  · rw [ht, List.filter_map]
    congr 1
    apply List.filter_congr
    intro row _
    simp only [Function.comp, openView]
    by_cases h1 : epView row.local = epView l <;> by_cases h2 : epView row.remote = epView r <;>
      simp [h1, h2]

theorem connectFailed_step {st : Dns L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (l r : Endpoint) :
    ∃ st' s', Dns.step st (.ConnectFailed l r) = ok (none, st') ∧
      DnsEngine.Transition cfg s (.connectFailed (epView l) (epView r)) none s' ∧
      Rel cfg st' s' := by
  obtain ⟨i, a, run, hi, hv⟩ := remove_opening_spec st l r h.openingCount
  refine ⟨{ st with opening_count := i, opening := a },
    { s with opening := s.opening.filter fun (x, y, _) => x != epView l || y != epView r },
    by simp [Dns.step, run], .connectFailed s _ _, { h with
    openingCount := hi
    opening := ?_ }⟩
  rw [hv, h.opening]

end DnsEngineRust
