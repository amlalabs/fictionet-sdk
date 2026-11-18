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
set_option linter.unusedSectionVars false

namespace DnsEngineRust

variable {B : Type} [ob : message.Octets B] {L S A C Q P X : Usize} {cfg : DnsEngine.Config}

/-! ## Inputs that change one field -/

theorem partialRead_step {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) (key : U64) :
    Dns.step ob st (.PartialRead key) = ok (none, st) ∧
      DnsEngine.Transition cfg s (.partialRead key.val) none s ∧ Rel cfg st s :=
  ⟨rfl, .partialRead s _, h⟩

theorem serverIdle_step {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) (ms : U64) :
    Dns.step ob st (.ServerIdlePolicy ms) = ok (none, { st with server_idle := some ms }) ∧
      DnsEngine.Transition cfg s (.serverIdlePolicy ms.val) none
        { s with serverIdleOverride := some ms.val } ∧
      Rel cfg { st with server_idle := some ms } { s with serverIdleOverride := some ms.val } :=
  ⟨rfl, .serverIdlePolicy s _, { h with idle := rfl }⟩

theorem entropy_step {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (below : s.draws = []) (id port : U16) :
    Dns.step ob st (.Entropy id port) = ok (none, { st with draw := some (id, port) }) ∧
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

/-- The root name the engine answers for a slot past its table reads as
the spec's root, the empty label list. -/
theorem nameView_root : nameView names.Name.ROOT = [] := by
  unfold nameView names.Name.ROOT
  have h : (Array.repeat 255#usize 0#u8).val.take (1#u8).val = [0#u8] := by
    rw [Array.repeat_val, List.take_replicate]; rfl
  rw [h, show (256 : Nat) = 255 + 1 from rfl, labels]
  simp

/-- `Dns::question` reads the current question of the lookup in a slot:
the question a queued query with that slot asks (`outView`). For every
slot: past the table both sides give the root with type and class 0. -/
theorem question_spec (st : Dns B L S A C Q P X) (slot : U16) :
    ∃ q, Dns.question st slot = ok q ∧ questionView q = slotQuestion st.lookups.rows slot := by
  have hcast := cast_u16_usize slot
  by_cases hs : slot.val < L.val
  · have hlt : ¬ UScalar.cast .Usize slot >= L := by scalar_tac
    have hlv : (UScalar.cast .Usize slot).val < L.val := by rw [hcast]; exact hs
    refine ⟨_, by simp only [Dns.question, lift, bind_ok, hlt, ↓reduceIte, index_ok _ _ hlv]; rfl, ?_⟩
    simp only [slotQuestion,
      List.getElem?_eq_getElem (l := st.lookups.rows.val) (by rw [array_length]; exact hs)]
    simp only [currentView, questionView, hcast]
  · have hge : UScalar.cast .Usize slot >= L := by scalar_tac
    refine ⟨_, by simp only [Dns.question, lift, bind_ok, hge, ↓reduceIte]; rfl, ?_⟩
    have hnone : st.lookups.rows.val[slot.val]? = none := by
      rw [List.getElem?_eq_none_iff, array_length]; omega
    simp only [slotQuestion, hnone, questionView, nameView_root]
    rfl

/-- `Dns::emit` copies the question of a queued query's slot into the
output: the output read on its own is the queued output's view. -/
theorem emit_spec (st : Dns B L S A C Q P X) (q : Queued B) :
    ∃ o, Dns.emit st q = ok o ∧ (emitView cfg) o = outView cfg st.lookups.rows q := by
  cases q with
  | Query r id slot opt =>
    obtain ⟨qn, hq, hqv⟩ := question_spec st slot
    refine ⟨Output.Query r id qn opt, by simp only [Dns.emit, hq, bind_ok], ?_⟩
    simp only [emitView, outView, hqv]
  | Connect l r => exact ⟨_, rfl, rfl⟩
  | Close k => exact ⟨_, rfl, rfl⟩
  | Failed hd w => exact ⟨_, rfl, rfl⟩
  | Respond r o => exact ⟨_, rfl, rfl⟩

/-- A drain pops the queue's head and hands it over complete: the output,
read on its own (`emitView`), is the spec's drained output. A query's
question is copied out of its lookup's slot at the drain, so it does not
change when the slot is later reused. -/
theorem drain_step {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s) :
    ∃ o st' s', Dns.step ob st .Drain = ok (o, st') ∧
      DnsEngine.Transition cfg s .drain (o.map (emitView cfg)) s' ∧ Rel cfg st' s' ∧
      st'.lookups = st.lookups := by
  obtain ⟨xs, hx, hs, hlive⟩ := h.output
  obtain ⟨q', hpop, hq'⟩ := QueueProofs.pop_spec st.output xs hx
  have hrel : Rel cfg { st with output := q' }
      { s with output := xs.tail.map (outView cfg st.lookups.rows) } :=
    { h with output := ⟨xs.tail, hq', rfl, fun o ho => hlive o (List.mem_of_mem_tail ho)⟩ }
  cases xs with
  | nil =>
    have hsame : { s with output := ([] : List (Queued B)).tail.map (outView cfg st.lookups.rows) } = s := by
      cases s; simp_all
    rw [hsame] at hrel
    refine ⟨none, { st with output := q' }, s, ?_, .drainEmpty s (by simpa using hs), hrel, rfl⟩
    simp [Dns.step, hpop]
  | cons x rest =>
    obtain ⟨o, he, hv⟩ := emit_spec { st with output := q' } x
    refine ⟨some o, { st with output := q' }, _, ?_, ?_, hrel, rfl⟩
    · simp [Dns.step, hpop, he]
    · rw [Option.map_some, hv]
      exact .drain s _ (rest.map _) (by simpa using hs)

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
theorem remove_opening_spec (st : Dns B L S A C Q P X) (l r : Endpoint)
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

theorem connectFailed_step {st : Dns B L S A C Q P X} {s : DnsEngine.State} (h : Rel cfg st s)
    (l r : Endpoint) :
    ∃ st' s', Dns.step ob st (.ConnectFailed l r) = ok (none, st') ∧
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
