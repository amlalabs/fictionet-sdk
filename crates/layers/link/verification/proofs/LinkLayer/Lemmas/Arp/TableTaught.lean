import RfcFormLinkCalls

/-! # Where the entries of the rule's ARP table come from

An event leaves in the table entries that were in it, and at most one more: the sender of the ARP packet that
the event takes. -/

open _root_.Link.Calls

set_option autoImplicit false

namespace LinkLayerArp

/-- `ea` is the sender of an ARP packet that the event takes. -/
def TakenFrom (ea : _root_.Link.Arp.Entry × _root_.Link.Arp.Times) : Ev → Prop
  | .station (.arp b f _ _ p) => ea.1 = ⟨p.pro, p.spa, p.sha⟩ ∧ _root_.Link.Eth.Receives b (.ok f) ∧
      _root_.Link.Arp.ofFrame f = some (.ok p)
  | _ => False

private theorem received {lock now : Nat} {st : _root_.Link.Arp.Station} {chk : _root_.Link.Arp.OptionalChecks}
    {table : _root_.Link.Arp.TimedTable} {p : _root_.Link.Arp.Packet} {ea : _root_.Link.Arp.Entry × _root_.Link.Arp.Times}
    (there : ea ∈ (_root_.Link.Arp.receiveWithLock lock now st chk table p).1) :
    ea ∈ table ∨ ea.1 = ⟨p.pro, p.spa, p.sha⟩ := by
  have merged : ∀ ea ∈ table.map (fun ea => if ea.1.pro == p.pro && ea.1.spa == p.spa then
      if _root_.Link.Arp.mergeOverrides lock now ea.2.changed ea.1.sha st p then
        ({ ea.1 with sha := p.sha }, ea.2.merge now (ea.1.sha != p.sha) (_root_.Link.Arp.confirms st p)) else ea
      else ea), ea ∈ table ∨ ea.1 = ⟨p.pro, p.spa, p.sha⟩ := by
    intro _ inside
    obtain ⟨old, held, rfl⟩ := List.mem_map.mp inside
    split
    · rename_i same
      simp only [Bool.and_eq_true, beq_iff_eq] at same
      split
      · exact .inr (by rw [← same.1, ← same.2])
      · exact .inl held
    · exact .inl held
  unfold _root_.Link.Arp.receiveWithLock at there
  dsimp only at there
  repeat' split at there
  all_goals first
    | exact .inl there
    | exact merged _ there
    | exact (List.mem_append.mp there).elim (merged _) fun new => .inr (by rw [List.mem_singleton.mp new])

private theorem station {c : _root_.Link.Station.Config} {q q' : _root_.Link.Station.State}
    {e : _root_.Link.Station.Ev} (step : _root_.Link.Station.Step c q e q') {ea : _root_.Link.Arp.Entry × _root_.Link.Arp.Times}
    (there : ea ∈ q'.table) : ea ∈ q.table ∨ TakenFrom ea (.station e) := by
  cases e with
  | arp b f t chk p =>
    obtain ⟨receives, _, _, packet, _, _, _, rfl⟩ := step
    exact (received there).imp_right fun same => ⟨same, receives, packet⟩
  | bad _ _ | send _ _ => obtain ⟨_, rfl⟩ := step; exact .inl there
  | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ => obtain ⟨_, _, _, rfl⟩ := step; exact .inl there
  | reply _ _ => obtain ⟨_, _, _, _, rfl⟩ := step; exact .inl there
  | request _ _ _ _ _ => obtain ⟨_, _, _, _, _, rfl⟩ := step; exact .inl there
  | flush _ _ _ => obtain ⟨_, _, _, rfl⟩ := step; exact .inl (List.mem_of_mem_erase there)
  | forget _ _ => obtain ⟨_, rfl⟩ := step; exact .inl (List.mem_of_mem_erase there)
  | taken => cases step; exact .inl there

/-- Go through the parts of a rule to the state it names, which has the table it started with. -/
local syntax "same_table " term:max : tactic
macro_rules
  | `(tactic| same_table $h) => `(tactic| first
      | exact (congrArg (fun q : State => q.arp.table) $h :)
      | exact Exists.elim $h fun _ held => by same_table held
      | exact And.elim (fun _ rest => by same_table rest) $h
      | exact Or.elim $h (fun held => by same_table held) (fun held => by same_table held))

private theorem kept {c : Config} {q q' : State} {e : Ev} (step : Step c q e q') (station : ∀ s, e ≠ .station s)
    (own : ∀ r s, e ≠ .deviceRefusedOwn r s) : q'.arp.table = q.arp.table := by
  cases e with
  | station s => exact absurd rfl (station s)
  | deviceRefusedOwn r s => exact absurd rfl (own r s)
  | bareIpIn _ _ | bareIpOut _ => rw [step.2.1]
  | nd _ _ _ _ _ out _ declined _ =>
    obtain ⟨_, _, _, _, _, _, _, next⟩ := step
    cases out with
    | routerRedirect => cases next
    | discard => cases declined <;> [same_table next; cases next]
    | accept _ _ => same_table next
  | send6 _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, next⟩ := step
    dsimp only at next
    split at next
    · rw [next]; split <;> rfl
    · obtain ⟨_, _, _, _, _, _, rfl⟩ := next
      dsimp only
      split <;> rfl
  | address4 rq =>
    cases rq with
    | withdraw _ => same_table step
    | install _ => rw [step]; split <;> rfl
  | up _ _ =>
    obtain ⟨_, _, next⟩ := step
    dsimp only at next
    split at next <;> same_table next
  | evict _ claim _ =>
    obtain ⟨_, _, _, _, _, _, removes⟩ := step
    cases claim <;> same_table removes
  | _ => same_table step

/-- An entry of the table after an event was in it before, or is the sender of the ARP packet taken. -/
theorem table_of_step {c : Config} {q q' : State} {e : Ev} (step : Step c q e q')
    {ea : _root_.Link.Arp.Entry × _root_.Link.Arp.Times} (there : ea ∈ q'.arp.table) : ea ∈ q.arp.table ∨ TakenFrom ea e := by
  cases e with
  | station _ => obtain ⟨_, _, step, _, rfl, _⟩ := step; exact station step there
  | deviceRefusedOwn _ dropped =>
    left
    cases dropped with
    | reply _ _ | request _ _ _ _ _ =>
      obtain ⟨_, _, sent, _, rfl, _⟩ := step
      exact (station sent there).resolve_right id
    | _ => exact (show q'.arp.table = q.arp.table by same_table step) ▸ there
  | _ => exact .inl (kept step (by simp) (by simp) ▸ there)

end LinkLayerArp
