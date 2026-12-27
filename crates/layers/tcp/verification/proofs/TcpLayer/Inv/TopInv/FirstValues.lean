import TcpLayer.Inv.TopInv.PawsUsed

/-! # What a record's agreement has from the peer's first SYN (`FirstValues`)

A SYN may have an option more than once, and rfc/tcp lets a receiver use any one of the values. TCP uses the
first (`Options.record` in crates/protocols/tcp/src/segment.rs keeps a value it has), and of two SYNs of a crossed open
those of the first (`crossing_syn_ack` in crates/layers/tcp/src/arrive.rs reads neither option). It uses timestamps
only when that first SYN has them (`agree` there). `TakesFirst` says it of one log, `FirstValues` of every
incarnation of every record. Once the peer's SYN is processed the log's growth changes nothing
(`TakesFirst.grow`), so only a step that processes the first SYN has something to show. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopInv

/-- `a` has the first MSS and the first Window Scale of the SYN segment `syn`, where it has them, and timestamps
only if `syn` has them. -/
def FirstOf (a : Agreed) (syn : Segment) : Prop :=
  (∀ m, syn.mssValues.head? = some m → a.sendMss = flooredMss m) ∧
    (∀ s, syn.wsValues.head? = some s → a.sndShift = effectiveShift s) ∧
    (a.tsOk = true → syn.tsValues ≠ [])

/-- From the values a decoder read, the first of each option. -/
theorem FirstOf.of_heads {a : Agreed} {syn : Segment} {mss ws : Option Nat} (mssHead : mss = syn.mssValues.head?)
    (wsHead : ws = syn.wsValues.head?) (sendMss : ∀ m, mss = some m → a.sendMss = flooredMss m)
    (shift : ∀ s, ws = some s → a.sndShift = effectiveShift s) (stamped : a.tsOk = true → syn.tsValues ≠ []) :
    FirstOf a syn :=
  ⟨fun m value => sendMss m (mssHead.trans value), fun s value => shift s (wsHead.trans value), stamped⟩

/-- `a` has the values of the peer's first SYN, once one is processed. -/
def TakesFirst (a : Agreed) (p : List Event) : Prop := ∀ r, peerSyn p = some r → FirstOf a r.seg

/-- The event processes a SYN of the peer. -/
def takesSyn : Event → Bool
  | .received x => x.seg.isSyn && x.d.action == .process
  | _ => false

section log

variable {a : Agreed} {p more : List Event} {x : Rx}

/-- The first SYN processed stays the first. -/
theorem peerSyn_append {r : Rx} (first : peerSyn p = some r) (rest : List Event) :
    peerSyn (p ++ rest) = some r := by
  unfold peerSyn rxs at first ⊢
  rw [List.filterMap_append, List.find?_append, first]; rfl

/-- Events that process no SYN of the peer keep its first one. -/
theorem peerSyn_still (none_ : more.any takesSyn = false) : peerSyn (p ++ more) = peerSyn p := by
  unfold peerSyn rxs
  rw [List.filterMap_append, List.find?_append]
  have : (more.filterMap Event.rx?).find? (fun r => r.seg.isSyn && r.d.action == .process) = none := by
    refine List.find?_eq_none.mpr fun x member => ?_
    obtain ⟨e, inside, arrives⟩ := List.mem_filterMap.mp member
    have := List.any_eq_false.mp none_ e inside
    cases e <;> cases arrives
    exact this
  rw [this, Option.or_none]

/-- Events with no arrival keep the peer's first SYN. -/
theorem peerSyn_sends (sends : more.any (fun e => e.rx?.isSome) = false) : peerSyn (p ++ more) = peerSyn p := by
  have none_ : more.filterMap Event.rx? = [] := List.filterMap_eq_nil_iff.mpr fun e member => by
    simpa using List.any_eq_false.mp sends e member
  unfold peerSyn rxs
  rw [List.filterMap_append, none_, List.append_nil]

/-- An arrival that is no SYN, or is not processed, is not the peer's first SYN. -/
theorem peerSyn_passed (passed : x.seg.isSyn = false ∨ x.d.action ≠ .process)
    (sends : more.any (fun e => e.rx?.isSome) = false := by rfl) :
    peerSyn (p ++ .received x :: more) = peerSyn p := by
  have other : (x.seg.isSyn && x.d.action == .process) = false := by
    rcases passed with h | h
    · rw [h, Bool.false_and]
    · rw [beq_false_of_ne h, Bool.and_false]
  rw [show p ++ .received x :: more = (p ++ [.received x]) ++ more by simp, peerSyn_sends sends]
  unfold peerSyn rxs
  rw [List.filterMap_append, List.find?_append]
  simp [Event.rx?, other]

/-- The first SYN processed. -/
theorem peerSyn_taken (before : peerSyn p = none) (syn : x.seg.isSyn = true) (taken : x.d.action = .process) :
    peerSyn (p ++ .received x :: more) = some x := by
  unfold peerSyn rxs at before ⊢
  rw [List.filterMap_append, List.find?_append, before]
  simp [Event.rx?, syn, taken]

theorem TakesFirst.of_none (none_ : peerSyn p = none) : TakesFirst a p :=
  fun r first => by rw [none_] at first; cases first

theorem TakesFirst.nil : TakesFirst a [] := .of_none rfl

/-- The step that processes the peer's first SYN. -/
theorem TakesFirst.of_syn (before : peerSyn p = none) (syn : x.seg.isSyn = true) (taken : x.d.action = .process)
    (values : FirstOf a x.seg) : TakesFirst a (p ++ .received x :: more) :=
  fun r first => by rw [peerSyn_taken before syn taken] at first; cases first; exact values

/-- An arrival before which no SYN of the peer was processed. -/
theorem TakesFirst.of_arrival (before : peerSyn p = none) (values : FirstOf a x.seg)
    (sends : more.any (fun e => e.rx?.isSome) = false := by rfl) : TakesFirst a (p ++ .received x :: more) := by
  by_cases first : x.seg.isSyn = true ∧ x.d.action = .process
  · exact .of_syn before first.1 first.2 values
  · refine .of_none ((peerSyn_passed ?_ sends).trans before)
    cases syn : x.seg.isSyn with
    | false => exact .inl rfl
    | true => exact .inr fun taken => first ⟨syn, taken⟩

/-- A log that grows with no first SYN of the peer in what it gains. -/
theorem TakesFirst.grow (old : TakesFirst a p) (still : peerSyn p = none → peerSyn (p ++ more) = none) :
    TakesFirst a (p ++ more) := by
  cases first : peerSyn p with
  | none => exact .of_none (still first)
  | some r => intro r' first'; rw [peerSyn_append first] at first'; cases first'; exact old r first

/-- A log that grows by events with no arrival. -/
theorem TakesFirst.sends (old : TakesFirst a p) (sends : more.any (fun e => e.rx?.isSome) = false := by rfl) :
    TakesFirst a (p ++ more) :=
  old.grow fun none_ => (peerSyn_sends sends).trans none_

end log

/-- `TakesFirst` in every incarnation of every record the log names. -/
def FirstValues (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) : Prop :=
  ∀ nm ∈ names (toHostLog l), ∀ inc ∈ cs nm, TakesFirst inc.agreed inc.proto

variable {cs cs' : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}

/-- The general frame: each incarnation after the step has the agreed values and the segments of one
before it, or has its SYN's first values. -/
theorem FirstValues.step (h : FirstValues cs l)
    (back : ∀ n ∈ names (toHostLog l'), ∀ c ∈ cs' n,
      (∃ m ∈ names (toHostLog l), ∃ old ∈ cs m, c.agreed = old.agreed ∧ c.proto = old.proto) ∨
        TakesFirst c.agreed c.proto) : FirstValues cs' l' := by
  intro n named c member
  rcases back n named c member with ⟨m, old_named, old, old_member, agreed, proto⟩ | first
  · rw [agreed, proto]; exact h m old_named old old_member
  · exact first

/-- It holds of a record's last incarnation. -/
theorem FirstValues.of_last (h : FirstValues cs l) {nm : Nat} {init : List (Inc Msg)} {inc : Inc Msg}
    (named : nm ∈ names (toHostLog l)) (record : cs nm = init ++ [inc]) : TakesFirst inc.agreed inc.proto :=
  h nm named inc (by rw [record]; simp)

/-- The records keep their logs and no name is new. -/
theorem FirstValues.same_records (h : FirstValues cs l)
    (namesBack : ∀ n ∈ names (toHostLog l'), n ∈ names (toHostLog l)) : FirstValues cs l' :=
  fun n named => h n (namesBack n named)

/-- One record's last incarnation changes. -/
theorem FirstValues.last (h : FirstValues cs l) {nm : Nat} {init : List (Inc Msg)} {inc inc' : Inc Msg}
    (namesBack : ∀ n ∈ names (toHostLog l'), n ∈ names (toHostLog l))
    (before : cs nm = init ++ [inc]) (after : cs' nm = init ++ [inc'])
    (other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n)
    (first : TakesFirst inc.agreed inc.proto → TakesFirst inc'.agreed inc'.proto) : FirstValues cs' l' := by
  intro n named c member
  have old_named := namesBack n named
  by_cases same : n = nm
  · subst same
    rw [after, List.mem_append, List.mem_singleton] at member
    rcases member with earlier | rfl
    · exact h n old_named c (by rw [before]; exact List.mem_append_left _ earlier)
    · exact first (h.of_last old_named before)
  · rw [other n same old_named] at member
    exact h n old_named c member

/-- One record's last log grows by events with no arrival. -/
theorem FirstValues.sends (h : FirstValues cs l) {nm : Nat} {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {added : List Event} (namesBack : ∀ n ∈ names (toHostLog l'), n ∈ names (toHostLog l))
    (before : cs nm = init ++ [inc]) (after : cs' nm = init ++ [inc'])
    (other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n)
    (agreed : inc'.agreed = inc.agreed) (grown : inc'.proto = inc.proto ++ added)
    (sends : added.any (fun e => e.rx?.isSome) = false := by rfl) : FirstValues cs' l' :=
  h.last namesBack before after other fun old => by
    rw [agreed, grown]; exact old.sends sends

/-- A fresh record; the others keep their logs. -/
theorem FirstValues.fresh (h : FirstValues cs l) {nm : Nat} {inc : Inc Msg}
    (namesBack : ∀ n ∈ names (toHostLog l'), n = nm ∨ n ∈ names (toHostLog l))
    (opened : cs' nm = [inc]) (other : ∀ n, n ≠ nm → n ∈ names (toHostLog l) → cs' n = cs n)
    (first : TakesFirst inc.agreed inc.proto) : FirstValues cs' l' := by
  intro n named c member
  by_cases same : n = nm
  · subst same
    rw [opened, List.mem_singleton] at member
    rw [member]; exact first
  · have old_named := (namesBack n named).resolve_left same
    rw [other n same old_named] at member
    exact h n old_named c member

/-- A log with no names. -/
theorem FirstValues.of_no_names (empty : names (toHostLog l) = []) : FirstValues cs l :=
  fun n named => by rw [empty] at named; cases named

end TcpLayerTopInv
