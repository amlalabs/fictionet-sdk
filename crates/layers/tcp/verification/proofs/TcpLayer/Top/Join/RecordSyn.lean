import TcpLayer.Top.Join.RecordOpened

/-! # The record that sends a SYN holds the pair

`holds_of_begun`: a record holds the pair of its connection while that is past the start and not over.

`holds_of_syn`: a record that sent a SYN held the TCB of the segment's pair just before the SYN or just after it. An
active OPEN's SYN goes from a TCB that the OPEN made, a SYN,ACK from one that the peer's SYN made (RFC 9293 3.10.1,
3.10.7.2), and neither segment ends the connection. -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {Message Secret : Type} {cfgOf : Secret → NamedConfig} {secret : Secret} {tolPpm : Nat}
  {log : List (HostEv Message)} {cs : Nat → List (Inc Message)} {cookies : Option Cookie.Tag} {nm : Nat}

/-- The connection log that an event of a record is in, and its place there. -/
theorem split_at {e : Ev Message} : ∀ {zs : List (Inc Message)} {n : Nat},
    (zs.map fun z => z.own).flatten[n]? = some e → ∃ before c after j, zs = before ++ c :: after ∧
      n = (before.map fun z => z.own).flatten.length + j ∧ c.own[j]? = some e ∧ incAt zs n = some c
  | [], _, no => nomatch no
  | c :: rest, n, at_ => by
    rw [List.map_cons, List.flatten_cons, List.getElem?_append] at at_
    unfold incAt
    split at at_ <;> rename_i inside
    · exact ⟨[], c, rest, n, rfl, by simp, at_, by rw [ite_eq_left inside]⟩
    · obtain ⟨before, d, after, j, rfl, is, own, inc⟩ := split_at at_
      refine ⟨c :: before, d, after, j, rfl, ?_, own, by rw [ite_eq_right inside, inc]⟩
      rw [List.map_cons, List.flatten_cons, List.length_append]
      omega

theorem incAt_split : ∀ (before after : List (Inc Message)) (c : Inc Message) {j : Nat}, j < c.own.length →
    incAt (before ++ c :: after) ((before.map fun z => z.own).flatten.length + j) = some c
  | [], _, _, _, inside => by simp [incAt, inside]
  | b :: before, after, c, j, inside => by
    have := incAt_split before after c inside
    simp only [List.cons_append, List.map_cons, List.flatten_cons, List.length_append, incAt]
    rw [ite_eq_right (by omega), Nat.add_assoc, Nat.add_sub_cancel_left, this]

/-- A record holds the pair of its connection where that is past the start and not over. -/
theorem holds_of_begun (linked : Linked none ((cs nm).map Inc.toConn)) {before after : List (Inc Message)}
    {c : Inc Message} (split : cs nm = before ++ c :: after) {t : Nat} (inside : t ≤ c.own.length) {upTo : List (HostEv Message)}
    (count : (subLog nm upTo).length = (before.map fun z => z.own).flatten.length + t)
    (live : ended (proj (entries (c.carried ++ c.own.take t))) = false)
    (begun : phase c.agreed (proj (entries (c.carried ++ c.own.take t))) ≠ .start) : (recordAt cs upTo nm).tcbs = [c.pair] := by
  have now_ : current (cs nm) (subLog nm upTo).length = some (c, c.carried ++ c.own.take t) := by
    have foldl := foldl_own_length_eq before 0
    rw [count, split]
    rcases inside.lt_or_eq with small | rfl
    · have := PrivateHelpers.current_append_add before after c t small
      rwa [foldl, Nat.zero_add] at this
    · rw [List.take_length] at live ⊢
      cases after with
      | nil =>
        have := Uniq.current_last (before ++ [c]) c (by simp)
        simpa [Conn.log] using this
      | cons e rest =>
        obtain ⟨_, ⟨over, -⟩, -⟩ :=
          follows_at none (cs nm) before.length c e linked (by simp [split]) (by simp [split])
        exact (Bool.false_ne_true (live.symm.trans over)).elim
  unfold recordAt stateOf
  rw [now_]
  simp [live, begun]

/-- A connection at the start owes no reset that ends it. -/
theorem calm_at_start {cfgOf : Secret → LocalConfig} {net : Network} {a : Agreed} {p q : List Event}
    (trace : ValidTraceUntimed cfgOf secret net tolPpm a (p ++ q)) (start : phase a p = .start) :
    awaitingRstClose p = false := by
  unfold awaitingRstClose
  split
  · rename_i r last
    obtain ⟨before, after, rfl⟩ := List.append_of_mem (List.mem_of_mem_filter (List.mem_of_getLast? last))
    have event := trace.2.2.2.2.2.2.2.2.2.2 (before, .received r) (by
      rw [List.append_assoc]; exact mem_withPrefix_split _ _ _)
    have early : phase a before = .start := by
      have := isStartPhase_prefix (p := before) (q := .received r :: after) (by rw [← phase_eq_start_iff a, start]; rfl)
      rw [← phase_eq_start_iff a] at this
      exact beq_iff_eq.mp this
    have action := (event.2.2.2.2.2.2 : RecvOk net (cfgOf secret) a before r).action
    simp only [ActionOk, early] at action
    grind
  · rfl

/-- **A record that sent a SYN held its pair before the SYN or after it.** -/
theorem holds_of_syn (reads : HostReads cfgOf secret tolPpm tcpEndpointConfig log cs cookies) {i : Nat}
    {x : Tagged Message} (at_ : log[i]? = some (.conn nm x)) {tx : Tx} {more : SendMore}
    (sent : x.ev = .entry (.sent tx more)) (syn : tx.seg.isSyn = true) {pair : Lookup.Pair Address}
    (ends : x.pair = some pair) :
    pair ∈ (recordAt cs (log.take i) nm).tcbs ∨ pair ∈ (recordAt cs (log.take (i + 1)) nm).tcbs := by
  have record := reads.1 nm (mem_names_of_conn_mem (List.mem_of_getElem? at_))
  have next : log.take (i + 1) = log.take i ++ [.conn nm x] := by rw [List.take_add_one, at_]; rfl
  have more_ : subLog nm (log.take (i + 1)) = subLog nm (log.take i) ++ [x] := by
    rw [next, Uniq.subLog_append]; simp [subLog]
  have place : (subLog nm log)[(subLog nm (log.take i)).length]? = some x := by
    conv_lhs => rw [← List.take_append_drop (i + 1) log, Uniq.subLog_append, more_]
    simp
  have own : ((cs nm).map fun z => z.own).flatten[(subLog nm (log.take i)).length]? =
      some (.entry (.sent tx more)) := by
    rw [← record.ownEvents, List.getElem?_map, place, Option.map_some, sent]
  obtain ⟨before, c, after, j, split, count, at_j, inc⟩ := split_at own
  obtain ⟨d, inc', tag⟩ := record.tagAt place
  cases inc.symm.trans inc'
  obtain rfl : c.pair = pair := Option.some.inj ((tag.2.1 (by rw [sent]; rfl)).symm.trans ends)
  obtain ⟨net, -, -, trace⟩ := record.2.2.2.2.2.2.2.2 c (List.mem_of_getElem? (i := before.length) (by simp [split]))
  have small := (List.getElem?_eq_some_iff.mp at_j).1
  -- The connection log up to the SYN, and with it.
  have up : c.own.take (j + 1) = c.own.take j ++ [.entry (.sent tx more)] := by rw [List.take_add_one, at_j]; rfl
  obtain ⟨was, isWas⟩ : ∃ was, was = proj (entries (c.carried ++ c.own.take j)) := ⟨_, rfl⟩
  have isNow : proj (entries (c.carried ++ c.own.take (j + 1))) = was ++ [.sent tx] := by
    rw [up, ← List.append_assoc, Uniq.entries_append, Uniq.proj_append, ← isWas]; rfl
  have whole : proj (entries c.log) = was ++ .sent tx :: proj (entries (c.own.drop (j + 1))) := by
    rw [show c.log = (c.carried ++ c.own.take (j + 1)) ++ c.own.drop (j + 1) by
      rw [List.append_assoc, List.take_append_drop]; rfl, Uniq.entries_append, Uniq.proj_append, isNow]
    simp
  have valid := trace.2.2.2.2.1
  rw [whole] at valid
  have going := Uniq.ended_prefix_false valid (List.cons_ne_nil _ _)
  by_cases start : phase c.agreed was = .start
  · right
    have live : ended (was ++ [.sent tx]) = false := by
      rw [Uniq.ended_snoc, going, calm_at_start valid start]; rfl
    have begun : phase c.agreed (was ++ [.sent tx]) ≠ .start := fun is => by
      have := phase_eq_start_iff c.agreed (was ++ [.sent tx])
      simp [is, isStartPhase, ourSyns, txs, Event.tx?, syn] at this
    rw [holds_of_begun record.2.1 split small (by rw [more_, List.length_append, count]; rfl) (isNow ▸ live) (isNow ▸ begun)]
    exact List.mem_singleton_self _
  · left
    rw [holds_of_begun record.2.1 split small.le count (isWas ▸ going) (isWas ▸ start)]
    exact List.mem_singleton_self _

#print axioms holds_of_syn

end TcpLayerTopJoin
