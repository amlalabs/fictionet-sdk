import TcpLayer.Lemmas.HandshakeStays.Ack
import TcpLayer.Lemmas.Late.LogBefore
import TcpLayer.Lemmas.ReceiveGives.BeforeOpen
import TcpLayer.Lemmas.ReceiveGives.LastLog

/-! # A connection that another reading saw open before

`xs` reads a record's events `tl₁` and `ys` reads `tl₁ ++ tl₂`. A connection open in `xs` is the last one of `ys`: an open
connection does not go back to LISTEN, so no later one of the record has an OPEN (`current_of_open`). By the end of `tl₁`
it has at least the entries that `xs` counts to it, where these are its first (`seen_before`). -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.HostCalls.Uniq
open TcpLayerReceiveGives TcpLayerHandshakeStays

set_option autoImplicit false

namespace TcpLayerLate

variable {Secret M : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl tl₁ tl₂ : List (Tagged M)} {xs ys zs : List (Inc M)}
  {s s₁ s₂ : Inc M → Nat → List (Option Bool)} {h h₁ h₂ : Inc M → Bool} {c c₀ : Inc M}

/-- A connection whose user sent text has its OPEN. -/
theorem open_of_text (reads : RecReads cfgOf secret tolPpm cfg tl zs s h) (stays : Stays tl) (member : c ∈ zs)
    (text : sendStream (entries c.log) ≠ []) : (entries c.log).any Entry.openCall = true := by
  by_contra none_
  refine text (sendStream_nil fun t d u p sent => none_ ?_)
  obtain ⟨before, after, split⟩ := List.append_of_mem sent
  obtain ⟨_, _, _, trace⟩ := reads.2.2.2.2.2.2.2.2 c member
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
  obtain ⟨live, -⟩ := trace.user_calls_state (before, .user t (.send d u p)) (by
    rw [split]; exact mem_prefixes_split _ _ _)
  simp only [connectionLive, (log_told reads stays k c at_).1, Bool.false_and, Bool.or_false, Bool.and_eq_true] at live
  rw [split, List.any_append, live.1, Bool.true_or]

theorem current_of_open (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) ys s₂ h₂) (stays : Stays (tl₁ ++ tl₂))
    (openFirst : OpenFirst (tl₁ ++ tl₂)) (passiveFirst : PassiveFirst (tl₁ ++ tl₂)) (last : ys.getLast? = some c)
    (live : ended c.proto = false) (opens : (entries c.log).any Entry.openCall = true) (member : c₀ ∈ xs) {a : Agreed}
    (open_ : established a c₀.proto = true) :
    ∃ before, current ys tl₁.length = some (c, before) ∧ proj (entries before) ≠ [] := by
  -- The arrival that opened the connection is among the first events.
  obtain ⟨x, listed, takes⟩ := ack_of_established open_
  obtain ⟨e, inLog, event⟩ := List.mem_filterMap.mp listed
  obtain ⟨v, inside, of_⟩ := mem_entries.mp inLog
  obtain ⟨k, at₀⟩ := List.mem_iff_getElem?.mp member
  have told := (log_told one stays.front k c₀ at₀).2 v inside
  have shows {l : List (Ev M)} (inside : v ∈ l) : .received x ∈ proj (entries l) :=
    List.mem_filterMap.mpr ⟨e, mem_entries.mpr ⟨v, inside, of_⟩, event⟩
  have isLast := last
  obtain ⟨front, rfl⟩ := List.getLast?_eq_some_iff.mp last
  -- No connection before the last one took it.
  have later : v ∉ (front.map fun z => z.own).flatten := fun early => by
    obtain ⟨_, ofZ, own⟩ := List.mem_flatten.mp early
    obtain ⟨z, before, rfl⟩ := List.mem_map.mp ofZ
    obtain ⟨_, _, _, trace⟩ := two.2.2.2.2.2.2.2.2 z (List.mem_append_left _ before)
    have synced := synchronized_of_ack trace.events_ok (shows (List.mem_append_right _ own)) takes
    obtain rfl := is_last two openFirst passiveFirst stays isLast (fun _ => opens) (List.mem_append_left _ before)
      fun _ next => unsynchronized_of_listens trace.valid_trace next synced
    exact Bool.false_ne_true (live.symm.trans (ended_of_mem_init_linked front z two.2.1 z before))
  have own := congrArg (List.take tl₁.length) two.2.2.2.2.2.1
  rw [List.map_append, List.take_left' (List.length_map _), List.map_append, List.flatten_append, List.take_append] at own
  rw [own] at told
  have mine := (List.mem_append.mp told).resolve_left fun early => later (List.mem_of_mem_take early)
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil] at mine
  obtain ⟨i, long⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_sub_pos (Nat.pos_of_ne_zero fun none_ => by
    rw [none_] at mine; cases mine)))
  rw [long, Nat.add_sub_cancel_left] at mine
  exact ⟨_, by rw [long]; exact current_in_last front c i, fun none_ =>
    List.not_mem_nil (none_ ▸ shows (List.mem_append_right _ mine))⟩

/-- Two fronts with the same events, each with `tail` after it, begin one log. Where the tail has an event, the first is
no longer than the second. -/
private theorem front_le_of_tail {front₁ front₂ tail whole : List (Entry M)} (one : front₁ ++ tail <+: whole)
    (two : front₂ ++ tail <+: whole) (same : proj front₁ = proj front₂) (some_ : proj tail ≠ []) :
    front₁.length ≤ front₂.length := by
  by_contra less
  obtain ⟨v, events⟩ := List.exists_cons_of_ne_nil some_
  obtain ⟨rest, events⟩ := events
  obtain ⟨q, x, r, rfl, quiet, event, -⟩ := List.filterMap_eq_cons_iff.mp events
  have none_ : proj q = [] := List.filterMap_eq_nil_iff.mpr quiet
  obtain ⟨more, is⟩ : front₂ ++ q ++ [x] <+: front₁ ++ q := by
    refine List.prefix_of_prefix_length_le (l₃ := whole) (.trans ⟨r, by simp⟩ two) (.trans ⟨x :: r, by simp⟩ one) ?_
    simp only [List.length_append, List.length_singleton]
    omega
  have size := congrArg (fun log => (proj log).length) is
  have one_ : proj [x] = [v] := List.filterMap_cons_some event
  simp only [SendStream.proj_append, one_, same, none_, List.length_append, List.length_singleton, List.length_nil] at size
  omega

theorem seen_before (one : RecReads cfgOf secret tolPpm cfg tl₁ xs s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl₁ ++ tl₂) ys s₂ h₂) (stays : Stays (tl₁ ++ tl₂))
    (clean₁ : AllListenStartClean xs) (clean : AllListenStartClean ys)
    (openFirst₁ : OpenFirst tl₁) (openFirst : OpenFirst (tl₁ ++ tl₂))
    (passiveFirst₁ : PassiveFirst tl₁) (passiveFirst : PassiveFirst (tl₁ ++ tl₂))
    (noPassiveIcmp₁ : ActiveNoPassiveIcmp tl₁) (noPassiveIcmp : ActiveNoPassiveIcmp (tl₁ ++ tl₂))
    (timer₁ : TimerOpen tl₁) (timer : TimerOpen (tl₁ ++ tl₂))
    (last₀ : xs.getLast? = some c₀) (last : ys.getLast? = some c) (live : ended c.proto = false)
    (text : sendStream (entries c.log) ≠ []) {a : Agreed} (open_ : established a c₀.proto = true)
    (first : entries c₀.log <+: entries c.log) :
    ∃ before, current ys tl₁.length = some (c, before) ∧ (entries c₀.log).length ≤ (entries before).length := by
  obtain ⟨before, now_, some_⟩ := current_of_open one two stays openFirst passiveFirst last live
    (open_of_text two stays (List.mem_of_getLast? last) text) (List.mem_of_getLast? last₀) open_
  have reopen : AllReopenClean xs := fun z member y m ⟨again, _⟩ => by
    obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
    have fresh := (log_told one stays.front k z at_).1
    rw [again] at fresh; cases fresh
  obtain ⟨_, is, same, -, size⟩ := events_before one two stays reopen clean₁ clean last live now_ some_
  obtain rfl := Option.some.inj (last₀.symm.trans is)
  obtain ⟨front₁, front₂, tail, log₀, rfl, ⟨is₁, -⟩, -, -⟩ := log_before one two stays.front stays reopen clean₁ clean
    openFirst₁ openFirst passiveFirst₁ passiveFirst noPassiveIcmp₁ noPassiveIcmp timer₁ timer last₀ last size live now_
  obtain ⟨-, rest, whole⟩ := current_mem _ _ _ _ now_
  have there : entries front₂ ++ entries tail <+: entries c.log :=
    ⟨entries rest, by rw [← entries_append, ← entries_append, whole]⟩
  unfold Conn.proto at same open_
  rw [log₀, entries_append, proj_append] at same open_
  rw [entries_append, proj_append] at same
  rw [log₀, entries_append] at first ⊢
  refine ⟨_, now_, ?_⟩
  rw [entries_append, List.length_append, List.length_append]
  refine Nat.add_le_add_right (front_le_of_tail first there (List.append_cancel_right same) fun none_ => ?_) _
  have shut := (Unsent.of_front is₁ (entries front₁).length).established (a := a)
  rw [List.take_length] at shut
  rw [none_, List.append_nil, shut] at open_
  cases open_

end TcpLayerLate
