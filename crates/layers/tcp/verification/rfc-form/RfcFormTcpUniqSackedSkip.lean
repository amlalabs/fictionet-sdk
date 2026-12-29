import RfcFormTcpUniqPlaces
import RfcFormTcpCalls.SackedSkip

/-! # Reported text is not sent again, on every reading

If in one reading of a record's log no connection sends text again that it holds as reported
(`SackedSkipOk`), then none does in any reading of it, nor of a log that grows by events that send no text
(`sackedSkipOk_of_reads`). The readings cut the log at the same protocol events (`recReads_event_back`),
and what a connection log takes from the log before it reports nothing. -/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

variable {Message : Type} {places : Nat}

/-- Before this side's <SYN> no text is reported. -/
theorem sackedRuns_of_no_syn {a : Agreed} {tr : List (Entry Message)} (unopened : ourSyns (proj tr) = []) :
    sackedRuns places a tr = [] := by
  induction tr using List.reverseRecOn with
  | nil => rfl
  | append_singleton tr e ih =>
    rw [proj_append, ourSyns_append, List.append_eq_nil_iff] at unopened
    have none_ (r : Rx) : validSackBlocks a tr r = [] := by
      simp [validSackBlocks, sackAgreed, unopened.1]
    rw [sackedRuns_snoc, ih unopened.1]
    cases e <;> simp [sackRunsStep, none_]

private theorem sackAgreed_protoRel {p₁ p₂ : List Event} (rel : ProtoRel p₁ p₂) :
    sackAgreed p₁ = sackAgreed p₂ := by
  have theirs := congrArg (fun s => s.any (·.hasSackPermitted)) (peerSyn_seg_protoRel rel)
  simp only [Option.any_map] at theirs
  unfold sackAgreed
  rw [ourSyns_protoRel rel]
  exact congrArg _ theirs

/-- The runs held read the same after the same entries. -/
private theorem sackedRuns_after {a₁ a₂ : Agreed} {h₁ h₂ : List (Entry Message)}
    (rel : ProtoRel (proj h₁) (proj h₂)) (unopened : ourSyns (proj h₁) = []) (w : List (Entry Message)) :
    sackedRuns places a₁ (h₁ ++ w) = sackedRuns places a₂ (h₂ ++ w) := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [List.append_nil, List.append_nil, sackedRuns_of_no_syn unopened,
      sackedRuns_of_no_syn (by rw [← ourSyns_protoRel rel]; exact unopened)]
  | append_singleton w e ih =>
    have before : ProtoRel (proj (h₁ ++ w)) (proj (h₂ ++ w)) := by
      rw [proj_append, proj_append]
      exact rel.append _
    have una (r : Rx) := (sndState_core_eq a₁ a₂ (before.append [.received r])).2.1
    have nxt := (sndState_core_eq a₁ a₂ before).2.2.1
    rw [← List.append_assoc, ← List.append_assoc, sackedRuns_snoc, sackedRuns_snoc, ih]
    cases e <;> simp only [sackRunsStep, validSackBlocks, sackAgreed_protoRel before, una, nxt]

/-- An entry of a connection log is one of its events. -/
private theorem split_at_entry {l : List (Ev Message)} {w post : List (Entry Message)} {e : Entry Message}
    (at_ : entries l = w ++ e :: post) : ∃ q ev r, l = q ++ ev :: r ∧ entries q = w ∧ entries [ev] = [e] := by
  induction l generalizing w with
  | nil => simp [entries] at at_
  | cons ev l ih =>
    have split : entries [ev] ++ entries l = w ++ e :: post := by rw [← entries_append]; exact at_
    have joined (q : List (Ev Message)) : entries (ev :: q) = entries [ev] ++ entries q := entries_append [ev] q
    have few : entries [ev] = [] ∨ ∃ x, entries [ev] = [x] := by cases ev <;> simp [entries]
    rcases few with none_ | ⟨x, one⟩
    · rw [none_, List.nil_append] at split
      obtain ⟨q, ev', r, rfl, rfl, sent⟩ := ih split
      exact ⟨ev :: q, ev', r, rfl, by rw [joined, none_, List.nil_append], sent⟩
    · rw [one] at split
      cases w with
      | nil =>
        obtain ⟨rfl, _⟩ := List.cons.inj split
        exact ⟨[], ev, l, rfl, rfl, one⟩
      | cons _ w =>
        obtain ⟨rfl, later⟩ := List.cons.inj split
        obtain ⟨q, ev', r, rfl, rfl, sent⟩ := ih later
        exact ⟨ev :: q, ev', r, rfl, by rw [joined, one]; rfl, sent⟩

/-- How many protocol events there are. -/
private abbrev events (l : List (Ev Message)) : Nat := (proj (entries l)).length

private theorem events_append (l m : List (Ev Message)) : events (l ++ m) = events l + events m := by
  rw [events, entries_append, proj_append, List.length_append]

/-- An event of the whole log is one of a connection log's own. -/
private theorem split_own {xs : List (Inc Message)} {l r : List (Ev Message)} {e : Ev Message}
    (at_ : (xs.map fun c => c.own).flatten = l ++ e :: r) :
    ∃ init c tail q z, xs = init ++ c :: tail ∧ c.own = q ++ e :: z ∧
      l = (init.map fun c => c.own).flatten ++ q := by
  induction xs generalizing l with
  | nil => simp at at_
  | cons c xs ih =>
    rw [List.map_cons, List.flatten_cons] at at_
    rcases List.append_eq_append_iff.mp at_ with ⟨w, rfl, later⟩ | ⟨w, own, later⟩
    · obtain ⟨init, d, tail, q, z, rfl, own, rfl⟩ := ih later
      exact ⟨c :: init, d, tail, q, z, rfl, own, by simp⟩
    · cases w with
      | nil =>
        obtain ⟨init, d, tail, q, z, rfl, own', none_⟩ := ih (l := []) later.symm
        obtain ⟨before, rfl⟩ := List.append_eq_nil_iff.mp none_.symm
        exact ⟨c :: init, d, tail, [], z, rfl, own', by simp [before, own]⟩
      | cons _ w =>
        obtain ⟨rfl, _⟩ := List.cons.inj later
        exact ⟨[], c, xs, l, w, rfl, own, rfl⟩

section Readings

variable {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
  {cfg : EndpointConfig} {tl more : List (Tagged Message)} {xs₁ xs₂ : List (Inc Message)}
  {s₁ s₂ : Inc Message → Nat → List (Option Bool)} {h₁ h₂ : Inc Message → Bool}

/-- The connection logs before one with events of its own have as many in the longer log's reading, and
that one goes on there. -/
private theorem places_forward (one : RecReads cfgOf secret tolPpm cfg tl xs₁ s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl ++ more) xs₂ s₂ h₂) (reopens : AllReopenClean xs₁)
    (listens : AllListenStartClean xs₁) {init tail : List (Inc Message)} {c₁ : Inc Message}
    (cut : xs₁ = init ++ c₁ :: tail) (own : pevs c₁ ≠ []) :
    ∃ init₂ c₂ tail₂, xs₂ = init₂ ++ c₂ :: tail₂ ∧ init₂.length = init.length ∧
      events (init₂.map fun c => c.own).flatten = events (init.map fun c => c.own).flatten ∧
      ProtoRel (proj (entries c₁.carried)) (proj (entries c₂.carried)) ∧
      events c₁.own ≤ events c₂.own := by
  have align := recReads_proto_align_at one two reopens listens
  have flat (xs : List (Inc Message)) : events (xs.map fun c => c.own).flatten =
      (xs.map pevs).flatten.length := congrArg List.length (proj_entries_flatten xs)
  have over : ∀ d ∈ init, ended d.proto = true := by
    have linked := one.2.1
    rw [cut] at linked
    rcases List.eq_nil_or_concat tail with rfl | ⟨rest, z, rfl⟩
    · exact ended_of_mem_init_linked init c₁ linked
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at linked
      exact fun d member => ended_of_mem_init_linked _ z linked d (List.mem_append_left _ member)
  rcases align init.length c₁ (by rw [cut]; simp) with none_ | ⟨c₂, tail₂, dropped, -, closed, live⟩
  · rw [proto_eq_carried_append_pevs, List.append_eq_nil_iff] at none_
    exact absurd none_.2 own
  have within : init.length < xs₂.length := by
    have := congrArg List.length dropped
    simp only [List.length_drop, List.length_cons] at this
    omega
  have same : (xs₂.take init.length).map pevs = init.map pevs := by
    refine List.ext_getElem? fun i => ?_
    rcases Nat.lt_or_ge i init.length with below | above
    · have at_ : xs₁[i]? = some init[i] := by
        rw [cut, List.getElem?_append_left below, List.getElem?_eq_getElem below]
      have ends := over init[i] (List.getElem_mem below)
      rcases align i init[i] at_ with none_ | ⟨d, _, dropped, -, closed, -⟩
      · rw [none_] at ends
        cases ends
      · have atd : xs₂[i]? = some d := by
          rw [← List.head?_drop, dropped]
          rfl
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_take_of_lt below, atd,
          List.getElem?_eq_getElem below]
        exact congrArg some (closed ends).2
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simpa using above)]
  obtain ⟨p₂, ext, rel, log, grown⟩ : ∃ p₂ ext, ProtoRel c₁.proto p₂ ∧ c₂.proto = p₂ ++ ext ∧
      pevs c₂ = pevs c₁ ++ ext := by
    cases ends : ended c₁.proto with
    | true => exact ⟨c₂.proto, [], (closed ends).1, by simp, by simp [(closed ends).2]⟩
    | false =>
      obtain ⟨p₂, ext, rel, log, grown, -⟩ := live ends
      exact ⟨p₂, ext, rel, log, grown⟩
  refine ⟨xs₂.take init.length, c₂, tail₂, by rw [← dropped, List.take_append_drop], by simp; omega,
    by rw [flat, flat, same], ?_, by
      have := congrArg List.length grown
      rw [List.length_append] at this
      exact Nat.le.intro this.symm⟩
  rw [proto_eq_carried_append_pevs, grown, ← List.append_assoc] at log
  rw [← List.append_cancel_right log, proto_eq_carried_append_pevs] at rel
  have lengths := rel.length
  rw [List.length_append, List.length_append] at lengths
  have carried := rel.take (proj (entries c₁.carried)).length
  rwa [List.take_left, List.take_left' (by omega)] at carried

/-- An event of the protocol log stands in the same connection log of every reading of the log or of a
longer one, after the same entries, but for entries that are no protocol events before the log's first. -/
theorem recReads_event_back (one : RecReads cfgOf secret tolPpm cfg tl xs₁ s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl ++ more) xs₂ s₂ h₂) (reopens : AllReopenClean xs₁)
    (listens : AllListenStartClean xs₁) {init tail : List (Inc Message)} {c₂ : Inc Message}
    (cut : xs₂ = init ++ c₂ :: tail) {q r : List (Ev Message)} {e : Ev Message} (own : c₂.own = q ++ e :: r)
    (event : 0 < events [e]) (inside : ((init.map fun c => c.own).flatten ++ q).length < tl.length) :
    ∃ c₁ ∈ xs₁, ProtoRel (proj (entries c₁.carried)) (proj (entries c₂.carried)) ∧
      ∃ n₁ n₂ w r₁, c₁.own = n₁ ++ w ++ e :: r₁ ∧ q = n₂ ++ w ∧
        proj (entries n₁) = [] ∧ proj (entries n₂) = [] := by
  have headed (b : List (Ev Message)) : events (e :: b) = events [e] + events b := events_append [e] b
  have whole := two.2.2.2.2.2.1
  rw [cut, List.map_append, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons, own,
    List.append_assoc, List.cons_append, ← List.append_assoc] at whole
  obtain ⟨z, found⟩ : ∃ z, tl.map Tagged.ev = ((init.map fun c => c.own).flatten ++ q) ++ e :: z := by
    rcases List.append_eq_append_iff.mp whole with ⟨w, longer, _⟩ | ⟨w, first, rest⟩
    · have := congrArg List.length longer
      simp only [List.length_append, List.length_map] at this inside
      omega
    · cases w with
      | nil =>
        have := congrArg List.length first
        simp only [List.length_append, List.length_map, List.length_nil] at this inside
        omega
      | cons _ w =>
        obtain ⟨rfl, _⟩ := List.cons.inj rest
        exact ⟨w, first⟩
  obtain ⟨init₁, c₁, tail₁, q₁, r₁, cut₁, own₁, before⟩ := split_own (one.2.2.2.2.2.1.symm.trans found)
  have total := congrArg events before
  have some₁ : events c₁.own = events q₁ + (events [e] + events r₁) := by rw [own₁, events_append, headed]
  have some₂ : events c₂.own = events q + (events [e] + events r) := by rw [own, events_append, headed]
  obtain ⟨initD, d, tailD, cutD, len, same, rel, grows⟩ := places_forward one two reopens listens cut₁
    fun none_ => by
      have : events c₁.own = 0 := congrArg List.length none_
      omega
  rw [events_append, events_append] at total
  have flat (w rest : List (Inc Message)) (c : Inc Message) :
      events ((w ++ c :: rest).map fun c => c.own).flatten =
        events (w.map fun c => c.own).flatten + (events c.own + events (rest.map fun c => c.own).flatten) := by
    simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, events_append]
  have placed : init = initD ∧ c₂ = d := by
    rcases List.append_eq_append_iff.mp (cut.symm.trans cutD) with ⟨w, rfl, rest⟩ | ⟨w, rfl, rest⟩
    · cases w with
      | nil => exact ⟨by simp, (List.cons.inj rest).1⟩
      | cons _ w =>
        obtain ⟨rfl, _⟩ := List.cons.inj rest
        rw [flat] at same
        omega
    · cases w with
      | nil => exact ⟨by simp, (List.cons.inj rest).1.symm⟩
      | cons _ w =>
        obtain ⟨rfl, _⟩ := List.cons.inj rest
        rw [flat] at total
        omega
  obtain ⟨rfl, rfl⟩ := placed
  refine ⟨c₁, by rw [cut₁]; simp, rel, ?_⟩
  rcases List.append_eq_append_iff.mp before with ⟨n, longer, ends⟩ | ⟨n, longer, ends⟩
  · rw [longer, events_append] at same
    exact ⟨[], n, q₁, r₁, own₁, ends, rfl, List.eq_nil_of_length_eq_zero (by change events n = 0; omega)⟩
  · rw [longer, events_append] at same
    exact ⟨n, [], q, r₁, by rw [own₁, ends], rfl, List.eq_nil_of_length_eq_zero (by change events n = 0; omega),
      rfl⟩

/-- If what comes after `tl` sends no text, the text sent comes in `tl`. -/
private theorem text_inside (two : RecReads cfgOf secret tolPpm cfg (tl ++ more) xs₂ s₂ h₂)
    (quiet : (entries (more.map Tagged.ev)).any Entry.sendsText = false) {init tail : List (Inc Message)}
    {c : Inc Message} (cut : xs₂ = init ++ c :: tail) {q r : List (Ev Message)} {ev : Ev Message}
    (own : c.own = q ++ ev :: r) {x : Tx} {m : SendMore} (sent : entries [ev] = [.sent x m])
    (text : x.seg.data ≠ []) : ((init.map fun c => c.own).flatten ++ q).length < tl.length := by
  by_contra beyond
  have whole := two.2.2.2.2.2.1
  rw [cut, List.map_append, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons, own,
    List.append_assoc, List.cons_append, ← List.append_assoc] at whole
  have found : ev ∈ more.map Tagged.ev := by
    have later := congrArg (List.drop tl.length) whole
    rw [List.drop_left' (by simp), List.drop_append_of_le_length (by omega)] at later
    rw [later]
    simp
  obtain ⟨a, b, split⟩ := List.append_of_mem found
  rw [split, ← List.singleton_append, entries_append, entries_append, sent] at quiet
  simp [Entry.sendsText, text] at quiet

/-- Only the text among a connection log's own events has anything to show. -/
private theorem sackedSkipOk_of_own (reads : RecReads cfgOf secret tolPpm cfg tl xs₂ s₂ h₂)
    {c : Inc Message} (member : c ∈ xs₂)
    (skips : ∀ q ev r x m, c.own = q ++ ev :: r → entries [ev] = [.sent x m] → x.seg.data ≠ [] →
      SackedSkipAtSend places c.agreed (entries (c.carried ++ q)) x) :
    SackedSkipOk places c.agreed (entries c.log) := by
  rw [sackedSkipOk_iff]
  intro pre x m post log
  have unopened := no_own_syn_carried reads member
  rw [Conn.log, entries_append] at log
  rcases List.append_eq_append_iff.mp log with ⟨w, rfl, own⟩ | ⟨w, before, -⟩
  · obtain ⟨q, ev, r, at_, rfl, sent⟩ := split_at_entry own
    by_cases text : x.seg.data = []
    · exact .of_no_text text
    · rw [← entries_append]
      exact skips q ev r x m at_ sent text
  · rw [before, proj_append, ourSyns_append, List.append_eq_nil_iff] at unopened
    intro run held
    rw [sackedRuns_of_no_syn unopened.1] at held
    cases held

/-- In a log that sends no text no connection sends reported text again. -/
theorem sackedSkipOk_of_no_text (reads : RecReads cfgOf secret tolPpm cfg tl xs₂ s₂ h₂)
    (quiet : (entries (tl.map Tagged.ev)).any Entry.sendsText = false) :
    ∀ c ∈ xs₂, SackedSkipOk places c.agreed (entries c.log) := by
  intro c member
  obtain ⟨init, tail, cut⟩ := List.append_of_mem member
  refine sackedSkipOk_of_own reads member fun q ev r x m own sent text => ?_
  cases text_inside (tl := []) reads quiet cut own sent text

/-- If no connection of one reading of a log sends reported text again, none of another reading does, nor
of a reading of the log grown by events that send no text. -/
theorem sackedSkipOk_of_reads (one : RecReads cfgOf secret tolPpm cfg tl xs₁ s₁ h₁)
    (two : RecReads cfgOf secret tolPpm cfg (tl ++ more) xs₂ s₂ h₂) (reopens : AllReopenClean xs₁)
    (listens : AllListenStartClean xs₁) (quiet : (entries (more.map Tagged.ev)).any Entry.sendsText = false)
    (skips : ∀ c ∈ xs₁, SackedSkipOk places c.agreed (entries c.log)) :
    ∀ c ∈ xs₂, SackedSkipOk places c.agreed (entries c.log) := by
  intro c member
  obtain ⟨init, tail, cut⟩ := List.append_of_mem member
  refine sackedSkipOk_of_own two member fun q ev r x m own sent text => ?_
  obtain ⟨c₁, member₁, rel, n₁, n₂, w, r₁, own₁, rfl, none₁, none₂⟩ :=
    recReads_event_back one two reopens listens cut own (by rw [events, sent]; exact Nat.one_pos)
      (text_inside two quiet cut own sent text)
  have skip := sackedSkipOk_iff.mp (skips c₁ member₁) (entries (c₁.carried ++ n₁) ++ entries w) x m
    (entries r₁) (by
      have rest : entries (ev :: r₁) = .sent x m :: entries r₁ := by
        rw [← List.singleton_append, entries_append, sent, List.singleton_append]
      simp only [Conn.log, own₁, entries_append, rest, List.append_assoc])
  have same := sackedRuns_after (places := places) (a₁ := c₁.agreed) (a₂ := c.agreed)
    (h₁ := entries (c₁.carried ++ n₁)) (h₂ := entries (c.carried ++ n₂))
    (by rwa [entries_append, entries_append, proj_append, proj_append, none₁, none₂, List.append_nil,
      List.append_nil]) (by
      rw [entries_append, proj_append, none₁, List.append_nil]
      exact no_own_syn_carried one member₁) (entries w)
  unfold SackedSkipAtSend at skip ⊢
  rwa [same, ← entries_append, List.append_assoc] at skip

end Readings

end Uniq
end HostCalls
end TcpProtoSpec
