import Dns.Spec.Resolver
import DnsEngine.Effect.Lib.Search
import DnsEngine.Lemmas.Resolver.Endpoint

/-! # Which server a lookup asks next -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

/-- The server did not fail and was asked fewer than `sends` times on this way. -/
def askable (tcp : Bool) (sends : U32) (s : lookup.ServerRow) : Bool :=
  !s.removed && decide ((if tcp then s.tcp_sends else s.udp_sends) < sends)

/-- The endpoints of these servers. -/
def endpoints (servers : List lookup.ServerRow) : List Dns.Endpoint :=
  servers.map fun s => epOf(s.remote)

/-- `s` at place `k` may be the next server a lookup asks: of those that may be asked
the one that cut its reply short, or else one that RFC 1035 7.2 recommends. -/
def Next (row : lookup.LookupRow) (servers : List lookup.ServerRow) (sends : U32)
    (k : Usize) (s : lookup.ServerRow) : Prop :=
  let slist := servers.filter (askable row.tcp sends)
  servers[k.val]? = some s ∧ s ∈ slist ∧
  match row.preferred with
  | some place => k = place
  | none => Dns.Resolver.NextAddressRecommended (endpoints slist)
      (endpoints (servers.filter (·.tried))) epOf(s.remote)

theorem eligible_eq (s : lookup.ServerRow) (tcp : Bool) (sends : U32) :
    lookup.eligible s tcp sends = ok (askable tcp sends s) := by
  cases tcp <;> cases removed : s.removed <;> simp [lookup.eligible, askable, removed]

/-- `round_over`: every server that may be asked was asked in this round. -/
theorem round_ok (servers : Slice lookup.ServerRow) (tcp : Bool) (sends : U32) :
    ∃ over, lookup.round_over servers tcp sends = ok over ∧
      (over = true ↔ ∀ s ∈ servers.val.filter (askable tcp sends), s.tried = true) := by
  obtain ⟨r, answer, found⟩ := search (n := Slice.len servers)
    (fits := fun j => ∃ s, servers.val[j]? = some s ∧ askable tcp sends s = true ∧ s.tried = false)
    (hit := fun _ => false) (miss := true) (loop := lookup.round_over_loop servers tcp sends)
    (turn := fun i below => by
      have below : i.val < servers.val.length := by simpa using below
      rw [lookup.round_over_loop.eq_def]
      by_cases ask : askable tcp sends servers.val[i.val] = true <;>
        cases tried : servers.val[i.val].tried <;>
        simp [show i < Slice.len servers by simpa using below, index_eq servers i below,
          eligible_eq, List.getElem?_eq_getElem below, ask, tried])
    (stop := fun i past => by
      rw [lookup.round_over_loop.eq_def]
      simp [show ¬ i < Slice.len servers by simpa using past]) 0#usize
  refine ⟨r, answer, ?_⟩
  simp only [List.mem_filter]
  rcases found with ⟨k, _, _, ⟨s, at_, ask, fresh⟩, _, rfl⟩ | ⟨none_, rfl⟩
  · refine iff_of_false Bool.false_ne_true fun all => ?_
    rw [all s ⟨List.mem_of_getElem? at_, ask⟩] at fresh
    cases fresh
  · refine iff_of_true rfl fun s ⟨mem, ask⟩ => ?_
    obtain ⟨j, lt, is⟩ := List.getElem_of_mem mem
    by_contra fresh
    exact none_ j (by simp) (by simpa using lt) ⟨s, by simp [lt, is], ask, by simpa using fresh⟩

/-- When no two servers have one endpoint, the endpoints tell which were asked. -/
private theorem tried_iff {servers : List lookup.ServerRow} (apart : (endpoints servers).Nodup)
    {s : lookup.ServerRow} (mem : s ∈ servers) :
    epOf(s.remote) ∈ endpoints (servers.filter (·.tried)) ↔ s.tried = true := by
  refine ⟨fun held => ?_, fun tried => List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, tried⟩)⟩
  obtain ⟨other, held, same⟩ := List.mem_map.mp held
  obtain ⟨held, tried⟩ := List.mem_filter.mp held
  exact List.inj_on_of_nodup_map apart held mem same ▸ tried

/-- `Next` in the words of the table: the server that is asked first, or one whose turn it is in
this round, or in the next one when this one is over. -/
theorem next_iff {row : lookup.LookupRow} {servers : List lookup.ServerRow} {sends : U32}
    (apart : (endpoints servers).Nodup) {k : Usize} {s : lookup.ServerRow} :
    Next row servers sends k s ↔ servers[k.val]? = some s ∧ askable row.tcp sends s = true ∧
      match row.preferred with
      | some place => k = place
      | none => s.tried = true →
          ∀ s' ∈ servers, askable row.tcp sends s' = true → s'.tried = true := by
  refine and_congr_right fun at_ => ?_
  have mem := List.mem_of_getElem? at_
  simp only [List.mem_filter, mem, true_and]
  refine and_congr_right fun ask => ?_
  cases row.preferred with
  | some => rfl
  | none =>
    have here : epOf(s.remote) ∈ endpoints (servers.filter (askable row.tcp sends)) :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨mem, ask⟩)
    have every : (∀ e ∈ endpoints (servers.filter (askable row.tcp sends)),
        e ∈ endpoints (servers.filter (·.tried))) ↔
        ∀ s' ∈ servers, askable row.tcp sends s' = true → s'.tried = true := by
      rw [endpoints, List.forall_mem_map]
      simp only [List.mem_filter, and_imp]
      exact forall₂_congr fun s held => imp_congr_right fun _ => tried_iff apart held
    simp only [Dns.Resolver.NextAddressRecommended, here, true_and, tried_iff apart mem, every]
    exact ⟨fun h tried => h.resolve_left (absurd tried), fun h => or_iff_not_imp_left.2 fun no =>
      h (not_not.1 no)⟩

variable (row : lookup.LookupRow) (servers : Slice lookup.ServerRow) (sends : U32)

private theorem is_next_ok (apart : (endpoints servers.val).Nodup) {over : Bool}
    (round : over = true ↔ ∀ s ∈ servers.val.filter (askable row.tcp sends), s.tried = true)
    (k : Usize) (inside : k.val < servers.val.length) :
    ∃ r, lookup.is_next row servers k sends over = ok r ∧
      (r = true ↔ ∃ s, Next row servers.val sends k s) := by
  have at_ := List.getElem?_eq_getElem inside
  have one : (∃ s, Next row servers.val sends k s) ↔
      Next row servers.val sends k servers.val[k.val] :=
    ⟨fun ⟨s, next⟩ => by
      obtain rfl := Option.some.inj (at_.symm.trans next.1)
      exact next, fun next => ⟨_, next⟩⟩
  rw [one]
  rw [next_iff apart]
  unfold lookup.is_next
  simp only [index_eq servers k inside, eligible_eq, bind_ok, at_, true_and]
  cases ask : askable row.tcp sends servers.val[k.val]
  · exact ⟨false, by simp, by simp⟩
  cases pref : row.preferred with
  | some place => exact ⟨_, by simp only [↓reduceIte]; rfl, by simp [eq_comm]⟩
  | none =>
    refine ⟨_, by simp only [↓reduceIte]; rfl, ?_⟩
    simp only [List.mem_filter, and_imp] at round
    simp only [← round, true_and]
    cases over <;> cases (servers.val[k.val]).tried <;> simp

/-- `is_next` answers whether `Next` allows the server, once `round_over` answered. -/
theorem next_ok (apart : (endpoints servers.val).Nodup) {over : Bool}
    (round : lookup.round_over servers row.tcp sends = ok over) (k : Usize)
    (inside : k.val < servers.val.length) :
    ∃ r, lookup.is_next row servers k sends over = ok r ∧
      (r = true ↔ ∃ s, Next row servers.val sends k s) := by
  obtain ⟨_, answer, iff⟩ := round_ok servers row.tcp sends
  obtain rfl := ok_inj (answer.symm.trans round)
  exact is_next_ok row servers sends apart iff k inside

/-- What `first_ready` answers from place `i` on, with the earliest wait so far. -/
private theorem ready_ok (now : U64) (over : Bool)
    (next : ∀ k : Usize, k.val < servers.val.length →
      ∃ r, lookup.is_next row servers k sends over = ok r ∧
      (r = true ↔ ∃ s, Next row servers.val sends k s)) (earliest : U64) (i : Usize) :
    ∃ ready, lookup.first_ready_loop row servers sends over now earliest i = ok ready ∧
      match ready with
      | .Ok k => ∃ s, Next row servers.val sends k s ∧ s.next.val ≤ now.val
      | .Err wait => wait.val ≤ earliest.val ∧
          (∀ k s, i.val ≤ k.val → Next row servers.val sends k s →
            now.val < s.next.val ∧ wait.val ≤ s.next.val) ∧
          (wait = earliest ∨ ∃ k s, Next row servers.val sends k s ∧ wait = s.next) := by
  rw [lookup.first_ready_loop.eq_def]
  by_cases below : i.val < servers.val.length
  · obtain ⟨after, step, is⟩ := Loop.loopIndex_next i (Slice.len servers) (by simpa using below)
    obtain ⟨r, answer, iff⟩ := next i below
    have at_ := List.getElem?_eq_getElem below
    simp only [show i < Slice.len servers by simpa using below, ↓reduceIte, answer, bind_ok,
      index_eq servers i below, step]
    -- What holds of the places after `i` holds from `i` on.
    have widen : ∀ {wait : U64}, (∀ s, Next row servers.val sends i s →
          now.val < s.next.val ∧ wait.val ≤ s.next.val) →
        (∀ k s, after.val ≤ k.val → Next row servers.val sends k s →
          now.val < s.next.val ∧ wait.val ≤ s.next.val) →
        ∀ k s, i.val ≤ k.val → Next row servers.val sends k s →
          now.val < s.next.val ∧ wait.val ≤ s.next.val := by
      intro wait here rest k s from_ is_
      by_cases same : k = i
      · exact here s (same ▸ is_)
      · refine rest k s ?_ is_
        have : k.val ≠ i.val := fun h => same (UScalar.eq_of_val_eq h)
        omega
    cases r with
    | false =>
      have none_ : ¬ ∃ s, Next row servers.val sends i s := fun h => by simpa using iff.mpr h
      obtain ⟨ready, rest, is_⟩ := ready_ok now over next earliest after
      refine ⟨ready, by simpa using rest, ?_⟩
      cases ready with
      | Ok k => exact is_
      | Err wait => exact ⟨is_.1, widen (fun s h => absurd ⟨s, h⟩ none_) is_.2.1, is_.2.2⟩
    | true =>
      obtain ⟨s, chosen⟩ := iff.mp rfl
      obtain rfl := Option.some.inj (at_.symm.trans chosen.1)
      by_cases due : (servers.val[i.val]).next.val ≤ now.val
      · exact ⟨.Ok i, by simp [show servers.val[i.val].next ≤ now from due], _, chosen, due⟩
      have own : ∀ s, Next row servers.val sends i s → s = servers.val[i.val] :=
        fun s h => (Option.some.inj (at_.symm.trans h.1)).symm
      by_cases sooner : (servers.val[i.val]).next.val < earliest.val
      · obtain ⟨ready, rest, is_⟩ := ready_ok now over next (servers.val[i.val]).next after
        refine ⟨ready, by simpa [show ¬ servers.val[i.val].next ≤ now from due,
          show servers.val[i.val].next < earliest from sooner] using rest, ?_⟩
        cases ready with
        | Ok k => exact is_
        | Err wait =>
          exact ⟨by have := is_.1; omega, widen (fun s h => own s h ▸ ⟨by omega, is_.1⟩) is_.2.1,
            .inr (is_.2.2.elim (fun h => ⟨i, _, chosen, h⟩) id)⟩
      · obtain ⟨ready, rest, is_⟩ := ready_ok now over next earliest after
        refine ⟨ready, by simpa [show ¬ servers.val[i.val].next ≤ now from due,
          show ¬ servers.val[i.val].next < earliest from sooner] using rest, ?_⟩
        cases ready with
        | Ok k => exact is_
        | Err wait =>
          exact ⟨is_.1, widen (fun s h => own s h ▸ ⟨by omega, by have := is_.1; omega⟩) is_.2.1,
            is_.2.2⟩
  · refine ⟨.Err earliest, by simp [show ¬ i < Slice.len servers by simpa using below],
      le_refl _, fun k s from_ is_ => ?_, .inl rfl⟩
    have := (List.getElem?_eq_some_iff.mp is_.1).1
    omega
termination_by servers.val.length - i.val
decreasing_by all_goals omega

/-- A lookup asks a server that `Next` allows, for as long as there is one: over UDP the
first whose own wait is over (`first_ready`), over TCP the first (`first_next`). When
each has to wait, `first_ready` gives the time the first wait is over. -/
def ChoosesNext (round_over : Slice lookup.ServerRow → Bool → U32 → Result Bool) : Prop :=
  ∀ (row : lookup.LookupRow) (servers : Slice lookup.ServerRow) (sends : U32) (now : U64),
    (endpoints servers.val).Nodup →
    ∃ over first ready, round_over servers row.tcp sends = ok over ∧
      lookup.first_next row servers sends over = ok first ∧
      lookup.first_ready row servers sends over now = ok ready ∧
      (match first with
        | some k => ∃ s, Next row servers.val sends k s
        | none => ∀ k s, ¬ Next row servers.val sends k s) ∧
      match ready with
      | .Ok k => ∃ s, Next row servers.val sends k s ∧ s.next.val ≤ now.val
      | .Err wait => (∀ k s, Next row servers.val sends k s → now.val < s.next.val ∧
          wait.val ≤ s.next.val) ∧
          (wait = core.num.U64.MAX ∨ ∃ k s, Next row servers.val sends k s ∧ wait = s.next)

theorem next_rfc : ChoosesNext lookup.round_over := by
  intro row servers sends now apart
  obtain ⟨over, round, iff⟩ := round_ok servers row.tcp sends
  have next := is_next_ok row servers sends apart iff
  obtain ⟨first, answer, found⟩ := search (n := Slice.len servers)
    (fits := fun j => ∃ k : Usize, k.val = j ∧ ∃ s, Next row servers.val sends k s)
    (hit := some) (miss := none) (loop := lookup.first_next_loop row servers sends over)
    (turn := fun i below => by
      have below : i.val < servers.val.length := by simpa using below
      obtain ⟨r, answer, iff⟩ := next i below
      have here : (∃ k : Usize, k.val = i.val ∧ ∃ s, Next row servers.val sends k s) ↔ r = true :=
        ⟨fun ⟨k, same, h⟩ => iff.mpr (UScalar.eq_of_val_eq same ▸ h), fun h => ⟨i, rfl, iff.mp h⟩⟩
      rw [here, lookup.first_next_loop.eq_def]
      cases r <;> simp [show i < Slice.len servers by simpa using below, answer])
    (stop := fun i past => by
      rw [lookup.first_next_loop.eq_def]
      simp [show ¬ i < Slice.len servers by simpa using past]) 0#usize
  obtain ⟨ready, wait, is_⟩ := ready_ok row servers sends now over next core.num.U64.MAX 0#usize
  refine ⟨over, first, ready, round, answer, wait, ?_, ?_⟩
  · rcases found with ⟨k, _, _, ⟨k', same, h⟩, _, rfl⟩ | ⟨none_, rfl⟩
    · exact UScalar.eq_of_val_eq same ▸ h
    · intro k s h
      exact none_ k.val (by simp) (by simpa using (List.getElem?_eq_some_iff.mp h.1).1)
        ⟨k, rfl, s, h⟩
  · cases ready with
    | Ok k => exact is_
    | Err wait => exact ⟨fun k s => is_.2.1 k s (by simp), is_.2.2⟩

end DnsResolver
