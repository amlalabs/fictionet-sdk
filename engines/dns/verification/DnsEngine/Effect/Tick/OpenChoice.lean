import FictionetEngineDns
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.L3Loop

/-! # `tick::open_choice`, the one place proofs read it

`open_choice` decides what a lookup without a usable TCP connection does,
looking at its servers in order: at the first server that is next in turn
(`lookup::is_next`) and either has a connection opening to it (`Wait`) or a
configured source that reaches it (`source_to`; `Open` from that source),
it stops; with no such server, `Nothing`. `open_choice_effect` states a run
as `OpenChoiceRun`; this file is the only proof that unfolds
`tick.open_choice` or its loop. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Tick

variable {S A C P X : Usize}

/-- Server `j` of the lookup row `row` is passed over: past the server table,
not next in turn, or with no connection opening to it and no source that
reaches it. -/
inductive OpenChoiceSkip (row : Pending S A) (c : Config P X) (opening : Std.Array Open C)
    (opening_count : Usize) (all_in : Bool) (j : Usize) : Prop
  | far (past : ¬ j.val < S.val)
  | notNext (next : lookup.is_next row j c.retry_limit all_in = ok false)
  | unreachable {remote : Endpoint} {wanted : Address} {src : Usize}
      (next : lookup.is_next row j c.retry_limit all_in = ok true)
      (toward : Array.index_usize row.request.servers j = ok remote)
      (idle : table.any table.OpeningTo.Insts.Fictionet_engine_dnsTableTestOpen opening
        opening_count remote = ok false)
      (want : Array.index_usize row.request.sources j = ok wanted)
      (source : tick.Config.source_to c remote wanted = ok src)
      (none : ¬ (src.val < P.val ∧ src.val < c.source_count.val))

/-- Server `j` decides the choice. -/
private inductive OpenChoiceHit (row : Pending S A) (c : Config P X) (opening : Std.Array Open C)
    (opening_count : Usize) (all_in : Bool) : Usize → tick.OpenChoice → Prop
  | wait {j : Usize} {remote : Endpoint}
      (next : lookup.is_next row j c.retry_limit all_in = ok true)
      (toward : Array.index_usize row.request.servers j = ok remote)
      (busy : table.any table.OpeningTo.Insts.Fictionet_engine_dnsTableTestOpen opening
        opening_count remote = ok true) :
      OpenChoiceHit row c opening opening_count all_in j .Wait
  | opens {j : Usize} {remote : Endpoint} {wanted : Address} {src : Usize} {loc : Endpoint}
      (next : lookup.is_next row j c.retry_limit all_in = ok true)
      (toward : Array.index_usize row.request.servers j = ok remote)
      (idle : table.any table.OpeningTo.Insts.Fictionet_engine_dnsTableTestOpen opening
        opening_count remote = ok false)
      (want : Array.index_usize row.request.sources j = ok wanted)
      (source : tick.Config.source_to c remote wanted = ok src)
      (below : src.val < c.source_count.val) (from_src : Array.index_usize c.sources src = ok loc) :
      OpenChoiceHit row c opening opening_count all_in j (.Open loc remote)

/-- What a run of `open_choice` answered: `Wait` or `Open` from the first
server that decides, or `Nothing` when every server is passed over. -/
inductive OpenChoiceRun (row : Pending S A) (c : Config P X) (opening : Std.Array Open C)
    (opening_count : Usize) (all_in : Bool) : tick.OpenChoice → Prop
  /-- Server `i` has a connection opening to it. -/
  | wait {n i : Usize} {remote : Endpoint}
      (count : lookup.server_count row.request = ok n) (below_n : i.val < n.val)
      (next : lookup.is_next row i c.retry_limit all_in = ok true)
      (toward : Array.index_usize row.request.servers i = ok remote)
      (busy : table.any table.OpeningTo.Insts.Fictionet_engine_dnsTableTestOpen opening
        opening_count remote = ok true)
      (before : ∀ j : Usize, j.val < i.val → OpenChoiceSkip row c opening opening_count all_in j) :
      OpenChoiceRun row c opening opening_count all_in .Wait
  /-- Server `i` is reached from source `src`. -/
  | opens {n i : Usize} {remote : Endpoint} {wanted : Address} {src : Usize} {loc : Endpoint}
      (count : lookup.server_count row.request = ok n) (below_n : i.val < n.val)
      (next : lookup.is_next row i c.retry_limit all_in = ok true)
      (toward : Array.index_usize row.request.servers i = ok remote)
      (idle : table.any table.OpeningTo.Insts.Fictionet_engine_dnsTableTestOpen opening
        opening_count remote = ok false)
      (want : Array.index_usize row.request.sources i = ok wanted)
      (source : tick.Config.source_to c remote wanted = ok src)
      (below : src.val < c.source_count.val) (from_src : Array.index_usize c.sources src = ok loc)
      (before : ∀ j : Usize, j.val < i.val → OpenChoiceSkip row c opening opening_count all_in j) :
      OpenChoiceRun row c opening opening_count all_in (.Open loc remote)
  /-- Every server is passed over. -/
  | nothing {n : Usize} (count : lookup.server_count row.request = ok n)
      (all : ∀ j : Usize, j.val < n.val → OpenChoiceSkip row c opening opening_count all_in j) :
      OpenChoiceRun row c opening opening_count all_in .Nothing

private theorem open_choice_loop_iff (row : Pending S A) (c : Config P X)
    (opening : Std.Array Open C) (opening_count : Usize) (all_in : Bool) (n start : Usize)
    (r : tick.OpenChoice) :
    tick.open_choice_loop row.request row.current row.attempts row.attempt_count row.removed
        row.round row.round_count row.sent row.sent_count row.udp_sends row.tcp_sends row.next
        row.server_next row.remaining row.tcp row.edns row.udp_size row.middle_size_tried
        row.preferred c.work_limit c.max_retained c.max_lookups c.udp_receive c.udp_minimum
        c.no_history c.retry_limit c.tcp_wait c.server_idle c.sources c.source_count c.excluded
        c.excluded_count c.unicast c.unicast_count opening opening_count all_in c.retry_limit n
        start = ok r ↔
      LoopFirst n (OpenChoiceSkip row c opening opening_count all_in)
        (OpenChoiceHit row c opening opening_count all_in) .Nothing start r := by
  apply loopSearch_iff (fun i => tick.open_choice_loop row.request row.current row.attempts
    row.attempt_count row.removed row.round row.round_count row.sent row.sent_count
    row.udp_sends row.tcp_sends row.next row.server_next row.remaining row.tcp row.edns
    row.udp_size row.middle_size_tried row.preferred c.work_limit c.max_retained c.max_lookups
    c.udp_receive c.udp_minimum c.no_history c.retry_limit c.tcp_wait c.server_idle c.sources
    c.source_count c.excluded c.excluded_count c.unicast c.unicast_count opening opening_count
    all_in c.retry_limit n i)
  · intro i r hge
    have hn : ¬ i < n := by scalar_tac
    conv_lhs => unfold tick.open_choice_loop
    simp only [hn, ↓reduceIte]
    exact ⟨fun h => (ok_inj h).symm, fun h => by rw [h]⟩
  · intro i i1 r hlt inc
    have hl : i < n := by scalar_tac
    conv_lhs => unfold tick.open_choice_loop
    simp only [hl, ↓reduceIte]
    by_cases hS : i < S
    · simp only [hS, ↓reduceIte]
      constructor
      · intro h
        obtain ⟨b, hb, h⟩ := bind_ok_inv h
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, inc, bind_ok] at h
          exact Or.inr ⟨.notNext hb, h⟩
        | true =>
          simp only [↓reduceIte] at h
          obtain ⟨remote, toward, h⟩ := bind_ok_inv h
          obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
          cases b4 with
          | true =>
            simp only [↓reduceIte] at h
            rw [← ok_inj h]
            exact Or.inl (.wait hb toward hb4)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨wanted, want, h⟩ := bind_ok_inv h
            obtain ⟨src, source, h⟩ := bind_ok_inv h
            by_cases hP : src < P
            · by_cases hc : src < c.source_count
              · simp only [hP, hc, ↓reduceIte] at h
                obtain ⟨loc, from_src, h⟩ := bind_ok_inv h
                rw [← ok_inj h]
                exact Or.inl (.opens hb toward hb4 want source (by scalar_tac) from_src)
              · simp only [hP, hc, ↓reduceIte, inc, bind_ok] at h
                exact Or.inr ⟨.unreachable hb toward hb4 want source
                  (fun hh => hc (by scalar_tac)), h⟩
            · simp only [hP, ↓reduceIte, inc, bind_ok] at h
              exact Or.inr ⟨.unreachable hb toward hb4 want source
                (fun hh => hP (by scalar_tac)), h⟩
      · rintro (hit | ⟨sk, h⟩)
        · cases hit with
          | wait next toward busy =>
            rw [next, bind_ok]
            simp only [↓reduceIte, toward, bind_ok, busy]
          | @opens _ _ src _ next toward idle want source below from_src =>
            have hP : src < P := by have := loopIndex_lt from_src; scalar_tac
            have hc : src < c.source_count := by scalar_tac
            rw [next, bind_ok]
            simp only [↓reduceIte, toward, bind_ok, idle, Bool.false_eq_true, want]
            rw [source, bind_ok]
            simp only [hP, hc, ↓reduceIte, from_src, bind_ok]
        · cases sk with
          | far past => exact absurd (by scalar_tac) past
          | notNext next =>
            rw [next, bind_ok]
            simp only [Bool.false_eq_true, ↓reduceIte, inc, bind_ok]
            exact h
          | @unreachable _ _ src next toward idle want source none =>
            rw [next, bind_ok]
            simp only [↓reduceIte, toward, bind_ok, idle, Bool.false_eq_true, want]
            rw [source, bind_ok]
            by_cases hP : src < P
            · have hc : ¬ src < c.source_count := fun hc => none ⟨by scalar_tac, by scalar_tac⟩
              simp only [hP, hc, ↓reduceIte, inc, bind_ok]
              exact h
            · simp only [hP, ↓reduceIte, inc, bind_ok]
              exact h
    · simp only [hS, ↓reduceIte, inc, bind_ok]
      constructor
      · intro h; exact Or.inr ⟨.far (by scalar_tac), h⟩
      · rintro (hit | ⟨-, h⟩)
        · cases hit with
          | wait _ toward => exact absurd (by have := loopIndex_lt toward; scalar_tac) hS
          | opens _ toward => exact absurd (by have := loopIndex_lt toward; scalar_tac) hS
        · exact h

/-- The effect lemma of `tick::open_choice`. -/
theorem open_choice_effect (row : Pending S A) (c : Config P X) (opening : Std.Array Open C)
    (opening_count : Usize) (all_in : Bool) (r : tick.OpenChoice) :
    tick.open_choice row c opening opening_count all_in = ok r ↔
      OpenChoiceRun row c opening opening_count all_in r := by
  unfold tick.open_choice
  constructor
  · intro h
    obtain ⟨n, count, h⟩ := bind_ok_inv h
    rw [open_choice_loop_iff] at h
    cases h with
    | hit _ below_n before hit =>
      have before' := fun j hj => before j (Nat.zero_le _) hj
      cases hit with
      | wait next toward busy => exact .wait count below_n next toward busy before'
      | opens next toward idle want source below from_src =>
        exact .opens count below_n next toward idle want source below from_src before'
    | none all => exact .nothing count (fun j hj => all j (Nat.zero_le _) hj)
  · intro run
    cases run with
    | wait count below_n next toward busy before =>
      rw [count, bind_ok, open_choice_loop_iff]
      exact .hit (Nat.zero_le _) below_n (fun j _ hj => before j hj) (.wait next toward busy)
    | opens count below_n next toward idle want source below from_src before =>
      rw [count, bind_ok, open_choice_loop_iff]
      exact .hit (Nat.zero_le _) below_n (fun j _ hj => before j hj)
        (.opens next toward idle want source below from_src)
    | nothing count all =>
      rw [count, bind_ok, open_choice_loop_iff]
      exact .none (fun j _ hj => all j hj)

end DnsEffect.Tick
