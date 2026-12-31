import DnsEngine.Lemmas.Responder.Rate.Bound
import DnsEngine.Lemmas.Responder.Rate.Held
import DnsEngine.Lemmas.Responder.Rate.Pace

/-! # The rate limit that runs keeps its rules

Of the table that the program gives, the proof asks that it reads and writes one slice (`DnsResponderArena.Lawful`). Arrays, vectors and slices
do, as `Record/Responder/Given.lean` proves. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses (Endpoint)
open responder.rate (Account Config RateLimit)
open DnsEffect.Responder.Rate

set_option autoImplicit false

namespace DnsRate

variable {T : Type} {ref : core.convert.AsRef T (Slice Account)} {put : core.convert.AsMut T (Slice Account)} {settings : Config} {accounts : Nat}
  {asked : List Asked} {s : RateLimit T}

/-- Without a rate every reply goes whole. -/
private theorem run_unlimited (lawful : DnsResponderArena.Lawful ref put) (unlimited : settings.responses_per_second.val = 0)
    (run : Run (engine ref put) settings accounts asked s) : s.config = settings ∧ ∀ one ∈ asked, one.verdict = .Send := by
  induction run with
  | new room made =>
    obtain ⟨-, _, has, -⟩ := new_ok lawful room made
    exact ⟨has.config, by simp⟩
  | @reply _ s _ client ms _ _ call ih =>
    obtain ⟨config, sent⟩ := ih
    obtain ⟨rfl, rfl⟩ : _ ∧ _ := by simpa [engine, reply_unlimited ref put (config ▸ unlimited) client ms] using call
    exact ⟨config, fun one member => (List.mem_append.mp member).elim (sent one) fun last => List.mem_singleton.mp last ▸ rfl⟩

private theorem limited_of_held {one : Asked} (lawful : DnsResponderArena.Lawful ref put) (run : Run (engine ref put) settings accounts asked s)
    (member : one ∈ asked) (held : one.verdict ≠ .Send) : settings.responses_per_second.val ≠ 0 :=
  fun unlimited => held ((run_unlimited lawful unlimited run).2 one member)

/-- The rate limit that runs keeps every rule of `LimitsReplies`, on any table that reads and writes one slice. -/
theorem engine_limitsReplies (lawful : DnsResponderArena.Lawful ref put) : LimitsReplies (engine ref put) where
  builds room settings := by
    obtain ⟨table, reads, rfl⟩ := room
    have built := build_ok lawful settings reads
    split at built
    · obtain ⟨s, -, runs, -⟩ := built
      simp_all [engine]
    · simp_all [engine]
  returns {settings _ _ s} run client ms := by
    by_cases unlimited : settings.responses_per_second.val = 0
    · exact ⟨_, reply_unlimited ref put ((run_unlimited lawful unlimited run).1 ▸ unlimited) client ms⟩
    · obtain ⟨_, _, story⟩ := run_story lawful unlimited
      obtain ⟨_, has, _⟩ := story run
      obtain ⟨_, _, isPrefix⟩ := exists_prefix settings
      obtain ⟨_, _, _, replied, _⟩ :=
        reply_ok lawful unlimited (in_range (run_settings lawful run)).1 has (isPrefix ref put s client has.config) ms
      exact ⟨_, replied⟩
  bounded {settings _ _ part _} run counted limited within forward _ _ time _ kept := by
    obtain ⟨front, back, rfl⟩ := within
    obtain ⟨_, keeps, story⟩ := run_story lawful limited
    obtain ⟨_, _, story⟩ := story run
    obtain ⟨rows, story⟩ := story.earlier
    exact story.bounded keeps limited ((in_range (run_settings lawful run)).2 limited) (by simp at counted ⊢; omega) forward time kept
  spares run forward held := by
    have limited := limited_of_held lawful run (by simp) held
    obtain ⟨_, keeps, story⟩ := run_story lawful limited
    obtain ⟨_, _, story⟩ := story run
    exact ⟨limited, story.spares keeps forward held⟩
  recovers run forward own held := by
    obtain ⟨_, keeps, story⟩ := run_story lawful (limited_of_held lawful run (by simp) held)
    obtain ⟨_, _, story⟩ := story run
    exact story.recovers keeps forward own held
  slips {settings _ asked _} run network held inARow none many slipping := by
    obtain ⟨verdict, member⟩ := List.exists_mem_of_length_pos (many ▸ Nat.pos_of_ne_zero slipping)
    obtain ⟨one, there, rfl⟩ := List.mem_map.mp (inARow.subset member)
    obtain ⟨_, keeps, story⟩ := run_story lawful
      (limited_of_held lawful run (List.mem_of_mem_filter there) fun sent => none (sent ▸ member))
    obtain ⟨_, _, story⟩ := story run
    exact story.slips keeps slipping none many inARow
  drops {settings _ _ _} run never := by
    by_cases unlimited : settings.responses_per_second.val = 0
    · exact fun one member => by simp [(run_unlimited lawful unlimited run).2 one member]
    · obtain ⟨_, _, story⟩ := run_story lawful unlimited
      obtain ⟨_, _, story⟩ := story run
      exact story.drops never

end DnsRate
