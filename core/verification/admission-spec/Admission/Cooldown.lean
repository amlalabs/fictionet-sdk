module

public import Admission.Keyed

@[expose] public section

/-!
# Keyed cooldowns

A history of the last send time per key, a test that the minimum interval
since that send has passed, and expiry of rows too old to matter. Link's
ARP flood limit (RFC 1122 section 2.3.2.1), its Neighbor Solicitation limit
of one per neighbor per RetransTimer (RFC 4861 sections 7.2.2 and 7.3.3) and
its unsolicited Neighbor Advertisement spacing (RFC 4861 section 7.2.6) are
all this shape.

This is not a token bucket. An ICMP error rate limit (RFC 4443 section
2.4(f)) allows bursts and keeps a credit, not a time per key; IP's
`errorCredit` stays its own. The interval and the horizon after which a row
may go are each protocol's: link keeps NS history for the largest RetransTimer
a later Router Advertisement could set, not today's.

The facts: marking sends at most one row per key and adds at most one row;
after a mark the key is refused until the interval has passed and other
keys are unaffected; expiring rows at a horizon no shorter than the interval
leaves every decision unchanged.
-/

namespace Admission.Cooldown

section

variable {K : Type}

/-- The time of the last send to `k`, if the history has one. -/
def last [BEq K] (history : List (K × Nat)) (k : K) : Option Nat :=
  (history.find? fun x => x.1 == k).map (·.2)

/-- A send to `k` is allowed at `now` when the history has none, or the last
was at least `interval` ago. -/
def allowed [BEq K] (history : List (K × Nat)) (interval now : Nat) (k : K) : Bool :=
  match history.find? (fun x => x.1 == k) with
  | none => true
  | some (_, time) => time + interval ≤ now

/-- Record a send to `k` at `now`, replacing the key's earlier row. -/
def mark [BEq K] (history : List (K × Nat)) (k : K) (now : Nat) : List (K × Nat) :=
  replaceKey Prod.fst (k, now) history

/-- Drop the rows at least `horizon` old. -/
def expire (history : List (K × Nat)) (horizon now : Nat) : List (K × Nat) :=
  keepLive (fun x => x.2 + horizon) now history

theorem mark_eq [BEq K] (history : List (K × Nat)) (k : K) (now : Nat) :
    mark history k now = history.filter (fun x => x.1 != k) ++ [(k, now)] := rfl

theorem expire_eq (history : List (K × Nat)) (horizon now : Nat) :
    expire history horizon now = history.filter (fun x => decide (now < x.2 + horizon)) := rfl

/-- A row still inside the horizon is still the one found under its key. -/
theorem find?_expire_of_live [BEq K] {history : List (K × Nat)} {horizon now : Nat} {k : K}
    {row : K × Nat} (found : history.find? (fun x => x.1 == k) = some row)
    (live : now < row.2 + horizon) :
    (expire history horizon now).find? (fun x => x.1 == k) = some row :=
  find?_filter_of_find? found (by simpa using live)

/-- Pruning keeps every refusal for an interval up to the horizon, whatever
the rows: the row that refuses is still inside the horizon. -/
theorem allowed_expire_of_blocked [BEq K] {history : List (K × Nat)} {interval horizon now : Nat}
    {k : K} (within : interval ≤ horizon) (blocked : allowed history interval now k = false) :
    allowed (expire history horizon now) interval now k = false := by
  unfold allowed at blocked ⊢
  cases found : history.find? (fun x => x.1 == k) with
  | none => simp [found] at blocked
  | some row =>
    obtain ⟨key, time⟩ := row
    have waiting : now < time + interval := by
      simp only [found, decide_eq_false_iff_not] at blocked
      omega
    rw [find?_expire_of_live found (show now < time + horizon by omega)]
    simp only [decide_eq_false_iff_not]
    omega

theorem allowed_eq_last [BEq K] (history : List (K × Nat)) (interval now : Nat) (k : K) :
    allowed history interval now k = match last history k with
      | none => true
      | some time => decide (time + interval ≤ now) := by
  unfold allowed last
  cases history.find? (fun x => x.1 == k) <;> rfl

theorem last_mark_self [BEq K] [LawfulBEq K] (history : List (K × Nat)) (k : K) (now : Nat) :
    last (mark history k now) k = some now := by
  unfold last mark
  rw [find?_replaceKey_self Prod.fst (k, now) history]
  rfl

theorem last_mark_of_ne [BEq K] [LawfulBEq K] {k j : K} (history : List (K × Nat)) (now : Nat)
    (other : k ≠ j) : last (mark history k now) j = last history j := by
  unfold last mark
  rw [find?_replaceKey_of_ne (k, now) history other]

/-- Minimum spacing: after a send at `now`, the key is allowed again exactly
when `interval` has passed. -/
theorem allowed_mark_self [BEq K] [LawfulBEq K] (history : List (K × Nat)) (k : K)
    (interval now later : Nat) :
    allowed (mark history k now) interval later k = decide (now + interval ≤ later) := by
  rw [allowed_eq_last, last_mark_self]

/-- A send to one key does not change another key's decision. -/
theorem allowed_mark_of_ne [BEq K] [LawfulBEq K] {k j : K} (history : List (K × Nat))
    (interval now later : Nat) (other : k ≠ j) :
    allowed (mark history k now) interval later j = allowed history interval later j := by
  rw [allowed_eq_last, allowed_eq_last, last_mark_of_ne history now other]

/-- At most one row per key. -/
theorem nodup_mark [BEq K] [LawfulBEq K] {history : List (K × Nat)} (k : K) (now : Nat)
    (distinct : (history.map (·.1)).Nodup) : ((mark history k now).map (·.1)).Nodup :=
  nodup_keys_replaceKey (k, now) distinct

/-- A mark adds at most one row. -/
theorem length_mark_le [BEq K] (history : List (K × Nat)) (k : K) (now : Nat) :
    (mark history k now).length ≤ history.length + 1 :=
  length_replaceKey_le Prod.fst (k, now) history

/-- The keys after a mark are the old keys and the marked one. -/
theorem keys_mark_subset [BEq K] [LawfulBEq K] (history : List (K × Nat)) (k : K) (now : Nat) :
    (mark history k now).map (·.1) ⊆ k :: history.map (·.1) :=
  keys_replaceKey_subset Prod.fst (k, now) history

theorem nodup_expire {history : List (K × Nat)} (horizon now : Nat)
    (distinct : (history.map (·.1)).Nodup) : ((expire history horizon now).map (·.1)).Nodup :=
  nodup_keys_keepLive _ _ now distinct

theorem length_expire_le (history : List (K × Nat)) (horizon now : Nat) :
    (expire history horizon now).length ≤ history.length :=
  length_keepLive_le _ now history

/-- Safe pruning: with one row per key, dropping rows at least `horizon` old
changes no decision at `now` for an interval up to `horizon`. -/
theorem allowed_expire [BEq K] [LawfulBEq K] {history : List (K × Nat)} {interval horizon : Nat}
    (now : Nat) (k : K) (distinct : (history.map (·.1)).Nodup) (within : interval ≤ horizon) :
    allowed (expire history horizon now) interval now k = allowed history interval now k := by
  induction history with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨key, time⟩ := row
    have restAllowed := ih distinct.2
    by_cases same : key = k
    · subst same
      have absent : ∀ x ∈ rest, x.1 ≠ key := fun x member equal =>
        distinct.1 (List.mem_map.mpr ⟨x, member, equal⟩)
      have expiredNone : (expire rest horizon now).find? (fun x => x.1 == key) = none := by
        rw [List.find?_eq_none]
        intro x member
        simpa using absent x (mem_keepLive.mp member).1
      by_cases live : now < time + horizon
      · simp [expire, keepLive, live, allowed]
      · have gone : expire ((key, time) :: rest) horizon now = expire rest horizon now := by
          simp [expire, keepLive, live]
        have before : allowed ((key, time) :: rest) interval now key = true := by
          have hit : ((key, time) :: rest).find? (fun x => x.1 == key) = some (key, time) :=
            List.find?_cons_of_pos (by simp)
          simp only [allowed, hit, decide_eq_true_eq]
          omega
        have after : allowed (expire rest horizon now) interval now key = true := by
          simp only [allowed, expiredNone]
        rw [gone, before, after]
    · have skip : allowed ((key, time) :: rest) interval now k = allowed rest interval now k := by
        simp [allowed, same]
      rw [skip, ← restAllowed]
      by_cases live : now < time + horizon
      · simp [expire, keepLive, live, allowed, same]
      · simp [expire, keepLive, live]

end

end Admission.Cooldown
