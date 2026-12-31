import SshEngine.Window.Account

/-! # Packets as turns -/

open Aeneas Aeneas.Std
open fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine.Window

variable {B N : Type}

/-- What a packet of the server does to the client's number. -/
def say : types.Msg B N → Option Turn
  | .ChannelClose n | .ChannelOpenFailure n _ _ _ => some (.ends n)
  | .ChannelWindowAdjust n bytes => some (.octets n bytes.val)
  | _ => none

/-- The number that a packet of the server opens. -/
def opening : types.Msg B N → Option Opened
  | .ChannelOpen n window _ _ => some ⟨n, none, window⟩
  | .ChannelOpenConfirmation peer n window _ _ => some ⟨n, some peer, window⟩
  | _ => none

/-- What a packet of the client does to the server's number. -/
def hear (read : B → Slice U8) : types.Msg B N → Option Turn
  | .ChannelClose n | .ChannelOpenFailure n _ _ _ => some (.ends n)
  | .ChannelData n data | .ChannelExtendedData n _ data => some (.octets n (read data).length)
  | .ChannelOpenConfirmation n peer _ _ _ => some (.joins n peer)
  | _ => none

/-- The number that a packet of the client opens. -/
def takes : types.Msg B N → Option U32
  | .ChannelOpen n _ _ _ | .ChannelOpenConfirmation _ n _ _ _ => some n
  | _ => none

variable {read : B → Slice U8} {n p : U32} {packets xs ys : List (types.Msg B N)}

theorem since_one {m : types.Msg B N} :
    since n (packets ++ [m]) = if ends n m then [] else m :: since n packets := by
  cases h : ends n m <;> simp [since, h]

theorem recent_since {turn : types.Msg B N → Option Turn}
    (cut : ∀ m, ends n m = true ↔ turn m = some (.ends n)) :
    recent n (packets.filterMap turn) = ((since n packets).filterMap turn).reverse := by
  induction packets using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs m ih =>
    by_cases h : ends n m
    · simp [since_one, h, (cut m).mp h, recent_end]
    · have other := mt (cut m).mpr h
      cases eq : turn m <;> simp_all [since_one, recent_one]

theorem ended_filterMap {turn : types.Msg B N → Option Turn}
    (cut : ∀ m, ends n m = true ↔ turn m = some (.ends n)) :
    ended n (packets.filterMap turn) = packets.countP (ends n) := by
  induction packets <;> grind [ended]

theorem say_ends (m : types.Msg B N) : ends n m = true ↔ say m = some (.ends n) := by
  cases m <;> simp [ends, say]

theorem hear_ends (m : types.Msg B N) : ends n m = true ↔ hear read m = some (.ends n) := by
  cases m <;> simp [ends, hear]

theorem granted_eq : granted n packets = spent n (packets.filterMap say) := by
  rw [spent, recent_since say_ends, total_reverse, granted]
  induction since n packets with
  | nil => rfl
  | cons m _ ih => cases m <;> simpa [say, total, List.filterMap_cons] using ih

theorem used_eq : used read n packets = spent n (packets.filterMap (hear read)) := by
  rw [spent, recent_since hear_ends, total_reverse, used]
  induction since n packets with
  | nil => rfl
  | cons m _ ih => cases m <;> simpa [hear, total, List.filterMap_cons] using ih

theorem openings_length : (openings n packets).length = times n (packets.filterMap opening) := by
  rw [openings, ← List.countP_eq_length_filter, times, List.countP_filterMap]
  exact List.countP_congr fun m _ => by cases m <;> simp [opens, opening]

theorem opens_length : (openings n packets).length = (packets.filterMap takes).count n := by
  rw [openings, ← List.countP_eq_length_filter, List.count, List.countP_filterMap]
  exact List.countP_congr fun m _ => by cases m <;> simp [opens, takes]

theorem newest_eq {m : types.Msg B N} (h : (openings n packets).getLast? = some m) :
    newest n (packets.filterMap opening) = opening m := by
  obtain ⟨before, eq⟩ := List.getLast?_eq_some_iff.mp h
  have mine : opens n m := (List.mem_filter.mp (by rw [← openings, eq]; simp)).2
  have same : (packets.filterMap opening).filter (·.id = n) =
      (openings n packets).filterMap opening := by
    rw [openings, List.filterMap_filter, List.filter_filterMap]
    refine List.filterMap_congr fun m _ => ?_
    cases m <;> simp [opens, opening, Option.filter]
  rw [newest, same, eq]
  cases m <;> simp_all [opens, opening]

/-- The two ends of a channel, as an account has them. -/
theorem joined_newest {window : U32} {outs : List (types.Msg B N)} (h : Joined n p window packets outs) :
    newest n (outs.filterMap opening) = some ⟨n, some p, window⟩ ∨
      newest n (outs.filterMap opening) = some ⟨n, none, window⟩ ∧
        Joins n p (packets.filterMap (hear read)) := by
  refine h.imp (fun ⟨_, _, confirmed⟩ => newest_eq confirmed)
    (And.imp (fun ⟨_, _, asked⟩ => newest_eq asked) fun ⟨_, _, _, late⟩ => ?_)
  rw [Joins, recent_since hear_ends, List.mem_reverse]
  exact List.mem_filterMap.mpr ⟨_, late, rfl⟩

/-- Once the server has processed every use of the client's number `p`, it has
processed the confirmation from `p` too. -/
theorem joins_of (sub : xs.Sublist ys)
    (cuts : ended n (xs.filterMap (hear read)) = ended n (ys.filterMap (hear read)))
    (same : (openings p ys).length ≤ (openings p xs).length)
    (late : Joins n p (ys.filterMap (hear read))) : Joins n p (xs.filterMap (hear read)) := by
  have all := (sub.filter (opens p)).eq_of_length_le same
  have count (l : List (types.Msg B N)) : (l.filterMap (hear read)).count (.joins n p) =
      ((l.filter (opens p)).filterMap (hear read)).count (.joins n p) := by
    simp only [List.filterMap_filter, List.count, List.countP_filterMap]
    refine List.countP_congr fun m _ => ?_
    cases m <;> grind [opens, hear]
  rw [Joins, recent, cuts]
  exact mem_later (sub.filterMap _) (by rw [count, all, ← count]) cuts (by simp) late

end SshEngine.Window
