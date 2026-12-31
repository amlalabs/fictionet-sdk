import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Responder.Rate.Count
import DnsEngine.Effect.Responder.Rate.RowFor
import DnsEngine.Record.Responder.Arena

/-! # `RateLimit::reply`, the one place proofs read it

A reply is counted on one row of the table: that of the client's prefix, or else the one used least recently, which then holds the prefix.
Every other row stays as it is (`Counts`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses (Address Endpoint)
open responder.rate (Account Config Verdict RateLimit)

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- The rate limit has these settings, these rows and this turn, and every account in it is sound. -/
structure Has {T : Type} (ref : core.convert.AsRef T (Slice Account)) (settings : Config) (s : RateLimit T) (rows : List Account) (turn : Nat) :
    Prop where
  config : s.config = settings
  table : ∃ table, ref.as_ref s.accounts = ok table ∧ table.val = rows
  turn : s.turn.val = turn
  sound : ∀ row ∈ rows, row.turn.val ≠ 0 → Sound settings row

/-- A reply to the prefix `at_` at the second `now` was counted on these rows, as the call number `turn`. -/
inductive Counts (settings : Config) (at_ : Address) (now turn : Nat) (rows : List Account) : Verdict → List Account → Prop
  /-- On the prefix's own account. -/
  | own {place : Nat} {old new : Account} {verdict : Verdict} (there : rows[place]? = some old) (holds : Holds at_ old) (now_ : Holds at_ new)
      (used : new.turn.val = turn) (sound : Sound settings old)
      (counted : Refilled settings old now verdict new ∨ Earned settings old now verdict new) :
      Counts settings at_ now turn rows verdict (rows.set place new)
  /-- On an account just made, in the row that was used least recently. -/
  | made {place : Nat} {old new : Account} {verdict : Verdict} (there : rows[place]? = some old) (none : ∀ row ∈ rows, ¬ Holds at_ row)
      (oldest : Oldest rows old) (now_ : Holds at_ new) (used : new.turn.val = turn) (counted : Full settings now verdict new) :
      Counts settings at_ now turn rows verdict (rows.set place new)
  /-- On none: the numbers of the calls have run out, and no row is older than any other. -/
  | lost {verdict : Verdict} (none : ∀ row ∈ rows, ¬ Holds at_ row) (last : ∀ row ∈ rows, row.turn.val = U64.max) (sent : verdict = .Send) :
      Counts settings at_ now turn rows verdict rows

theorem reply_unlimited {T : Type} (ref : core.convert.AsRef T (Slice Account)) (put : core.convert.AsMut T (Slice Account)) {s : RateLimit T}
    (unlimited : s.config.responses_per_second.val = 0) (client : Endpoint) (ms : U64) : RateLimit.reply ref put s client ms = ok (.Send, s) := by
  simp [RateLimit.reply, show s.config.responses_per_second = 0#u32 by scalar_tac]

/-- Counts the reply on the account `start` and writes it to its row. -/
private theorem store_ok {T : Type} {ref : core.convert.AsRef T (Slice Account)} {put : core.convert.AsMut T (Slice Account)} {settings : Config}
    (limited : settings.responses_per_second.val ≠ 0) (window : 1 ≤ settings.window_s.val ∧ settings.window_s.val ≤ 3600) {accounts : T}
    {table : Slice Account} {back : Slice Account → T} (view : DnsResponderArena.LawfulAt ref put accounts table back)
    (all : ∀ row ∈ table.val, row.turn.val ≠ 0 → Sound settings row) {place : Usize} (inside : place.val < table.val.length) {start : Account}
    {now : U64} (sound : Fresh settings now.val start ∨ Sound settings start) :
    ∃ verdict new s', (do
        let account1 ← responder.rate.credit start settings now
        let (verdict, account2) ← responder.rate.debit account1 settings
        let rows1 ← Slice.update table place account2
        ok (verdict, ({ config := settings, accounts := back rows1, turn := start.turn } : RateLimit T))) = ok (verdict, s') ∧
      Has ref settings s' (table.val.set place.val new) start.turn.val ∧ new.prefix = start.prefix ∧ new.turn = start.turn ∧
      (Fresh settings now.val start ∧ Full settings now.val verdict new ∨
        Sound settings start ∧ (Refilled settings start now.val verdict new ∨ Earned settings start now.val verdict new)) := by
  obtain ⟨mid, verdict, new, credited, debited, isPrefix, isTurn, counted⟩ := count_ok limited window start now sound
  obtain ⟨rows1, updated, isRows⟩ := Lib.ok_of_spec (Slice.update_spec table place new (by simpa using inside))
  refine ⟨verdict, new, ⟨settings, back rows1, start.turn⟩, by simp [credited, debited, updated],
    ⟨rfl, ⟨rows1, view.write_back _ (by simp [isRows]), by simp [isRows]⟩, rfl, ?_⟩, isPrefix, isTurn, counted⟩
  intro row member used
  rcases List.mem_or_eq_of_mem_set member with before | rfl
  · exact all row before used
  · exact counted.elim (·.2.sound) (·.2.elim (·.sound) (·.sound))

theorem reply_ok {T : Type} {ref : core.convert.AsRef T (Slice Account)} {put : core.convert.AsMut T (Slice Account)}
    (lawful : DnsResponderArena.Lawful ref put) {settings : Config} (limited : settings.responses_per_second.val ≠ 0)
    (window : 1 ≤ settings.window_s.val ∧ settings.window_s.val ≤ 3600) {s : RateLimit T} {rows : List Account} {turn : Nat}
    (has : Has ref settings s rows turn) {client : Endpoint} {at_ : Address} (isPrefix : RateLimit.prefix_of ref put s client = ok at_) (ms : U64) :
    ∃ verdict s' rows', RateLimit.reply ref put s client ms = ok (verdict, s') ∧ Has ref settings s' rows' (min U64.max (turn + 1)) ∧
      Counts settings at_ (ms.val / 1000) (min U64.max (turn + 1)) rows verdict rows' := by
  obtain ⟨table, reads, rfl⟩ := has.table
  obtain ⟨table', back, view⟩ := lawful s.accounts
  obtain rfl := Lib.ok_inj (reads.symm.trans view.as_ref)
  obtain ⟨now, isNow, nowVal⟩ := UScalar.div_spec ms (y := 1000#u64) (by simp)
  have next : (core.num.U64.saturating_add s.turn 1#u64).val = min U64.max (turn + 1) := by
    simpa [has.turn] using Library.u64_saturating_add_val s.turn 1#u64
  have used : (core.num.U64.saturating_add s.turn 1#u64).val ≠ 0 := by rw [next]; scalar_tac
  obtain ⟨place, placed, found⟩ := row_for_ok table at_
  simp only [RateLimit.reply, has.config, isPrefix, isNow, view.as_mut, bind_ok, lift, show settings.responses_per_second ≠ 0#u32 by scalar_tac]
  rw [show ms.val / 1000 = now.val by simpa using nowVal.symm, ← next]
  have reads_ : ∀ {old}, table.val[place.val]? = some old → place.val < table.val.length ∧ Slice.index_usize table place = ok old := fun there =>
    ⟨(List.getElem?_eq_some_iff.mp there).1, (Lib.slice_index_iff _ _ _).mpr there⟩
  rcases found with ⟨old, there, holds⟩ | ⟨none, ⟨past, last⟩ | ⟨old, there, oldest⟩⟩
  · obtain ⟨inside, read⟩ := reads_ there
    have sound := has.sound old (List.mem_of_getElem? there) holds.1
    obtain ⟨verdict, new, s', run, has', isPrefix, isTurn, counted⟩ := store_ok limited window view has.sound inside (now := now)
      (start := { old with turn := core.num.U64.saturating_add s.turn 1#u64 }) (.inr ⟨sound.owes, sound.below, sound.slipped⟩)
    have counted := (counted.resolve_left fun ⟨fresh, _⟩ => sound.below.ne fresh.1).2
    refine ⟨verdict, s', _, ?_, has', .own there holds ⟨isTurn ▸ used, isPrefix.trans holds.2⟩ (by rw [isTurn]) sound
      (counted.imp (fun refilled => ⟨refilled.toFull, refilled.moved⟩) fun earned => ⟨earned.second, earned.back, earned.sound, earned.debited⟩)⟩
    simpa [placed, inside.not_ge, read, show old.turn ≠ 0#u64 from fun free => holds.1 (by simp [free]), core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default, AddressSame.address_eq, holds.2] using run
  · exact ⟨.Send, ⟨settings, back table, core.num.U64.saturating_add s.turn 1#u64⟩, table.val, by simp [placed, past],
      ⟨rfl, ⟨table, view.write_back _ rfl, rfl⟩, rfl, has.sound⟩, .lost none last rfl⟩
  · obtain ⟨inside, read⟩ := reads_ there
    obtain ⟨verdict, new, s', run, has', isPrefix, isTurn, counted⟩ := store_ok limited window view has.sound inside (now := now)
      (start := ⟨core.num.U64.saturating_add s.turn 1#u64, at_, UScalar.hcast .I64 settings.responses_per_second, now, 0#u32⟩)
      (.inl ⟨signed_val _ (by scalar_tac), rfl, rfl⟩)
    have full := (counted.resolve_right fun ⟨sound, _⟩ => sound.below.ne (signed_val _ (by scalar_tac))).2
    refine ⟨verdict, s', _, ?_, has', .made there none oldest ⟨isTurn ▸ used, isPrefix⟩ (by rw [isTurn]) full⟩
    have other := none old (List.mem_of_getElem? there)
    by_cases free : old.turn = 0#u64
    · simpa [placed, inside.not_ge, read, free, responder.rate.signed] using run
    · have : old.prefix ≠ at_ := fun same => other ⟨by scalar_tac, same⟩
      simpa [placed, inside.not_ge, read, free, responder.rate.signed, core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default,
        AddressSame.address_eq, this] using run

end DnsEffect.Responder.Rate
