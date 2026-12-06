import FictionetEngineDns
import Queue
import DnsEngine.Lemmas.Resolver.UdpRoute
import DnsEngine.Lemmas.Resolver.Select
import DnsEngine.Lemmas.Resolver.LookupValid
import DnsEngine.Record.Clause.Expire
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Retry.Restart
import DnsEngine.Effect.Retry.Spend
import DnsEngine.Effect.Retry.RetryTcp
import DnsEngine.Effect.Lookup.Removed
import DnsEngine.Effect.TakeReply.Retry
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lookup.OthersLive
import DnsEngine.Effect.Lookup.OthersTried
import DnsEngine.Effect.Lookup.LeaveRound
import DnsEngine.Effect.Table.Remove
import DnsEngine.Effect.Retry.RemoveServer
import DnsEngine.Effect.Retry.ConsumeAttempt
import Dns.Facts.ProtoSpec
import Dns.Spec.Resolver
import DnsEngine.Record.Notation

/-! # A server fault: `removeServer` and `consumeAttempt`, one spec per function

RFC 1035 7.2: "If a resolver gets a server error or other bizarre response
from a name server, it should remove it from SLIST, and may wish to schedule
an immediate transmission to the next candidate server address."

* `others_live_spec`: whether a server other than `k` is still live;
* `leave_round_spec`: the round bookkeeping;
* `remove_server_spec`: with another live server, bit `k` is set, the row is
  due now with no preferred server, and one unit of work is spent; without
  one, the lookup ends (`finish` with `NoServers`);
* `consume_attempt_spec`: the answered transmission leaves the row;
* `live`, `live_remove`: the live server list as `rfc/dns` reads it, and
  setting bit `k` takes exactly server `k` out of it. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsEngineTakeReplyFault

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Std.Usize}

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-- `others_live`: whether a server of the lookup other than `k` is not removed. -/
theorem others_live_spec (p : Pending S A) (k : Std.Usize) :
    ∃ b, lookup.others_live p k = ok b ∧
      (b = true ↔ ∃ j, j < (if p.request.server_count < S then p.request.server_count else S).val ∧
        j ≠ k.val ∧ ¬ (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1)) := by
  refine ⟨_, DnsEffect.Lookup.others_live_eq p k, ?_⟩
  unfold DnsEffect.Lookup.othersLive DnsEffect.Lookup.serverCount
  constructor
  · intro h
    obtain ⟨j, hj, hl⟩ := List.any_eq_true.mp h
    rw [List.mem_range] at hj
    unfold DnsEffect.Lookup.liveOther DnsEffect.Lookup.removedBit at hl
    have h1 := (Bool.and_eq_true _ _).mp hl
    refine ⟨j, hj, of_decide_eq_true h1.1, ?_⟩
    intro hr
    have h2 := h1.2
    rw [decide_eq_true hr] at h2
    exact absurd h2 (by decide)
  · rintro ⟨j, hj, hne, hr⟩
    refine List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
    unfold DnsEffect.Lookup.liveOther DnsEffect.Lookup.removedBit
    rw [decide_eq_true hne, decide_eq_false hr]
    rfl

/-- `leave_round` changes only the round. -/
theorem leave_round_spec (p : Pending S A) (k : Std.Usize)
    (hrc : p.round_count.val ≤ S.val) :
    ∃ round rc, lookup.leave_round p k = ok { p with round := round, round_count := rc } := by
  obtain ⟨place, hplace, -⟩ := DnsEffect.Lookup.round_place_spec p k
  by_cases hin : place.val < p.round_count.val
  · obtain ⟨c, hc, -⟩ := DnsEffect.Lib.ok_of_spec
      (UScalar.sub_spec (x := p.round_count) (y := 1#usize) (by scalar_tac))
    exact ⟨_, c, (DnsEffect.Lookup.leave_round_effect _ _ _).mpr (.present hplace hin hrc hc)⟩
  · exact ⟨p.round, p.round_count,
      (DnsEffect.Lookup.leave_round_effect _ _ _).mpr (.absent hplace (by omega))⟩

/-- What `removeServer` of server `k` leaves when another server is live: the
row's mask `mask`, round `round` of `rc` servers, work `rem`, and the engine's
credits `cred`. -/
structure RemovedRun (s : Dns L S A C Q P X) (at_ slot k : Std.Usize) (p : Pending S A) :
    Type where
  mask : Std.U64
  round : Aeneas.Std.Array Std.U8 S
  rc : Std.Usize
  rem : Std.U32
  cred : Std.U64
  ok_eq : retry.Dns.remove_server s at_ slot k =
    ok { s with
          client_credits := cred,
          lookups := { s.lookups with
            rows := Aeneas.Std.Array.set s.lookups.rows slot
              { p with
                removed := mask, round := round, round_count := rc, next := s.now,
                preferred := none, remaining := rem } } }
  mask_eq : mask.val = p.removed.val ||| 2 ^ k.val
  spent : 0 < p.remaining.val → rem.val = p.remaining.val - 1 ∧
    cred.val = s.client_credits.val - 2
  idle : p.remaining.val = 0 → rem = p.remaining ∧ cred = s.client_credits

/-- `removeServer` of server `k` for the lookup at position `at_` in slot
`slot` (RFC 1035 7.2): with another live server, bit `k` is set in the mask,
only the round changes besides, the row is due now with no preferred server,
and one unit of work is spent; with none, the lookup ends with `NoServers`. -/
theorem remove_server_spec (self : Dns L S A C Q P X)
    (at_ slot k : Std.Usize) (p : Pending S A)
    (hrow : self.lookups.rows.val[slot.val]? = some p) (hk : k.val < 64)
    (hrc : p.round_count.val ≤ S.val)
    (hcred : 0 < p.remaining.val → 2 ≤ self.client_credits.val) :
    ((∃ j, j < (if p.request.server_count < S then p.request.server_count else S).val ∧
        j ≠ k.val ∧ ¬ (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1)) →
      Nonempty (RemovedRun self at_ slot k p)) ∧
    ((¬ ∃ j, j < (if p.request.server_count < S then p.request.server_count else S).val ∧
        j ≠ k.val ∧ ¬ (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1)) →
      retry.Dns.remove_server self at_ slot k = tick.Dns.finish self at_ Failure.NoServers) := by
  obtain ⟨-, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  obtain ⟨b, hb, hbiff⟩ := others_live_spec p k
  refine ⟨fun hex => ?_, fun hnot => ?_⟩
  · have hbt : b = true := hbiff.mpr hex
    rw [hbt] at hb
    obtain ⟨tried, htried⟩ : ∃ t, lookup.others_tried p k = ok t :=
      ⟨_, DnsEffect.Lookup.others_tried_eq p k⟩
    obtain ⟨sh, hsh, hshv, -⟩ := DnsEffect.Lib.ok_of_spec
      (UScalar.ShiftLeft_spec (x := 1#u64) (y := k) (UScalar.size .U64) (by scalar_tac) rfl)
    have hshval : sh.val = 2 ^ k.val := by
      rw [hshv, show (1#u64).val = 1 from rfl, Nat.one_shiftLeft]
      have hsz : UScalar.size .U64 = 2 ^ 64 := by rw [UScalar.size_def]; rfl
      rw [hsz]
      exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)
    obtain ⟨round, rc, hlr⟩ := leave_round_spec (DnsEffect.Retry.removeServerMark p sh) k hrc
    let row1 : Pending S A := { DnsEffect.Retry.removeServerMark p sh with
      round := round, round_count := rc }
    let row3 : Pending S A := DnsEffect.Retry.removeServerRow row1 tried self.now
    have hrow3 : (DnsEffect.Lib.withRow self slot row3).lookups.rows.val[slot.val]? = some row3 :=
      DnsEngineTakeReplyRetry.set_get self.lookups.rows slot p row3 hrow
    have hrem3 : row3.remaining = p.remaining := by cases tried <;> rfl
    have hcred3 : 0 < row3.remaining.val → 2 ≤ self.client_credits.val := by
      rw [hrem3]; exact hcred
    obtain ⟨rem, cred, sp⟩ := DnsEngineTakeReplyRetry.spend_spec
      (DnsEffect.Lib.withRow self slot row3) slot row3 hrow3 hcred3
    refine ⟨{
      mask := p.removed ||| sh, round := round, rc := row3.round_count, rem := rem, cred := cred
      ok_eq := ?_
      mask_eq := by rw [UScalar.val_or, hshval]
      spent := by rw [← hrem3]; exact sp.spent
      idle := by rw [← hrem3]; exact sp.idle }⟩
    rw [(DnsEffect.Retry.remove_server_effect _ _ _ _ _).mpr
      (.removed hidx hb htried hsh hlr sp.ok_eq)]
    simp only [DnsEffect.Lib.withRow, DnsEngineTakeReplyRetry.set_set]
    cases tried <;> rfl
  · have hbf : b = false := by
      cases hb' : b with
      | false => rfl
      | true => exact absurd (hbiff.mp hb') hnot
    rw [hbf] at hb
    exact DnsEffect.Retry.remove_server_no_servers self at_ slot k hidx hb

/-- `consumeAttempt`: only the row's transmissions change. -/
theorem consume_attempt_spec (self : Dns L S A C Q P X)
    (slot : Std.Usize) (route : Route) (id : Std.U16) (p : Pending S A)
    (hrow : self.lookups.rows.val[slot.val]? = some p) :
    ∃ cnt arr, retry.Dns.consume_attempt self slot route id =
      ok { self with
            lookups := { self.lookups with
              rows := Aeneas.Std.Array.set self.lookups.rows slot
                { p with attempts := arr, attempt_count := cnt } } } := by
  obtain ⟨-, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  have htot := fun a =>
    DnsEngineTakeReplyRetry.transmission_test_total (DnsEffect.Retry.consumeAttemptKey route id) a
  obtain ⟨cnt, hrm, -⟩ := DnsEffect.Table.remove_spec Attempt.Insts.CoreMarkerCopy
    table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt p.attempts p.attempt_count
    (DnsEffect.Retry.consumeAttemptKey route id) (fun a => Classical.choose (htot a))
    (fun a _ => Classical.choose_spec (htot a))
  exact ⟨cnt, _, (DnsEffect.Retry.consume_attempt_effect _ _ _ _ _).mpr (.run hidx hrm)⟩

/-! ## The live server list after a server fault (RFC 1035 7.2)

The live servers of a lookup are its first `count` configured servers whose
bit in the `removed` mask is clear, as the endpoints `rfc/dns` reads. Setting
bit `k` takes exactly server `k` out: when the configured servers are
distinct, that is `Dns.Resolver.PruneRecommended`'s
`after = before.filter (· ≠ server)`. -/

/-- The live servers of a mask `m` over the servers `sv`. -/
def live (sv : Array Endpoint S) (cnt m : Nat) : List Dns.Endpoint :=
  (List.range cnt).filterMap fun j =>
    if j < 64 ∧ m / 2 ^ j % 2 = 1 then none else (sv.val[j]?).map fun e => epOf(e)

theorem bit_or (m k j : Nat) (hk : k < 64) :
    ((j < 64 ∧ (m ||| 2 ^ k) / 2 ^ j % 2 = 1) ↔ ((j < 64 ∧ m / 2 ^ j % 2 = 1) ∨ j = k)) := by
  have hb : ∀ x i : Nat, (x / 2 ^ i % 2 = 1) ↔ x.testBit i = true := by
    intro x i
    rw [Nat.testBit_eq_decide_div_mod_eq]
    simp
  rw [hb, hb, Nat.testBit_or, Nat.testBit_two_pow]
  constructor
  · rintro ⟨hj, h⟩
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact Or.inl ⟨hj, h⟩
    · right; simpa [eq_comm] using h
  · rintro (⟨hj, h⟩ | h)
    · exact ⟨hj, by simp [h]⟩
    · subst h; exact ⟨hk, by simp⟩

/-- Setting bit `k` removes server `k` and no other: with distinct servers,
the new live list is the old one without server `k`. -/
theorem live_remove (sv : Array Endpoint S) (cnt m k : Nat) (hk : k < 64)
    (hks : k < S.val)
    (hdist : ∀ i j (hi : i < S.val) (hj : j < S.val), i < cnt → j < cnt →
      epOf(sv.val[i]'(by rw [sv.property]; exact hi)) =
        epOf(sv.val[j]'(by rw [sv.property]; exact hj)) → i = j)
    (hkc : k < cnt) :
    live sv cnt (m ||| 2 ^ k) =
      (live sv cnt m).filter (· ≠ epOf(sv.val[k]'(by rw [sv.property]; exact hks))) := by
  have hksl : k < sv.val.length := by rw [sv.property]; exact hks
  unfold live
  rw [List.filter_filterMap]
  apply List.filterMap_congr
  intro j hj
  rw [List.mem_range] at hj
  have hbit := bit_or m k j hk
  by_cases hjk : j = k
  · rw [hjk]
    have h1 : k < 64 ∧ (m ||| 2 ^ k) / 2 ^ k % 2 = 1 := (bit_or m k k hk).mpr (Or.inr rfl)
    simp only [h1, and_self, ↓reduceIte]
    by_cases hr : k < 64 ∧ m / 2 ^ k % 2 = 1
    · simp only [hr, and_self, ↓reduceIte, Option.filter_none]
    · have hr2 : ¬ (m / 2 ^ k % 2 = 1) := fun h => hr ⟨hk, h⟩
      simp only [true_and, hr2, ↓reduceIte, List.getElem?_eq_getElem hksl, Option.map_some,
        Option.filter_some, ne_eq, eq_self_iff_true, not_true_eq_false, decide_false,
        Bool.false_eq_true]
  · by_cases hr : j < 64 ∧ m / 2 ^ j % 2 = 1
    · have h1 : j < 64 ∧ (m ||| 2 ^ k) / 2 ^ j % 2 = 1 := hbit.mpr (Or.inl hr)
      simp only [h1, hr, and_self, ↓reduceIte, Option.filter_none]
    · have hnot : ¬ (j < 64 ∧ (m ||| 2 ^ k) / 2 ^ j % 2 = 1) := fun h => by
        rcases hbit.mp h with h | h
        · exact hr h
        · exact hjk h
      simp only [hnot, hr, ↓reduceIte]
      by_cases hjs : j < S.val
      · have hjsl : j < sv.val.length := by rw [sv.property]; exact hjs
        have hne : epOf(sv.val[j]'hjsl) ≠ epOf(sv.val[k]'hksl) :=
          fun h => hjk (hdist j k hjs hks hj hkc h)
        simp only [List.getElem?_eq_getElem hjsl, Option.map_some, Option.filter_some, ne_eq,
          hne, not_false_eq_true, decide_true, ↓reduceIte]
      · have hjn : sv.val.length ≤ j := by rw [sv.property]; omega
        simp only [List.getElem?_eq_none hjn, Option.map_none, Option.filter_none]


end DnsEngineTakeReplyFault
