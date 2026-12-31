import Http1Engine.Effect.Overrun.Fits
import Http1Engine.Effect.Returns.RunInv

/-! # Every accepted request has a row in the table -/

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns
open Http1EngineLengthBody (bind_eq_ok)
open Http1EngineReturns (RunInv)

set_option autoImplicit false

namespace Http1Timeout

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- The exchange table has a row for each request in the ring, and no
others. -/
structure Paired (s : Engine) : Prop where
  table : ExchangesOk s.server s.exchanges s.oldest s.rules
  start : s.rules.start.val < PENDING.val
  next : s.rules.next_number.val = (s.rules.first.val + s.rules.pending.val) % 2 ^ 64

theorem Paired.of_run (inv : RunInv s) (live : s.connection.live = true)
    (more : s.rules.stop_requests = false) : Paired s := by
  cases inv with
  | server inv =>
    have ring := inv.rules_inv
    have running : s.rules.stop_processing = false := by
      cases stop : s.rules.stop_processing
      · rfl
      · exact absurd (ring.procReq stop) (by simp [more])
    have h := ring.live (ring.open_ running).1
    exact ⟨by rw [inv.is_server]; exact inv.exch live, ring.start,
      by rw [h.next, h.first, h.count]; simp [Nat.add_mod]⟩
  | client inv =>
    have ring := inv.rules_inv
    have h := ring.live (ring.open_ more).1 (ring.open_ more).2.1
    exact ⟨by rw [inv.is_client]; exact inv.exch live, ring.start,
      by rw [h.next, h.first, h.count]; simp [Nat.add_mod]⟩

/-- A free place in the ring is a free row in the table. -/
theorem Paired.inserts {t : Engine} {row head info} (paired : Paired s)
    (run : rules.Http1.insert aR aM cB hH kK cC t s.rules.next_number head = ok (row, next))
    (table : t.exchanges = s.exchanges) (oldest : t.oldest = s.oldest)
    (took : Http1EngineRules.Took s.rules t.rules info) :
    row ≠ none :=
  (http1_insert_ok aR aM cB hH kK cC (by rw [table, oldest]; exact paired.table) took run).is_some

theorem insert_fits {n head row}
    (run : rules.Http1.insert aR aM cB hH kK cC s n head = ok (some row, next)) :
    Fits s next 0 0 := by
  cases http1_insert_effect aR aM cB hH kK cC _ _ _ _ _ run <;> grind only [Fits]

end Http1Timeout
