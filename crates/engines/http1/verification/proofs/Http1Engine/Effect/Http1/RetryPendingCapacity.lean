import Http1Engine.Effect.Http1.RetryRequestSend

open Aeneas Aeneas.Std Result fictionet_engine_http1
open Http1EngineRuns Http1EngineRules

set_option autoImplicit false

namespace Http1EnginePorts

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- On every public history an allowed request has both indices below
the capacity. Only a ring larger than half the address space can overflow. -/
theorem pending_bound_of_reached {now} {timed : Engine}
    (reached : RetryReached aR aM cB hH kK cC s)
    (time : rules.Http1.time aR aM cB hH kK cC s now = ok timed)
    (allowed : connection.Rules.request_allowed timed.rules = ok true) :
    timed.rules.start.val + timed.rules.pending.val ≤ 2 * (PENDING.val - 1) ∧
    (timed.rules.start.val + timed.rules.pending.val ≤ Usize.max ∨
      timed.rules.start.val + timed.rules.pending.val = Usize.max + 1) := by
  have safe := WriterSafe.of_reached aR aM cB hH kK cC reached
  have fit := (WriterSafe.time aR aM cB hH kK cC time safe).1
  have start := fit.1
  have sum := fit.2
  obtain ⟨_, _, _, capacity⟩ := request_allowed_true allowed
  omega

/-- The capacity check uses the available user slots. Any accepted
configuration also passes this check with a very large pending ring. -/
theorem fits_large_ring {config server}
    (fit : Http1.fits HEAD LINES PENDING USER WIRE aR aM cB hH kK cC config server = ok true) :
    ∃ p u, Http1.fits HEAD LINES p u WIRE aR aM cB hH kK cC config server = ok true ∧
      Usize.max < 2 * (p.val - 1) := by
  cases (http1_fits_iff aR aM cB hH kK cC _ _ _).mp fit with
  | pendingZero _ eq | userSmall _ _ eq | wireSmall _ _ _ _ _ eq
  | userPendingSmall _ _ _ _ _ _ _ _ eq => cases eq
  | checked _ _ i add enough _ _ _ cfg =>
    let u := Usize.ofNatCore Usize.max (by scalar_tac)
    have top : u.val = Usize.max := by simp [u]
    obtain ⟨p, sub, size⟩ := Library.ok_of_spec
      (Usize.sub_spec (x := u) (y := 5#usize) (by scalar_tac))
    exact ⟨p, u, (http1_fits_iff aR aM cB hH kK cC _ _ _).mpr
      (.checked (by scalar_tac) (by scalar_tac) i add enough p sub (by simp) cfg), by scalar_tac⟩

namespace PendingFits

variable {P : Usize}

private def ordinary : connection.Info :=
  { connection.Info.IDLE with
    received := true
    traits := { connection.Info.IDLE.traits with idempotent := true } }

/-- A history of the connection rules alone. It makes no claim about
a corresponding history of public engine calls. -/
inductive RuleHistory : connection.Rules P → Prop where
  | fresh {r} (made : connection.Rules.new P false = ok r) : RuleHistory r
  | sent {r next n} (before : RuleHistory r)
      (allowed : connection.Rules.request_allowed r = ok true)
      (send : connection.Rules.send_request r ordinary = ok (some n, next)) : RuleHistory next
  | received {r next} (before : RuleHistory r) (busy : 0 < r.pending.val)
      (receive : connection.Rules.final_received r false = ok next) : RuleHistory next

private structure Position (r : connection.Rules P) (start pending : Nat) : Prop where
  reached : RuleHistory r
  cursor : r.start.val = start
  length : r.pending.val = pending
  open_ : r.stop_requests = false
  recovery : r.recovery_gate = false
  last : r.last.val = 0

private theorem Position.allowed {r : connection.Rules P} {i n}
    (atPos : Position r i n) (room : n < P.val) :
    connection.Rules.request_allowed r = ok true := by
  have cleared : r.last = 0#usize := UScalar.eq_of_val_eq atPos.last
  simp [request_allowed_eq, requestAllowedVal, atPos.open_, atPos.recovery, cleared,
    UScalar.lt_equiv, atPos.length, room]

private theorem Position.send {r : connection.Rules P} {i n}
    (atPos : Position r i n) (cursor : i < P.val) (space : n < P.val)
    (fits : i + n ≤ Usize.max) : ∃ next : connection.Rules P,
      Position next i (n + 1) ∧ next.rows.val[(i + n) % P.val]? = some ordinary := by
  have allowed := atPos.allowed space
  have clean : ordinary.error = none := by simp [ordinary, connection.Info.IDLE]
  obtain ⟨number, next, send⟩ := (send_request_iff_fits allowed ordinary clean).mpr
    (by rw [atPos.cursor, atPos.length]; exact fits)
  obtain ⟨same, added, rows, eq⟩ := send_request_ok
    (by rwa [atPos.cursor]) (by rwa [atPos.length]) send
  change number = some r.next_number at same
  subst number
  change next = _ at eq
  refine ⟨next, ?_, ?_⟩
  · refine { reached := .sent atPos.reached allowed send, cursor := ?_, length := ?_,
             open_ := ?_, recovery := ?_, last := ?_ }
    all_goals simp [eq, rows.start, rows.pending, rows.gate, rows.last, atPos.cursor, atPos.length,
      atPos.recovery, atPos.last, ordinary, isLast, connection.Info.IDLE]
  · rw [eq]
    simp only [rows.rows, atPos.cursor, atPos.length]
    rw [List.getElem?_set_self (by simp; exact Nat.mod_lt _ (by omega))]

private theorem idle (i : Nat) (inside : i < P.val) :
    ∃ r : connection.Rules P, Position r i 0 := by
  induction i with
  | zero =>
    have new : ∃ r, connection.Rules.new P false = ok r := ⟨_, by unfold connection.Rules.new; rfl⟩
    obtain ⟨r, made⟩ := new
    have fresh := rules_new_post made
    exact ⟨r, {
      reached := .fresh made
      cursor := by rw [fresh.start]; rfl
      length := by rw [fresh.pending]; rfl
      open_ := fresh.stop_requests
      recovery := fresh.recovery_gate
      last := by rw [fresh.last]; rfl }⟩
  | succ i ih =>
    obtain ⟨r, atPos⟩ := ih (by omega)
    obtain ⟨sent, one, row⟩ := atPos.send (by omega) (by omega) (by scalar_tac)
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), ← one.cursor] at row
    have first := (oldest_iff sent (some ordinary)).mpr
      (.some (by have := one.length; scalar_tac) (by have := one.cursor; scalar_tac) ordinary row rfl)
    obtain ⟨j, inc, size⟩ := Http1Bridge.usize_add_ok sent.start 1#usize
      (by have := one.cursor; scalar_tac)
    have sub : sent.pending - 1#usize = ok 0#usize := by
      obtain ⟨_, sub, diff⟩ := Library.ok_of_spec
        (Usize.sub_spec (x := sent.pending) (y := 1#usize) (by have := one.length; scalar_tac))
      rw [sub]
      exact congrArg ok (UScalar.eq_of_val_eq (by have := one.length; scalar_tac))
    have clean : ordinary.error = none := by simp [ordinary, connection.Info.IDLE]
    have more : isLast ordinary = false := by simp [ordinary, isLast, connection.Info.IDLE]
    have remove := (remove_oldest_iff _ _).mpr
      (.some ordinary first sent.errors (by simp [clean, core.option.Option.is_some])
        sent.last (by simp [more]) j
        ((slot_iff _ _ _).mpr (.inRange _ inc (by have := one.cursor; scalar_tac) rfl)) _ sub rfl)
    have received := (rules_final_received_iff (closes := false)).mpr ⟨_, remove, rfl⟩
    exact ⟨_, {
      reached := .received one.reached (by rw [one.length]; decide) received
      cursor := by simp [size, one.cursor]
      length := rfl
      open_ := by simp [one.open_]
      recovery := rfl
      last := one.last }⟩

private theorem fill (i n : Nat) (inside : i < P.val) (room : n < P.val)
    (sum : i + n ≤ Usize.max + 1) : ∃ r : connection.Rules P, Position r i n := by
  induction n with
  | zero => exact idle i inside
  | succ n ih =>
    obtain ⟨r, atPos⟩ := ih (by omega) (by omega)
    obtain ⟨next, after, _⟩ := atPos.send inside (by omega) (by omega)
    exact ⟨next, after⟩

/-- The extra one is attained by the rules themselves. Send and retire
one request at a time to advance the cursor, then fill all but one slot.
The next index overflows even though a request is allowed. -/
theorem large_ring (large : Usize.max < 2 * (P.val - 1)) :
    ∃ r : connection.Rules P, RuleHistory r ∧ PendingFits r ∧
      connection.Rules.request_allowed r = ok true ∧
      r.start.val + r.pending.val = Usize.max + 1 ∧
      ∀ info : connection.Info, info.error = none →
        ¬ ∃ number next, connection.Rules.send_request r info = ok (number, next) := by
  have max : P.val ≤ Usize.max := by scalar_tac
  let i := Usize.max + 1 - (P.val - 1)
  have inside : i < P.val := by unfold i; omega
  have sum : i + (P.val - 1) = Usize.max + 1 := by unfold i; omega
  obtain ⟨r, atPos⟩ := fill i (P.val - 1) inside (by omega) sum.le
  have eq : r.start.val + r.pending.val = Usize.max + 1 := by
    rw [atPos.cursor, atPos.length, sum]
  have can := atPos.allowed (by omega)
  have safe : PendingFits r := ⟨by rwa [atPos.cursor], eq.le⟩
  apply Exists.intro r
  simp only [atPos.reached, safe, can, eq, true_and]
  intro info clean
  rw [send_request_iff_fits can info clean, eq]
  omega

end PendingFits
end Http1EnginePorts
