import Http1Engine.PublicReturns
import Http1Engine.Effect.Http1.Process
import Http1Engine.Effect.Http1.Processed
import Http1Engine.Effect.Http1.RetryFinishSending
import Http1Engine.Effect.Rules.Process
import Http1Engine.Effect.Rules.Processed

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EnginePorts Http1EngineRules

variable {r : connection.Rules PENDING}

private theorem blocks (fit : PendingFits r) {i : Usize} (inside : i < r.pending)
    (number : U64) (safe : Bool) : Returns (connection.Rules.blocks r i number safe) := by
  obtain ⟨j, slot⟩ := slot_returns r i fit.1 (((UScalar.lt_equiv _ _).mp inside).le.trans fit.2.1)
  simp only [Returns, blocks_iff]
  by_cases past : j ≥ PENDING
  · exact ⟨_, .badSlot j slot past rfl⟩
  have index : j.val < r.rows.val.length := by rw [rows_length]; scalar_tac
  exact ⟨_, .checked j slot past _ (List.getElem?_eq_getElem index) rfl⟩

private def scan (r : connection.Rules PENDING) (number : U64) (rt : connection.RequestTraits)
    (allowed : Bool) (i : Usize) : Result Bool :=
  match r.process_limit with
  | none => connection.Rules.process_loop0 r.rows r.start r.pending r.first r.next_number r.errors
      r.last r.stop_requests r.stop_processing r.recovery_gate number rt allowed i
  | some limit => connection.Rules.process_loop1 r.rows r.start r.pending r.first r.next_number r.errors
      r.last limit r.stop_requests r.stop_processing r.recovery_gate number rt allowed i

private theorem scan_step (r : connection.Rules PENDING) (n : U64) (rt : connection.RequestTraits)
    (allowed : Bool) (i : Usize) :
    scan r n rt allowed i = (do
      if i < r.pending then
        let blocked ← connection.Rules.blocks r i n rt.safe
        let j ← i + 1#usize
        scan r n rt (allowed && (¬ blocked)) j
      else ok allowed) := by
  cases limit : r.process_limit <;> simp only [scan, limit]
  · rw [connection.Rules.process_loop0.eq_1, ← limit]
  · rw [connection.Rules.process_loop1.eq_1]
    have same : { r with process_limit := some ‹U64› } = r := by rw [← limit]
    rw [same]

private theorem scan_returns (fit : PendingFits r) (n : U64) (rt : connection.RequestTraits)
    (allowed : Bool) (i : Usize) : Returns (scan r n rt allowed i) := by
  rw [scan_step]
  split
  · rename_i inside
    obtain ⟨_, block⟩ := blocks fit inside n rt.safe
    obtain ⟨j, inc, greater⟩ := Http1Bridge.usize_add_ok i 1#usize (by scalar_tac)
    rw [block, bind_ok, inc, bind_ok]
    exact scan_returns fit n rt _ j
  · exact ⟨_, rfl⟩
termination_by r.pending.val - i.val
decreasing_by scalar_tac

private theorem start (fit : PendingFits r) (n : U64) :
    ∃ b after, connection.Rules.process r n = ok (b, after) := by
  simp only [process_iff]
  cases stopped : r.stop_processing
  case true => exact ⟨_, _, .stopped stopped rfl rfl⟩
  by_cases limit : ∀ k, r.process_limit = some k → ¬ n > k
  case neg =>
    push Not at limit
    obtain ⟨k, set, late⟩ := limit
    exact ⟨_, _, .overLimit stopped k set late rfl rfl⟩
  obtain ⟨i, row⟩ := fit.row n
  by_cases past : i ≥ PENDING
  · exact ⟨_, _, .missed stopped limit i row past rfl rfl⟩
  have index : i.val < r.rows.val.length := by rw [rows_length]; scalar_tac
  have get := List.getElem?_eq_getElem index
  let w := r.rows.val[i.val]
  cases ready : processRowReady w
  case false => exact ⟨_, _, .notReady stopped limit i row past w get ready rfl rfl⟩
  have checked : Returns (processScan r n w.traits) := scan_returns fit n w.traits true 0#usize
  obtain ⟨b, result⟩ := checked
  cases b with
  | false => exact ⟨_, _, .blocked stopped limit i row past w get ready result rfl rfl⟩
  | true => exact ⟨_, _, .started stopped limit i row past w get ready result rfl rfl⟩

private theorem finish (fit : PendingFits r) (n : U64) :
    ∃ b after, connection.Rules.processed r n = ok (b, after) := by
  simp only [processed_iff]
  cases stopped : r.stop_processing
  case true => exact ⟨_, _, .stopped stopped rfl rfl⟩
  obtain ⟨i, row⟩ := fit.row n
  by_cases past : i ≥ PENDING
  · exact ⟨_, _, .missed stopped i row past rfl rfl⟩
  have index : i.val < r.rows.val.length := by rw [rows_length]; scalar_tac
  have get := List.getElem?_eq_getElem index
  by_cases running : r.rows.val[i.val].work = .Running
  · exact ⟨_, _, .finished stopped i row past _ get running rfl rfl⟩
  · exact ⟨_, _, .notRunning stopped i row past _ get running rfl rfl⟩

theorem process_returns (fit : PendingFits s.rules) (n : U64) :
    Returns (rules.Http1.process aR aM cB hH kK cC s n) := by
  obtain ⟨_, _, done⟩ := start fit n
  simp only [rules.Http1.process, done, bind_ok, uncurry_apply_pair]
  split <;> exact ⟨_, rfl⟩

theorem processed_returns (fit : PendingFits s.rules) (n : U64) :
    Returns (rules.Http1.processed aR aM cB hH kK cC s n) := by
  obtain ⟨_, _, done⟩ := finish fit n
  simp only [rules.Http1.processed, done, bind_ok, uncurry_apply_pair]
  split <;> exact ⟨_, rfl⟩

end Http1EngineReturns
