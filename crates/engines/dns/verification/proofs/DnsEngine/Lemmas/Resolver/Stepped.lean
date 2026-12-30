import DnsEngine.Effect.Resolver.Build
import DnsEngine.Effect.Resolver.Scans

/-! # The clock moves on, and the shape stays -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P}

/-- `over` returns, and only a lookup that goes on is over. When it is not over but due, it has
work left. -/
@[step]
theorem over_returns (row : lookup.LookupRow) (now : U64) :
    lookup.over row now ⦃ why => (why ≠ none → row.state = .Live) ∧
      (why = none → row.state = .Live → row.next.val ≤ now.val → 0 < row.remaining.val) ⦄ := by
  unfold lookup.over
  cases row.state <;> step*

/-- What holds of every row, and still when a lookup ends, holds after `step`. -/
private theorem step_rows {P : Usize → lookup.LookupRow → Prop} (now : U64)
    (ends : ∀ slot row why, P slot row → row.state = .Live →
      P slot { row with state := .Ended why })
    (rows : Slice lookup.LookupRow) (i : Usize)
    (all : ∀ (slot : Usize) row, rows.val[slot.val]? = some row → P slot row) :
    resolver.Resolver.step_loop0 now rows i ⦃ after => after.length = rows.length ∧
      ∀ (slot : Usize) row, after.val[slot.val]? = some row → P slot row ⦄ := by
  unfold resolver.Resolver.step_loop0
  dsimp only
  split
  · next below =>
    step as ⟨row, row_⟩
    have at_ := at_row below row_
    step as ⟨why, live, _⟩
    cases why with
    | none =>
      step as ⟨next, next_⟩
      exact step_rows now ends rows next all
    | some why =>
      step as ⟨found, puts, found_, puts_⟩
      obtain rfl : row = found := row_.trans found_.symm
      step as ⟨next, next_⟩
      have all' (slot : Usize) (other : lookup.LookupRow)
          (there : (puts { row with state := .Ended why }).val[slot.val]? = some other) :
          P slot other := by
        rw [puts_, Slice.set_val_eq, List.getElem?_set] at there
        split at there
        · next same =>
          obtain rfl := UScalar.eq_of_val_eq same
          obtain ⟨-, rfl⟩ := by simpa using there
          exact ends _ _ _ (all _ _ at_) (live (by simp))
        · exact all slot other there
      step with step_rows now ends _ next all' as ⟨after, long, all₁⟩
      exact ⟨by simpa [puts_] using long, all₁⟩
  · exact (WP.spec_ok _).2 ⟨rfl, all⟩
termination_by rows.length - i.val
decreasing_by all_goals simp [*]; scalar_tac

private theorem step_links (now : U64) (links : Slice connections.ConnectionRow) (i : Usize) :
    resolver.Resolver.step_loop1 now links i ⦃ after => after.length = links.length ⦄ := by
  unfold resolver.Resolver.step_loop1
  step*
  simp [*]
termination_by links.length - i.val
decreasing_by all_goals scalar_decr_tac

/-- A later time fits as well. -/
theorem RowFits.later {set : resolver.Settings} {now later : U64} {row : lookup.LookupRow}
    {servers : List lookup.ServerRow} {attempts : List lookup.Attempt}
    (fits : RowFits set now row servers attempts) (after : now.val ≤ later.val) :
    RowFits set later row servers attempts :=
  { fits with
    attempts := fun a flies => (fits.attempts a flies).imp_right fun sent => sent.trans after }

theorem step_shape (lawful : MemoryLawful mem) (shaped : Shaped mem r)
    (now : fictionet_core.Time) :
    resolver.Resolver.step mem r now ⦃ _ r' => Shaped mem r' ⦄ := by
  obtain ⟨t, tables, shape⟩ := shaped
  unfold resolver.Resolver.step
  split
  · exact (WP.spec_ok _).2 ⟨t, tables, shape⟩
  step as ⟨time, time_⟩
  simp only [limit_eq, bind_ok]
  split
  · exact (WP.spec_ok _).2 ⟨t, tables, shape⟩
  next inside =>
  step with view_returns lawful.lookups tables.lookups as ⟨view, back, view_, stored⟩
  subst view_
  have later : r.now.val ≤ time.val := by scalar_tac
  step with step_rows (P := fun slot row => RowFits r.settings time row
      (t.serversOf r.settings slot row) (t.attemptsOf r.settings slot row)) time
    (fun slot row why fits live => { fits with
      asks := fun _ => fits.asks (by simp [live]), named := fun _ => fits.named (by simp [live]) })
    t.lookups 0#usize (fun slot row at_ => (shape.rows slot row at_).later later)
    as ⟨rows, many, fits⟩
  step with view_returns lawful.connections tables.connections as ⟨view, back', view_, stored'⟩
  subst view_
  step with step_links as ⟨links, long⟩
  have largest : (show U64 from now).val ≤ U64.max := by scalar_tac
  refine ⟨{ t with lookups := rows, connections := links },
    { tables with lookups := stored _ many, connections := stored' _ long }, ?_⟩
  exact {
    settings := shape.settings
    now := ⟨by scalar_tac, by simp only at largest ⊢; omega⟩
    servers := by simpa [← many] using shape.servers
    attempts := by simpa [← many] using shape.attempts
    oldest := shape.oldest
    means := shape.means
    rows := fits }

end DnsResolver
