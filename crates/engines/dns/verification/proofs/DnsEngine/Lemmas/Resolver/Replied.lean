import DnsEngine.Effect.Resolver.Remembers
import DnsEngine.Effect.Resolver.ReplyWays
import DnsEngine.Lemmas.Resolver.Faulted
import DnsEngine.Lemmas.Resolver.Matches
import DnsEngine.Lemmas.Resolver.Stepped
import DnsEngine.Top.Resolver.Found

/-! # A reply is taken, and the shape stays -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables} {slot place : Usize}
  {row : lookup.LookupRow} {a : lookup.Attempt}

private theorem use_shape (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (shape : Shape r t) (at_ : t.lookups.val[slot.val]? = some row) (live : row.state ≠ .Free)
    (asked : (t.attemptsOf r.settings slot row)[place.val]? = some a) (found : message.Found)
    (named : ∀ new, found = .LeadsTo new → ∃ n : Dns.Name, n.Valid ∧
      DnsQueryWire.nameOf { row.question with «name» := new } = Dns.Name.flat n) :
    use mem r slot place found ⦃ _ r' => Shaped mem r' ⦄ := by
  cases found with
  | Data new =>
    obtain ⟨_, back, puts, takes, there⟩ := row_open lawful tables at_
    refine after_run takes (after_run there ?_)
    have c := changes_row (after := { row with state := .Free }) lawful tables takes there rfl
    exact (WP.spec_ok _).2 ⟨_, c.tables, c.shape shape rfl rfl {
      shape.rows slot row at_ with asks := by simp, named := by simp }⟩
  | LeadsTo new => exact follow_shape lawful tables shape at_ (named new rfl)
  | Bizarre => exact fault_shape lawful tables shape at_ live asked
  | NameError | NoData | Loop => exact end_shape lawful tables shape at_ live _

theorem reply_shape (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
    {octets : Slice U8} {msg : message.Message} {m : Dns.Message} (read : ReadFrom octets msg m)
    (at_ : t.lookups.val[slot.val]? = some row) (live : row.state ≠ .Free)
    (asked : (t.attemptsOf r.settings slot row)[place.val]? = some a) :
    resolver.Resolver.reply mem r slot place msg ⦃ _ r' => Shaped mem r' ⦄ := by
  have fits := shape.rows slot row at_
  obtain ⟨n, valid, named⟩ := fits.named live
  obtain ⟨known, before⟩ := fits.attempts a (List.mem_of_getElem? asked)
  obtain ⟨code, codes, code_⟩ := full_rcode_ok read
  simp only [resolver.Resolver.reply, tables.lookups, bind_ok, (slice_index_iff _ _ _).2 at_]
  refine WP.spec_bind (Pₘ := fun _ => True) (by cases row.mode <;> simp) fun required _ => ?_
  step with attempts_of_returns tables shape at_ as ⟨attempts, attempts_⟩
  rw [(slice_index_iff _ _ _).2 (attempts_ ▸ asked), bind_ok]
  simp only [truncated_ok read, codes, has_opt_ok read, bind_ok]
  split
  · refine WP.spec_bind (Pₘ := fun _ => True) (by cases a.route <;> simp [Route.is_udp])
      fun udp _ => ?_
    split
    · exact over_tcp_shape lawful tables shape at_ known
    · exact end_shape lawful tables shape at_ live _
  next whole =>
  split
  · split
    · exact end_shape lawful tables shape at_ live _
    · exact without_edns_shape lawful tables shape at_ known
  split
  · exact fault_shape lawful tables shape at_ live asked
  next fine =>
  obtain ⟨found, finds, -, is_⟩ := found_rfc octets msg m read row.question n valid named
    (Bool.eq_false_iff.2 whole) (by
      simpa [← code_, Dns.Rcode.noError, Dns.Rcode.nxDomain, UScalar.eq_equiv,
        or_iff_not_imp_left] using fine)
  have leads (new) (same : found = .LeadsTo new) : ∃ n : Dns.Name, n.Valid ∧
      DnsQueryWire.nameOf { row.question with «name» := new } = Dns.Name.flat n := by
    subst same
    obtain ⟨target, valid, named, -⟩ := is_
    exact ⟨target, valid, named⟩
  cases a.route with
  | Udp host remote =>
    step with view_returns lawful.roundTrips tables.roundTrips as ⟨view, back, view_, stored⟩
    subst view_
    step as ⟨time, time_⟩
    step with remember_returns (time := time) shape.oldest shape.means
      (by have := shape.now; omega)
      as ⟨oldest, trips, long, few, means⟩
    refine after_run finds ?_
    have := use_shape (r := { r with oldest, round_trips := back trips })
      (t := { t with roundTrips := trips }) lawful
      { tables with roundTrips := stored _ long }
      { shape with oldest := few, means := means } at_ live asked found leads
    cases found <;> exact this
  | Tcp key =>
    refine after_run finds ?_
    have := use_shape lawful tables shape at_ live asked found leads
    cases found <;> exact this

theorem take_below_shape (lawful : MemoryLawful mem) (shaped : Shaped mem r)
    (now : fictionet_core.Time) (route : fictionet_engine_dns.Route) {octets : Slice U8}
    {msg : message.Message} {m : Dns.Message} (read : ReadFrom octets msg m) :
    resolver.Resolver.take_below mem r now route msg ⦃ _ r' => Shaped mem r' ⦄ := by
  unfold resolver.Resolver.take_below
  step with step_shape lawful shaped now as ⟨taken, r₁, shaped₁⟩
  split
  swap
  · exact (WP.spec_ok _).2 shaped₁
  obtain ⟨t, tables, shape⟩ := shaped₁
  step with answered_returns tables shape read route as ⟨found, found_⟩
  cases found with
  | none => exact (WP.spec_ok _).2 ⟨t, tables, shape⟩
  | some at_ =>
    obtain ⟨slot, place⟩ := at_
    obtain ⟨row, a, at_, live, asked⟩ := found_ _ rfl
    step with reply_shape lawful tables shape read at_ (by simp [live]) asked as ⟨out, r', shaped'⟩
    exact shaped'

end DnsResolver
