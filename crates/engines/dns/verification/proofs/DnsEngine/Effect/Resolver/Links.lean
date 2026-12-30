import CoreProofs.Lemmas.AddressSame
import DnsEngine.Effect.Lib.Search
import DnsEngine.Record.Resolver.Held
import DnsEngine.Record.Resolver.Memory

/-! # The connections of a resolver, and what the program says of them -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

/-- `with_key` finds a connection that has the key, open or to be closed. -/
theorem with_key_ok {rows : Slice connections.ConnectionRow} {key : U64} {found : Option Usize}
    (run : connections.with_key rows key = ok found) :
    (∃ place conn, found = some place ∧ rows.val[place.val]? = some conn ∧
        HasKey key conn) ∨
      found = none ∧ ∀ conn ∈ rows.val, ¬ HasKey key conn := by
  refine first_row (rows := rows)
    (Fits := HasKey key)
    (loop := connections.with_key_loop rows key)
    (fun i below r run => ?_) (fun i r past run => ?_) run <;>
    rw [connections.with_key_loop.eq_def] at run
  · simp only [show i < Slice.len rows by simpa using below, ↓reduceIte, bind_ok,
      index_eq rows i below, connections.ConnectionRow.key] at run
    cases link : (rows.val[i.val]).link <;> simp only [HasKey, link, bind_ok] at run ⊢
    case Free | Opening => exact .inr ⟨by simp, bind_ok_inv run⟩
    all_goals
      split at run <;> rename_i same
      · exact .inl ⟨by simp [same], (ok_inj run).symm⟩
      · exact .inr ⟨by simp [same], bind_ok_inv run⟩
  · simpa [past, eq_comm] using run

/-- The program is opening this connection from `host` to `remote`. -/
def BeingOpened (host : fictionet_core.addresses.Address)
    (remote : fictionet_core.addresses.Endpoint) (conn : connections.ConnectionRow) : Prop :=
  (∃ deadline, conn.link = .Opening deadline) ∧ conn.local = host ∧ conn.remote = remote

/-- `being_opened` finds a connection that the program is opening from `host` to `remote`. -/
theorem being_opened_ok {rows : Slice connections.ConnectionRow}
    {host : fictionet_core.addresses.Address} {remote : fictionet_core.addresses.Endpoint}
    {found : Option Usize} (run : connections.being_opened rows host remote = ok found) :
    (∃ place conn, found = some place ∧ rows.val[place.val]? = some conn ∧
        BeingOpened host remote conn) ∨
      found = none ∧ ∀ conn ∈ rows.val, ¬ BeingOpened host remote conn := by
  exact first_row (rows := rows) (Fits := BeingOpened host remote)
    (loop := connections.being_opened_loop rows host remote)
    (fun i below r run => by
      rw [connections.being_opened_loop.eq_def] at run
      simp only [show i < Slice.len rows by simpa using below, ↓reduceIte, bind_ok,
        index_eq rows i below, AddressSame.address_eq, AddressSame.endpoint_eq] at run
      cases link : (rows.val[i.val]).link <;> simp only [BeingOpened, link] at run ⊢
      case Opening =>
        split at run <;> rename_i same
        · exact .inl ⟨by simpa using same, (ok_inj run).symm⟩
        · exact .inr ⟨by simpa using same, bind_ok_inv run⟩
      all_goals exact .inr ⟨by simp, bind_ok_inv run⟩)
    (fun i r past run => by
      rw [connections.being_opened_loop.eq_def] at run
      simpa [past, eq_comm] using run) run

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t : Tables}

/-- `opened_or_not`: a connection that was being opened to `remote` has the link `link`. -/
theorem opened_or_not_ok (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    {host : fictionet_core.addresses.Address} {remote : fictionet_core.addresses.Endpoint}
    {link : connections.Link} {answer : Answer}
    (run : resolver.Resolver.opened_or_not mem r host remote link = ok (answer, r')) :
    answer = .Refused ∧ r' = r ∧ (∀ conn ∈ t.connections.val, ¬ BeingOpened host remote conn) ∨
      answer = .Consumed ∧ ∃ links conns, ∃ conn : connections.ConnectionRow,
        r' = { r with connections := links } ∧
        TablesOf mem r' { t with connections := conns } ∧ BeingOpened host remote conn ∧
        Puts t.connections.val conns.val conn { conn with link } := by
  simp only [resolver.Resolver.opened_or_not, tables.connections, bind_ok] at run
  obtain ⟨found, finds, run⟩ := bind_ok_inv run
  rcases being_opened_ok finds with ⟨place, conn', rfl, at_', opening⟩ | ⟨rfl, none_⟩
  swap
  · cases ok_inj run; exact .inl ⟨rfl, rfl, none_⟩
  obtain ⟨⟨_, back⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨⟨conn, puts⟩, there, run⟩ := bind_ok_inv run
  cases ok_inj run
  obtain ⟨at_, writes⟩ := row_put lawful.connections tables.connections takes there
  cases at_.symm.trans at_'
  exact .inr ⟨rfl, _, puts { conn' with link }, conn', rfl,
    { tables with connections := (writes _).1 }, opening, _, at_, (writes _).2⟩

end DnsResolver
