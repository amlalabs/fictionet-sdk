import DnsEngine.Effect.Resolver.Turns
import DnsEngine.Lemmas.Resolver.Acts

/-! # A lookup asks again or ends, and the shape stays -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables} {slot : Usize} {row : lookup.LookupRow}

variable (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
  (at_ : t.lookups.val[slot.val]? = some row)
include lawful tables shape at_

/-- The row at `slot` and its servers can be written, and nothing else changes then. -/
private theorem servers_open : ∃ first last view back puts all back' own puts',
    slot * r.settings.servers = ok first ∧
    mem.coreconvertAsMutSelf_LookupsSliceLookupRowInst.as_mut r.lookups = ok (view, back) ∧
    Slice.index_mut_usize view slot = ok (row, puts) ∧
    mem.coreconvertAsMutSelf_ServersSliceServerRowInst.as_mut r.servers = ok (all, back') ∧
    first + row.servers = ok last ∧
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice lookup.ServerRow)
      all { start := first, «end» := last } = ok (own, puts') ∧
    own.val = t.serversOf r.settings slot row ∧ own.val.length = row.servers.val ∧
    ∀ (after : lookup.LookupRow) (new : Slice lookup.ServerRow), after.servers = row.servers →
      new.val.length = own.val.length → RowFits r.settings r.now after new.val
        (t.attemptsOf r.settings slot after) → ∃ t',
      let r' := { r with lookups := back (puts after), servers := back' (puts' new) }
      TablesOf mem r' t' ∧ Shape r' t' ∧ t'.lookups.val = t.lookups.val.set slot.val after := by
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  have places := shape.server_places inside
  have few := (shape.rows slot row at_).servers
  have most := t.servers.property
  obtain ⟨first, product, first_⟩ := ok_of_spec
    (first_returns (slot := slot) (s := t.servers) (width := r.settings.servers)
      (count := r.settings.servers) places)
  obtain ⟨view, back, puts, takes, place⟩ := row_open lawful tables at_
  obtain ⟨⟨_, back'⟩, takes', rfl, -⟩ := ok_of_spec (view_returns lawful.servers tables.servers)
  obtain ⟨last, sum, last_⟩ := ok_of_spec
    (Usize.add_spec (x := first) (y := row.servers) (by omega))
  obtain ⟨⟨own, puts'⟩, part⟩ := part_returns (s := t.servers) last_ (by omega)
  obtain ⟨-, own_, writes⟩ := changes_servers lawful tables at_ takes place takes' product sum part
  have long : own.val.length = row.servers.val := by
    rw [own_, Tables.serversOf, List.length_take, List.length_drop]; omega
  refine ⟨first, last, view, back, puts, _, back', own, puts', product, takes, place, takes', sum,
    part, own_, long, fun after new room same fits => ?_⟩
  obtain ⟨t', c, servers, attempts⟩ := writes after new room same
  refine ⟨t', c.tables, c.shape_own shape (.of_part few ?_ c.servers (by omega))
    (attempts ▸ .refl) ?_, c.lookups⟩
  · exact (congrArg List.length servers).trans (same.trans long)
  · have own' : t'.serversOf r.settings slot after = new.val := by
      rw [Tables.serversOf, room]; exact servers
    rw [own', Tables.attemptsOf, attempts]
    exact fits

theorem end_shape (live : row.state ≠ .Free) (why : Failure) :
    resolver.Resolver.end mem r slot why ⦃ _ r' => Shaped mem r' ⦄ := by
  have fits := shape.rows slot row at_
  obtain ⟨_, back, puts, takes, place⟩ := row_open lawful tables at_
  refine after_run takes (after_run place ?_)
  have c := changes_row (after := { row with state := .Ended why }) lawful tables takes place rfl
  exact (WP.spec_ok _).2 ⟨_, c.tables, c.shape shape rfl rfl { fits with
    asks := fun _ => fits.asks live, named := fun _ => fits.named live }⟩

theorem over_tcp_shape {server : Usize} (known : server.val < row.servers.val) :
    resolver.Resolver.again_over_tcp mem r slot server ⦃ _ r' => Shaped mem r' ⦄ := by
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  have fits := shape.rows slot row at_
  have places := shape.server_places inside
  have few := fits.servers
  unfold resolver.Resolver.again_over_tcp
  step with servers_of_returns tables shape at_ as ⟨servers, servers_⟩
  have long : servers.length = row.servers.val := by
    simp [servers_, Tables.serversOf]; omega
  step as ⟨s, s_⟩
  rw [eligible_eq, bind_ok]
  obtain ⟨_, back, puts, takes, place⟩ := row_open lawful tables at_
  refine after_run takes (after_run place ?_)
  refine WP.spec_bind (Pₘ := fun first => ∀ place, first = some place → place = server)
    (by split <;> simp [eq_comm]) fun preferred preferred_ => ?_
  have c := changes_row (after := { row with
    attempts := 0#usize, next := r.now, tcp := true, preferred }) lawful tables takes place rfl
  step with spend_shape lawful c.tables (c.shape shape rfl rfl { fits with
    work := by have := fits.work; simp only; scalar_tac
    preferred := fun place same => preferred_ place same ▸ known
    attempts := by simp [Tables.attemptsOf] }) (List.getElem?_eq_some_iff.mp c.at_).1
    as ⟨r', t', tables', shape', _⟩
  exact ⟨t', tables', shape'⟩

theorem without_edns_shape {server : Usize} (known : server.val < row.servers.val) :
    resolver.Resolver.again_without_edns mem r slot server ⦃ _ r' => Shaped mem r' ⦄ := by
  have fits := shape.rows slot row at_
  obtain ⟨first, last, _, back, puts, _, back', own, puts', product, takes, place, takes', sum,
    part, own_, long, writes⟩ := servers_open lawful tables shape at_
  refine after_run product (after_run takes (after_run place (after_run takes' (after_run sum
    (after_run part ?_)))))
  step with new_round_returns own as ⟨fresh_, fresh__⟩
  step as ⟨s, puts₁, s_, puts₁_⟩
  obtain ⟨t', tables', shape', set⟩ := writes { row with
    attempts := 0#usize, next := r.now, edns := false, preferred := none }
    (puts₁ { s with next := r.now }) rfl (by simp [puts₁_, fresh__]) { fits with
      apart := by
        rw [puts₁_, Slice.set_val_eq, endpoints_set (was := s)
          (now := { s with next := r.now }) (by simp [s_]) rfl, fresh__,
          endpoints_fresh, own_]
        exact fits.apart
      work := by have := fits.work; simp only; scalar_tac
      preferred := by simp
      attempts := by simp [Tables.attemptsOf] }
  step with spend_shape lawful tables' shape'
    (by simpa [Slice.length, set] using (List.getElem?_eq_some_iff.mp at_).1)
    as ⟨r', t₁, tables₁, shape₁, _⟩
  exact ⟨t₁, tables₁, shape₁⟩

theorem follow_shape {new : names.Name} (named : ∃ n : Dns.Name, n.Valid ∧
      DnsQueryWire.nameOf { row.question with «name» := new } = Dns.Name.flat n) :
    resolver.Resolver.follow mem r slot new ⦃ _ r' => Shaped mem r' ⦄ := by
  have fits := shape.rows slot row at_
  obtain ⟨first, last, _, back, puts, _, back', own, puts', product, takes, place, takes', sum,
    part, own_, long, writes⟩ := servers_open lawful tables shape at_
  refine after_run product (after_run takes (after_run place (after_run takes' (after_run sum
    (after_run part ?_)))))
  obtain ⟨renews, run, -⟩ := ok_of_spec (follow_loop_returns own r.now 0#usize)
  have renews_ := follow_loop_ok run
  let after : lookup.LookupRow := { row with
    question := { row.question with «name» := new }, attempts := 0#usize, next := r.now
    tcp := row.tcp_first, preferred := none }
  have follows : lookup.follow row own new r.now = ok (after, renews) := by
    simp only [lookup.follow, run, bind_ok, after]
  refine after_run follows ?_
  obtain ⟨t', tables', shape', -⟩ := writes after renews rfl (by simp [renews_]) { fits with
      apart := by simpa [renews_, own_, endpoints, renewed, Function.comp_def] using fits.apart
      work := by have := fits.work; simp only [after]; scalar_tac
      preferred := by simp [after]
      attempts := by simp [Tables.attemptsOf, after]
      named := fun _ => named }
  exact (WP.spec_ok _).2 ⟨t', tables', shape'⟩

end DnsResolver
