import DnsEngine.Effect.Lib.Returns
import DnsEngine.Effect.Names.WithCase
import DnsEngine.Effect.Resolver.Writes

/-! # A query that goes out keeps the shape -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib
open DnsEngineNotation

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r r' : resolver.Resolver M L S T C R D P} {t : Tables} {slot : Usize} {row : lookup.LookupRow}

private theorem send_returns (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (shape : Shape r t)
    (at_ : t.lookups.val[slot.val]? = some row) (left : 0 < row.remaining.val) {server : Usize}
    {servers : Slice lookup.ServerRow} (own : servers.val = t.serversOf r.settings slot row)
    (may : MayAsk row servers r.settings.sends_per_server server)
    {route : fictionet_engine_dns.Route} {draw : Draw} {wait : U64}
    (late : r.now.val + wait.val ≤ U64.max) :
    resolver.Resolver.send mem r slot server route draw wait ⦃ _ => True ⦄ := by
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  have fits := shape.rows slot row at_
  have places := shape.server_places inside
  have places' := shape.attempt_places inside
  have few := fits.servers
  have work := fits.work
  obtain ⟨⟨_, _⟩, takes, rfl, -⟩ := ok_of_spec (view_returns lawful.lookups tables.lookups)
  obtain ⟨⟨found, _⟩, place, is_, -⟩ :=
    ok_of_spec (Slice.index_mut_usize_spec t.lookups slot inside)
  obtain rfl : row = found :=
    (Option.some.inj ((List.getElem?_eq_getElem inside).symm.trans at_)).symm.trans is_.symm
  obtain ⟨first, product, first_⟩ := ok_of_spec
    (first_returns (slot := slot) (width := r.settings.servers) (s := t.servers)
      (count := row.servers) (by omega))
  obtain ⟨begins, product', begins_⟩ := ok_of_spec
    (first_returns (slot := slot) (s := t.attempts) places')
  obtain ⟨⟨_, _⟩, takes₁, rfl, -⟩ := ok_of_spec (view_returns lawful.servers tables.servers)
  obtain ⟨last, sum, last_⟩ := ok_of_spec (Usize.add_spec (x := first) (y := row.servers) (by
    have := t.servers.property; omega))
  obtain ⟨⟨asked, _⟩, part⟩ := part_returns (s := t.servers) last_ (by omega)
  obtain ⟨⟨_, _⟩, takes₂, rfl, -⟩ := ok_of_spec (view_returns lawful.attempts tables.attempts)
  obtain ⟨ends, sum', ends_⟩ := ok_of_spec (Usize.add_spec (x := begins) (y := r.settings.work) (by
    have := t.attempts.property; omega))
  obtain ⟨⟨flying, _⟩, part'⟩ := part_returns (s := t.attempts) ends_ (by omega)
  obtain ⟨own_, -⟩ := slice_range_mut_ok sum part
  obtain ⟨-, long, -⟩ := slice_range_mut_ok sum' part'
  rw [mul_val product] at own_
  have records (a : lookup.Attempt) (same : a.server = server) (sent : a.sent = r.now) :=
    ok_of_spec (record_returns (row := row) (attempts := flying) (a := a) (wait := wait)
      (by rw [Slice.length, long]; omega) left (sent ▸ late)
      (show MayAsk row asked r.settings.sends_per_server a.server by
        rw [same, MayAsk, own_]; rwa [MayAsk, own] at may))
  obtain ⟨opt, offers⟩ : ∃ opt,
      (if row.edns then ok (some row.udp_bytes) else ok none : Result (Option U16)) = ok opt := by
    split <;> exact ⟨_, rfl⟩
  obtain ⟨⟨_, _, _⟩, answer, -⟩ :=
    records { route, draw, opt, sent := r.now, server } rfl rfl
  exact after_run takes (after_run place (after_run offers (after_run product (after_run product'
    (after_run takes₁ (after_run sum (after_run part (after_run takes₂
      (after_run sum' (after_run part'
      (after_run answer (after_run (DnsEffect.Names.with_case_eq ..) (by simp)))))))))))))

private theorem map_set_same {α β : Type} (f : α → β) {rows : List α} {k : Nat} {was now : α}
    (at_ : rows[k]? = some was) (same : f now = f was) : (rows.set k now).map f = rows.map f := by
  refine List.ext_getElem? fun j => ?_
  rw [List.getElem?_map, List.getElem?_map, List.getElem?_set]
  split
  · next here =>
    subst here
    rw [at_, ite_eq_left (List.getElem?_eq_some_iff.mp at_).1]
    simp [same]
  · rfl

/-- Another row for the same server leaves the endpoints as they were. -/
theorem endpoints_set {servers : List lookup.ServerRow} {k : Nat} {was now : lookup.ServerRow}
    (at_ : servers[k]? = some was) (same : now.remote = was.remote) :
    endpoints (servers.set k now) = endpoints servers :=
  map_set_same _ at_ (by simp only [same])

theorem endpoints_fresh (servers : List lookup.ServerRow) :
    endpoints (servers.map fresh) = endpoints servers := by
  simp [endpoints, fresh, Function.comp_def]

/-- What `send` leaves fits: the query is one of the lookup's now, and it took one unit
of its work. -/
private theorem sent_shape (lawful : MemoryLawful mem) (tables : TablesOf mem r t)
    (shape : Shape r t)
    (at_ : t.lookups.val[slot.val]? = some row) {server : Usize}
    {route : fictionet_engine_dns.Route} {draw : Draw} {wait : U64} {out : Output}
    (run : resolver.Resolver.send mem r slot server route draw wait = ok (out, r')) :
    Shaped mem r' := by
  have inside := (List.getElem?_eq_some_iff.mp at_).1
  have fits := shape.rows slot row at_
  have places := shape.server_places inside
  have places' := shape.attempt_places inside
  have few := fits.servers
  have work := fits.work
  obtain ⟨t', row', servers, servers', own, own', -, tables', r'_, t'_, -, -, servers_, records,
    lookups, inside_, outside, own_, inside_', outside'⟩ := send_ok lawful tables at_ run
  obtain ⟨⟨next, -, row'_, more, less, over, was, udp, tcp, -, was_, servers'_, -, -⟩, room,
    own'_⟩ := record_ok records
  have long : servers'.val.length = row.servers.val := by
    have : servers.val.length = row.servers.val := by simp [servers_, Tables.serversOf]; omega
    rw [servers'_, List.length_set]; split <;> simp [this]
  have same : row'.servers = row.servers := by rw [row'_]
  have servers₁ : t'.serversOf r.settings slot row' = servers'.val := by
    rw [← inside_, Tables.serversOf, Tables.serversOf, same]
  have attempts₁ : t'.attemptsOf r.settings slot row' = own'.val.take row'.attempts.val := by
    rw [← inside_', List.take_take, min_eq_left (by omega)]; rfl
  refine ⟨t', tables', Shape.of_same (shape.row lookups
    (.of_part few ((congrArg List.length inside_).trans long) outside (by omega))
    (.of_part le_rfl (by rw [inside_', own'_, List.length_set, own_]; simp; omega) outside' places')
    (by rw [t'_]) ?_) (by rw [r'_])⟩
  rw [servers₁, attempts₁]
  exact {
    apart := by
      have kept := endpoints_set was_ (now := { was with
        tried := true, udp_sends := udp, tcp_sends := tcp
        next := if row.tcp then was.next else next }) rfl
      rw [servers'_, kept]
      split <;> simpa only [endpoints_fresh, servers_] using fits.apart
    servers := same ▸ few
    asks := fun some_ => same ▸ fits.asks (by rwa [row'_] at some_)
    named := fun some_ => by rw [row'_] at some_ ⊢; exact fits.named some_
    work := by omega
    preferred := by rw [row'_]; simp
    attempts := fun a flies => by
      rw [more, own'_, List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self room,
        own_, List.take_take, min_eq_left (by omega), List.mem_append] at flies
      rcases flies with old | new
      · exact same ▸ fits.attempts a old
      · obtain rfl : a = _ := by simpa using new
        have := (List.getElem?_eq_some_iff.mp was_).1
        refine ⟨?_, le_rfl⟩
        rw [same, ← long, servers'_, List.length_set]; exact this }

/-- `send` returns when the lookup has work left and may ask the server, and the shape stays. -/
theorem send_shape (lawful : MemoryLawful mem) (tables : TablesOf mem r t) (shape : Shape r t)
    (at_ : t.lookups.val[slot.val]? = some row) (left : 0 < row.remaining.val) {server : Usize}
    {servers : Slice lookup.ServerRow} (own : servers.val = t.serversOf r.settings slot row)
    (may : MayAsk row servers r.settings.sends_per_server server)
    {route : fictionet_engine_dns.Route} {draw : Draw} {wait : U64}
    (late : r.now.val + wait.val ≤ U64.max) :
    resolver.Resolver.send mem r slot server route draw wait ⦃ _ r' => Shaped mem r' ⦄ := by
  obtain ⟨⟨_, _⟩, run, -⟩ :=
    ok_of_spec (send_returns (route := route) (draw := draw) lawful tables shape at_ left own
      may late)
  exact run ▸ (WP.spec_ok _).2 (sent_shape lawful tables shape at_ run)

end DnsResolver
