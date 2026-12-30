import DnsEngine.Lemmas.Resolver.Connections
import DnsEngine.Record.Resolver.Blocked

/-! # A place for a new connection -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

/-- `free` finds a free place. -/
theorem free_ok {rows : Slice connections.ConnectionRow} {found : Option Usize}
    (run : connections.free rows = ok found) :
    (∃ place conn, found = some place ∧ rows.val[place.val]? = some conn ∧ conn.link = .Free) ∨
      found = none ∧ ∀ conn ∈ rows.val, conn.link ≠ .Free := by
  refine first_row (rows := rows) (Fits := fun conn : connections.ConnectionRow => conn.link = .Free)
    (loop := connections.free_loop rows) (fun i below r run => ?_) (fun i r past run => ?_) run <;>
    rw [connections.free_loop.eq_def] at run
  · simp only [show i < Slice.len rows by simpa using below, ↓reduceIte, bind_ok,
      index_eq rows i below] at run
    cases link : (rows.val[i.val]).link <;>
      simp only [link, bind_ok, Bool.false_eq_true, ↓reduceIte] at run ⊢
    case Free => exact .inl ⟨trivial, (ok_inj run).symm⟩
    all_goals exact .inr ⟨nofun, bind_ok_inv run⟩
  · simpa [past, eq_comm] using run

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables}

/-- `in_use` answers whether the connection is `InUse`. -/
theorem in_use_iff (tables : TablesOf mem r t)
    (apart : ∀ slot row, t.Going slot row → (endpoints (t.serversOf r.settings slot row)).Nodup)
    {key : U64} {remote : fictionet_core.addresses.Endpoint} {b : Bool}
    (run : resolver.Resolver.in_use mem r key remote = ok b) :
    b = true ↔ InUse r.settings t r.now key remote := by
  rw [in_use_ok tables apart run]
  constructor
  · rintro ⟨slot, row, going, used⟩
    exact ⟨slot, _, going.held, going.2, used⟩
  · rintro ⟨slot, x, held, live, used⟩
    obtain ⟨row, at_, rfl⟩ := Option.map_eq_some_iff.1 held
    exact ⟨slot, row, ⟨at_, live⟩, used⟩

/-- `out_of_use` finds an open connection that is not in use. -/
theorem out_of_use_ok (tables : TablesOf mem r t)
    (apart : ∀ slot row, t.Going slot row → (endpoints (t.serversOf r.settings slot row)).Nodup)
    {found : Option U64} (run : resolver.Resolver.out_of_use mem r = ok found) :
    match (generalizing := false) found with
    | some key => ∃ conn ∈ t.connections.val, conn.link = .Open key ∧
        ¬ InUse r.settings t r.now key conn.remote
    | none => ∀ conn ∈ t.connections.val, ∀ key, conn.link = .Open key →
        InUse r.settings t r.now key conn.remote := by
  simp only [resolver.Resolver.out_of_use, tables.connections, bind_ok] at run
  suffices ∀ i : Usize, resolver.Resolver.out_of_use_loop mem r.opened r.now r.draw r.oldest
      r.settings r.lookups r.servers r.attempts r.connections r.round_trips r.addresses r.ports
      t.connections i = ok found → match (generalizing := false) found with
      | some key => ∃ conn ∈ t.connections.val, conn.link = .Open key ∧
          ¬ InUse r.settings t r.now key conn.remote
      | none => ∀ conn ∈ t.connections.val.drop i.val, ∀ key, conn.link = .Open key →
          InUse r.settings t r.now key conn.remote by simpa using this _ run
  clear run
  intro i run
  induction low : t.connections.val.length - i.val using Nat.strongRecOn generalizing i with
  | ind _ ih =>
  subst low
  rw [resolver.Resolver.out_of_use_loop.eq_def] at run
  by_cases below : i.val < t.connections.val.length
  · simp only [show i < Slice.len t.connections by simpa using below, ↓reduceIte, bind_ok,
      index_eq t.connections i below, connections.ConnectionRow.open] at run
    have after (here : ∀ key, (t.connections.val[i.val]).link = .Open key →
        InUse r.settings t r.now key (t.connections.val[i.val]).remote)
        (run : (do
          let next ← i + 1#usize
          resolver.Resolver.out_of_use_loop mem r.opened r.now r.draw r.oldest r.settings
            r.lookups r.servers r.attempts r.connections r.round_trips r.addresses r.ports
            t.connections next) = ok found) : match (generalizing := false) found with
          | some key => ∃ conn ∈ t.connections.val, conn.link = .Open key ∧
              ¬ InUse r.settings t r.now key conn.remote
          | none => ∀ conn ∈ t.connections.val.drop i.val, ∀ key, conn.link = .Open key →
              InUse r.settings t r.now key conn.remote := by
      obtain ⟨next, step, run⟩ := bind_ok_inv run
      have step : next.val = i.val + 1 := by simpa using add_val step
      have rest := ih _ (by omega) next run rfl
      cases found with
      | some => exact rest
      | none =>
        rw [List.drop_eq_getElem_cons below]
        exact List.forall_mem_cons.2 ⟨here, step ▸ rest⟩
    cases link : (t.connections.val[i.val]).link <;> simp only [link, bind_ok] at run
    case Open key =>
      obtain ⟨used, uses, run⟩ := bind_ok_inv run
      have iff := in_use_iff tables apart uses
      cases used with
      | true => exact after (fun own is_ => by cases link.symm.trans is_; exact iff.1 rfl) run
      | false =>
        cases ok_inj run
        exact ⟨_, List.getElem_mem below, link, fun used => nomatch iff.2 used⟩
    all_goals exact after (by simp [link]) run
  · simp only [show ¬ i < Slice.len t.connections by simpa using below, ↓reduceIte] at run
    cases ok_inj run
    simp [List.drop_eq_nil_of_le (Nat.not_lt.1 below)]

end DnsResolver
