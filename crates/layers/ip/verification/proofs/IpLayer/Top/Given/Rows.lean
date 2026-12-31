import IpLayer.Top.Given.Routing

/-! # The rows IP gets are the routes given, in their order

`Kept` says it of the routes of one family: each has its row, in the order of the list, or one of them is the default gateway and
the others have theirs. That one is the only default route of the family and never expires. `routing_kept4` and `routing_kept6`
prove it of `GivenRoutes.routing`. -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

set_option autoImplicit false

namespace IpGiven

/-- The row of IP for an IPv4 route through an IPv4 router. -/
def row4 (r : given.GivenRoute) : Option routes.Route4 :=
  match r.cidr.address, r.via_router with
  | .V4 net, .V4 via => some {
      «prefix» := core.num.U32.from_be_bytes net, prefix_len := r.cidr.length
      gateway := core.num.U32.from_be_bytes via, expires_at := expiry r.expires_at }
  | _, _ => none

/-- The row of IP for an IPv6 route through an IPv6 router. -/
def row6 (r : given.GivenRoute) : Option routes.Route6 :=
  match r.cidr.address, r.via_router with
  | .V6 net, .V6 via => some {
      «prefix» := core.num.U128.from_be_bytes net, prefix_len := r.cidr.length
      gateway := core.num.U128.from_be_bytes via, expires_at := expiry r.expires_at }
  | _, _ => none

/-- The IPv4 rows in use. -/
def rowsOf (table : given.Routing) : List routes.Route4 := table.routes4.val.take table.routes4_len.val

/-- The IPv6 rows in use. -/
def rowsOf6 (table : given.Routing) : List routes.Route6 := table.routes6.val.take table.routes6_len.val

section

variable {α G : Type} (row : given.GivenRoute → Option α) (width : α → U8) (router : α → G)

/-- What IP has of the routes `list` of the family whose rows `row` makes: `rows` and the default gateway, `none_` if it has
none. -/
def Kept (none_ : G) (list : List given.GivenRoute) (rows : List α) (gateway : G) : Prop :=
  rows = list.filterMap row ∧ gateway = none_ ∨
  ∃ before r after its, list = before ++ r :: after ∧ row r = some its ∧ width its = 0#u8 ∧ r.expires_at = none ∧
    gateway = router its ∧ rows = (before ++ after).filterMap row ∧
    ∀ other ∈ before ++ after, ∀ o, row other = some o → width o ≠ 0#u8

variable {row width router}

/-- Every row comes from a route of the list. -/
theorem Kept.origin {none_ gateway : G} {list : List given.GivenRoute} {rows : List α}
    (kept : Kept row width router none_ list rows gateway) {its : α} (mem : its ∈ rows) : ∃ r ∈ list, row r = some its := by
  rcases kept with ⟨rfl, -⟩ | ⟨before, r, after, _, rfl, -, -, -, -, rfl, -⟩ <;> obtain ⟨r, there, is⟩ := List.mem_filterMap.mp mem
  exacts [⟨r, there, is⟩, ⟨r, by grind, is⟩]

/-- Every route of the list has its row, or is the default gateway. -/
theorem Kept.all {none_ gateway : G} {list : List given.GivenRoute} {rows : List α}
    (kept : Kept row width router none_ list rows gateway) {r : given.GivenRoute} (mem : r ∈ list) {its : α}
    (is : row r = some its) : its ∈ rows ∨ width its = 0#u8 ∧ gateway = router its := by
  rcases kept with ⟨rfl, -⟩ | ⟨before, d, after, _, rfl, row_, zero, -, rfl, rfl, -⟩
  · exact .inl (List.mem_filterMap.mpr ⟨r, mem, is⟩)
  · by_cases same : r = d
    · cases row_.symm.trans (same ▸ is); exact .inr ⟨zero, rfl⟩
    · exact .inl (List.mem_filterMap.mpr ⟨r, by grind, is⟩)

/-- The default gateway is a default route of the list that never expires. -/
theorem Kept.gateway {none_ gateway : G} {list : List given.GivenRoute} {rows : List α}
    (kept : Kept row width router none_ list rows gateway) : gateway = none_ ∨
      ∃ r ∈ list, ∃ its, row r = some its ∧ width its = 0#u8 ∧ r.expires_at = none ∧ gateway = router its := by
  rcases kept with ⟨-, none_⟩ | ⟨before, r, after, its, rfl, is, zero, never, gateway, -, -⟩
  exacts [.inl none_, .inr ⟨r, by simp, its, is, zero, never, gateway⟩]

variable {own : List fictionet_core.addresses.Cidr} {all : List given.GivenRoute}
  {rows : given.Routing → List α} {gateway : given.Routing → G}

/-- The row a route has: none if it is the default gateway. -/
private def inTable (own : List fictionet_core.addresses.Cidr) (all : List given.GivenRoute)
    (row : given.GivenRoute → Option α) (r : given.GivenRoute) : Option α :=
  if isGateway own all r then none else row r

/-- One route puts its row behind the others, or is the default gateway. -/
private def Puts (own : List fictionet_core.addresses.Cidr) (all : List given.GivenRoute) (row : given.GivenRoute → Option α)
    (router : α → G) (rows : given.Routing → List α) (gateway : given.Routing → G) : Prop :=
  ∀ table r, (rows table).length < 8 →
    rows (routeStep own all table r) = rows table ++ (inTable own all row r).toList ∧
    gateway (routeStep own all table r) = if isGateway own all r then (row r).elim (gateway table) router else gateway table

private theorem foldl_rows (step : Puts own all row router rows gateway) (list : List given.GivenRoute) (table : given.Routing)
    (room : (rows table).length + list.length ≤ 8) :
    rows (list.foldl (routeStep own all) table) = rows table ++ list.filterMap (inTable own all row) ∧
      ((∀ r ∈ list, isGateway own all r = true → row r = none) →
        gateway (list.foldl (routeStep own all) table) = gateway table) := by
  induction list generalizing table with
  | nil => simp
  | cons r list ih =>
    simp only [List.length_cons] at room
    obtain ⟨put, is⟩ := step table r (by omega)
    have one := Option.length_toList_le (o := inTable own all row r)
    obtain ⟨later, same⟩ := ih (routeStep own all table r) (by rw [put, List.length_append]; omega)
    rw [List.foldl_cons, later, put, List.filterMap_cons]
    refine ⟨by cases inTable own all row r <;> simp, fun nothing => ?_⟩
    rw [same fun other mem => nothing other (List.mem_cons_of_mem _ mem), is]
    split <;> simp_all

private theorem kept {none_ : G} (step : Puts own all row router rows gateway)
    (reads : ∀ r other its o, row r = some its → row other = some o →
      width its = r.cidr.length ∧ isDefault r.via_router other = (width o == 0#u8))
    (few : all.length ≤ 8) (start : rows given.Routing.NONE = []) (unset : gateway given.Routing.NONE = none_) :
    Kept row width router none_ all (rows (all.foldl (routeStep own all) given.Routing.NONE))
      (gateway (all.foldl (routeStep own all) given.Routing.NONE)) := by
  have default {r its} (row_ : row r = some its) (is : isGateway own all r = true) :
      width its = 0#u8 ∧ r.expires_at = none ∧ all.countP (isDefault r.via_router) = 1 := by
    simp only [isGateway, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at is
    exact ⟨(reads r r its its row_ row_).1.trans (UScalar.eq_of_val_eq is.1.2), is.1.1.2, is.2⟩
  by_cases some_ : ∃ r ∈ all, isGateway own all r = true ∧ ∃ its, row r = some its
  · obtain ⟨r, mem, is, its, row_⟩ := some_
    obtain ⟨before, after, split⟩ := List.append_of_mem mem
    obtain ⟨zero, never, one⟩ := default row_ is
    have sole : ∀ other ∈ before ++ after, ∀ o, row other = some o → width o ≠ 0#u8 := fun other there o row_o none_ => by
      have itself : isDefault r.via_router r = true := by simp [(reads r r its its row_ row_).2, zero]
      have other_ : isDefault r.via_router other = true := by simp [(reads r other its o row_ row_o).2, none_]
      have := List.countP_pos_iff.mpr ⟨other, there, other_⟩
      simp only [split, List.countP_append, List.countP_cons, itself, ↓reduceIte] at one this
      omega
    have others : ∀ other ∈ before ++ after, isGateway own all other = true → row other = none := fun other there gateway_ =>
      Option.eq_none_iff_forall_ne_some.mpr fun o row_o => sole other there o row_o (default row_o gateway_).1
    have size := congrArg List.length split
    simp only [List.length_append, List.length_cons] at size
    obtain ⟨first, -⟩ := foldl_rows step before given.Routing.NONE (by simp [start]; omega)
    rw [start, List.nil_append] at first
    have short := List.length_filterMap_le (inTable own all row) before
    obtain ⟨put, set⟩ := step (before.foldl (routeStep own all) given.Routing.NONE) r (by rw [first]; omega)
    have gone : inTable own all row r = none := by simp [inTable, is]
    rw [gone, Option.toList_none, List.append_nil, first] at put
    obtain ⟨last, same⟩ := foldl_rows step after (routeStep own all (before.foldl (routeStep own all) given.Routing.NONE) r)
      (by rw [put]; omega)
    have whole : all.foldl (routeStep own all) given.Routing.NONE =
        after.foldl (routeStep own all) (routeStep own all (before.foldl (routeStep own all) given.Routing.NONE) r) := by
      rw [← List.foldl_cons, ← List.foldl_append, ← split]
    refine .inr ⟨before, r, after, its, split, row_, zero, never, ?_, ?_, sole⟩
    · rw [whole, same fun other there => others other (List.mem_append_right _ there), set]
      simp [is, row_]
    · rw [whole, last, put, ← List.filterMap_append]
      refine List.filterMap_congr fun other there => ?_
      simpa [inTable] using fun gateway_ => (others other there gateway_).symm
  · have nothing : ∀ r ∈ all, isGateway own all r = true → row r = none := fun r mem is =>
      Option.eq_none_iff_forall_ne_some.mpr fun its row_ => some_ ⟨r, mem, is, its, row_⟩
    obtain ⟨put, same⟩ := foldl_rows step all given.Routing.NONE (by simpa [start] using few)
    refine .inl ⟨?_, (same nothing).trans unset⟩
    rw [put, start, List.nil_append]
    refine List.filterMap_congr fun r mem => ?_
    simpa [inTable] using fun is => (nothing r mem is).symm

end

/-- A count below the table's size goes up by one. -/
private theorem count_succ {count : Usize} (room : count.val < 8) :
    (⟨count.bv + BitVec.ofNat _ 1⟩ : Usize).val = count.val + 1 := by
  obtain ⟨_, run, value⟩ := ok_of_spec (Usize.add_spec (x := count) (y := 1#usize) (by scalar_tac))
  rw [succ_ok _ room, ok.injEq] at run
  rw [run, value]; rfl

variable (own : List fictionet_core.addresses.Cidr) {all : List given.GivenRoute} (few : all.length ≤ 8)
include few

/-- **IP has the IPv4 routes given, in their order.** -/
theorem routing_kept4 :
    let table := all.foldl (routeStep own all) given.Routing.NONE
    Kept row4 (·.prefix_len) (·.gateway) 0#u32 all (rowsOf table) table.gateway4 := by
  refine kept (rows := rowsOf) (gateway := (·.gateway4)) ?_ ?_ few
    (by simp [rowsOf, given.Routing.NONE]) (by simp [given.Routing.NONE])
  · intro table r short
    have room : table.routes4_len.val < 8 := by simp [rowsOf] at short; omega
    obtain ⟨⟨net, len⟩, via, expires⟩ := r
    cases net <;> cases via <;> simp only [routeStep, inTable, row4, room, ↓reduceIte] <;> split_ifs <;>
      simp [rowsOf, count_succ room, take_set_succ, room]
  · rintro ⟨⟨net, _⟩, via, _⟩ ⟨⟨net', _⟩, via', _⟩ its o row_ row_o
    cases net <;> cases via <;> cases row_
    cases net' <;> cases via' <;> cases row_o
    simp [isDefault, sameFamily, u8_zero]

/-- **IP has the IPv6 routes given, in their order.** -/
theorem routing_kept6 :
    let table := all.foldl (routeStep own all) given.Routing.NONE
    Kept row6 (·.prefix_len) (·.gateway) 0#u128 all (rowsOf6 table) table.gateway6 := by
  refine kept (rows := rowsOf6) (gateway := (·.gateway6)) ?_ ?_ few
    (by simp [rowsOf6, given.Routing.NONE]) (by simp [given.Routing.NONE])
  · intro table r short
    have room : table.routes6_len.val < 8 := by simp [rowsOf6] at short; omega
    obtain ⟨⟨net, len⟩, via, expires⟩ := r
    cases net <;> cases via <;> simp only [routeStep, inTable, row6, room, ↓reduceIte] <;> split_ifs <;>
      simp [rowsOf6, count_succ room, take_set_succ, room]
  · rintro ⟨⟨net, _⟩, via, _⟩ ⟨⟨net', _⟩, via', _⟩ its o row_ row_o
    cases net <;> cases via <;> cases row_
    cases net' <;> cases via' <;> cases row_o
    simp [isDefault, sameFamily, u8_zero]

end IpGiven
