import StackProofs.Acceptance.NextHop
import IpLayer.Top.Given.Routing
import IpLayer.Top.Form.State
import IpLayer.Top.OnLink

/-! # The first hop IP chooses for a packet from an address it holds

`best_router` and `no_router` say which route of the program the router that IP takes, or its lack, comes from.
`hop4_right` says of `hop4WithStatic`, with no Redirect, what the clause `StationsRight` asks of a hop: the
destination itself when it is on the link, a broadcast address or a group, and else a router of the best route
that leads there now. The routes and the default gateway are those `GivenRoutes.routing` reads from the routes
the program gave. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerHost IpLayerTop IpLayerWire

set_option autoImplicit false

namespace StackAccept

/-- The addresses and prefix lengths of IP, as the text has them. -/
abbrev netsOf (e4 : List Cidr4) : List (Nat × Nat) := e4.map fun c => (c.address.val, c.«prefix».val)

/-! ## Networks and broadcast addresses -/

/-- The broadcast address of a network, as the text says it. -/
theorem directed_iff {c : Cidr4} (short : c.«prefix».val < 31) (a : Nat) :
    (directed c).toNat = a ↔ Shares false (c.address.val, c.«prefix».val) a ∧
      a % 2 ^ (32 - c.«prefix».val) = 2 ^ (32 - c.«prefix».val) - 1 := by
  have size := Nat.two_pow_pos (32 - c.«prefix».val)
  have known := broadcastOf4_iff c a
  simp only [BroadcastOf4, short, true_and] at known
  rw [eq_comm, ← known]
  refine Iff.trans ?_ (Nat.div_mod_unique size).symm
  rw [Nat.mul_comm, Nat.add_comm]
  exact ⟨fun same => ⟨same.symm, Nat.sub_lt size Nat.one_pos⟩, fun same => same.1.symm⟩

/-- The broadcast addresses of the text are those IP and Link know. -/
theorem toAll_iff (e4 : List Cidr4) (a : Nat) :
    ToAll (netsOf e4) a ↔ a = 2 ^ 32 - 1 ∨ a = 0xa9feffff ∨ ∃ c ∈ e4, c.«prefix».val < 31 ∧ (directed c).toNat = a := by
  unfold ToAll
  simp only [List.mem_map, exists_exists_and_eq_and]
  exact or_congr_right (or_congr_right (exists_congr fun c => and_congr_right fun _ =>
    and_congr_right fun short => (directed_iff short a).symm))

/-- A router is a broadcast address for the code when it is one by the text. -/
theorem bcastHop4_iff (e4 : List Cidr4) (hop : U32) : bcastHop4 e4 hop = true ↔ ToAll (netsOf e4) hop.val :=
  (IpLayerTop.bcastHop4_iff e4 hop).trans (toAll_iff e4 hop.val).symm

/-- No broadcast address of a network of the interface is a group. -/
theorem toAll_not_multicast {held : List (Nat × Nat)} (valid : ∀ c ∈ held, c.1 / 2 ^ 24 < 224) {a : Nat}
    (all : ToAll held a) : a / 2 ^ 28 ≠ 14 := by
  rcases all with rfl | rfl | ⟨c, mem, -, shares, ones⟩
  · decide
  · decide
  · have low := valid c mem
    change a / 2 ^ (32 - c.2) = c.1 / 2 ^ (32 - c.2) at shares
    generalize 32 - c.2 = n at shares ones
    intro group
    by_cases long : n ≤ 28
    · have cut (x : Nat) : x / 2 ^ n / 2 ^ (28 - n) = x / 2 ^ 28 := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_cancel' long]
      have same := cut a
      rw [shares, cut] at same
      omega
    · have bit : (a % 2 ^ n).testBit 28 = (2 ^ n - 1).testBit 28 := by rw [ones]
      rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_eq_decide_div_mod_eq, group] at bit
      simp [Nat.lt_of_not_le long] at bit

/-! ## The routes the program gave -/

/-- The row of IP for an IPv4 route through an IPv4 router. -/
private def rowOf (r : given.GivenRoute) : Option routes.Route4 :=
  match r.cidr.address, r.via_router with
  | .V4 net, .V4 via => some {
      «prefix» := core.num.U32.from_be_bytes net, prefix_len := r.cidr.length
      gateway := core.num.U32.from_be_bytes via, expires_at := IpGiven.expiry r.expires_at }
  | _, _ => none

/-- The IPv4 rows in use. -/
def rowsOf (table : given.Routing) : List routes.Route4 := table.routes4.val.take table.routes4_len.val

/-- An IPv4 default route through a router that is not the host itself. -/
private abbrev default4 (own : List fictionet_core.addresses.Cidr) : given.GivenRoute → Bool :=
  IpGiven.isDefault own (.V4 (Array.repeat 4#usize 0#u8))

private theorem isDefault_v4 (own : List fictionet_core.addresses.Cidr) (via : Std.Array U8 4#usize) :
    IpGiven.isDefault own (.V4 via) = default4 own := by
  funext ⟨⟨net, _⟩, router, _, _⟩
  cases net <;> cases router <;> rfl

/-- One of the routes `all` goes at the end of the rows, or is their only default route and stands in no row. -/
private theorem routeStep_rows (own : List fictionet_core.addresses.Cidr) (all : List given.GivenRoute)
    (table : given.Routing) (r : given.GivenRoute) (room : table.routes4_len.val < 8) :
    let next := IpGiven.routeStep own all table r
    next.routes4_len.val ≤ table.routes4_len.val + 1 ∧
    (rowsOf next = rowsOf table ++ (rowOf r).toList ∧ next.gateway4 = table.gateway4 ∨
      rowsOf next = rowsOf table ∧ all.countP (default4 own) = 1 ∧ default4 own r = true ∧ r.expires_at = none ∧
        ∃ row, rowOf r = some row ∧ row.prefix_len.val = 0 ∧ next.gateway4 = row.gateway) := by
  have succ : (⟨table.routes4_len.bv + BitVec.ofNat _ 1⟩ : Usize).val = table.routes4_len.val + 1 := by
    obtain ⟨z, run, value⟩ := Library.ok_of_spec (Usize.add_spec (x := table.routes4_len) (y := 1#usize) (by scalar_tac))
    rw [IpGiven.succ_ok _ room] at run
    rw [Library.ok_inj run, value]; rfl
  obtain ⟨⟨net, len⟩, via, pref, expires⟩ := r
  cases net <;> cases via <;> simp only [IpGiven.routeStep, rowOf, room, ↓reduceIte]
  case V4.V4 net via =>
    split_ifs with default
    · simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at default
      obtain ⟨⟨⟨other, never⟩, zero⟩, one⟩ := default
      rw [isDefault_v4] at one
      exact ⟨Nat.le_succ _, .inr ⟨rfl, one, by simpa [IpGiven.isDefault, IpGiven.sameFamily, zero] using other,
        never, _, rfl, zero, rfl⟩⟩
    · refine ⟨succ.le, .inl ⟨?_, rfl⟩⟩
      simp only [rowsOf, succ, Array.set_val_eq, Option.toList_some]
      exact IpGiven.take_set_succ _ _ _ (by simp; omega)
  all_goals (try split_ifs) <;> exact ⟨Nat.le_succ _, .inl ⟨(List.append_nil _).symm, by trivial⟩⟩

/-- What IP has of the routes given: a row for each that is not the default gateway, and nothing else. -/
private structure Holds (own : List fictionet_core.addresses.Cidr) (rs : List given.GivenRoute)
    (table : given.Routing) : Prop where
  few : table.routes4_len.val ≤ rs.length
  origin : ∀ row ∈ rowsOf table, ∃ r ∈ rs, rowOf r = some row
  all : ∀ r ∈ rs, ∀ row, rowOf r = some row → row ∈ rowsOf table ∨
    row.prefix_len.val = 0 ∧ (row.gateway ≠ 0#u32 → table.gateway4 ≠ 0#u32)
  gateway : table.gateway4 = 0#u32 ∨
    ∃ r ∈ rs, default4 own r = true ∧
      ∃ row, rowOf r = some row ∧ row.prefix_len.val = 0 ∧ r.expires_at = none ∧ row.gateway = table.gateway4

/-- A gateway held is a default route, so the only default route of all finds none held. -/
private theorem holds_routing (own : List fictionet_core.addresses.Cidr) {all : List given.GivenRoute}
    (few : all.length ≤ 8) {rs : List given.GivenRoute} (first : rs <+: all) :
    Holds own rs (rs.foldl (IpGiven.routeStep own all) given.Routing.NONE) := by
  induction rs using List.reverseRecOn with
  | nil =>
    have empty : given.Routing.NONE.routes4_len.val = 0 := by simp [given.Routing.NONE]
    exact ⟨by simp [empty], by simp [rowsOf, empty], by simp, .inl (by simp [given.Routing.NONE])⟩
  | append_singleton done r ih =>
    have within := first.length_le
    simp only [List.length_append, List.length_singleton] at within
    obtain ⟨short, origin, every, gateway⟩ := ih ((List.prefix_append ..).trans first)
    have free (one : all.countP (default4 own) = 1) (is : default4 own r = true) :
        (done.foldl (IpGiven.routeStep own all) given.Routing.NONE).gateway4 = 0#u32 :=
      gateway.resolve_right fun ⟨old, there, default, _⟩ => by
        have two := first.sublist.countP_le (p := default4 own)
        have := List.countP_pos_iff.mpr ⟨old, there, default⟩
        simp only [List.countP_append, List.countP_singleton, is, ↓reduceIte] at two
        omega
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    obtain ⟨len, step⟩ := routeStep_rows own all _ r (Nat.lt_of_le_of_lt short (by omega))
    constructor
    · grind
    all_goals rcases step with ⟨rows, same⟩ | ⟨rows, one, is_, never, row, is, zero, same⟩ <;> grind

private theorem rowOf_reads {r : given.GivenRoute} {row : routes.Route4} (is : rowOf r = some row) :
    row.prefix_len = r.cidr.length ∧ row.gateway.val = valueOf r.via_router ∧
      row.expires_at = IpGiven.expiry r.expires_at := by
  obtain ⟨⟨net, len⟩, via, pref, expires⟩ := r
  cases net <;> cases via <;> cases is
  exact ⟨rfl, rfl, rfl⟩

private theorem row_of_leads {clock : Int} {dst : Nat} {r : given.GivenRoute} (leads : Leads clock dst r) :
    ∃ row, rowOf r = some row := by
  obtain ⟨net, via, -⟩ := leads
  obtain ⟨⟨_ | _, len⟩, _ | _, pref, expires⟩ := r <;> simp_all [isV6, rowOf]

/-- A route with no expiry is live at every time a clock can show. -/
private theorem never_expires {now : Nat} (soon : now < U64.max) : now < (IpGiven.expiry none).val := by
  have value : (IpGiven.expiry none).val = U64.max := by simp [IpGiven.expiry, U64.max, U64.rMax, U64.numBits]
  rwa [value]

/-- A row matches when its route leads there now. -/
private theorem matches_iff {r : given.GivenRoute} {row : routes.Route4} (is : rowOf r = some row) {clock : Int}
    (soon : clock.toNat / 1000 < U64.max) (dst : U32) :
    routeMatches4 (clock.toNat / 1000) dst.bv (toSpecRoute4 row) ↔ Leads clock dst.val r := by
  obtain ⟨⟨net, len⟩, via, pref, expires⟩ := r
  cases net <;> cases via <;> cases is
  rename_i net via
  have live : clock.toNat / 1000 < (IpGiven.expiry expires).val ↔
      ∀ t, expires = some t → clock.toNat / 1000 ≤ t.val.toNat / 1000 := by
    cases expires with
    | none => simpa using never_expires soon
    | some t =>
      have small : t.val.toNat / 1000 < 2 ^ 64 := by scalar_tac
      have stored : (IpGiven.microsMs t).val = t.val.toNat / 1000 := Nat.mod_eq_of_lt small
      simp only [IpGiven.expiry, core.num.U64.saturating_add_val_eq, stored, Option.some.injEq, forall_eq']
      scalar_tac
  have router : (core.num.U32.from_be_bytes via).bv ≠ 0#32 ↔ (core.num.U32.from_be_bytes via).val ≠ 0 :=
    not_congr ⟨fun zero => congrArg BitVec.toNat zero, fun zero => BitVec.eq_of_toNat_eq zero⟩
  simp only [routeMatches4, toSpecRoute4, Leads, isV6, valueOf, true_and, live, router]
  constructor
  · rintro ⟨now, size, named, net⟩
    exact ⟨named, size, now, ((same_network4_iff _ _ _ size).mp net).symm⟩
  · rintro ⟨named, size, now, net⟩
    exact ⟨now, size, named, (same_network4_iff _ _ _ size).mpr net.symm⟩

/-! ## The router -/

variable {own : List fictionet_core.addresses.Cidr} {rs : List given.GivenRoute} {selected : Option U32} {dst : U32} {clock : Int}

/-- The router that IP takes, of the row it selected or else the default gateway, is the one of a best route. -/
theorem best_router {hop : U32} (few : rs.length ≤ 8) (soon : clock.toNat / 1000 < U64.max)
    (chosen : LongestPrefixRoute4 ((rowsOf (rs.foldl (IpGiven.routeStep own rs) given.Routing.NONE)).map toSpecRoute4)
      dst.bv (clock.toNat / 1000) (selected.map UScalar.bv))
    (router : selected = some hop ∨ selected = none ∧
      (rs.foldl (IpGiven.routeStep own rs) given.Routing.NONE).gateway4 = hop ∧ hop ≠ 0#u32) :
    ∃ r ∈ rs, Leads clock dst.val r ∧ hop.val = valueOf r.via_router ∧
      ∀ other ∈ rs, Leads clock dst.val other → other.cidr.length.val ≤ r.cidr.length.val := by
  have table := holds_routing own few (List.prefix_refl rs)
  have best {row : routes.Route4} (longest : ∀ other ∈ rowsOf (rs.foldl (IpGiven.routeStep own rs) given.Routing.NONE),
        routeMatches4 (clock.toNat / 1000) dst.bv (toSpecRoute4 other) → other.prefix_len.val ≤ row.prefix_len.val) :
      ∀ other ∈ rs, Leads clock dst.val other → other.cidr.length.val ≤ row.prefix_len.val := by
    intro other mem leads
    obtain ⟨its, is⟩ := row_of_leads leads
    rw [← (rowOf_reads is).1]
    rcases table.all other mem its is with there | ⟨zero, -⟩
    · exact longest its there ((matches_iff is soon dst).mpr leads)
    · omega
  rcases router with rfl | ⟨rfl, same, set⟩
  · obtain ⟨_, mem, leads, via, longest⟩ := chosen
    obtain ⟨row, listed, rfl⟩ := List.mem_map.mp mem
    obtain ⟨r, there, is⟩ := table.origin row listed
    obtain ⟨len, router, -⟩ := rowOf_reads is
    exact ⟨r, there, (matches_iff is soon dst).mp leads, (congrArg BitVec.toNat via).symm.trans router,
      len ▸ best fun other mem => longest _ (List.mem_map_of_mem mem)⟩
  · rcases table.gateway with none | ⟨r, there, -, row, is, zero, never, via⟩
    · exact absurd (same.symm.trans none) set
    obtain ⟨len, router, expires⟩ := rowOf_reads is
    have hopIs : row.gateway = hop := via.trans same
    refine ⟨r, there, (matches_iff is soon dst).mp ⟨?_, ?_, ?_, ?_⟩, hopIs ▸ router,
      len ▸ best fun other mem matched => absurd matched (chosen _ (List.mem_map_of_mem mem))⟩
    · simpa only [toSpecRoute4, expires, never] using never_expires soon
    · simp [toSpecRoute4, zero]
    · exact fun none => set (hopIs ▸ UScalar.eq_of_val_eq (congrArg BitVec.toNat none))
    · simp [toSpecRoute4, zero, cidrMask4]

/-- When IP selected no row and has no default gateway, no route leads there. -/
theorem no_router (few : rs.length ≤ 8) (soon : clock.toNat / 1000 < U64.max)
    (chosen : LongestPrefixRoute4 ((rowsOf (rs.foldl (IpGiven.routeStep own rs) given.Routing.NONE)).map toSpecRoute4)
      dst.bv (clock.toNat / 1000) none)
    (none_ : (rs.foldl (IpGiven.routeStep own rs) given.Routing.NONE).gateway4 = 0#u32) :
    ∀ r ∈ rs, ¬ Leads clock dst.val r := by
  intro r mem leads
  obtain ⟨row, is⟩ := row_of_leads leads
  rcases (holds_routing own few (List.prefix_refl rs)).all r mem row is with there | ⟨-, set⟩
  · exact chosen _ (List.mem_map_of_mem there) ((matches_iff is soon dst).mpr leads)
  · exact set (fun zero => leads.2.2.1 (by rw [← (rowOf_reads is).2.1, zero]; rfl)) none_

/-! ## The hop -/

/-- A packet from `src` needs no router: `dst` is on the link, a broadcast address, a group or an address of the host. -/
def GoesDirect (held : List (Nat × Nat)) (src dst : Nat) : Prop :=
  Straight held src dst ∨ dst = 0 ∨ ToAll held dst ∨ dst / 2 ^ 28 = 14 ∨ dst ∈ held.map Prod.fst

/-- IP sends the packets straight to their destination that need no router. -/
theorem direct_iff {c : Config} {e4 : List Cidr4} (sizes : ∀ e ∈ e4, e.«prefix».val ≤ 32) (src dst : U32) :
    direct4 (hostOf c e4 ⟨[], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = true ↔
      GoesDirect (netsOf e4) src.val dst.val := by
  rw [direct4_iff c sizes, GoesDirect, toAll_iff]
  simp only [Straight, Shares, widthOf, List.mem_map, exists_exists_and_eq_and, Bool.false_eq_true, ↓reduceIte]
  grind

open Classical in
/-- With no Redirect, a packet goes to its destination when it needs no router, and
any other to a router of the best route that leads there at `clock`, which is no broadcast address. -/
theorem hop4_right {c : Config} {e4 : List Cidr4} {src hop : U32} {tos : U8}
    (few : rs.length ≤ 8) (sizes : ∀ e ∈ e4, e.«prefix».val ≤ 32) (soon : clock.toNat / 1000 < U64.max)
    (gateway : c.gateway4 = (rs.foldl (IpGiven.routeStep own rs) given.Routing.NONE).gateway4)
    (chosen : LongestPrefixRoute4 ((rowsOf (rs.foldl (IpGiven.routeStep own rs) given.Routing.NONE)).map toSpecRoute4)
      dst.bv (clock.toNat / 1000) (selected.map UScalar.bv))
    (ran : hop4WithStatic c e4 none selected src dst tos = some hop) :
    if GoesDirect (netsOf e4) src.val dst.val then
      hop = dst
    else NextHop (netsOf e4) rs clock src.val dst.val hop.val ∧ bcastHop4 e4 hop = false := by
  rw [hop4WithStatic_iff] at ran
  split_ifs with near
  · rwa [ite_eq_left ((direct_iff sizes src dst).mpr near)] at ran
  rw [ite_eq_right (mt (direct_iff sizes src dst).mp near), gateway] at ran
  exact ⟨.inr ⟨fun straight => near (.inl straight), best_router few soon chosen ran.1⟩, ran.2⟩

#print axioms best_router
#print axioms no_router
#print axioms hop4_right

end StackAccept
