import StackProofs.Acceptance.NextHop
import IpLayer.Top.Given.Rows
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

export IpGiven (rowsOf)

/-- What the row of a route has of it. -/
theorem row_reads {r : given.GivenRoute} {row : routes.Route4} (is : IpGiven.row4 r = some row) :
    row.prefix_len = r.cidr.length ∧ row.gateway.val = valueOf r.via_router ∧
      row.expires_at = IpGiven.expiry r.expires_at := by
  obtain ⟨⟨net, len⟩, via, expires⟩ := r
  cases net <;> cases via <;> cases is
  exact ⟨rfl, rfl, rfl⟩

/-- A route that leads to an IPv4 address has a row. -/
theorem row_of_leads {clock : Int} {dst : Nat} {r : given.GivenRoute} (leads : Leads clock dst r) :
    ∃ row, IpGiven.row4 r = some row := by
  obtain ⟨net, via, -⟩ := leads
  obtain ⟨⟨_ | _, len⟩, _ | _, pref, expires⟩ := r <;> simp_all [isV6, IpGiven.row4]

/-- A route with no expiry is live at every time a clock can show. -/
theorem never_expires {now : Nat} (soon : now < U64.max) : now < (IpGiven.expiry none).val := by
  have value : (IpGiven.expiry none).val = U64.max := by simp [IpGiven.expiry, U64.max, U64.rMax, U64.numBits]
  rwa [value]

/-- A row is live until its route expires. -/
theorem live_iff {clock : Int} (soon : clock.toNat / 1000 < U64.max) (expires : Option I64) :
    clock.toNat / 1000 < (IpGiven.expiry expires).val ↔
      ∀ t, expires = some t → clock.toNat / 1000 ≤ t.val.toNat / 1000 := by
  cases expires with
  | none => simpa using never_expires soon
  | some t =>
    have small : t.val.toNat / 1000 < 2 ^ 64 := by scalar_tac
    have stored : (IpGiven.microsMs t).val = t.val.toNat / 1000 := Nat.mod_eq_of_lt small
    simp only [IpGiven.expiry, core.num.U64.saturating_add_val_eq, stored, Option.some.injEq, forall_eq']
    scalar_tac

/-- A row matches when its route leads there now. -/
theorem matches_iff {r : given.GivenRoute} {row : routes.Route4} (is : IpGiven.row4 r = some row) {clock : Int}
    (soon : clock.toNat / 1000 < U64.max) (dst : U32) :
    routeMatches4 (clock.toNat / 1000) dst.bv (toSpecRoute4 row) ↔ Leads clock dst.val r := by
  obtain ⟨⟨net, len⟩, via, expires⟩ := r
  cases net <;> cases via <;> cases is
  rename_i net via
  have router : (core.num.U32.from_be_bytes via).bv ≠ 0#32 ↔ (core.num.U32.from_be_bytes via).val ≠ 0 :=
    not_congr ⟨fun zero => congrArg BitVec.toNat zero, fun zero => BitVec.eq_of_toNat_eq zero⟩
  simp only [routeMatches4, toSpecRoute4, Leads, isV6, valueOf, true_and, live_iff soon, router]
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
  have table := IpGiven.routing_kept4 own few
  have best {row : routes.Route4} (longest : ∀ other ∈ rowsOf (rs.foldl (IpGiven.routeStep own rs) given.Routing.NONE),
        routeMatches4 (clock.toNat / 1000) dst.bv (toSpecRoute4 other) → other.prefix_len.val ≤ row.prefix_len.val) :
      ∀ other ∈ rs, Leads clock dst.val other → other.cidr.length.val ≤ row.prefix_len.val := by
    intro other mem leads
    obtain ⟨its, is⟩ := row_of_leads leads
    rw [← (row_reads is).1]
    rcases table.all mem is with there | ⟨zero, -⟩
    · exact longest its there ((matches_iff is soon dst).mpr leads)
    · simp [zero]
  rcases router with rfl | ⟨rfl, same, set⟩
  · obtain ⟨_, mem, leads, via, longest⟩ := chosen
    obtain ⟨row, listed, rfl⟩ := List.mem_map.mp mem
    obtain ⟨r, there, is⟩ := table.origin listed
    obtain ⟨len, router, -⟩ := row_reads is
    exact ⟨r, there, (matches_iff is soon dst).mp leads, (congrArg BitVec.toNat via).symm.trans router,
      len ▸ best fun other mem => longest _ (List.mem_map_of_mem mem)⟩
  · rcases table.gateway with none | ⟨r, there, row, is, zero, never, via⟩
    · exact absurd (same.symm.trans none) set
    obtain ⟨len, router, expires⟩ := row_reads is
    have hopIs : row.gateway = hop := via.symm.trans same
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
  rcases (IpGiven.routing_kept4 own few).all mem is with there | ⟨-, via⟩
  · exact chosen _ (List.mem_map_of_mem there) ((matches_iff is soon dst).mpr leads)
  · exact leads.2.2.1 (by rw [← (row_reads is).2.1, ← via, none_]; rfl)

/-! ## The hop -/

/-- A packet from `src` needs no router: `dst` is on the link, a broadcast address, a group or an address of the host. -/
def GoesDirect (held : List (Nat × Nat)) (src dst : Nat) : Prop :=
  Straight held src dst ∨ dst = 0 ∨ ToAll held dst ∨ dst / 2 ^ 28 = 14 ∨ dst ∈ held.map Prod.fst

/-- IP sends the packets straight to their destination that need no router. -/
theorem direct_iff {c : Config} {e4 : List Cidr4} (sizes : ∀ e ∈ e4, e.«prefix».val ≤ 32) (src dst : U32) :
    direct4 (hostOf c e4 ⟨[], [], []⟩ [] []) (natBytes 4 src.val) (natBytes 4 dst.val) = true ↔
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
