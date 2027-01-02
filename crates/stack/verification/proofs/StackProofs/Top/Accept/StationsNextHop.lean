import StackProofs.Top.Accept.StationsRedirect
import IpLayer.Top.Given.Rows
import IpLayer.Top.Admission.OwedHop4
import IpLayer.Top.OnLink

/-! # The first hop IP chooses for a packet from an address it holds

`best_router` and `no_router` say which route of the program the router that IP takes, or its lack, comes from.
`goesRight_of_goesBy4` says of the hop of IP (`GoesBy4`) what the clause `StationsRight` asks (`GoesRight`): the
destination itself when it is on the link, a broadcast address or a group, and else a router of the best route
that leads there now, or one that Redirects lead to from there. The routes and the default gateway are those
`GivenRoutes.routing` reads from the routes the program gave. -/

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
theorem live_iff {clock : Int} (soon : clock.toNat / 1000 < U64.max) (expires : Option fictionet_core.Time) :
    clock.toNat / 1000 < (IpGiven.expiry expires).val ↔
      ∀ t, expires = some t → clock.toNat / 1000 ≤ t.micros.val / 1000 := by
  cases expires with
  | none => simpa using never_expires soon
  | some t =>
    have stored : (IpGiven.expiry (some t)).val = t.micros.val / 1000 + 1 := Nat.mod_eq_of_lt (by scalar_tac)
    simp only [stored, Option.some.injEq, forall_eq', Nat.lt_succ_iff]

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
/-- `hop` is a first hop from `src` to `dst` by the routes at `made` and the Redirects that came. A packet that needs no
router goes to its destination, and no router is a broadcast address or a group. -/
def GoesRight (came : List (List U8)) (held : List (Nat × Nat)) (routes : List given.GivenRoute) (made : Int) (src dst hop : Nat) :
    Prop :=
  if GoesDirect held src dst then hop = dst else GoesBy came held routes made src dst hop ∧ ¬ ToAll held hop ∧ hop / 2 ^ 28 ≠ 14

/-- **The hop that IP gives is the right one.** `single`: no router of a route is a group, which `set_routes` refuses. `legal`: only
what is for a broadcast address goes to one. -/
theorem goesRight_of_goesBy4 {c₀ : Config} {st : IpEvolvedState} {below : List Whole.Below} {came : List (List U8)} {src hop : U32}
    {tos : U8} {at_ : U64} (few : rs.length ≤ 8) (sizes : ∀ e ∈ st.addrs4, e.«prefix».val ≤ 32)
    (soon : clock.toNat / 1000 < U64.max)
    (gateway : st.gateway4 = (rs.foldl (IpGiven.routeStep own rs) given.Routing.NONE).gateway4)
    (chosen : LongestPrefixRoute4 ((rowsOf (rs.foldl (IpGiven.routeStep own rs) given.Routing.NONE)).map toSpecRoute4)
      dst.bv (clock.toNat / 1000) ((selectRoute4 st.tried4 dst at_).map UScalar.bv))
    (single : ∀ r ∈ rs, isV6 r.via_router = false → valueOf r.via_router / 2 ^ 28 ≠ 14)
    (legal : bcastHop4 st.addrs4 hop = true → hop.val = dst.val) (brought : RedirectsIn came below)
    (goes : st.GoesBy4 c₀ below at_ src dst tos (natBytes 4 hop.val)) :
    GoesRight came (netsOf st.addrs4) rs clock src.val dst.val hop.val := by
  have open_ (far : ¬ GoesDirect (netsOf st.addrs4) src.val dst.val) : ¬ ToAll (netsOf st.addrs4) hop.val := fun all =>
    far (.inr (.inr (.inl (legal ((bcastHop4_iff _ _).mpr all) ▸ all))))
  unfold GoesRight
  rcases goes with ⟨next, ran, is⟩ | ⟨far, multi, router, is, chain⟩
  · obtain rfl : hop = next := UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) is)
    rw [IpEvolvedState.hop4, hop4WithStatic_iff] at ran
    split_ifs with near
    · rw [ite_eq_left ((direct_iff sizes src dst).mpr near)] at ran
      exact congrArg UScalar.val ran
    rw [ite_eq_right (mt (direct_iff sizes src dst).mp near), gateway] at ran
    obtain ⟨r, there, leads, is, best⟩ := best_router few soon chosen ran.1
    exact ⟨⟨_, .inr ⟨fun straight => near (.inl straight), r, there, leads, is, best⟩, .inl rfl⟩, open_ near,
      is ▸ single r there leads.2.1⟩
  · have near : ¬ GoesDirect (netsOf st.addrs4) src.val dst.val := fun near =>
      Bool.false_ne_true (far.symm.trans ((direct_iff sizes src dst).mpr near))
    have best := best_router (hop := router) few soon chosen (by
      rw [← gateway]
      unfold IpEvolvedState.router4 at is
      cases selected : selectRoute4 st.tried4 dst at_ with
      | some => rw [selected] at is; exact .inl is
      | none => rw [selected] at is; simp at is; grind)
    have value (a : U32) : be32 (natBytes 4 a.val) 0 = a.val := by
      have := Witness.be32_natBytes a.val []
      rwa [List.append_nil, Nat.mod_eq_of_lt (u32_lt a)] at this
    rw [ite_eq_right near]
    refine ⟨⟨router.val, .inr ⟨fun straight => near (.inl straight), best⟩, .inr ⟨fun straight => near (.inl straight), ?_⟩⟩,
      open_ near, fun group => multi ?_⟩
    · have := Relation.TransGen.lift (be32 · 0) (fun _ _ said => brought.redirected said) _ _ chain
      rwa [Function.onFun, value, value] at this
    · have := (IpLayerV4.multicast4_natBytes hop).mpr (by simpa using group)
      simpa [multicast4, byteAt, List.head?_eq_getElem?] using this

#print axioms best_router
#print axioms no_router
#print axioms goesRight_of_goesBy4

end StackAccept
