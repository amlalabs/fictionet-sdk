import StackProofs.Acceptance.NextHop6
import StackProofs.Top.Accept.Cidr6Read
import StackProofs.Top.Accept.RoutesByList
import StackProofs.Top.Glue.PollEntryIpConfiguredState

/-! # The first hop IP chooses for an IPv6 packet

`nextHop6_right` says of the hop that IP computes (`hop6Of`) what the clause `StationsRight6` asks of one: the destination itself
when it is on the link, else the router of the program's list, else the router that the link advertised. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host IpLayerHost IpLayerTop IpLayerSend

set_option autoImplicit false

namespace StackAccept

/-- The addresses and prefix lengths of IP, as the text has them. -/
abbrev netsOf6 (configured : List Cidr6) : List (Nat × Nat) := configured.map fun c => (c.address.val, c.«prefix».val)

/-- The networks on the link are those of the addresses configured. -/
theorem straight6_iff {six : Configured6} {e6 : Addresses6} {gateway : U128} {room : Nat} {v : Whole.Six}
    (rel : RoutedSix six e6 gateway v) (first : v.held = v.assigned.take room)
    (sizes : ∀ c ∈ configuredCidrs six, c.«prefix».val ≤ 128)
    (dst : U128) :
    Straight6 (netsOf6 (configuredCidrs six)) dst.val ↔ dst.val / 2 ^ 118 = 1018 ∨
      e6.networks.any (fun c => (c.address.bv &&& mask6Of c.«prefix».val) == (dst.bv &&& mask6Of c.«prefix».val)) = true := by
  have shares (c : Cidr6) (size : c.«prefix».val ≤ 128) :
      ((c.address.bv &&& mask6Of c.«prefix».val) == (dst.bv &&& mask6Of c.«prefix».val)) = true ↔
        Shares true (c.address.val, c.«prefix».val) dst.val := by
    rw [beq_iff_eq]
    exact (bitvec_and_cidrMask_iff_div _ _ _ size).trans eq_comm
  have inside {c : Cidr6} (held : c ∈ e6.held) : c ∈ configuredCidrs six := by
    have among := List.mem_of_mem_take (first ▸ rel.held.symm ▸ List.mem_map_of_mem (f := cidr6Of) held)
    simp only [Whole.Six.assigned, List.mem_map, List.mem_append, List.mem_filter] at among
    have among : cidr6Of c ∈ (configuredCidrs six).map cidr6Of := by
      rw [configuredCidrs, ← configuredOf_cidrs, ← rel.configured]
      obtain ⟨e, ⟨there, -⟩ | ⟨there, -⟩, is⟩ := among <;> exact List.mem_map.mpr ⟨e, there, is⟩
    exact (List.mem_map_of_injective cidr6Of_injective).mp among
  refine or_congr_right ?_
  simp only [List.mem_map, exists_exists_and_eq_and, List.any_eq_true, Addresses6.networks, List.mem_append, rel.networks]
  exact ⟨fun ⟨c, there, near⟩ => ⟨c, .inr there, (shares c (sizes c there)).mpr near⟩,
    fun ⟨c, there, near⟩ => have there := there.elim inside id; ⟨c, there, (shares c (sizes c there)).mp near⟩⟩

variable {held : List (Nat × Nat)} {own : List fictionet_core.addresses.Cidr} {routes : List given.GivenRoute}
  {failed : addresses.Address → Prop} {listed : Nat → Prop} {clock : Int}

/-- **The hop of an IPv6 packet to no group.** The order in which IP tries the default routes starts at `first`. The router of each
one before it `failed`, when the route still leads anywhere. `router` is the one the link named, or zero. -/
theorem nextHop6_right {e6 : Addresses6} {octets : Std.Array U8 16#usize} {dst hop router : U128} {lookup : U64} {first : Nat}
    {table : given.Routing} (is : table = routes.foldl (IpGiven.routeStep own routes) given.Routing.NONE)
    (reads : core.num.U128.from_be_bytes octets = dst) (few : routes.length ≤ 8) (soon : clock.toNat / 1000 < U64.max)
    (near : Straight6 held dst.val ↔ dst.val / 2 ^ 118 = 1018 ∨
      e6.networks.any (fun c => (c.address.bv &&& mask6Of c.«prefix».val) == (dst.bv &&& mask6Of c.«prefix».val)) = true)
    (now : IpGiven.rowsOf6 table ≠ [] → lookup.val = clock.toNat / 1000)
    (passed : ∀ r its, IpGiven.row6 r = some its → its ∈ (IpGiven.rowsOf6 table).take first → r.cidr.length.val = 0 →
      LeadsTo clock (.V6 octets) r → failed r.via_router)
    (named : router ≠ 0#u128 → listed router.val) (alone : dst.val / 2 ^ 120 ≠ 255)
    (ran : hop6Of ((selectRoute6 (triedOrder (·.prefix_len) first (IpGiven.rowsOf6 table)) dst lookup).getD
      (if table.gateway6 = 0#u128 then router else table.gateway6)) e6 dst = some hop) :
    NextHop6 held routes failed listed clock (.V6 octets) hop.val := by
  subst reads
  unfold NextHop6
  unfold hop6Of at ran
  by_cases straight : Straight6 held (valueOf (.V6 octets))
  · rw [ite_eq_left (.inr (near.mp straight))] at ran
    rw [ite_eq_left straight, ← Option.some.inj ran]; rfl
  rw [ite_eq_right (not_or.mpr ⟨alone, straight ∘ near.mpr⟩)] at ran
  rw [ite_eq_right straight]
  obtain ⟨clocked, at_, same⟩ : ∃ clocked : U64, clocked.val = clock.toNat / 1000 ∧
      ∀ dst, selectRoute6 (triedOrder (·.prefix_len) first (IpGiven.rowsOf6 table)) dst lookup =
        selectRoute6 (triedOrder (·.prefix_len) first (IpGiven.rowsOf6 table)) dst clocked := by
    by_cases empty : IpGiven.rowsOf6 table = []
    · exact ⟨UScalar.ofNatCore (clock.toNat / 1000) (by scalar_tac), by simp, fun _ => by
        rw [empty, triedOrder_eq_nil.mpr rfl]; rfl⟩
    · exact ⟨lookup, now empty, fun _ => rfl⟩
  obtain ⟨found, best, gives⟩ := router6_found own few (at_ ▸ soon) at_ octets first
  simp only [← is] at gives best
  rw [same] at ran
  obtain ⟨some_, ran⟩ := Option.ite_none_left_eq_some.mp ran
  cases ran
  generalize selectRoute6 _ _ clocked = selected at some_ gives ⊢
  have whole : selected.getD (if table.gateway6 = 0#u128 then router else table.gateway6) =
      (selected <|> if table.gateway6 = 0#u128 then none else some table.gateway6).getD router := by
    cases selected <;> split <;> rfl
  rw [whole] at some_ ⊢
  generalize (selected <|> _) = answer at some_ gives ⊢
  cases found with
  | none =>
    cases answer <;> [skip; cases gives]
    exact .inr ⟨byTheList best nofun, named some_⟩
  | some r =>
    cases answer <;> [cases gives; skip]
    rw [Option.getD_some, (Option.some.inj gives : UScalar.val _ = valueOf r.via_router)]
    exact .inl (byTheList best fun _ found before after split leads others _ => by
      cases found
      exact ⟨before, r, after, split, leads, rfl, fun other mem lead =>
        have ⟨zero, its, row, there⟩ := others other mem lead
        passed other its row there zero lead⟩)

#print axioms nextHop6_right

end StackAccept
