import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.Station
import StackProofs.Top.Accept.StationsNextHop

/-! # From the station of a hop to the station of a packet

Link says to which hardware address the frame of a hop goes (`LinkLayerTop.Station`), IP which hop a packet takes
(`hop4_right`). `rightStation_of_hop` joins the two to the text of the clause. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip fictionet_layer_link
open LinkLayerState IpLayerHost

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackAccept

/-- What Link knows of the addresses of IP: the broadcast addresses of their networks. -/
def BroadcastsOf (link : lm.State) (e4 : List Cidr4) : Prop :=
  ∀ a : U32, a ∈ link.ipv4_broadcasts.val.take link.broadcasts_len.val ↔
    ∃ c ∈ e4, c.«prefix».val < 31 ∧ a.bv = directed c

/-- Link and the text have the same broadcast addresses. -/
theorem link_toAll_iff {link : lm.State} {e4 : List Cidr4} (broadcasts : BroadcastsOf link e4) (hop : U32) :
    LinkLayerTop.ToAll link hop ↔ ToAll (netsOf e4) hop.val := by
  have same (c : Cidr4) : hop.bv = directed c ↔ (directed c).toNat = hop.val :=
    ⟨fun h => (congrArg BitVec.toNat h).symm, fun h => (BitVec.eq_of_toNat_eq h).symm⟩
  have ones (c : Cidr4) (short : c.«prefix».val < 31) (is : (directed c).toNat = hop.val) : hop.val % 4 = 3 := by
    have low := ((directed_iff short _).mp is).2
    obtain ⟨k, size⟩ : ∃ k, 32 - c.«prefix».val = k + 2 := ⟨30 - c.«prefix».val, by omega⟩
    rw [size, Nat.pow_add] at low
    have cut := Nat.mod_mul_left_mod hop.val (2 ^ k) (2 ^ 2)
    have := Nat.two_pow_pos k
    omega
  rw [toAll_iff, LinkLayerTop.ToAll, broadcasts hop]
  simp only [same]
  grind

open Classical in
/-- **The frame of a packet goes to the right station**, when its hop is the one the routes give at `made`: `made` is
now, or for an ICMP message a time since the frame it answers came. No router is a group (`single`), which
`set_routes` refuses. -/
theorem rightStation_of_hop {g : Program} {step : Step} {frame : List U8} {link : lm.State}
    {told : List (Nat × List U8)} {e4 : List Cidr4} {hop : U32} {made : Int}
    (held : heldBy step.addressing false = netsOf e4) (valid : ∀ e ∈ e4, e.address.val / 2 ^ 24 < 224)
    (broadcasts : BroadcastsOf link e4)
    (heard : ∀ row ∈ LinkLearn.rows link, LinkLearn.Live row link.now →
      (row.address.val, row.link.val) ∈ g.named ++ (g.got.map Prod.snd ++ step.read).filterMap claims)
    (station : LinkLayerTop.Station told link hop (frame.take 6)) (somewhere : long frame 30 ≠ 0)
    (goes : if Straight (netsOf e4) (long frame 26) (long frame 30) ∨ long frame 30 = 0 ∨
        ToAll (netsOf e4) (long frame 30) ∨ long frame 30 / 2 ^ 28 = 14 then hop.val = long frame 30
      else NextHop (netsOf e4) g.routes made (long frame 26) (long frame 30) hop.val ∧ bcastHop4 e4 hop = false)
    (timely : made = step.now ∨ octet frame 23 = 1 ∧ ∃ came ∈ g.got ++ step.read.map (step.now, ·),
      RepliesTo came.2 frame ∧ came.1 ≤ made ∧ made ≤ step.now)
    (single : ∀ r ∈ g.routes, isV6 r.via_router = false → valueOf r.via_router / 2 ^ 28 ≠ 14) :
    RightStation g step frame := by
  unfold RightStation
  simp only [held]
  simp only [LinkLayerTop.Station, link_toAll_iff broadcasts] at station
  split_ifs with all group
  · rw [ite_eq_left (.inr (.inr (.inl all)))] at goes
    have single := toAll_not_multicast (List.forall_mem_map.mpr valid) all
    rwa [goes, ite_eq_right single, ite_eq_left all] at station
  · rw [ite_eq_left (.inr (.inr (.inr group)))] at goes
    rwa [goes, ite_eq_left group] at station
  · have hopIs : NextHop (netsOf e4) g.routes made (long frame 26) (long frame 30) hop.val ∧
        ¬ ToAll (netsOf e4) hop.val ∧ hop.val / 2 ^ 28 ≠ 14 := by
      split_ifs at goes with near
      · rw [goes]
        have straight := near.resolve_right fun
          | .inl zero => somewhere zero
          | .inr (.inl every) => all every
          | .inr (.inr many) => group many
        exact ⟨.inl ⟨straight, rfl⟩, all, group⟩
      · by_cases same : hop.val = long frame 30
        · rw [same] at goes ⊢
          exact ⟨goes.1, all, group⟩
        · obtain ⟨-, r, there, leads, is, -⟩ := goes.1.resolve_left fun near => same near.2
          exact ⟨goes.1, fun every => Bool.false_ne_true (goes.2.symm.trans ((bcastHop4_iff _ _).mpr every)),
            is ▸ single r there leads.2.1⟩
    obtain ⟨leads, single, alone⟩ := hopIs
    simp only [single, alone, ↓reduceIte] at station
    obtain ⟨row, there, rfl, live, is, -⟩ := station
    refine ⟨row.address.val, is ▸ heard row there live, ?_⟩
    rcases timely with rfl | ⟨icmp, came, there, answers, since, before⟩
    · exact .inl leads
    · exact .inr ⟨icmp, came, there, answers, made, since, before, leads⟩

#print axioms rightStation_of_hop

end StackAccept
