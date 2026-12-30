import LinkLayer.Top.Station
import StackProofs.Top.Accept.StationsNextHop

/-! # From the station of a hop to the station of a packet

Link says to which hardware address the frame of a hop goes (`LinkLayerTop.Station`), IP which hop a packet takes
(`hop4_right`). `GoesToStation` says the first in the words of the text, and `rightStation_of_hop` joins the two to the clause for a
frame with a whole datagram or the first fragment of one. -/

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

/-- The pairs of an address and its station that the program or the wire told by the end of the call. -/
def toldBy (g : Program) (step : Step) : List (Nat × List U8) :=
  g.named ++ (g.got.map Prod.snd ++ step.read).filterMap claims

open Classical in
/-- The frame goes to the station that `hop` has now. -/
def GoesToStation (held : List (Nat × Nat)) (claimed : List (Nat × List U8)) (hop : Nat) (frame : List U8) : Prop :=
  if hop / 2 ^ 28 = 14 then (frame.take 6).map (·.val) = groupStation hop
  else if ToAll held hop then ToEvery frame
  else (hop, frame.take 6) ∈ claimed

/-- Link's station of a hop is that of the text. -/
theorem goesTo_of_station {frame : List U8} {link : lm.State} {told claimed : List (Nat × List U8)} {e4 : List Cidr4} {hop : U32}
    (broadcasts : BroadcastsOf link e4)
    (heard : ∀ row ∈ LinkLearn.rows link, LinkLearn.Live row link.now → (row.address.val, row.link.val) ∈ claimed)
    (station : LinkLayerTop.Station told link hop (frame.take 6)) : GoesToStation (netsOf e4) claimed hop.val frame := by
  unfold GoesToStation
  rw [← link_toAll_iff broadcasts]
  unfold LinkLayerTop.Station at station
  split_ifs at station ⊢
  · exact station
  · exact station
  · obtain ⟨row, there, rfl, live, is, -⟩ := station
    exact is ▸ heard row there live

open Classical in
/-- **The frame of a packet goes to the right station**, when its hop is the one the routes give at `made`: `made` is
now, or for an ICMP message a time since the frame it answers came. No router is a group (`single`), which
`set_routes` refuses. What is for the host itself is never put in a frame (`outside`). -/
theorem rightStation_of_hop {g : Program} {step : Step} {before : List (List U8)} {frame : List U8} {e4 : List Cidr4} {hop : U32}
    {made : Int} (first : word frame 20 % 2 ^ 13 = 0)
    (held : heldBy step.addressing false = netsOf e4) (valid : ∀ e ∈ e4, e.address.val / 2 ^ 24 < 224)
    (station : GoesToStation (netsOf e4) (toldBy g step) hop.val frame) (somewhere : long frame 30 ≠ 0)
    (outside : long frame 30 ∉ (heldBy step.addressing false).map Prod.fst)
    (goes : if GoesDirect (netsOf e4) (long frame 26) (long frame 30) then hop.val = long frame 30
      else NextHop (netsOf e4) g.routes made (long frame 26) (long frame 30) hop.val ∧ bcastHop4 e4 hop = false)
    (timely : made = step.now ∨ octet frame 23 = 1 ∧ ∃ came ∈ g.got ++ step.read.map (step.now, ·),
      RepliesTo came.2 frame ∧ came.1 ≤ made ∧ made ≤ step.now)
    (single : ∀ r ∈ g.routes, isV6 r.via_router = false → valueOf r.via_router / 2 ^ 28 ≠ 14) :
    RightStation g step before frame := by
  unfold RightStation
  rw [held] at outside
  simp only [held, first, ne_eq, not_true_eq_false, ↓reduceIte]
  unfold GoesToStation at station
  split_ifs with all group
  · rw [ite_eq_left (.inr (.inr (.inl all)))] at goes
    have single := toAll_not_multicast (List.forall_mem_map.mpr valid) all
    rwa [goes, ite_eq_right single, ite_eq_left all] at station
  · rw [ite_eq_left (.inr (.inr (.inr (.inl group))))] at goes
    rwa [goes, ite_eq_left group] at station
  · have hopIs : NextHop (netsOf e4) g.routes made (long frame 26) (long frame 30) hop.val ∧
        ¬ ToAll (netsOf e4) hop.val ∧ hop.val / 2 ^ 28 ≠ 14 := by
      split_ifs at goes with near
      · rw [goes]
        have straight := near.resolve_right fun
          | .inl zero => somewhere zero
          | .inr (.inl every) => all every
          | .inr (.inr (.inl many)) => group many
          | .inr (.inr (.inr here)) => outside here
        exact ⟨.inl ⟨straight, rfl⟩, all, group⟩
      · by_cases same : hop.val = long frame 30
        · rw [same] at goes ⊢
          exact ⟨goes.1, all, group⟩
        · obtain ⟨-, r, there, leads, is, -⟩ := goes.1.resolve_left fun near => same near.2
          exact ⟨goes.1, fun every => Bool.false_ne_true (goes.2.symm.trans ((bcastHop4_iff _ _).mpr every)),
            is ▸ single r there leads.2.1⟩
    obtain ⟨leads, single, alone⟩ := hopIs
    simp only [single, alone, ↓reduceIte] at station
    refine ⟨hop.val, station, ?_⟩
    rcases timely with rfl | ⟨icmp, came, there, answers, since, before⟩
    · exact .inl leads
    · exact .inr ⟨icmp, came, there, answers, made, since, before, leads⟩

#print axioms goesTo_of_station
#print axioms rightStation_of_hop

end StackAccept
