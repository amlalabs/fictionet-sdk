import FictionetRouter.Groups.table_Table_why_not_out
import LinkLayer.Effect.Decide
import RouterProofs.Effect.Cuts.HaveOffsets
import RouterProofs.Effect.Header.MayBeCut
import RouterProofs.Effect.Header.ValidSeen
import RouterProofs.Effect.Interface.Access
import RouterProofs.Effect.Interface.AddressScans
import RouterProofs.Effect.Interface.PlacesInv
import RouterProofs.Effect.Kinds.Total
import RouterProofs.Effect.Table.BroadcastPort
import RouterProofs.Effect.Table.Port

/-! # Effect of `Table::why_not_out`

It answers for every packet that was read (`why_not_out_ok`), and only in some ways (`why_not_out_says`). -/

open Aeneas Aeneas.Std Result fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Table

variable {Ports Routes D : Type} {portRoom : room.Room Ports (interface.Port D)}
  {routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route)} {t : table.Table Ports Routes}
  {arrival : Option Usize} {seen : header.Seen} {port : Usize} {address : fictionet_core.addresses.Address}

/-- The packet is lost, with a word to its sender or none, or it may go out: then to a next hop of its own IP version. -/
theorem why_not_out_says {out : Option table.Fate}
    (answer : table.Table.why_not_out portRoom routeRoom t arrival seen port address = ok out) :
    (∃ why word, out = some (.Tell why word)) ∨ (∃ why, out = some (.Drop why)) ∨
      out = none ∧ kinds.same_family address seen.destination = ok true := by
  unfold table.Table.why_not_out at answer
  obtain ⟨used, -, answer⟩ := Library.bind_ok_inv answer
  cases used with
  | none => exact .inr (.inl ⟨_, (Library.ok_inj answer).symm⟩)
  | some =>
    obtain ⟨family, same, answer⟩ := Library.bind_ok_inv answer
    cases family with
    | false => exact .inr (.inl ⟨_, (Library.ok_inj answer).symm⟩)
    | true =>
      simp only [↓reduceIte] at answer
      repeat' first
        | exact .inl ⟨_, _, (Library.ok_inj answer).symm⟩
        | exact .inr (.inl ⟨_, (Library.ok_inj answer).symm⟩)
        | exact .inr (.inr ⟨(Library.ok_inj answer).symm, same⟩)
        | refine (Library.bind_ok_inv answer).elim fun _ rest => ?_; replace answer := rest.2; clear rest
        | split at answer

/-- `Table::why_not_out` always answers. -/
theorem why_not_out_ok {portsIn : Ports → List (interface.Port D)} (hPorts : Keeps portRoom portsIn)
    (valid : Effect.Header.ValidSeen seen)
    (links : ∀ used, (portsIn t.ports)[port.val]?.bind (·.used) = some used → Effect.Interface.PlacesLinkInv used.link) :
    ∃ out, table.Table.why_not_out portRoom routeRoom t arrival seen port address = ok out := by
  obtain ⟨_, _, holds, is⟩ := port_spec hPorts routeRoom t port
  rw [Effect.Interface.at_ok, holds] at is
  obtain ⟨family, isFamily⟩ := Effect.Kinds.same_family_ok address seen.destination
  obtain ⟨_, unicast⟩ := Effect.Kinds.is_unicast_ok seen.source
  obtain ⟨_, broadcast⟩ := broadcast_port_ok hPorts routeRoom t seen.source fun s p =>
    Effect.Interface.broadcasts_ok Effect.Interface.kindsTotal s p seen.source
  obtain ⟨_, v4⟩ := Effect.Kinds.is_v4_ok seen.source
  obtain ⟨_, local_⟩ := Effect.Kinds.is_link_local_ok seen.destination
  obtain ⟨_, from_⟩ := Effect.Kinds.is_link_local_ok seen.source
  obtain ⟨may, cut, four⟩ := Library.ok_of_spec
    (Effect.Header.may_be_cut_spec seen.octets (by have := Effect.Header.validSeen_len_ge20 valid; omega))
  unfold table.Table.why_not_out
  rw [is, bind_ok]
  cases there : (portsIn t.ports)[port.val]?.bind (·.used) with
  | none => exact ⟨_, rfl⟩
  | some used =>
    obtain ⟨_, supports⟩ : ∃ b, fictionet_layer_link.Link.supports_family Effect.Places.placesMem used.link address = ok b :=
      ⟨_, LinkEffect.supports_family_eq ..⟩
    obtain ⟨mtu, isMtu, least⟩ : ∃ mtu, interface.Used.mtu used address = ok mtu ∧
        (family = true → may = true → 68 ≤ mtu.val) := by
      refine ⟨_, Effect.Interface.mtu_ok used address, fun alike cuts => ?_⟩
      rcases valid with ⟨_, _, _, to_, _⟩ | ⟨_, _, _, _, _, _, _, _, six⟩
      · rw [to_, alike] at isFamily
        cases address with
        | V4 => exact (links used there).device_mtu_min
        | V6 => cases Library.ok_inj isFamily
      · have := four cuts; omega
    simp only [isFamily, unicast, broadcast, v4, local_, from_, cut, supports, isMtu, bind_ok, lift]
    repeat' first
      | exact ⟨_, rfl⟩
      | split
    all_goals
      obtain ⟨_, offsets⟩ := Cuts.have_offsets_ok seen.octets mtu (least ‹_› ‹_›) (by scalar_tac)
      simp only [offsets, bind_ok]
      split <;> exact ⟨_, rfl⟩

end RouterProofs.Table
