import CoreProofs.Lemmas.Copies
import DhcpEngine.Effect.Returns.Choose

/-! # Cloning can change arena contents but preserves the client clock -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect

set_option autoImplicit false

namespace DhcpReturns

variable {A B M O Q V W S E : Type} {read : core.convert.AsRef B (Slice U8)}
    {cl : core.clone.Clone B} {inst : Memory M B O Q V W S} {source : Entropy E}

local notation "State" => Client B M O Q V W S

variable {c : Client B M O Q V W S} {n : Nat}

open fictionet_proto_dhcp

private theorem clone_index (i : dhcp.Index) : dhcp.Index.Insts.CoreCloneClone.clone i = ok i := by
  have count : core.array.CloneArray.clone core.clone.CloneU8 i.count = ok i.count :=
    Machines.Storage.copies_array (c := core.clone.CloneU8) (fun _ => rfl) _ _
  have pos : core.array.CloneArray.clone core.clone.CloneU16 i.at = ok i.at :=
    Machines.Storage.copies_array (c := core.clone.CloneU16) (fun _ => rfl) _ _
  have len : core.array.CloneArray.clone core.clone.CloneU8 i.len = ok i.len :=
    Machines.Storage.copies_array (c := core.clone.CloneU8) (fun _ => rfl) _ _
  simp only [dhcp.Index.Insts.CoreCloneClone.clone, count, pos, len, bind_ok]

private theorem copy_lease (copy : Total cl.clone) (item : Option (Lease B)) :
    Returns (fictionet_core.clone_option (Lease.Insts.CoreCloneClone cl) item) := by
  cases item with
  | none => exact ⟨_, rfl⟩
  | some l =>
    obtain ⟨other, ran⟩ := clone_lease copy l
    simp only [fictionet_core.clone_option, ran, bind_ok]
    exact ⟨_, rfl⟩

private theorem copy_offer (copy : Total cl.clone) (item : Option (Offer B)) :
    Returns (fictionet_core.clone_option (Offer.Insts.CoreCloneClone cl) item) := by
  obtain ⟨other, ran⟩ := clone_offer copy item
  cases ran with
  | none => exact ⟨_, rfl⟩
  | some eq =>
    simp only [fictionet_core.clone_option, eq, bind_ok]
    exact ⟨_, rfl⟩

variable (offers : core.clone.Clone O) (outputs : core.clone.Clone Q) (values : core.clone.Clone V)
    (vendors : core.clone.Clone W) (scratch : core.clone.Clone S)

theorem clone_returns (inst : Memory M B O Q V W S) (copy : Total cl.clone) (s : State)
    (co : Total offers.clone) (cq : Total outputs.clone) (cv : Total values.clone)
    (cw : Total vendors.clone) (cs : Total scratch.clone) :
    Returns (Client.Insts.CoreCloneClone.clone cl inst offers outputs values vendors scratch s) := by
  obtain ⟨_, lease⟩ := copy_lease copy s.lease
  obtain ⟨_, candidate⟩ := copy_lease copy s.candidate
  obtain ⟨_, chosen⟩ := copy_offer copy s.chosen
  obtain ⟨_, remembered⟩ := copy_lease copy s.remembered
  obtain ⟨_, releasing⟩ := copy_lease copy s.releasing
  obtain ⟨_, rows⟩ := co s.offers
  obtain ⟨_, slots⟩ := cq s.outputs.slots
  obtain ⟨_, bytes⟩ := cv s.values
  obtain ⟨_, spans⟩ := cw s.vendors
  obtain ⟨_, space⟩ := cs s.scratch
  simp only [Client.Insts.CoreCloneClone.clone, lease, candidate, chosen, remembered, releasing,
    rows, fictionet_core.queue.Ring.Insts.CoreCloneClone.clone, slots, clone_index, bytes, spans,
    space, bind_ok]
  exact ⟨_, rfl⟩

theorem clone_clock {s : State} (before : Clock s)
    (run : Client.Insts.CoreCloneClone.clone cl inst offers outputs values vendors scratch s =
      ok c) : Clock c := by
  unfold Client.Insts.CoreCloneClone.clone at run
  iterate 11 obtain ⟨_, -, run⟩ := bind_eq_ok.mp run
  cases ok_inj run
  exact before

end DhcpReturns
