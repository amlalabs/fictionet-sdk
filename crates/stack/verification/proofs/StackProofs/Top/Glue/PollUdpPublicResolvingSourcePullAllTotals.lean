import StackProofs.Top.Glue.PollUdpPublicResolvingSourcePullAllState
import UdpLayer.Top.AddressListReads

/-! # The totals of two runs of pulls, one after the other -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

theorem UdpSameDatagram.refl (m : Meta) : UdpSameDatagram m m := ⟨rfl, rfl⟩

theorem UdpSameDatagram.trans {a b c : Meta} (first : UdpSameDatagram a b) (next : UdpSameDatagram b c) :
    UdpSameDatagram a c :=
  ⟨by rw [next.1, first.1], next.2.trans first.2⟩

theorem UdpSameDatagram.all_refl (es : List Meta) : List.Forall₂ UdpSameDatagram es es :=
  List.forall₂_same.mpr fun m _ => .refl m

theorem UdpSameDatagram.all_trans {xs ys zs : List Meta} (first : List.Forall₂ UdpSameDatagram xs ys)
    (next : List.Forall₂ UdpSameDatagram ys zs) : List.Forall₂ UdpSameDatagram xs zs := by
  induction first generalizing zs with
  | nil => cases next; exact .nil
  | cons one _ ih => cases next with | cons two rest => exact .cons (one.trans two) (ih rest)

/-- Which entries are left, and where, depends on their places alone. -/
theorem publicSourceAfterDrops_places (gone : Usize → Nat) (entries : List PublicSourceEntry) :
    (publicSourceAfterDrops gone entries).map (·.place) = (entries.map (·.place)).filterMap fun p =>
      if p.2 < gone p.1.slot then none else some (p.1, p.2 - gone p.1.slot) := by
  unfold publicSourceAfterDrops
  rw [List.map_filterMap, List.filterMap_map]
  refine List.filterMap_congr fun e _ => ?_
  change Option.map _ (if e.pos < gone e.slot then none else _) = if e.pos < gone e.slot then none else _
  split
  · rfl
  · simp only [Option.map_some, PublicSourceEntry.place, PublicSourceEntry.at_occ, PublicSourceEntry.at_pos]; rfl

section Queues

variable {UM U P Rows Addr : Type}

theorem UdpQueuesLeft.trans {mem : memory.Memory UM U P Rows Addr} {a b c : Rows} {gone later : Usize → Nat}
    (first : UdpQueuesLeft mem a b gone) (next : UdpQueuesLeft mem b c later) :
    UdpQueuesLeft mem a c fun i => gone i + later i := by
  refine ⟨fun i none_ => next.empty i (first.empty i none_), fun i sock es met pay read view => ?_⟩
  obtain ⟨sock₁, es₁, met₁, read₁, view₁, le₁, same₁, wait₁, port₁, addr₁, remote₁, boot₁, rx₁⟩ :=
    first.row i sock es met pay read view
  obtain ⟨sock₂, es₂, met₂, read₂, view₂, le₂, same₂, wait₂, port₂, addr₂, remote₂, boot₂, rx₂⟩ :=
    next.row i sock₁ es₁ met₁ pay read₁ view₁
  have len := same₁.length_eq
  rw [List.length_drop] at len
  refine ⟨sock₂, es₂, met₂, read₂, view₂, show gone i + later i ≤ _ by omega, ?_, ?_, port₂.trans port₁,
      addr₂.trans addr₁,
    remote₂.trans remote₁, boot₂.trans boot₁, rx₂.trans rx₁⟩
  · have moved := List.forall₂_drop (later i) same₁
    rw [List.drop_drop] at moved
    exact UdpSameDatagram.all_trans moved same₂
  · rw [wait₂, wait₁]
    by_cases x : gone i = 0 <;> by_cases y : later i = 0 <;> simp [x, y]

end Queues

end StackGlue.Poll
