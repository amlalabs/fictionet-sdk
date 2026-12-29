module

public import CoreProofs.Lemmas.QueueClone
public import FictionetEngineDns.Groups.Dns_Insts_CoreCloneClone_clone
import all FictionetEngineDns.Groups.Dns_Insts_CoreCloneClone_clone
import all FictionetEngineDns.Groups.Pending
import all FictionetEngineDns.Groups.Queued
import all FictionetEngineDns.Groups.Rtt
import all FictionetEngineDns.Groups.slots_Slots
import FictionetEngineDns.Groups.slots_Slots_Insts_CoreCloneClone

public section

/-! # Cloning the resolver -/

open Aeneas Aeneas.Std Result Machines.Storage fictionet_engine_dns

namespace DnsEffect

private theorem slots_copies {T : Type} {N : Usize} {c : core.clone.Clone T}
    (copy : Copies c) : Copies (slots.Slots.Insts.CoreCloneClone N c) := by
  intro held
  have rows : core.array.CloneArray.clone c held.rows = ok held.rows := copies_array copy N held.rows
  have order : core.array.CloneArray.clone core.clone.CloneU16 held.order = ok held.order :=
    copies_array (c := core.clone.CloneU16) (fun _ => rfl) N held.order
  simp [slots.Slots.Insts.CoreCloneClone.clone, rows, order, lift]

/-- Cloning preserves the outstanding lookups, timing history and queued outputs. -/
theorem dns_copies (L S A C Q P X : Usize) :
    Copies (Dns.Insts.CoreCloneClone L S A C Q P X) := by
  intro dns
  have output := QueueProofs.clone_copies (c := Queued.Insts.CoreCloneClone) (fun _ => rfl) dns.output
  have lookups := slots_copies (c := Pending.Insts.CoreCloneClone S A) (fun _ => rfl) dns.lookups
  have rtts := slots_copies (c := Rtt.Insts.CoreCloneClone) (fun _ => rfl) dns.rtts
  dsimp only [fictionet_core.queue.Queue.Insts.CoreCloneClone] at output
  dsimp only [slots.Slots.Insts.CoreCloneClone] at lookups rtts
  simp [Dns.Insts.CoreCloneClone.clone, output, lookups, rtts]

end DnsEffect
