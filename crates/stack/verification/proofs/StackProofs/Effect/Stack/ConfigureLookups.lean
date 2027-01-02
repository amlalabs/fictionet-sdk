import StackProofs.Acceptance.OnMemory
import Library
import StackProofs.Effect.Iface.New
import StackProofs.Effect.SetLoopback
import StackProofs.Effect.Stack.New
import StackProofs.Effect.Stack.SyncLinkDue

/-! # The turn of the lookups in a new interface and through a configuration -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}

namespace StackEffect

variable {im : IpMemory} {ipArenas : im.Arenas} {packetBytes : Usize} {s out : stackOn! lm im}

theorem copied_keeps_turns (ran : Stack.copied lm.mem im.mem s = ok out) :
    out.lookups = s.lookups ∧ out.own_last = s.own_last := by
  unfold Stack.copied at ran
  iterate 8 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  exact Library.ok_inj ran ▸ ⟨rfl, rfl⟩

/-- A configuration leaves the turns of the lookups and of the transports alone, accepted or refused. -/
theorem configure_keeps_turns {v4 n4 v6 n6 routing answer}
    (ran : Stack.configure lm.mem im.mem s v4 n4 v6 n6 routing = ok (answer, out)) :
    out.lookups = s.lookups ∧ out.own_last = s.own_last := by
  unfold Stack.configure at ran
  iterate 5 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
  split at ran
  · iterate 15 obtain ⟨_, _, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, copied, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, synced, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj ran
    rw [sync_link_due_run] at synced
    have kept := copied_keeps_turns copied
    cases Library.ok_inj synced
    exact kept
  · exact (Library.ok_pair_inj ran).2 ▸ ⟨rfl, rfl⟩

/-- A new interface has put no lookup off, and the layers below had no frame yet. -/
theorem iface_new_turns {D : Type} {driver : device.Device D} {address : Option (Std.Array U8 6#usize)}
    {linkSources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : entropy.Ipv4IdKey}
    {dev dev' : D} {now : fictionet_core.Time} {s : ifaceOn! lm im}
    (ran : iface.InterfaceOf.new lm.mem im.mem driver arenas ipArenas address linkSources ports ipv4Ids packetBytes dev now = ok (some s, dev')) :
    s.stack.lookups = .Last ∧ s.stack.own_last = false := by
  obtain ⟨_, _, _, _, _, _, stack, _, _, _, _, _, _, new, loopback, _, rfl, _⟩ := iface_new_some_iff.mp ran
  rw [set_loopback_eq] at loopback
  cases Library.ok_inj loopback
  rw [new_eq] at new
  iterate 2 obtain ⟨_, _, new⟩ := Library.bind_ok_inv new
  split at new
  · cases Library.ok_inj new
  obtain ⟨_, _, new⟩ := Library.bind_ok_inv new
  obtain ⟨link, _, new⟩ := Library.bind_ok_inv new
  cases link with
  | none => cases Library.ok_inj new
  | some _ =>
    obtain ⟨ip, _, new⟩ := Library.bind_ok_inv new
    cases ip with
    | none => cases Library.ok_inj new
    | some _ =>
      obtain ⟨_, configured, new⟩ := Library.bind_ok_inv new
      obtain ⟨_, _, new⟩ := Library.bind_ok_inv new
      exact Option.some.inj (Library.ok_inj new) ▸ configure_keeps_turns configured

end StackEffect
