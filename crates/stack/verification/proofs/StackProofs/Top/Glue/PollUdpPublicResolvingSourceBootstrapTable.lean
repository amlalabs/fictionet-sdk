import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapFrame
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapPermit
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapEnd

/-! # The queued datagrams across a permission and its end

The same datagrams stay queued at the same rows and indexes with the same octets.
Only a new permission changes a check, and only on its own port. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpQueue UdpEffect Machines.Storage StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

theorem BootstrapUdpTracked.permittedOn_occ (port : U16) (t : BootstrapUdpTracked) :
    (t.permittedOn port).occ = t.occ ∧ (t.permittedOn port).pos = t.pos := by
  unfold BootstrapUdpTracked.permittedOn
  split
  · split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- The native rewrite of an entry is the one of its record. -/
theorem BootstrapUdpEntry.revoked {t : BootstrapUdpTracked} {pay : List U8} {m : Meta} (port : U16)
    (entry : BootstrapUdpEntry t.occ t.check pay m) :
    BootstrapUdpEntry t.occ (t.permittedOn port).check pay (revokeMeta port m) := by
  unfold BootstrapUdpTracked.permittedOn revokeMeta
  have was := entry.entryEq
  rcases entry.checkOf with check | check
  · rw [check] at was
    simp only [check, was]
    split
    · exact { entry with checkOf := .inr rfl, entryEq := rfl }
    · rw [check] at entry; simp only [check]; exact entry
  · rw [check] at was
    simp only [check, was]
    rw [check] at entry; exact entry

/-- An entry that was not queued under a permission is not rewritten. -/
theorem revokeMeta_other {m : Meta} (port : U16) (other : ¬ IsBootstrapMeta m) : revokeMeta port m = m := by
  unfold revokeMeta
  split
  · rename_i sp tos ttl df opts is_
    exact (other ⟨sp, .Unspecified, tos, ttl, df, opts, is_, .inl rfl⟩).elim
  · rfl

end StackGlue.Poll
