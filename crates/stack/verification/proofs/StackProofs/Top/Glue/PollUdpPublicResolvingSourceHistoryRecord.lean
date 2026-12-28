import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryTurn

/-! # The log of a datagram from a named source after it was accepted

The native steps of `Turn` and the whole-table source check, as extensions of the
one history. Each log entry is the step's own: the check written to each named
entry, the SEND given to IP, the octets written, or the reason it was refused. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- The check a native source check at `c` wrote to each entry from a named source of `entries`,
each `back` places on after it. -/
def publicSourceRechecks (c : Cfg) (back : Nat) (entries : List PublicSourceEntry) : PublicUdpLog :=
  entries.filterMap fun
    | .named t => some (.source (.named (.recheck t.occ t.pos (t.pos - back) t.check
        (t.rechecked c.s4 c.s6 c.addrs).check)))
    | .wildcard _ | .bootstrap _ => none

theorem publicSourceRechecks_quiet (c : Cfg) (back : Nat) (entries : List PublicSourceEntry) :
    (publicSourceRechecks c back entries).model = [] ∧ (publicSourceRechecks c back entries).lookups = [] := by
  constructor <;>
  · induction entries with
    | nil => rfl
    | cons e rest ih => rcases e with _ | _ | _ <;> exact ih

/-- The entries of row `i`, and those behind its first. -/
def publicSourceOn (entries : List PublicSourceEntry) (i : Usize) : List PublicSourceEntry :=
  entries.filter fun e => decide (e.slot = i)

def publicSourceBehind (entries : List PublicSourceEntry) (i : Usize) : List PublicSourceEntry :=
  entries.filter fun e => decide (e.slot = i ∧ e.pos ≠ 0)

/-- A lookup that stays has the same first entry. -/
theorem PublicSourceLookupsLogged.kept {entries entries' : List PublicSourceEntry}
    {lookups lookups' : ColdWildcardLookups} {log : List PublicSourceLookupEvent}
    (old : PublicSourceLookupsLogged entries lookups log)
    (same_ : ∀ i hop, (lookups' i).hop? = some hop → (lookups i).hop? = some hop ∧
      ∀ e ∈ entries, e.slot = i → e.pos = 0 → ∃ e' ∈ entries', e'.occ = e.occ ∧ e'.pos = 0) :
    PublicSourceLookupsLogged entries' lookups' log := by
  intro i hop some_
  obtain ⟨before, heads⟩ := same_ i hop some_
  obtain ⟨e, he, slot, pos, source, logged⟩ := old i hop before
  obtain ⟨e', he', occ, pos'⟩ := heads e he slot pos
  exact ⟨e', he', by unfold PublicSourceEntry.slot at slot ⊢; rw [occ]; exact slot, pos', source,
    by rw [occ]; exact logged⟩

theorem PublicSourceLookupsLogged.map {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries lookups log)
    (f : PublicSourceEntry → PublicSourceEntry) (keeps : ∀ e, (f e).occ = e.occ ∧ (f e).pos = e.pos) :
    PublicSourceLookupsLogged (entries.map f) lookups log :=
  old.kept fun _ _ some_ => ⟨some_, fun e he _ pos =>
    ⟨_, List.mem_map_of_mem he, (keeps e).1, (keeps e).2.trans pos⟩⟩

theorem PublicSourceEntry.onRow_keeps {i : Usize} {g : PublicSourceEntry → PublicSourceEntry}
    (keeps : ∀ e, (g e).occ = e.occ ∧ (g e).pos = e.pos) (e : PublicSourceEntry) :
    (e.onRow i g).occ = e.occ ∧ (e.onRow i g).pos = e.pos := by
  unfold onRow; split
  · exact keeps e
  · exact ⟨rfl, rfl⟩

/-- The first entry of row `i` left with its lookup. -/
theorem PublicSourceLookupsLogged.left {entries : List PublicSourceEntry} {lookups : ColdWildcardLookups}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries lookups log) (i : Usize) :
    PublicSourceLookupsLogged (publicSourceLeft entries i) (lookups.set i .none) log := by
  refine old.kept fun j hop some_ => ?_
  have other : j ≠ i := by
    rintro rfl
    rw [show lookups.set j .none j = .none from Function.update_self ..] at some_; cases some_
  rw [show lookups.set i .none j = lookups j from Function.update_of_ne other ..] at some_
  exact ⟨some_, fun e he slot pos => ⟨e, mem_publicSourceLeft.mpr ⟨e, he, fun z => other (slot.symm.trans z.1),
    (PublicSourceEntry.onRow_other (slot ▸ other)).symm⟩, rfl, pos⟩⟩

end StackGlue.Poll
