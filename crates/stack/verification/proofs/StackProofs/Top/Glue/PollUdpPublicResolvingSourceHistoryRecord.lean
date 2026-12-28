import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryMove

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
whose index is now `moved` of the one it had. -/
def publicSourceRechecks (c : Cfg) (moved : Nat → Nat) (entries : List PublicSourceEntry) : PublicUdpLog :=
  entries.filterMap fun
    | .named t => some (.source (.named (.recheck t.occ t.pos (moved t.pos) t.check
        (t.rechecked c.s4 c.s6 c.addrs).check)))
    | .wildcard _ | .bootstrap _ => none

theorem publicSourceRechecks_quiet (c : Cfg) (moved : Nat → Nat) (entries : List PublicSourceEntry) :
    (publicSourceRechecks c moved entries).model = [] ∧ (publicSourceRechecks c moved entries).lookups = [] := by
  constructor <;>
  · induction entries with
    | nil => rfl
    | cons e rest ih => rcases e with _ | _ | _ <;> exact ih

/-- The entries of row `i`, and those of them at another index than `k`. -/
def publicSourceOn (entries : List PublicSourceEntry) (i : Usize) : List PublicSourceEntry :=
  entries.filter fun e => decide (e.slot = i)

def publicSourceOthers (entries : List PublicSourceEntry) (i : Usize) (k : Nat) : List PublicSourceEntry :=
  entries.filter fun e => decide (e.slot = i ∧ e.pos ≠ k)

theorem PublicSourceEntry.onRow_keeps {i : Usize} {g : PublicSourceEntry → PublicSourceEntry}
    (keeps : ∀ e, (g e).occ = e.occ ∧ (g e).wait = e.wait) (e : PublicSourceEntry) :
    (e.onRow i g).occ = e.occ ∧ (e.onRow i g).wait = e.wait := by
  unfold onRow; split
  · exact keeps e
  · exact ⟨rfl, rfl⟩

/-- An entry that waits now waited before. -/
theorem PublicSourceLookupsLogged.kept {entries entries' : List PublicSourceEntry} {log : List PublicSourceLookupEvent}
    (old : PublicSourceLookupsLogged entries log)
    (same_ : ∀ e' ∈ entries', ∃ e ∈ entries, e'.occ = e.occ ∧ e'.wait = e.wait) :
    PublicSourceLookupsLogged entries' log := by
  intro e' he' hop some_
  obtain ⟨e, he, occ, wait⟩ := same_ e' he'
  rw [occ]; exact old e he hop (wait ▸ some_)

theorem PublicSourceLookupsLogged.map {entries : List PublicSourceEntry}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries log)
    (f : PublicSourceEntry → PublicSourceEntry) (keeps : ∀ e, (f e).occ = e.occ ∧ (f e).wait = e.wait) :
    PublicSourceLookupsLogged (entries.map f) log :=
  old.kept fun _ he' => let ⟨e, he, is_⟩ := List.mem_map.mp he'; ⟨e, he, is_ ▸ keeps e⟩

/-- An entry left its row. -/
theorem PublicSourceLookupsLogged.left {entries : List PublicSourceEntry}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries log) (i : Usize) (k : Nat) :
    PublicSourceLookupsLogged (publicSourceLeft entries i k) log :=
  old.kept fun _ he' => let ⟨e, he, _, is_⟩ := mem_publicSourceLeft.mp he'
    ⟨e, he, is_ ▸ PublicSourceEntry.onRow_keeps (fun e => ⟨e.at_occ _, e.at_wait _⟩) e⟩

/-- The entry that waited for `token` waited for it before too. -/
theorem PublicSourceLookupsLogged.failed {entries : List PublicSourceEntry}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries log) (token : U128) :
    PublicSourceLookupsLogged (entries.map (·.failLookup token)) log := by
  intro e' he' hop some_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
  rw [PublicSourceEntry.failLookup_wait, UdpLookup.fail_hop] at some_
  rw [PublicSourceEntry.failLookup_occ]; exact old e he hop some_

/-- The log grew. -/
theorem PublicSourceLookupsLogged.more {entries : List PublicSourceEntry}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries log)
    (later : List PublicSourceLookupEvent) : PublicSourceLookupsLogged entries (log ++ later) :=
  fun e he hop some_ => let ⟨source, logged⟩ := old e he hop some_; ⟨source, List.mem_append_left _ logged⟩

/-- The entry `e` started to wait for `hop`. -/
theorem PublicSourceLookupsLogged.waits {entries : List PublicSourceEntry}
    {log : List PublicSourceLookupEvent} (old : PublicSourceLookupsLogged entries log)
    (ordered : entries.Pairwise fun a b => a.slot = b.slot → a.pos < b.pos)
    {e : PublicSourceEntry} (queued : e ∈ entries) (source : addresses.Address) (hop : U128) :
    PublicSourceLookupsLogged (publicSourceWaits entries e.slot e.pos (.resolving hop)) (log ++ [.waits e.occ source hop]) := by
  intro e' he' hop' some_
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp he'
  split at some_ <;> rename_i this_
  · obtain rfl := publicSource_same_place ordered ho queued this_.1 this_.2
    rw [ite_eq_left this_, PublicSourceEntry.withWait_occ]
    refine ⟨source, List.mem_append_right _ (List.mem_singleton.mpr ?_)⟩
    cases o <;> cases some_ <;> rfl
  · rw [ite_eq_right this_]; exact old.more _ o ho hop' some_

end StackGlue.Poll
