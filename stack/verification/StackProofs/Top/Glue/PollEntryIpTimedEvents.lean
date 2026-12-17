import StackProofs.Top.Glue.PollEntryIpTaken

/-! The IPv4 reassembly timeout of a running host. A timeout that is set is for the
reassemblies opened after it: one that is open keeps the timeout it was opened under, joins
further fragments by it, and ends by it. The events of the RFC model that speak of it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The open IPv4 reassemblies, each with the timeout it was opened under. -/
def IpEvolvedState.opened4 (st : IpEvolvedState) : List (Key × Nat × U64) :=
  st.q.reasm.filterMap fun entry => match entry.1 with
    | .v4 .. => some (entry.1, entry.2.first, st.timeoutOf entry.1 entry.2.first)
    | .v6 .. => none

/-- The smallest timeout after `ms` is set, where `old` was the smallest. A timeout of zero
counts as one millisecond: the datagram lifetime read from it is two minutes either way. -/
def leastTimeoutAfter (old ms : U64) : U64 :=
  let counted : U64 := if ms = 0#u64 then 1#u64 else ms
  if counted.val ≤ old.val then counted else old

theorem leastTimeoutAfter_val (old ms : U64) : (leastTimeoutAfter old ms).val = min old.val (max 1 ms.val) := by
  have counted : (if ms = 0#u64 then 1#u64 else ms : U64).val = max 1 ms.val := by
    split
    · rename_i zero; subst zero; rfl
    · rename_i nonzero
      have : ms.val ≠ 0 := fun zero => nonzero (UScalar.eq_of_val_eq zero)
      omega
  unfold leastTimeoutAfter
  generalize (if ms = 0#u64 then 1#u64 else ms : U64) = least at counted ⊢
  dsimp only
  split <;> omega

/-- The greatest timeout after `ms` is set, where `old` was the greatest. -/
def greatestTimeoutAfter (old ms : U64) : U64 := if old.val ≤ ms.val then ms else old

theorem greatestTimeoutAfter_val (old ms : U64) : (greatestTimeoutAfter old ms).val = max old.val ms.val := by
  unfold greatestTimeoutAfter
  split <;> omega

/-- The state after the reassembly timeout is set to `ms`: it is for reassemblies opened from
now on, and each open one keeps its own. -/
def IpEvolvedState.setTimeout (st : IpEvolvedState) (ms : U64) : IpEvolvedState :=
  { st with
    timeout4 := ms
    kept4 := st.opened4
    leastTimeout4 := leastTimeoutAfter st.leastTimeout4 ms
    greatestTimeout4 := greatestTimeoutAfter st.greatestTimeout4 ms }

/-- The state without the older timeout kept for `k`. -/
def IpEvolvedState.forgetTimeout (st : IpEvolvedState) (k : Key) : IpEvolvedState :=
  { st with kept4 := st.kept4.filter fun old => decide (old.1 ≠ k) }

theorem IpEvolvedState.setTimeout_lifetime (st : IpEvolvedState) (ms : U64) {k : Key}
    {r : Reassembly} (inside : (k, r) ∈ st.q.reasm) :
    (st.setTimeout ms).lifetime k r.first = st.lifetime k r.first := by
  cases k with
  | v6 => rfl
  | v4 source destination protocol id =>
    show ((st.setTimeout ms).timeoutOf _ _).val = (st.timeoutOf _ _).val
    have found : ∃ old, (st.opened4.find? fun old =>
        decide (old.1 = .v4 source destination protocol id ∧ old.2.1 = r.first)) = some old := by
      refine Option.isSome_iff_exists.mp (List.find?_isSome.mpr
        ⟨(.v4 source destination protocol id, r.first, st.timeoutOf _ r.first),
          List.mem_filterMap.mpr ⟨_, inside, rfl⟩, by simp⟩)
    obtain ⟨old, found⟩ := found
    have key := List.find?_some found
    simp only [decide_eq_true_eq] at key
    obtain ⟨entry, _, named⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
    have value : old.2.2 = st.timeoutOf old.1 old.2.1 := by
      obtain ⟨k', r'⟩ := entry
      cases k' with
      | v4 => cases Option.some.inj named; rfl
      | v6 => cases named
    have read : (st.setTimeout ms).timeoutOf (.v4 source destination protocol id) r.first = old.2.2 := by
      show ((st.opened4.find? _).map _).getD _ = _
      rw [found]; rfl
    rw [read, value, key.1, key.2]

theorem IpEvolvedState.forgetTimeout_lifetime {st : IpEvolvedState} {gone : Key} (closed : ∀ r, (gone, r) ∉ st.q.reasm)
    {k : Key} {r : Reassembly} (inside : (k, r) ∈ st.q.reasm) :
    (st.forgetTimeout gone).lifetime k r.first = st.lifetime k r.first := by
  have other : k ≠ gone := fun same => closed r (same ▸ inside)
  cases k with
  | v6 => rfl
  | v4 =>
    unfold IpEvolvedState.lifetime IpEvolvedState.timeoutOf IpEvolvedState.forgetTimeout
    simp only [List.find?_filter]
    congr 4
    funext old
    by_cases same : old.1 = gone <;> simp [same, Ne.symm other]

/-- The IPv4 reassembly an event joins or ends by its timeout. -/
def timedKey4 : Whole.Ev → Option Key
  | .frag4 _ p _ | .discardOverlap4 _ p _ => some (FictionetSpec.Ip.Host.key4 p)
  | .expireReasm4 _ k _ => some k
  | _ => none

/-- The host for one event, with the reassembly timeout of the reassembly it is about. -/
def IpEvolvedState.hostConfigFor (c₀ : Config) (st : IpEvolvedState) (ev : Whole.Ev) : HostConfig :=
  match (timedKey4 ev).bind fun k => (st.q.reasm.find? fun open_ => decide (open_.1 = k)).map
      fun open_ => st.lifetime k open_.2.first with
  | none => st.hostConfig c₀
  | some timeout => { st.hostConfig c₀ with timeout4 := timeout }

/-- It reads the host, the open reassemblies and their timeouts. -/
theorem IpEvolvedState.hostConfigFor_congr {c₀ : Config} {s1 s2 : IpEvolvedState}
    (cfg : s1.hostConfig c₀ = s2.hostConfig c₀) (open_ : s1.q.reasm = s2.q.reasm)
    (now : s1.timeout4 = s2.timeout4) (kept : s1.kept4 = s2.kept4) (ev : Whole.Ev) :
    s1.hostConfigFor c₀ ev = s2.hostConfigFor c₀ ev := by
  have same (k : Key) (first : Nat) : s1.lifetime k first = s2.lifetime k first := by
    cases k <;> simp only [IpEvolvedState.lifetime, IpEvolvedState.timeoutOf, now, kept]
  unfold IpEvolvedState.hostConfigFor
  rw [cfg, open_]
  simp only [same]

/-- The events that set a timeout or go by an older one. -/
inductive IpTimedEv where
  /-- The timeout is set to `ms`. -/
  | set (ms : U64)
  /-- No call: the older timeout of `k`, which is no longer open, is forgotten, so that a new
  reassembly of the same datagram, opened at the same clock, has the timeout set now. -/
  | closed (k : Key)
  /-- As `.taken`, for a fragment or the expiry of an IPv4 reassembly, by that one's own timeout. -/
  | own (ev : Whole.Ev) (lookup : U64) (address : TakenAddress) (sg4 : Option U32) (sg6 : Option U128)

#print axioms leastTimeoutAfter_val
#print axioms IpEvolvedState.setTimeout_lifetime
#print axioms IpEvolvedState.forgetTimeout_lifetime
#print axioms IpEvolvedState.hostConfigFor_congr

end StackGlue.Poll
