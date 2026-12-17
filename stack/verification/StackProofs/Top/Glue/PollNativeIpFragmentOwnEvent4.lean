import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV4GatherHelpers
import StackProofs.Top.Glue.PollNativeIpTimesOpens

/-! The event of an IPv4 fragment goes by the reassembly's own timeout: which host judges it, the
times after it, and the routed event itself. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st : IpEvolvedState} {k : Key}

/-- The timeout by which the state judges an event about the reassembly of `k`: its own if it is
open, else the configured one. -/
def IpEvolvedState.judgedBy (c₀ : Config) (st : IpEvolvedState) (k : Key) : Nat :=
  ((st.q.reasm.find? fun open_ => decide (open_.1 = k)).map
    fun open_ => st.lifetime k open_.2.first).getD (st.hostConfig c₀).timeout4

theorem IpEvolvedState.hostConfigFor_judged {ev : Whole.Ev} (about : timedKey4 ev = some k) :
    st.hostConfigFor c₀ ev = { st.hostConfig c₀ with timeout4 := st.judgedBy c₀ k } := by
  unfold hostConfigFor judgedBy
  rw [about]
  simp only [Option.bind_some]
  cases (st.q.reasm.find? fun open_ => decide (open_.1 = k)) <;> rfl

theorem IpEvolvedState.judgedBy_open (distinct : st.q.reasm.Pairwise fun a b => a.1 ≠ b.1) {r : Reassembly}
    (inside : (k, r) ∈ st.q.reasm) : st.judgedBy c₀ k = st.lifetime k r.first := by
  unfold judgedBy
  obtain ⟨found, is⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr
    ⟨(k, r), inside, by simp⟩ : (st.q.reasm.find? fun open_ => decide (open_.1 = k)).isSome)
  have named : found.1 = k := by simpa using List.find?_some is
  have there : (k, found.2) ∈ st.q.reasm := by rw [← named]; exact List.mem_of_find?_eq_some is
  rw [is]
  show st.lifetime k found.2.first = _
  rw [pairwise_unique_val distinct there inside]

/-- Once the older timeout of an IPv4 key that is not open is forgotten, the key opens with the
timeout set now, and every open reassembly keeps its own. -/
theorem IpEvolvedState.forgetTimeout_opens (ipv4 : ∃ a b p i, k = .v4 a b p i) (closed : ∀ r, (k, r) ∉ st.q.reasm)
    (t : Nat) : st.times.Opens (st.forgetTimeout k).times st.q.reasm k t where
  stored := rfl
  greatest := rfl
  kept := fun _ _ inside => st.forgetTimeout_lifetime closed inside
  fresh := fun _ => by
    obtain ⟨a, b, p, i, rfl⟩ := ipv4
    show (((st.kept4.filter fun old => decide (old.1 ≠ _)).find? _).map _ |>.getD st.timeout4).val = st.timeout4.val
    have none_ : ((st.kept4.filter fun old => decide (old.1 ≠ Key.v4 a b p i)).find? fun old =>
        decide (old.1 = Key.v4 a b p i ∧ old.2.1 = t)) = none := by
      rw [List.find?_eq_none]
      intro old member
      have other := (List.mem_filter.mp member).2
      simp only [decide_eq_true_eq] at other ⊢
      exact fun same => other same.1
    rw [none_]; rfl
  six := fun _ _ _ _ => rfl

/-- A reassembly that is open keeps the times as they are. -/
theorem IpEvolvedState.times_opens {r : Reassembly} (inside : (k, r) ∈ st.q.reasm) (t : Nat) :
    st.times.Opens st.times st.q.reasm k t :=
  ⟨rfl, rfl, fun _ _ _ => rfl, fun none_ => absurd inside (none_ r), fun _ _ _ _ => rfl⟩

/-- A fragment that joins, opens or ends the reassembly of `k` is one event by that one's own time,
with the address the host takes in for it. -/
theorem ownEv4_step {cfg : HostConfig} {ev : Whole.Ev} {lookup : U64} {address : TakenAddress} {q' : Whole.State}
    (host : st.hostConfig c₀ = cfg) (about : timedKey4 ev = some k)
    (clock : lookup.val = st.q.aged ∨ ipEvolvedTime c₀ (.normal ev) = some lookup.val)
    (fragment : ∀ now k owe, ev ≠ .expireReasm4 now k owe)
    (taking : st.Taking c₀ lookup address (arrivingDatagram ev))
    (step : TakenStep (hostConfigTaking { cfg with timeout4 := st.judgedBy c₀ k } address)
      { cfg with timeout4 := st.judgedBy c₀ k } ipChoices st.q ev q') :
    IpNativeRoutedStep c₀ st (.timed (.own ev lookup address none none)) { st with q := q' } := by
  refine ⟨⟨k, about⟩, ⟨clock, IpEvolvedState.namesEnd4_of_other fragment _ _ _⟩, taking, (fun _ no => by cases no), (fun _ no => by cases no), q', ?_, rfl⟩
  rw [IpEvolvedState.hostConfigFor_judged about, host]
  exact step

#print axioms IpEvolvedState.hostConfigFor_judged
#print axioms IpEvolvedState.judgedBy_open
#print axioms IpEvolvedState.forgetTimeout_opens
#print axioms ownEv4_step

end StackGlue.Poll
