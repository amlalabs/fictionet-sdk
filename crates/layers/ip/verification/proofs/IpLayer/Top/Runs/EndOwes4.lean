import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Top.Form.Rfc
import IpLayer.Top.Routes.Ordered4

/-! An IPv4 reassembly that ends by its timeout about an address the host takes in owes its
Time Exceeded by one event of IP's rules (RFC 1122 3.3.2), and which events end none. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st : IpEvolvedState}

/-- An event about a fragment names no end. -/
theorem IpEvolvedState.namesEnd4_of_other {ev : Whole.Ev} (other : ∀ now k owe, ev ≠ .expireReasm4 now k owe)
    (lookup : U64) (address : TakenAddress) (router : Option U32) : st.NamesEnd4 c₀ ev lookup address router := by
  cases ev with
  | expireReasm4 now k owe => exact absurd rfl (other now k owe)
  | _ => trivial

theorem IpEvolvedState.hostConfig_local4 (c₀ : Config) (st : IpEvolvedState) (address : U32) :
    (st.hostConfig c₀).local4 (natBytes 4 address.val) = st.holds4 address := by
  have names (cidr : Cidr4) : (natBytes 4 address.val == natBytes 4 cidr.address.val) = decide (cidr.address = address) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h.symm), fun h => by rw [h]⟩
  show ((st.addrs4.map fun e => (e.address, e.«prefix»)).any fun e => natBytes 4 address.val == natBytes 4 e.1.val) = _
  rw [List.any_map]
  unfold IpEvolvedState.holds4
  congr 1
  funext cidr
  exact names cidr

/-- The state may count as its own what it takes in for a datagram it already has. -/
theorem IpEvolvedState.takenFor4_taking (at_ : U64) (p : List UInt8) :
    st.Taking c₀ at_ (st.takenFor4 at_ p) none := by
  refine ⟨fun d named => ?_, fun d named => ?_, fun _ _ no => by cases no⟩
  · unfold IpEvolvedState.takenFor4 at named
    split at named
    · split at named
      · rename_i both
        cases named
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at both
        exact ⟨both.1, by rw [IpEvolvedState.hostConfig_local4]; exact both.2⟩
      · cases named
    · cases named
  · unfold IpEvolvedState.takenFor4 at named
    split at named
    · split at named <;> cases named
    · cases named

/-- The end of an IPv4 reassembly, about an address taken in or not. -/
def IpEvolvedEv.endsReasm4 : IpEvolvedEv → Bool
  | .configuredExpire4 .. => true
  | .normal ev | .routed ev .. | .routedWrap4 ev .. | .routedWrap6 ev .. | .configuredReconfig6 ev ..
  | .taken ev .. => IpLayerTop.endsReasm4 ev
  | _ => false

/-- Both conditions of the routed rule hold for an event that ends no IPv4 reassembly. -/
theorem IpEvolvedEv.noEnd4 {c₀ : Config} {st : IpEvolvedState} {ev : IpEvolvedEv} (other : ev.endsReasm4 = false) :
    ev.byTimeout4 = false ∧ ev.EndNamed c₀ st := by
  cases ev with
  | configuredExpire4 => cases other
  | taken ev =>
    refine ⟨rfl, st.namesEnd4_of_other (fun now k owe is => ?_) _ _ _⟩
    subst is; cases other
  | normal | routed | routedWrap4 | routedWrap6 | configuredReconfig6 => exact ⟨other, trivial⟩
  | commit | setting | configuredOut | configuredOutUnsent | groupOut | groupOutUnsent => exact ⟨rfl, trivial⟩

/-- An event that shows something above is no end of an IPv4 reassembly. -/
theorem IpEvolvedEv.endsReasm4_of_above {c₀ : Config} {ev : IpEvolvedEv} {shown : Whole.FromTransport}
    {rest : List Whole.FromTransport} (above : ipEvolvedAbove c₀ ev = shown :: rest) : ev.endsReasm4 = false := by
  cases ev with
  | configuredExpire4 => cases above
  | normal e | routed e | taken e | routedWrap4 e | routedWrap6 e =>
    cases e with
    | expireReasm4 => cases above
    | _ => rfl
  | configuredReconfig6 => cases above
  | _ => rfl

/-- A valid error `owe` about the first fragment `z` of the reassembly `k`, whose destination the
host takes in at the clock `now` of its end, with room for it, is one step of the relation. -/
theorem expire4_owes_step {k : Key} {r : Reassembly} {z : Zero} {now : U64} {owe : List StackBoundary.Frame}
    (entry : (k, r) ∈ st.q.reasm) (key : ∃ a b p i, k = .v4 a b p i)
    (ended : r.deadline ≤ now.val) (open_ : ¬ ∃ n z, Finished r n z)
    (zero : r.zero = some z) (live : r.abandoned = false)
    (taken : (st.takenFor4 now z.invoking).v4.isSome = true)
    (reply : TakenExpire4ReplyOk c₀ (st.hostConfig c₀) st.q.paths (st.takenFor4 now z.invoking)
      (selectRoute4 st.tried4 (wireSource4 z.invoking) now) z owe) :
    IpNativeRoutedStep c₀ st (.evolved (.taken (.expireReasm4 now.val k owe) now (st.takenFor4 now z.invoking)
        (selectRoute4 st.tried4 (wireSource4 z.invoking) now) none))
      { st with q := { st.q with
          owed := st.q.owed ++ owe, reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k))
          held := if st.q.held = some k then none else st.q.held } } := by
  refine ⟨⟨id, (fun no => by cases no), .inr rfl, IpEvolvedState.takenFor4_taking now _,
    fun gw chosen => ⟨_, by
      have longest := selectRoute4_longest_of_mem (order := st.tried4) (rows := st.routes4) (fun _ => mem_triedOrder) (wireSource4 z.invoking) now
      rwa [chosen] at longest⟩, (fun _ no => by cases no), _, .of_taken ?_, rfl⟩,
    rfl, rfl, r, z, entry, zero, rfl, taken, rfl, reply⟩
  obtain ⟨some_, owed, full, out, x, response, cut, fits, _⟩ := reply
  exact StepExpireReasm4Facts.step (ch := ipChoices) (r := r) {
    mem := entry, key_v4 := key
    timed_out := ended
    unfinished := open_
    reply := Or.inr ⟨some_, z, full, out, x, zero, live, owed, cut, fits, response⟩
    state_eq := rfl }

#print axioms expire4_owes_step

end IpLayerTop
