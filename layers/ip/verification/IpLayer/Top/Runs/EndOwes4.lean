import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Top.Form.Rfc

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

/-- The router `selectRoute4` picks is that of a longest live route, for a list of any length. -/
theorem selectRoute4_longest (rows : List routes.Route4) (dst : U32) (now : U64) {router : U32}
    (chosen : selectRoute4 rows dst now = some router) :
    LongestPrefixRoute4 (rows.map toSpecRoute4) dst.bv now.val (some router.bv) := by
  have reads (r : routes.Route4) : route4MatchesAt now dst r = true ↔ routeMatches4 now.val dst.bv (toSpecRoute4 r) := by
    unfold route4MatchesAt routeMatches4 toSpecRoute4
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨live, width⟩, named⟩, inside⟩
      exact ⟨live, width, fun zero => named (UScalar.eq_of_val_eq (congrArg BitVec.toNat zero)), inside⟩
    · rintro ⟨live, width, named, inside⟩
      exact ⟨⟨⟨live, width⟩, fun zero => named (congrArg UScalar.bv zero)⟩, inside⟩
  have walk : ∀ (rest seen : List routes.Route4) (best : Option (U8 × U32)),
      (best = none → ∀ r ∈ seen, route4MatchesAt now dst r = false) →
      (∀ p, best = some p → ∃ r ∈ seen, route4MatchesAt now dst r = true ∧ p = (r.prefix_len, r.gateway) ∧
        ∀ r' ∈ seen, route4MatchesAt now dst r' = true → r'.prefix_len.val ≤ r.prefix_len.val) →
      ∀ p, rest.foldl (selectRoute4Step now dst) best = some p →
        ∃ r ∈ seen ++ rest, route4MatchesAt now dst r = true ∧ p = (r.prefix_len, r.gateway) ∧
          ∀ r' ∈ seen ++ rest, route4MatchesAt now dst r' = true → r'.prefix_len.val ≤ r.prefix_len.val := by
    intro rest
    induction rest with
    | nil => intro seen best _ some_ p is; simpa using some_ p is
    | cons head rest ih =>
      intro seen best none_ some_ p is
      have := ih (seen ++ [head]) (selectRoute4Step now dst best head) ?_ ?_ p is
      · simpa using this
      · intro empty r inside
        unfold selectRoute4Step at empty
        cases live : route4MatchesAt now dst head with
        | true => rw [live] at empty; cases best with
          | none => cases empty
          | some b => obtain ⟨_, _⟩ := b; simp only [↓reduceIte] at empty; split at empty <;> cases empty
        | false =>
          rw [live] at empty; simp only [Bool.false_eq_true, ↓reduceIte] at empty
          rcases List.mem_append.mp inside with old | new
          · exact none_ empty r old
          · rw [List.mem_singleton.mp new]; exact live
      · intro b now_
        unfold selectRoute4Step at now_
        cases live : route4MatchesAt now dst head with
        | false =>
          rw [live] at now_; simp only [Bool.false_eq_true, ↓reduceIte] at now_
          obtain ⟨r, inside, matches_, shape, longest⟩ := some_ b now_
          refine ⟨r, List.mem_append_left _ inside, matches_, shape, fun r' inside' matches' => ?_⟩
          rcases List.mem_append.mp inside' with old | new
          · exact longest r' old matches'
          · rw [List.mem_singleton.mp new, live] at matches'; cases matches'
        | true =>
          rw [live] at now_
          have last : head ∈ seen ++ [head] := by simp
          cases best with
          | none =>
            simp only [↓reduceIte, Option.some.injEq] at now_
            refine ⟨head, last, live, now_.symm, fun r' inside' matches' => ?_⟩
            rcases List.mem_append.mp inside' with old | new
            · rw [none_ rfl r' old] at matches'; cases matches'
            · rw [List.mem_singleton.mp new]
          | some old_ =>
            obtain ⟨r, inside, matches_, shape, longest⟩ := some_ old_ rfl
            subst shape
            simp only [↓reduceIte] at now_
            split at now_
            · rename_i longer
              cases now_
              refine ⟨head, last, live, rfl, fun r' inside' matches' => ?_⟩
              rcases List.mem_append.mp inside' with old | new
              · exact (longest r' old matches').trans (Nat.le_of_lt longer)
              · rw [List.mem_singleton.mp new]
            · rename_i shorter
              cases now_
              refine ⟨r, List.mem_append_left _ inside, matches_, rfl, fun r' inside' matches' => ?_⟩
              rcases List.mem_append.mp inside' with old | new
              · exact longest r' old matches'
              · rw [List.mem_singleton.mp new]; exact Nat.le_of_not_lt shorter
  unfold selectRoute4 at chosen
  obtain ⟨p, found, is⟩ := Option.map_eq_some_iff.mp chosen
  obtain ⟨r, inside, matches_, shape, longest⟩ := walk rows [] none (fun _ _ no => by cases no) (fun _ no => by cases no) p found
  subst shape
  refine ⟨toSpecRoute4 r, List.mem_map_of_mem (by simpa using inside), (reads r).mp matches_, ?_, fun r' inside' matches' => ?_⟩
  · exact congrArg UScalar.bv is
  · obtain ⟨row, at_, rfl⟩ := List.mem_map.mp inside'
    exact longest row (by simpa using at_) ((reads row).mpr matches')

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
  | commit | setting | configuredOut | configuredOutUnsent => exact ⟨rfl, trivial⟩

/-- A valid error `owe` about the first fragment `z` of the reassembly `k`, whose destination the
host takes in at the clock `now` of its end, with room for it, is one step of the relation. -/
theorem expire4_owes_step {k : Key} {r : Reassembly} {z : Zero} {now : U64} {owe : List StackBoundary.Frame}
    (entry : (k, r) ∈ st.q.reasm) (key : ∃ a b p i, k = .v4 a b p i)
    (ended : r.deadline ≤ now.val) (open_ : ¬ ∃ n z, Finished r n z)
    (zero : r.zero = some z) (live : r.abandoned = false)
    (taken : (st.takenFor4 now z.invoking).v4.isSome = true)
    (reply : TakenExpire4ReplyOk c₀ (st.hostConfig c₀) st.q.paths (st.takenFor4 now z.invoking)
      (selectRoute4 st.routes4 (wireSource4 z.invoking) now) z owe) :
    IpNativeRoutedStep c₀ st (.evolved (.taken (.expireReasm4 now.val k owe) now (st.takenFor4 now z.invoking)
        (selectRoute4 st.routes4 (wireSource4 z.invoking) now) none))
      { st with q := { st.q with
          owed := st.q.owed ++ owe, reasm := st.q.reasm.filter (fun p => decide (p.1 ≠ k))
          held := if st.q.held = some k then none else st.q.held } } := by
  refine ⟨⟨id, (fun no => by cases no), .inr rfl, IpEvolvedState.takenFor4_taking now _,
    fun gw chosen => ⟨_, selectRoute4_longest _ _ _ chosen⟩, (fun _ no => by cases no), _, ?_, rfl⟩,
    rfl, rfl, r, z, entry, zero, rfl, taken, rfl, reply⟩
  obtain ⟨some_, owed, full, out, x, response, cut, fits, _⟩ := reply
  exact StepExpireReasm4Facts.step (ch := ipChoices) (r := r) {
    mem := entry, key_v4 := key
    timed_out := ended
    unfinished := open_
    reply := Or.inr ⟨some_, z, full, out, x, zero, live, owed, cut, fits, response⟩
    state_eq := rfl }

#print axioms selectRoute4_longest
#print axioms expire4_owes_step

end IpLayerTop
