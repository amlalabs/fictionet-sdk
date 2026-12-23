import LayerIpAcceptance.Runs.Owed

/-! The end of an IPv4 reassembly at its deadline (RFC 1122 3.3.2): with the Time Exceeded, or in
silence for one of the reasons named. -/

open Aeneas Aeneas.Std
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
set_option autoImplicit false

namespace IpLayerAcceptance.Runs

/-- `owe` is the Time Exceeded about the first fragment `z` of `k`, each frame by a first hop of its path, from
an address of the host. -/
def EndError4 (c₀ : Config) (pick : RoutePick) (st : IpHost) (k : Key) (z : Zero)
    (owe : List StackBoundary.Frame) : Prop :=
  let wide := st.hostFor c₀ pick st.clock (.recv4 z.invoking .unicast .none) (answerPathKey k)
  owe ≠ [] ∧ st.refusesSource4 c₀ (.recv4 z.invoking .unicast .none) = false ∧ ¬ zeroNoErrorAbout4 z ∧ ∃ out x,
    Icmp4ErrorResponse (errorContext4 wide wide.upper4)
      ⟨z.invoking, if z.linkGroup then .broadcast else .unicast, broadcastTo4 wide (destination4 z.header)⟩
      .reassemblyTimeout out x ∧
    Carries4Reply (min wide.mtu4 (st.q.paths.sendLimit wide (key4Datagram out))) out owe ∧
    ∀ f ∈ owe, f.bytes.length ≤ c₀.mtu.val ∧ f.tos = 0 ∧ st.SourceKept c₀ pick st.clock f ∧ st.FirstHopAt c₀ pick st.clock (frameKey f) f.nextHop

/-- The reassembly `k` ends at `now`, the clock moved: with the error, when there is room for one and one may
be sent; in silence only when no first fragment came, the reassembly was given up, the ring is full, the
source is the host itself, the destination is the host's no more, or no error may be sent about it. -/
def ReassemblyEnds4 (c₀ : Config) (pick : RoutePick) (st : IpHost) (now : Nat) (k : Key)
    (owe : List StackBoundary.Frame) (st' : IpHost) : Prop :=
  now = st.clock ∧ ∃ r, (k, r) ∈ st.q.reasm ∧ (∃ s d p i, k = .v4 s d p i) ∧ r.deadline ≤ now ∧ (¬ ∃ n z, Finished r n z) ∧
    ((owe = [] ∧ (r.zero = none ∨ r.abandoned = true ∨ st.q.ring ≤ st.q.owed.length ∨ ∃ z, r.zero = some z ∧
        (st.refusesSource4 c₀ (.recv4 z.invoking .unicast .none) = true ∨
          ¬ st.SendsFrom4 c₀ pick st.clock (destination4 z.header) ∨ ¬ ∃ fs, EndError4 c₀ pick st k z fs))) ∨
     (∃ z, r.zero = some z ∧ r.abandoned = false ∧ st.q.owed.length < st.q.ring ∧
        st.SendsFrom4 c₀ pick st.clock (destination4 z.header) ∧ EndError4 c₀ pick st k z owe)) ∧
    st' = { st with
      picked := st.picked ++ owe.map fun _ => some st.clock
      q := { st.q with
        owed := st.q.owed ++ owe
        reasm := st.q.reasm.filter fun p => decide (p.1 ≠ k)
        held := if st.q.held = some k then none else st.q.held } }

/-- What the error owes is what rule 1 asks of every message owed. -/
theorem reassemblyEnds4_owes {c₀ : Config} {pick : RoutePick} {st st' : IpHost} {now : Nat} {k : Key}
    {owe : List StackBoundary.Frame} (step : ReassemblyEnds4 c₀ pick st now k owe st') : Owes c₀ pick st st' owe := by
  obtain ⟨_, r, _, _, _, _, kind, rfl⟩ := step
  refine ⟨rfl, rfl, ?_⟩
  rcases kind with ⟨rfl, _⟩ | ⟨z, _, _, _, _, _, _, _, out, x, _, _, each⟩
  · exact fun _ mem => by cases mem
  · exact fun f mem => (each f mem).2.2

end IpLayerAcceptance.Runs
