import IpLayer.Lemmas.V4.Reasm.ReassembledHeader
import Ip.Facts.EncodeUnique
import IpLayer.Inv.Reasm
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Top.Routed.Reasons6
import IpLayer.Top.Runs.Routed
import IpLayer.Top.Runs.Setting

/-! The fragments of an open IPv4 reassembly are packets that came, in every run of IP's rules, and the datagram
put together has their sender and Identification, and the options of the first (RFC 791 3.2). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerReassemble (firstAt)

set_option autoImplicit false

namespace IpLayerTop

/-- `p` is an IPv4 packet that came: one of `came`, the packets from the link and from the host itself. -/
def Came4 (came : List Whole.Below) (p : List UInt8) : Prop := ∃ link, .input (.ipv4 p link) ∈ came

/-- The packet of which the host event keeps a piece for a reassembly. -/
def gathers4 : Whole.Ev → List Whole.Below
  | .frag4 _ p link => [.input (.ipv4 p link)]
  | _ => []

/-- As much of an event of the log. -/
def IpNativeRoutedEv.gathers4 (e : IpNativeRoutedEv) : List Whole.Below :=
  e.rule.elim [] fun r => IpLayerTop.gathers4 r.1

/-- An event takes in what it gathers. -/
theorem gathers4_taken (c₀ : fictionet_layer_ip.Config) (e : IpNativeRoutedEv) : e.gathers4 ⊆ ipNativeRoutedTakes c₀ e := by
  cases e with
  | evolved e => cases e <;> (try cases ‹Whole.Ev›) <;> first | exact List.nil_subset _ | exact List.Subset.refl _
  | inHost _ ev => cases ev <;> first | exact List.nil_subset _ | exact List.Subset.refl _
  | _ => exact List.nil_subset _

/-- It came from the link, unless it is a fragment that crossed inside the host. -/
theorem gathers4_below (c₀ : fictionet_layer_ip.Config) {e : IpNativeRoutedEv} (whole : e.partInside = false) :
    e.gathers4 ⊆ ipNativeRoutedBelow c₀ e := by
  cases e with
  | inHost _ ev => cases ev <;> first | exact List.nil_subset _ | cases whole
  | _ => exact gathers4_taken c₀ _

/-- `z` is the first fragment of a packet that came, `came` being the inputs so far: a packet with the key `k`,
that the host took and that asks for no route of its own. -/
def FirstCame4 (came : List Whole.Below) (k : Key) (z : Zero) : Prop :=
  ∃ cfg p link, .input (.ipv4 p link) ∈ came ∧ Host.key4 p = k ∧ z = zero4of cfg p link ∧
    WellFormed4 p ∧ SourceRouteAllowed4 IpLayerHost.ipChoices p

/-- The first of `fragments` has each octet of its own before any other does: a fragment that brings a part of what is there and a
part of what is not is discarded (`dropPartialOverlap4`). -/
def FirstAlone (fragments : List Fragment) : Prop :=
  ∀ f pos, firstAt fragments 0 = some f → pos < f.finish → firstAt fragments pos = some f

/-- The header and the fragments of each open IPv4 reassembly are of packets that came with its key, and one of these
is a fragment. -/
def Began4 (came : List Whole.Below) (q : Whole.State) : Prop :=
  ∀ k r, (k, r) ∈ q.reasm → (∃ s d pr i, k = .v4 s d pr i) →
    (∀ z, r.zero = some z → FirstCame4 came k z) ∧
      (∀ f ∈ r.fragments, ∃ p link, .input (.ipv4 p link) ∈ came ∧ Host.key4 p = k ∧ piece4 p = f ∧ ¬ Whole4 p ∧ Aligned f ∧
        f.bytes ≠ []) ∧ FirstAlone r.fragments ∧
      ∃ p link, .input (.ipv4 p link) ∈ came ∧ ¬ Whole4 p

theorem FirstAlone.append {fragments : List Fragment} {g : Fragment} (alone : FirstAlone fragments)
    (apart : ¬ g.PartialOverlap fragments) : FirstAlone (fragments ++ [g]) := by
  have at_ (n : Nat) : firstAt (fragments ++ [g]) n =
      (firstAt fragments n).or (if g.start ≤ n ∧ n < g.finish then some g else none) := by
    simp [firstAt, List.find?_append, List.find?_cons]; grind
  intro f pos first inside
  rw [at_] at first ⊢
  cases had : firstAt fragments 0 with
  | some f' =>
    obtain rfl : f' = f := by simpa [had] using first
    simp [alone f' pos had inside]
  | none =>
    obtain ⟨start, rfl⟩ : (g.start ≤ 0 ∧ 0 < g.finish) ∧ g = f := by rw [had] at first; grind
    have free : firstAt fragments pos = none := by
      unfold firstAt at had ⊢
      simp only [List.find?_eq_none, decide_eq_true_eq] at had ⊢
      exact fun old member covers => apart ⟨⟨pos, by omega, inside, old, member, covers⟩, 0, start.1, start.2,
        fun ⟨other, there, here⟩ => had other there here⟩
    simp [free, inside]; omega

theorem Began4.mono {came came' : List Whole.Below} {q : Whole.State} (h : Began4 came q) (sub : came ⊆ came') :
    Began4 came' q := by
  intro k r held v4
  obtain ⟨first, all, alone, p, link, input, part⟩ := h k r held v4
  refine ⟨fun z zero => ?_, fun f member => ?_, alone, p, link, sub input, part⟩
  · obtain ⟨cfg, p, link, input, rest⟩ := first z zero
    exact ⟨cfg, p, link, sub input, rest⟩
  · obtain ⟨p, link, input, rest⟩ := all f member
    exact ⟨p, link, sub input, rest⟩

theorem Began4.kept {came more : List Whole.Below} {q q' : Whole.State} (h : Began4 came q)
    (sub : ∀ e ∈ q'.reasm, e ∈ q.reasm) : Began4 (came ++ more) q' := by
  exact fun k r held => h.mono (List.subset_append_left ..) k r (sub _ held)

/-- An IPv6 fragment opens or changes no IPv4 reassembly. -/
private theorem began4_frag6 {cfg : HostConfig} {ch : Choices} {came : List Whole.Below} {q q' : Whole.State}
    {now : Nat} {p : List UInt8} {group : Bool} {position field : Nat}
    (step : Whole.Step cfg ch q (.frag6 now p group position field) q') (h : Began4 came q) : Began4 came q' := by
  obtain ⟨r', facts⟩ := Whole.step_frag6_facts step
  have table : q'.reasm = q.keep (.v6 (source6 p) (destination6 p) (fragId p position)) r' := by
    rcases facts.next_state with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  intro k r held v4
  rw [table] at held
  rcases IpLayerRuns.mem_keep_old held with ⟨rfl, -⟩ | ⟨-, old⟩
  · obtain ⟨_, _, _, _, other⟩ := v4; cases other
  · exact h k r old v4

theorem wholeStep_began4 {cfg : HostConfig} {came : List Whole.Below} {q q' : Whole.State} {e : Whole.Ev}
    (h : Began4 came q) (step : Whole.Step cfg IpLayerHost.ipChoices q e q') :
    Began4 (came ++ gathers4 e) q' := by
  by_cases touches : IpLayerRuns.TouchesReasm e
  · rcases IpLayerRuns.touches_cases e touches with ⟨k, gone⟩ | ⟨now, p, link, rfl⟩ | ⟨now, p, g, at_, field, rfl⟩ |
      ⟨now, k, p, g, at_, field, rfl⟩
    · exact h.kept fun e held => by
        rw [(IpLayerRuns.step_remove step gone).1] at held; exact (List.mem_filter.mp held).1
    · obtain ⟨r', facts⟩ := Whole.step_frag4_facts step
      have table : q'.reasm = q.keep (Host.key4 p) r' := by
        rcases facts.next_state with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      have before := h.kept (more := gathers4 (.frag4 now p link)) (q' := q) fun _ same => same
      intro k r held v4
      rw [table] at held
      rcases IpLayerRuns.mem_keep_old held with ⟨rfl, rfl⟩ | ⟨-, old⟩
      · have input : .input (.ipv4 p link) ∈ came ++ gathers4 (.frag4 now p link) :=
          List.mem_append_right _ (List.mem_singleton.mpr rfl)
        have fresh : ∀ z, zeroIf4 cfg p link (piece4 p) = some z →
            FirstCame4 (came ++ gathers4 (.frag4 now p link)) (Host.key4 p) z := by
          intro z made
          unfold zeroIf4 at made
          split at made
          · exact ⟨cfg, p, link, input, rfl,
              (Option.some.inj made).symm, facts.well_formed, facts.clean.2⟩
          · cases made
        rcases facts.entry with ⟨_, _, rfl⟩ | ⟨r0, there, _, apart, rfl⟩
        · exact ⟨fun z zero => fresh _ zero, fun f member => List.mem_singleton.mp member ▸
            ⟨p, link, input, rfl, rfl, facts.not_whole, facts.aligned⟩,
              .append (fragments := []) nofun
                (fun over => by obtain ⟨⟨_, _, _, _, no, _⟩, _⟩ := over; cases no), p, link, input, facts.not_whole⟩
        · obtain ⟨first, all, alone, -⟩ := before _ r0 there v4
          refine ⟨fun z zero => ?_, fun f member => (List.mem_append.mp member).elim (all f) fun last =>
            List.mem_singleton.mp last ▸ ⟨p, link, input, rfl, rfl, facts.not_whole, facts.aligned⟩, alone.append (apart rfl),
            p, link, input, facts.not_whole⟩
          cases had : r0.zero with
          | none => rw [had] at zero; exact fresh _ zero
          | some z0 => rw [had] at zero; exact first z (had.trans zero)
      · exact before k r old v4
    · exact began4_frag6 step (h.kept fun _ held => held)
    · obtain ⟨facts⟩ := Whole.step_complete_reasm_frag6_facts step
      exact began4_frag6 facts.kept (h.kept fun _ held => (List.mem_filter.mp held).1)
  · exact h.kept fun e held => by rwa [(IpLayerRuns.step_frame step touches).1] at held

private theorem takenStep_began4 {wide cfg : HostConfig} {came : List Whole.Below} {q q' : Whole.State} {e : Whole.Ev}
    (h : Began4 came q) (step : TakenStep wide cfg IpLayerHost.ipChoices q e q') :
    Began4 (came ++ gathers4 e) q' := by
  cases error : hasTakenRule e with
  | false => exact wholeStep_began4 h (takenStep_plain error step)
  | true => exact h.kept (takenStep_error_reasm error step)

theorem ipNativeRoutedStep_began4 {c₀ : fictionet_layer_ip.Config} {came : List Whole.Below}
    {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (h : Began4 came st.q) (step : IpNativeRoutedStep c₀ st e st') :
    Began4 (came ++ e.gathers4) st'.q := by
  cases e with
  | orderedExpire4 =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    exact h.kept fun _ held => (List.mem_filter.mp held).1
  | inHost =>
    obtain ⟨start, _, move, rfl⟩ := step.inside
    exact (takenStep_began4 (q := { start.state st.q with sent4 := [] }) h move.step :)
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := step; exact h.kept fun _ held => held
    | some _ =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact h.kept fun _ held => (List.mem_filter.mp held).1
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal ev =>
      obtain ⟨⟨_, q', host, rfl⟩, -⟩ := step
      by_cases settings : ev.Reconfig
      · exact h.kept fun e held => by rwa [(Whole.HostStepAnyIds4.reconfig_frame host settings).1] at held
      · obtain ⟨_, one, rfl⟩ := host
        exact (takenStep_began4 (q := { st.q with sent4 := [] }) h (one.taken settings) :)
    | routed ev =>
      obtain ⟨_, _, _, _, _, _, ⟨_, one, rfl⟩, rfl⟩ := step
      exact (wholeStep_began4 (q := { st.q with sent4 := [] }) h one :)
    | taken =>
      obtain ⟨_, _, _, _, _, _, _, ⟨_, taken, rfl⟩, rfl⟩ := step
      exact (takenStep_began4 (q := { st.q with sent4 := [] }) h taken :)
    | routedWrap4 => exact h.kept fun e held => by rwa [(ipEvolvedStep_routedWrap4_frame_fields step).2.2.2.2.1] at held
    | routedWrap6 => exact h.kept fun e held => by rwa [(ipEvolvedStep_routedWrap6_frame_fields step).2.2.2.2.1] at held
    | commit => obtain ⟨_, rfl⟩ := step; exact h.kept fun _ held => held
    | setting => exact h.kept fun e held => by rwa [(IpSettingStep.kept step).reasm] at held
    | configuredOut => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact h.kept fun _ held => held
    | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := step; exact h.kept fun _ held => held
    | groupOut => obtain ⟨_, _, _, rfl⟩ := step; exact h.kept fun _ held => held
    | groupOutUnsent => obtain ⟨_, _, rfl⟩ := step; exact h.kept fun _ held => held
    | configuredExpire4 =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := step
      exact h.kept fun _ held => (List.mem_filter.mp held).1
    | configuredReconfig6 =>
      obtain ⟨_, _, _, _, cases⟩ := step
      rcases cases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact h.kept fun _ held => held

/-- In every run the fragments of an open IPv4 reassembly are packets of which the log gathered a piece. -/
theorem ipNativeRoutedRuns_began4 {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) : Began4 (log.flatMap (·.gathers4)) st.q := by
  induction runs with
  | nil start => intro k r held; rw [start.2.2.2.2.2.2.1.fields.reasm_nil] at held; cases held
  | snoc _ step ih => simpa using ipNativeRoutedStep_began4 ih step

/-- They came from the link when no fragment crossed inside the host. -/
theorem ipNativeRoutedRuns_began4_below {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) (whole : ∀ e ∈ log, e.partInside = false) :
    Began4 (log.flatMap (ipNativeRoutedBelow c₀)) st.q := by
  refine (ipNativeRoutedRuns_began4 runs).mono fun x member => ?_
  obtain ⟨e, inside, gathered⟩ := List.mem_flatMap.mp member
  exact List.mem_flatMap.mpr ⟨e, inside, gathers4_below c₀ (whole e inside) gathered⟩

/-- Two packets with the same header, up to the fields that rejoining writes, have the same sender, the same
Identification, the same protocol and the same options. -/
theorem header4_reads {b p : List UInt8} (long : 5 ≤ v4Ihl p)
    (same : ∀ i, i = 0 ∨ i = 4 ∨ i = 5 ∨ i = 9 ∨ 12 ≤ i → i < v4Ihl p * 4 → b[i]? = p[i]?) :
    source4 b = source4 p ∧ v4Identification b = v4Identification p ∧
      FictionetSpec.Ip.v4Protocol b = FictionetSpec.Ip.v4Protocol p ∧ options4 b = options4 p := by
  have words : v4Ihl b = v4Ihl p := by
    unfold v4Ihl byteAt; rw [same 0 (by omega) (by omega)]
  refine ⟨?_, ?_, by unfold FictionetSpec.Ip.v4Protocol byteAt; rw [same 9 (by omega) (by omega)], ?_⟩
  · apply List.ext_getElem?
    intro i
    unfold source4 slice
    by_cases small : i < 4
    · rw [List.getElem?_take_of_lt small, List.getElem?_take_of_lt small, List.getElem?_drop, List.getElem?_drop,
        same (12 + i) (by omega) (by omega)]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
  · unfold v4Identification
    rw [Witness.be16_eq, Witness.be16_eq]
    unfold byteAt
    rw [same 4 (by omega) (by omega), same (4 + 1) (by omega) (by omega)]
  · have rest : (header4 b).drop 20 = (header4 p).drop 20 := by
      apply List.ext_getElem?
      intro i
      unfold header4
      rw [List.getElem?_drop, List.getElem?_drop, words]
      by_cases inside : 20 + i < v4Ihl p * 4
      · rw [List.getElem?_take_of_lt inside, List.getElem?_take_of_lt inside, same (20 + i) (by omega) inside]
      · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
    unfold options4
    rw [words, rest]

/-- A datagram put together has the sender, the Identification and the protocol of the packets with its key, and
asks for no route of its own. -/
theorem Began4.reassembled {came : List Whole.Below} {q : Whole.State} (h : Began4 came q) {k : Key}
    {r : Reassembly} {z : Zero} (held : (k, r) ∈ q.reasm) (v4 : ∃ s d pr i, k = .v4 s d pr i)
    (zero : r.zero = some z) (n code : Nat) (body : List UInt8) :
    (∀ p, Host.key4 p = k → source4 (reassembledEcn4 z.header n code ++ body) = source4 p ∧
      v4Identification (reassembledEcn4 z.header n code ++ body) = v4Identification p ∧
      FictionetSpec.Ip.v4Protocol (reassembledEcn4 z.header n code ++ body) = FictionetSpec.Ip.v4Protocol p) ∧
      SourceRouteAllowed4 IpLayerHost.ipChoices (reassembledEcn4 z.header n code ++ body) := by
  obtain ⟨_, p, link, _, key, rfl, formed, allowed⟩ := (h k r held v4).1 z zero
  obtain ⟨_, _, ihl, total, whole, _⟩ := formed
  have width : (header4 p).length = v4Ihl p * 4 := by
    unfold header4; rw [List.length_take]; omega
  obtain ⟨long, kept⟩ := reassembledEcn4_octets (h := header4 p) (by omega) n code
  obtain ⟨source, identification, protocol, options⟩ := header4_reads (b := reassembledEcn4 (header4 p) n code ++ body) ihl (by
    intro i field inside
    rw [List.getElem?_append_left (by omega), kept i field, header4, List.getElem?_take_of_lt inside])
  refine ⟨fun p' key' => ?_, ?_⟩
  · obtain ⟨from_, _, kind, number⟩ := Key.v4.inj (key.trans key'.symm)
    exact ⟨source.trans from_, identification.trans number, protocol.trans kind⟩
  change (options4 (reassembledEcn4 (header4 p) n code ++ body)).any sourceRoute = false
  rw [options]
  exact allowed

/-- The data of a datagram put together begins what the fragments held, and is all of it unless the header says less. -/
theorem Began4.payload4_prefix {came : List Whole.Below} {q : Whole.State} (began : Began4 came q) {k : Key} {r : Reassembly}
    {z : Zero} (held : (k, r) ∈ q.reasm) (v4 : ∃ s d pr i, k = .v4 s d pr i) (zero : r.zero = some z) (n code : Nat)
    (body : List UInt8) : payload4 (reassembledEcn4 z.header n code ++ body) <+: body := by
  obtain ⟨_, p, link, -, -, rfl, ⟨long, -, ihl, total, whole, -⟩, -⟩ := (began k r held v4).1 z zero
  have width : (header4 p).length = v4Ihl p * 4 := by unfold header4; rw [List.length_take]; omega
  have words : v4HeaderLen (header4 p) = (header4 p).length := by
    rw [width, v4HeaderLen, v4Ihl, v4Ihl, byteAt, byteAt, header4, List.getElem?_take_of_lt (by omega)]
  have size := (reassembledEcn4_octets (h := header4 p) (by omega) n code).1
  have starts := reassembledEcn4_headerLen (by omega) words n code body
  unfold v4HeaderLen at starts
  change payload4 (reassembledEcn4 (header4 p) n code ++ body) <+: body
  unfold payload4 slice
  rw [starts, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  exact List.take_prefix ..

end IpLayerTop
