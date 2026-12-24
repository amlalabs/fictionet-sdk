import Ip.Facts.EncodeUnique
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Top.Runs.Routed
import IpLayer.Top.Runs.Setting

/-! The first fragment of an open IPv4 reassembly is a packet that came, in every run of IP's rules, and the
datagram put together has that packet's sender, Identification and options (RFC 791 3.2). -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- `z` is the first fragment of a packet that came, `came` being the inputs so far: a packet with the key `k`,
that the host took and that asks for no route of its own. -/
def FirstCame4 (came : List Whole.Below) (k : Key) (z : Zero) : Prop :=
  ∃ cfg p link, .input (.ipv4 p link) ∈ came ∧ Host.key4 p = k ∧ z = zero4of cfg p link ∧
    WellFormed4 p ∧ SourceRouteAllowed4 IpLayerHost.ipChoices p

/-- Each open IPv4 reassembly that has its first fragment has it from a packet that came. -/
def Began4 (came : List Whole.Below) (q : Whole.State) : Prop :=
  ∀ k r z, (k, r) ∈ q.reasm → (∃ s d pr i, k = .v4 s d pr i) → r.zero = some z → FirstCame4 came k z

theorem Began4.kept {came more : List Whole.Below} {q q' : Whole.State} (h : Began4 came q)
    (sub : ∀ e ∈ q'.reasm, e ∈ q.reasm) : Began4 (came ++ more) q' := by
  intro k r z held v4 zero
  obtain ⟨cfg, p, link, input, rest⟩ := h k r z (sub _ held) v4 zero
  exact ⟨cfg, p, link, List.mem_append_left _ input, rest⟩

theorem wholeStep_began4 {cfg : HostConfig} {came : List Whole.Below} {q q' : Whole.State} {e : Whole.Ev}
    (h : Began4 came q) (step : Whole.Step cfg IpLayerHost.ipChoices q e q') (c₀ : fictionet_layer_ip.Config) :
    Began4 (came ++ ipEvolvedBelow c₀ (.normal e)) q' := by
  by_cases touches : IpLayerRuns.TouchesReasm e
  · rcases IpLayerRuns.touches_cases e touches with ⟨k, gone⟩ | ⟨now, p, link, rfl⟩ | ⟨now, p, g, at_, field, rfl⟩
    · exact h.kept fun e held => by
        rw [(IpLayerRuns.step_remove step gone).1] at held; exact (List.mem_filter.mp held).1
    · obtain ⟨r', facts⟩ := Whole.step_frag4_facts step
      have table : q'.reasm = q.reasm.filter (fun e => decide (e.1 ≠ Host.key4 p)) ++ [(Host.key4 p, r')] := by
        rcases facts.next_state with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      intro k r z held v4 zero
      rw [table] at held
      rcases List.mem_append.mp held with old | new
      · exact h.kept (q' := q) (fun _ same => same) k r z (List.mem_filter.mp old).1 v4 zero
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp new)
        have fresh : zeroIf4 cfg p link (piece4 p) = some z →
            FirstCame4 (came ++ ipEvolvedBelow c₀ (.normal (.frag4 now p link))) (Host.key4 p) z := by
          intro made
          unfold zeroIf4 at made
          split at made
          · exact ⟨cfg, p, link, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl,
              (Option.some.inj made).symm, facts.well_formed, facts.clean.2⟩
          · cases made
        rcases facts.entry with ⟨_, rfl⟩ | ⟨r0, there, _, _, rfl⟩
        · exact fresh zero
        · cases before : r0.zero with
          | none => rw [before] at zero; exact fresh zero
          | some z0 =>
            rw [before] at zero
            obtain rfl := Option.some.inj zero
            exact h.kept (q' := q) (fun _ same => same) _ r0 z0 there v4 before
    · obtain ⟨r', facts⟩ := Whole.step_frag6_facts step
      have table : q'.reasm =
          q.reasm.filter (fun e => decide (e.1 ≠ .v6 (source6 p) (destination6 p) (fragId p at_))) ++
          [(.v6 (source6 p) (destination6 p) (fragId p at_), r')] := by
        rcases facts.next_state with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
      intro k r z held v4 zero
      rw [table] at held
      rcases List.mem_append.mp held with old | new
      · exact h.kept (q' := q) (fun _ same => same) k r z (List.mem_filter.mp old).1 v4 zero
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp new)
        obtain ⟨_, _, _, _, other⟩ := v4; cases other
  · exact h.kept fun e held => by rwa [(IpLayerRuns.step_frame step touches).1] at held

theorem ipNativeRoutedStep_began4 {c₀ : fictionet_layer_ip.Config} {came : List Whole.Below}
    {st st' : IpEvolvedState} {e : IpNativeRoutedEv} (h : Began4 came st.q) (step : IpNativeRoutedStep c₀ st e st') :
    Began4 (came ++ ipNativeRoutedBelow c₀ e) st'.q := by
  cases e with
  | orderedExpire4 =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := step
    exact h.kept fun _ held => (List.mem_filter.mp held).1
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
      · exact h.kept fun e held => by rwa [(host.reconfig_frame settings).1] at held
      · exact wholeStep_began4 h ((Whole.hostStep_iff settings).1 host) c₀
    | routed ev => obtain ⟨_, _, _, _, _, _, whole, rfl⟩ := step; exact wholeStep_began4 h whole c₀
    | taken ev =>
      obtain ⟨_, _, _, _, _, _, _, taken, rfl⟩ := step
      cases error : sendsError6 ev with
      | false => exact wholeStep_began4 h (takenStep_plain error taken) c₀
      | true => exact h.kept (takenStep_error_reasm error taken)
    | routedWrap4 => exact h.kept fun e held => by rwa [(ipEvolvedStep_routedWrap4_frame_fields step).2.2.2.2.1] at held
    | routedWrap6 => exact h.kept fun e held => by rwa [(ipEvolvedStep_routedWrap6_frame_fields step).2.2.2.2.1] at held
    | commit => obtain ⟨_, rfl⟩ := step; exact h.kept fun _ held => held
    | setting => exact h.kept fun e held => by rwa [(IpSettingStep.kept step).reasm] at held
    | configuredOut => obtain ⟨_, _, _, _, _, rfl⟩ := step; exact h.kept fun _ held => held
    | configuredOutUnsent => obtain ⟨_, _, _, _, rfl⟩ := step; exact h.kept fun _ held => held
    | configuredExpire4 =>
      obtain ⟨_, _, _, _, _, _, rfl⟩ := step
      exact h.kept fun _ held => (List.mem_filter.mp held).1
    | configuredReconfig6 =>
      obtain ⟨_, _, _, cases⟩ := step
      rcases cases with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact h.kept fun _ held => held

/-- In every run the first fragment of an open IPv4 reassembly is a packet that came. -/
theorem ipNativeRoutedRuns_began4 {c₀ : fictionet_layer_ip.Config} {e4₀ : List fictionet_layer_ip.Cidr4}
    {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ log st) : Began4 (log.flatMap (ipNativeRoutedBelow c₀)) st.q := by
  induction runs with
  | nil start => intro k r z held; rw [start.2.2.2.2.1.fields.reasm_nil] at held; cases held
  | snoc _ step ih => simpa using ipNativeRoutedStep_began4 ih step

/-- The header of a datagram put together keeps the octets of the first fragment's header that rejoining does
not write: the version and header length, the Identification, the addresses and the options. -/
theorem reassembledEcn4_octets {h : List UInt8} (long : 20 ≤ h.length) (n code : Nat) :
    (reassembledEcn4 h n code).length = h.length ∧
      ∀ i, i = 0 ∨ i = 4 ∨ i = 5 ∨ 12 ≤ i → (reassembledEcn4 h n code)[i]? = h[i]? := by
  have sums : ∀ (b v : List UInt8), 20 ≤ b.length → v.length = 2 →
      (overwrite b 10 v).length = b.length ∧ ∀ i, i < 10 ∨ 12 ≤ i → (overwrite b 10 v)[i]? = b[i]? := by
    intro b v fits two
    refine ⟨by simp [overwrite]; omega, fun i away => ?_⟩
    unfold overwrite
    rcases away with before | after
    · rw [List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt before]
    · rw [List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 1; simp; omega
  have summed : ∀ (b : List UInt8), 20 ≤ b.length →
      (withChecksum b 10).length = b.length ∧ ∀ i, i < 10 ∨ 12 ≤ i → (withChecksum b 10)[i]? = b[i]? := by
    intro b fits
    obtain ⟨size, same⟩ := sums b [0, 0] fits rfl
    obtain ⟨size', same'⟩ := sums (overwrite b 10 [0, 0])
      (natBytes 2 (Wire.internetChecksum (toWire (overwrite b 10 [0, 0])))) (by omega) (by simp [natBytes])
    exact ⟨size'.trans size, fun i away => (same' i away).trans (same i away)⟩
  have edited : ∀ (raw : List UInt8) (tos : UInt8), raw.length = h.length →
      (∀ i, i = 0 ∨ i = 4 ∨ i = 5 ∨ 12 ≤ i → raw[i]? = h[i]?) →
      (withChecksum ((withChecksum raw 10).set 1 tos) 10).length = h.length ∧
        ∀ i, i = 0 ∨ i = 4 ∨ i = 5 ∨ 12 ≤ i → (withChecksum ((withChecksum raw 10).set 1 tos) 10)[i]? = h[i]? := by
    intro raw tos size octets
    obtain ⟨size1, same1⟩ := summed raw (by omega)
    obtain ⟨size2, same2⟩ := summed ((withChecksum raw 10).set 1 tos) (by rw [List.length_set]; omega)
    refine ⟨by rw [size2, List.length_set, size1, size], fun i kept => ?_⟩
    rw [same2 i (by omega), List.getElem?_set_ne (by omega), same1 i (by omega), octets i kept]
  refine edited _ _ (by simp) fun i kept => ?_
  rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
    List.getElem?_set_ne (by omega)]

/-- Two packets with the same header, up to the fields that rejoining writes, have the same sender, the same
Identification and the same options. -/
theorem header4_reads {b p : List UInt8} (long : 5 ≤ v4Ihl p)
    (same : ∀ i, i = 0 ∨ i = 4 ∨ i = 5 ∨ 12 ≤ i → i < v4Ihl p * 4 → b[i]? = p[i]?) :
    source4 b = source4 p ∧ v4Identification b = v4Identification p ∧ options4 b = options4 p := by
  have words : v4Ihl b = v4Ihl p := by
    unfold v4Ihl byteAt; rw [same 0 (by omega) (by omega)]
  refine ⟨?_, ?_, ?_⟩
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

/-- A datagram put together has the sender and the Identification of the packet that brought its first
fragment, and asks for no route of its own. -/
theorem Began4.reassembled {came : List Whole.Below} {q : Whole.State} (h : Began4 came q) {k : Key}
    {r : Reassembly} {z : Zero} (held : (k, r) ∈ q.reasm) (v4 : ∃ s d pr i, k = .v4 s d pr i)
    (zero : r.zero = some z) (n code : Nat) (body : List UInt8) :
    (∃ p link, .input (.ipv4 p link) ∈ came ∧ source4 (reassembledEcn4 z.header n code ++ body) = source4 p ∧
      v4Identification (reassembledEcn4 z.header n code ++ body) = v4Identification p) ∧
      SourceRouteAllowed4 IpLayerHost.ipChoices (reassembledEcn4 z.header n code ++ body) := by
  obtain ⟨_, p, link, input, _, rfl, formed, allowed⟩ := h k r z held v4 zero
  obtain ⟨_, _, ihl, total, whole, _⟩ := formed
  have width : (header4 p).length = v4Ihl p * 4 := by
    unfold header4; rw [List.length_take]; omega
  obtain ⟨long, kept⟩ := reassembledEcn4_octets (h := header4 p) (by omega) n code
  obtain ⟨source, identification, options⟩ := header4_reads (b := reassembledEcn4 (header4 p) n code ++ body) ihl (by
    intro i field inside
    rw [List.getElem?_append_left (by omega), kept i field, header4, List.getElem?_take_of_lt inside])
  refine ⟨⟨p, link, input, source, identification⟩, ?_⟩
  change (options4 (reassembledEcn4 (header4 p) n code ++ body)).any sourceRoute = false
  rw [options]
  exact allowed

end IpLayerTop
