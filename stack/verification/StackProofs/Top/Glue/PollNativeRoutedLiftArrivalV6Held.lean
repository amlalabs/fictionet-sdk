import StackProofs.Top.Glue.PollNativeRoutedLiftArrivalV6Gather
import StackProofs.Top.Glue.PollNativeRoutedLiftRefusedV6

/-! What completing a held IPv6 reassembly shows on the routed relation, and that holding it
misses no deadline. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerQueue IpLayerHost IpLayerTop IpLayerReassemble IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- What completing the held reassembly shows: one record up, at the native
clock, and the model state once the key is gone. It is a step of the host that
accepted the packet. -/
theorem RoutedV6Held.completes
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {s : StackDriven.IpState R MB} {q : Whole.State} {wide : HostConfig}
    (held : RoutedV6Held c e4 e6 r4 r6 g4 g6 s q wide) (H : Whole.Hosts) (t : Nat) :
    ∃ ev up,
      TakenStep wide (hostOf c e4 e6 g4 g6) ipChoices q ev
        { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ held.k)), held := none } ∧
      (Whole.whole H ipChoices).below ev = [] ∧ (Whole.whole H ipChoices).above ev = [] ∧
      (Whole.whole H ipChoices).up ev = [up] ∧ (Whole.whole H ipChoices).down ev = [] ∧
      ((Whole.whole H ipChoices).time ev = none ∨ (Whole.whole H ipChoices).time ev = some t) ∧
      ReadUp6 held.u up ∧
      ((∃ pr record, ev = .completeReasm6 held.k (wire held.unit.val) (castOf held.cast != .unicast)
          (.transport pr record)) ∨
        ∃ out pr x, ev = .completeReasmIcmp6 t held.k (wire held.unit.val) (castOf held.cast != .unicast) out
          (.toUpperLayer pr x) []) ∧
      ∀ pr dg, held.u = .Upward (.Transport pr dg) →
        wire dg.packet.val = wire held.unit.val ∧ dg.link = held.cast ∧
        (∃ pr pos, Accepted6 wide (wire held.unit.val) pr pos ∧ pr ≠ 50 ∧ pr ≠ 51 ∧ pr ≠ 58) ∧ limit6 (wire held.unit.val) ≤ U32.max := by
  rcases held.outcome with ⟨pr, record, recv, other, read, transport⟩ | ⟨pos, out, pr, x, accepted, recv, read, answer, _⟩
  · refine ⟨.completeReasm6 held.k (wire held.unit.val) (castOf held.cast != .unicast) (.transport pr record),
      .upward (.transport pr record),
      ⟨held.r, held.n, held.z, held.body, held.code, held.memQ, held.kV6, held.notAbandoned, held.notTooLong,
        held.finished, held.reasmBody, held.reasmEcn, held.fullEq, held.linkEq, recv, other, by simp [held.heldEq]⟩,
      rfl, rfl, rfl, rfl, Or.inl rfl, read, .inl ⟨pr, record, rfl⟩, fun pr' dg up => ?_⟩
    obtain ⟨packet, link, limit⟩ := transport pr' dg up
    obtain ⟨pos, accepted, icmp, esp, ah, _⟩ := recv
    exact ⟨packet, link, ⟨pr, pos, accepted, esp, ah, icmp⟩, limit⟩
  · have shown : out ≠ .none := by
      rintro rfl
      cases up : held.u with
      | ProbeDue _ _ => rw [up] at read; exact read
      | Upward record => rw [up] at read; cases record <;> exact read
    refine ⟨.completeReasmIcmp6 t held.k (wire held.unit.val) (castOf held.cast != .unicast) out (.toUpperLayer pr x) [],
      .upward out,
      ⟨held.r, held.n, held.z, held.body, held.code, held.memQ, held.kV6, held.notAbandoned, held.notTooLong,
        held.finished, held.reasmBody, held.reasmEcn, held.fullEq, held.linkEq, recv, pos, q.paths, q.sent6Frag,
        accepted, answer q t q.paths q.sent6 q.sent6Frag, by simp [held.heldEq]⟩,
      rfl, rfl, ?_, rfl, Or.inr rfl, read, .inr ⟨out, pr, x, rfl⟩, fun pr' dg up => ?_⟩
    · cases out with
      | none => exact absurd rfl shown
      | transport _ _ | error _ _ => rfl
    · rw [up] at read
      cases out with
      | none | error _ _ => exact False.elim read
      | transport _ _ => cases recv

/-- Holding a completed reassembly misses no deadline: its own completion
could still follow at the same time. -/
theorem ipNativeRouted_held_onTime
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l es : List IpNativeRoutedEv} {st0 st : IpEvolvedState} {t : Nat}
    (before : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st0)
    (sound : ∀ k r, (k, r) ∈ st0.q.reasm → (¬ ∃ n z, Finished r n z) → IpLayerRuns.Sound r)
    (runs : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ (l ++ es) st)
    (mtu : c.mtu = c₀.mtu) (host : st.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6)
    (held : RoutedV6Held c e4 e6 r4 r6 st.groups4 st.groups6 s st.q)
    (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es) :
    OnTime (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) l es t t := by
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let H : Whole.Hosts := .fixed (hostOf c e4 e6 st.groups4 st.groups6)
  obtain ⟨ev, _, step, showsBelow, showsAbove, showsUp, _, time, _⟩ := held.completes H t
  let done : IpNativeRoutedEv := .evolved (.normal ev)
  obtain ⟨free, released⟩ := reasm_release_spec (ipMem R MB) held.rCfg s.reasm
    (st.q.reasm.filter (fun e => decide (e.1 ≠ held.k))) held.idx held.k held.heldInv
  have inv := held.inv_on_free free released.inv released.count_eq released.data_max_eq released.holding_count
  have completed : IpEvolvedStep c₀ st (.normal ev) { st with q := { st.q with
      reasm := st.q.reasm.filter (fun e => decide (e.1 ≠ held.k)), held := none } } :=
    .normal (Whole.not_setsHost_of_above_nil showsAbove) _
      (Whole.not_reconfig_of_below_nil (H := H) (ch := ipChoices) showsBelow showsAbove) (by
        change Whole.Step (st.hostConfig c₀) ipChoices st.q ev _
        rw [host]; exact takenStep_self.1 step)
  have runs1 := runs.snoc (e := done) ⟨completed, IpEvolvedEv.noEnd4 (endsReasm4_of_up showsUp)⟩
  have last : r.At t [done] := by
    intro x mem tx when
    rw [List.mem_singleton.mp mem] at when
    rcases time with untimed | now_t
    · rw [show r.time done = none from untimed] at when; cases when
    · exact (Option.some.inj ((show r.time done = some t from now_t).symm.trans when)).symm
  have whole : OnTime r l (es ++ [done]) t t := by
    rw [List.append_assoc] at runs1
    refine ipNativeRouted_onTime_of_runs before sound runs1 rfl (fun f mem => by rw [← mtu]; exact inv.owedWire f mem) ?_
    intro x mem tx when
    rcases List.mem_append.mp mem with old | new
    · exact timed x old tx when
    · exact last x new tx when
  intro recoverable
  obtain ⟨ext, own, from_, finished⟩ := whole recoverable
  refine ⟨done :: ext, ?_, ?_, by simpa [List.append_assoc] using finished⟩
  · intro x mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨showsBelow, showsAbove⟩
    · exact own x rest
  · intro x mem tx when
    rcases List.mem_cons.mp mem with rfl | rest
    · exact (last _ (List.mem_singleton_self _) tx when).ge
    · exact from_ x rest tx when

#print axioms ipNativeRouted_held_onTime

end StackGlue.Poll
