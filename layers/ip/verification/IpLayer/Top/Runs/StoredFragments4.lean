import IpLayer.Lemmas.SpecFields.WireFacts
import IpLayer.Lemmas.V4.Reasm.ReassembledHeader
import IpLayer.Top.Runs.CachedRoutes

/-! # The stored fragments of ICMPv4 datagrams, on a host that took no Redirect

No first fragment held begins with the type of a Redirect, so no datagram completed from them is one. -/

open Aeneas.Std
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- A reassembly under `protocol` with no Redirect in it: its first header is one of a datagram of that
protocol, and of ICMP no fragment holds the first octet of a Redirect. -/
structure NoRedirectIn (protocol : Nat) (r : Reassembly) : Prop where
  header : ∀ z, r.zero = some z → ∃ p, WellFormed4 p ∧ v4Protocol p = protocol ∧ z.header = header4 p
  first : protocol = 1 → ∀ f ∈ r.fragments, f.byteAt 0 ≠ some 5

/-- No IPv4 reassembly has a Redirect in it. -/
def ReasmNoRedirect4 (reasm : List (Key × Reassembly)) : Prop :=
  ∀ source destination protocol ident r, (.v4 source destination protocol ident, r) ∈ reasm →
    NoRedirectIn protocol r

theorem piece4_first {p : List UInt8} (plain : ¬ IsRedirect4 p) (icmp : v4Protocol p = 1) :
    (piece4 p).byteAt 0 ≠ some 5 := by
  intro first
  refine plain ⟨icmp, ?_⟩
  simp only [Fragment.byteAt, piece4, payload4, slice, List.getElem?_take, List.getElem?_drop] at first
  unfold byteAt v4HeaderLen
  grind

/-- What is rejoined from such a reassembly is no Redirect. -/
theorem NoRedirectIn.rejoined {protocol n code : Nat} {r : Reassembly} {z : Zero} {body : List UInt8}
    (stored : NoRedirectIn protocol r) (finished : Finished r n z) (joined : Reassembles r.fragments n body) :
    ¬ IsRedirect4 (reassembledEcn4 z.header n code ++ body) := by
  rintro ⟨icmp, first⟩
  obtain ⟨p, ⟨long, -, words, inside, fits, -⟩, same, header⟩ := stored.header z finished.2.2
  have size : (header4 p).length = v4Ihl p * 4 := by simp only [header4, List.length_take]; omega
  have octet {i : Nat} (at_ : i < v4Ihl p * 4) (other : i ∉ [1, 2, 3, 6, 7, 10, 11]) :
      byteAt (reassembledEcn4 z.header n code ++ body) i = byteAt p i := by
    rw [header, IpLayerV4.byteAt_reassembledEcn4 (by omega) _ _ (by omega) other]
    exact IpLayerWireFacts.byteAt_take p _ i at_
  have ihl : v4HeaderLen (reassembledEcn4 z.header n code ++ body) = (reassembledEcn4 z.header n code).length := by
    rw [header, IpLayerV4.reassembledEcn4_length (by omega), size, ← header]
    simp only [v4HeaderLen, v4Ihl, octet (i := 0) (by omega) (by decide)]
  have protocol9 : v4Protocol p = 1 := by
    rw [← icmp]; exact (octet (i := 9) (by omega) (by decide)).symm
  rw [ihl] at first
  have begins : body[0]? = some 5 := by
    simp only [byteAt, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at first
    cases octet0 : body[0]? <;> simp_all [← UInt8.toNat_inj]
  obtain ⟨f, member, holds⟩ := joined.2 0 5 begins
  exact stored.first (same ▸ protocol9) f member holds

/-- A step that takes no Redirect stores none. -/
theorem wholeStep_stored {cfg : HostConfig} {ch : Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (stored : ReasmNoRedirect4 q.reasm) (plain : ∀ now p link, ev = .frag4 now p link → ¬ IsRedirect4 p)
    (step : Whole.Step cfg ch q ev q') : ReasmNoRedirect4 q'.reasm := by
  by_cases touches : IpLayerRuns.TouchesReasm ev
  · rcases IpLayerRuns.touches_cases ev touches with ⟨k, ends⟩ | ⟨now, p, link, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
    · rw [(IpLayerRuns.step_remove step ends).1]
      exact fun _ _ _ _ _ member => stored _ _ _ _ _ (List.mem_filter.mp member).1
    · obtain ⟨r', facts⟩ := step_frag4_facts step
      have table : q'.reasm = q.reasm.filter (fun e => decide (e.1 ≠ Host.key4 p)) ++ [(Host.key4 p, r')] := by
        rcases facts.next_state with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl
      have zero {z : Zero} (is : zeroIf4 cfg p link (piece4 p) = some z) :
          ∃ p', WellFormed4 p' ∧ v4Protocol p' = v4Protocol p ∧ z.header = header4 p' := by
        unfold zeroIf4 zero4of at is
        exact ⟨p, facts.well_formed, rfl, by grind⟩
      have fresh : NoRedirectIn (v4Protocol p) r' := by
        rcases facts.entry with ⟨-, rfl⟩ | ⟨r, member, -, -, rfl⟩
        · exact ⟨fun z is => zero is, fun icmp f one => by
            rw [List.mem_singleton.mp one]; exact piece4_first (plain _ _ _ rfl) icmp⟩
        · have old := stored _ _ _ _ _ member
          refine ⟨fun z is => ?_, fun icmp f one => ?_⟩
          · cases held : r.zero with
            | some z0 => exact old.header z (by simpa [held] using is)
            | none => exact zero (by simpa [held] using is)
          · rcases List.mem_append.mp one with before | new
            · exact old.first icmp f before
            · rw [List.mem_singleton.mp new]; exact piece4_first (plain _ _ _ rfl) icmp
      rw [table]
      intro _ _ _ _ _ member
      rcases List.mem_append.mp member with before | new
      · exact stored _ _ _ _ _ (List.mem_filter.mp before).1
      · cases List.mem_singleton.mp new; exact fresh
    · obtain ⟨r', facts⟩ := step_frag6_facts step
      intro source destination protocol ident r member
      refine stored source destination protocol ident r ?_
      rcases facts.next_state with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp_all
  · rw [(IpLayerRuns.step_frame step touches).1]; exact stored

end IpLayerTop
