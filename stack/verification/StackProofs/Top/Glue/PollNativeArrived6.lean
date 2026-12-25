import IpLayer.Top.Fragment.Arrive6Shows
import IpLayer.Top.Routed.Event6
import IpLayer.Top.Runs.NoRedirect4

/-! # The events of an IPv6 packet's arrival -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop
open FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {st st' : IpEvolvedState} {now : U64} {p : List UInt8}

/-- An event of an IPv6 packet's arrival at `now`: one between two calls, or the packet's own. -/
def Arrived6 (now : U64) (e : IpNativeRoutedEv) : Prop :=
  Between now.val e ∨ ∃ ev address router, (¬ ev.Reconfig ∧ ¬ sendsOrRoutes ev) ∧ e = routedEv ev now address router

/-- The events of a fragment's arrival. -/
theorem _root_.IpLayerTop.Fragment6.events {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosted : Hosted} {group : Bool} {a s'}
    {es : List IpNativeRoutedEv} (post : Fragment6 mem c₀ hosted now p group st a s' es st') :
    ∀ e ∈ es, Arrived6 now e := by
  intro e member
  cases post with
  | dropped _ quiet kind =>
    rcases List.mem_append.mp member with early | last
    · exact .inl (quiet e early)
    · exact .inr ⟨_, _, _, by rcases kind with rfl | rfl <;> exact ⟨id, id⟩, List.mem_singleton.mp last⟩
  | kept _ quiet _ rest =>
    obtain ⟨turns, after, _, rfl, _, each, last⟩ := rest
    rcases List.mem_append.mp member with early | later
    · exact .inl (quiet e early)
    rcases List.mem_cons.mp later with rfl | later
    · exact .inr ⟨_, _, _, ⟨id, id⟩, rfl⟩
    rcases List.mem_append.mp later with turn | ending
    · exact (each e turn).imp_right fun ⟨_, _, _, _, _, is_⟩ => ⟨_, _, _, ⟨id, id⟩, is_⟩
    rcases last with ⟨_, rfl, _⟩ | ⟨_, _, room, _, ev, router, rfl, _, inside, ends, _⟩ | ⟨_, rfl, _⟩
    · cases ending
    · rcases List.mem_append.mp ending with early | last
      · exact .inl (inside e early)
      · exact .inr ⟨ev, _, router, by cases ev <;> first | exact ⟨id, id⟩ | exact ends.elim, List.mem_singleton.mp last⟩
    · cases ending

end StackGlue.Poll
