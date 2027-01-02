import StackProofs.Top.Glue.PollNativeArrived6
import StackProofs.Top.Glue.PollNativeUnifiedIpClose

/-! # The steps of an IPv6 packet's arrival go on the record -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerHost IpLayerTop IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory} {c₀ : Config}

/-- No event of an arrival writes the IPv6 table. -/
theorem Arrived6.preservesSix (c₀ : Config) {now : U64} {e : IpNativeRoutedEv} (event : Arrived6 now e) : e.PreservesSix := by
  rcases event with between | ⟨ev, address, router, ordinary, rfl⟩
  · exact IpNativeRoutedEv.preservesSix_of_time_some (between.timed (c₀ := c₀))
  · exact routedEv_preservesSix ordinary _ _ _

/-- Nothing of an arrival from the link crossed inside the host. -/
theorem Arrived6.outside {now : U64} {e : IpNativeRoutedEv} (event : Arrived6 now e) : StackAccept.insideOnly e = false := by
  rcases event with between | ⟨_, _, _, _, rfl⟩
  · exact outside_of_between between
  · unfold routedEv; split <;> [rfl; (split <;> rfl)]

/-- An event of an arrival is quiet. -/
theorem Arrived6.quiet (c₀ : Config) {now : U64} {e : IpNativeRoutedEv} (event : Arrived6 now e) : IpEvQuiet apart e :=
  ipEvQuiet_of_outside (event.preservesSix c₀) event.outside

/-- An event of an arrival changes no settings. -/
theorem Arrived6.unset {now : U64} {e : IpNativeRoutedEv} (event : Arrived6 now e) : e.settingClock = none := by
  rcases event with between | ⟨_, _, _, _, rfl⟩
  · exact settingClock_of_between between
  · unfold routedEv; split <;> [rfl; (split <;> rfl)]

/-- Nor does it take a Redirect. -/
theorem Arrived6.inOrder4 {now : U64} {e : IpNativeRoutedEv} {st : IpEvolvedState} (event : Arrived6 now e) : e.InOrder4 st := by
  rcases event with between | ⟨_, _, _, _, rfl⟩
  · exact inOrder4_of_between between
  · unfold routedEv; split <;> [trivial; (split <;> trivial)]

/-- An event of an arrival with IP's reason, about no refused datagram, is a judged step. -/
theorem Arrived6.judged {now : U64} {e : IpNativeRoutedEv} {st st' : IpEvolvedState} (event : Arrived6 now e)
    (one : ReasonedStep c₀ st e st') (untold : ipNativeRoutedAbove c₀ e = []) : JudgedStep c₀ st e st' :=
  .of_reasoned one untold (whole_of_outside event.outside) event.unset event.inOrder4

variable {c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop} {s s' : StackDriven.IpState im}
  {l₀ l es : List IpNativeRoutedEv} {h xs : List IpEv} {st : IpEvolvedState} {q' : Whole.State} {t : Nat}

/-- **The steps `es` of an arrival go on the record** (`IpNativeUnifiedAt.close`). -/
theorem IpNativeUnifiedAt.close_v6
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (quiet : EventTailFrom (IpEvQuiet apart) l₀ l)
    (run : Machines.Rfc.Runs (· = st) (JudgedStep c₀) es { st with q := q' })
    (ids : RoutedIdsRun c₀ st (hostIds s.host) es { st with q := q' } (hostIds s'.host))
    (events : ∀ e ∈ es, ∃ now, Arrived6 now e)
    (back : (∀ e ∈ es, HandsNoneBack c₀ e) ∨ Came c₀ (l ++ es)) (shows : UnifiedSuffix apart c₀ h xs es)
    (left : RoutedAt (ipMem im) c₀ ⟨c, e4, e6, r4, r6, st.groups4, st.groups6⟩ s' { st with q := q' })
    (table : q'.six = st.q.six)
    (same : SameHeld s s') (limit4 : s'.host.limit4 = s.host.limit4)
    (redirect : redirOf s'.host = redirOf s.host) (routes : q'.paths.routes = st.q.paths.routes)
    (admitted : s.host.now.val ≤ t) (timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t es)
    (sync : (q'.aged = s'.host.now.val ∧ s'.host.now.val = (ipOwnClockRfc c₀ e4₀ g4 g6 six₀).latest (l ++ es)) ∨
      s'.host.now.val = t) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ extra q, IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ (es ++ extra)) (h ++ xs) { st with q } ∧
      q.six = st.q.six ∧ EventTailFrom (IpEvQuiet apart) l₀ (l ++ (es ++ extra)) ∧ (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At t
          (es ++ extra) ∧
      OnTime r l (es ++ extra) t t ∧
      (s'.host.now.val = t → ∃ e ∈ es ++ extra, ipNativeRoutedTime c₀ e = some t) :=
  have outside := outside_of_each fun e inside => let ⟨_, event⟩ := events e inside; event.outside
  atSt.close quiet outside back ids run shows left table same limit4 redirect routes admitted timed sync

#print axioms IpNativeUnifiedAt.close_v6

end StackGlue.Poll
