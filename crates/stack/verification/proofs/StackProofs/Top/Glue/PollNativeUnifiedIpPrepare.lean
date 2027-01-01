import IpLayer.Top.Settings.Waits
import IpLayer.Top.Settings.Wakes
import StackProofs.Top.Glue.PollNativeUnifiedIpTimed

/-! # IP gets its next message ready, on its log -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerHost IpLayerQueue IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop} {im : IpMemory} {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {ctor : Whole.State → Prop}
  {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState} {hd : layer.Header (Frame U32)}

/-- IP stands with its log after a call that offered its next message, by the header `hd`. -/
def IpNativeOffers (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState im) (l : List IpNativeRoutedEv) (h : List IpEv) (hd : layer.Header (Frame U32)) : Prop :=
  ∃ hosted limits k st, IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor hosted.config hosted.addresses4 hosted.addresses6 hosted.routes4
      hosted.routes6 s l h st ∧
    CallsAt (ipMem im) c₀ limits hosted k s st ∧ k.errors4 = errorTimes4 l ∧ k.offered = some hd ∧
    ∀ f rest, st.q.owed = f :: rest → decide (f.bytes.length ≥ 40 ∧ byteAt f.bytes 0 / 16 = 6) = true →
      f.bytes.length ≤ (st.q.cfg6 (st.hostConfig c₀)).mtu6 ∧
      f.bytes.length ≤ st.q.paths.sendLimit (st.q.cfg6 (st.hostConfig c₀)) (Whole.key6 f.bytes)

/-- **`prepare` keeps the relation**, by quiet events at the time of the call. It offers the next message, or IP has none that
can go now. -/
theorem IpNativeUnifiedAt.prepares (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) (now : U64) :
    let m := ipTakes im
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ o s' es st', m.LayerInst.prepare s now = ok (o, s') ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' (l ++ es) h st' ∧
      (∀ e ∈ es, IpEvQuiet apart e) ∧ AccountedRun c₀ st es st' ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → OnTime r l es (r.clock l now) (r.clock l now) ∧
        IpNativeOffers c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h hd) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) →
              QuietEnd true m s' (r.Finished (l ++ es)))) := by
  intro m r
  obtain ⟨_, _, here, counted⟩ := atSt.calls
  obtain ⟨o, s', es, st', _, _, ran, time, after, -, reasm, fits, -, -⟩ := here.prepare now
  obtain ⟨atEnd, errors, quiet, accounted, at_⟩ := atSt.passes here counted time after
  have onTime : OnTime r l es (r.clock l now) (r.clock l now) :=
    atSt.onTime atEnd (ipOwnClock_at_outside (fun e inside => (quiet e inside).2.1) at_)
  refine ⟨o, s', es, st', ran, atEnd, quiet, accounted, at_,
    fun _ is => ⟨onTime, _, _, _, st', atEnd, after, errors, is, fits⟩, fun _ => ⟨fun hrec => ?_, fun _ =>
      ⟨fun _ _ _ due => due, fun w hw_ok hw_max hrec => ?_⟩⟩⟩
  · obtain ⟨_, _, _, finished⟩ := ipOwnClock_recoverable.1 (onTime hrec)
    refine ipOwnClock_recoverable.2 (ipNativeRouted_recoverable_of_not_overdue atEnd.floor atEnd.runs (.of_finishes finished)
      atEnd.inv.heldNone (atEnd.inv.owedFits atEnd.mtu_eq_base) atEnd.reportsGo (r.clock l now + 1) ?_)
    rintro ⟨k, entry, inside, _, past⟩
    exact absurd past (Nat.not_lt.mpr (atSt.clock now ▸ reasm (k, entry) inside))
  · by_cases idle : st'.q.owed = [] ∧ st'.due = []
    · obtain ⟨_, asked, ends, -⟩ := after.wakes
      cases Library.ok_inj (asked.symm.trans hw_ok)
      obtain ⟨_, _, _, finished⟩ := ipOwnClock_recoverable.1 hrec
      exact .inl (atEnd.runs.finished (.of_finishes finished) idle.1 idle.2
        (List.eq_nil_iff_forall_not_mem.mpr fun e inside => (ends e inside).1 hw_max) atEnd.inv.heldNone)
    · obtain ⟨s'', freed, next⟩ := after.unblocked
      obtain ⟨w', asked, -, soon⟩ := next.wakes
      exact .inr ⟨s'', w', freed, asked, by rw [soon (not_and_or.mp idle) rfl]; simp [U64.max, U64.numBits]⟩

#print axioms IpNativeUnifiedAt.prepares

end StackGlue.Poll
