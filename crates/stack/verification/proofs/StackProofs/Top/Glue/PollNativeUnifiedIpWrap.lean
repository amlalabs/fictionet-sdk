import IpLayer.Top.HeaderReady
import IpLayer.Top.Inside.SameHost
import IpLayer.Top.Runs.SentTwice
import IpLayer.Top.Settings.Wrap
import StackProofs.Top.Glue.PollIpCallsLog
import StackProofs.Top.Glue.PollPublicPollJoinIpLog

/-! # A transport's datagram on IP's log -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerTop IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {ctor : Whole.State → Prop} {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {rq : IpSend U32 fictionet_interface_datagrams.Leading}

/-- The two events that IP's record gets when IP wraps `payload` for the request `rq` and has `written`: the send, by the
header that IP gives for it, from an address of the host or one it takes in, and the age of that moment. -/
def NativeTransportEvents
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128) (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState im) (l : List IpNativeRoutedEv) (h : List IpEv)
    (rq : IpSend U32 fictionet_interface_datagrams.Leading) (payload written : List U8) (es : List IpNativeRoutedEv) : Prop :=
  ∃ c e4 e6 r4 r6 st after hd at_ event now k4 k6,
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st ∧
    Host.header_for (ipMem im) s.host rq = ok (.Now hd) ∧
    at_.val = st.q.aged ∧ WroteEvent c₀ st (redirOf s.host) (st.takenFrom c₀ at_ rq) now (sendOf rq (wire payload))
      ⟨addrOf hd.requested.next_hop, wire written, hd.requested.tos.val⟩ event ∧
    IpNativeRoutedStep c₀ st event after ∧ es = [event, .evolved (.normal (.age now k4 k6))]

/-- The events of a send in a frame change no setting, cross nothing inside the host and send no message that IP owed. -/
theorem NativeTransportEvents.quiet {apart : Prop} {payload written : List U8} {es : List IpNativeRoutedEv}
    (sends : NativeTransportEvents c₀ e4₀ g4 g6 six₀ ctor s l h rq payload written es) :
    (∀ e ∈ es, IpEvQuiet apart e) ∧ es.any StackAccept.insideOnly = false ∧ ipOffTurn es = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, event, -, rfl⟩ := sends
  cases event <;> exact ⟨by simp [IpEvQuiet, IpNativeRoutedEv.refusedInside, StackAccept.insideOnly], rfl, rfl⟩

private theorem runs_none {S E : Type} {st last : S} {step : S → E → S → Prop} (run : Machines.Rfc.Runs (· = st) step [] last) :
    st = last := by
  generalize is : ([] : List E) = log at run
  cases run with
  | nil same => exact same.symm
  | snoc => simp at is

/-- **IP wraps a datagram of a transport for the link**, and its log goes on by the send and the age of that moment. -/
theorem IpNativeUnifiedRel.wraps (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) {hd : layer.Header (Frame U32)}
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd)) (now : U64) {out : Slice U8}
    (size : out.length = hd.requested.bytes.val) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es, (ipLayer im).wrap s now rq out = ok (s', out') ∧
      NativeTransportEvents c₀ e4₀ g4 g6 six₀ ctor s l h rq (out.val.drop hd.len.val) out'.val es ∧
      out'.length = out.length ∧ out'.val.drop (hd.len.val + rq.options.len.val) = out.val.drop (hd.len.val + rq.options.len.val) ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  intro r
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  obtain ⟨_, k, here, counted⟩ := atSt.calls
  obtain ⟨s', out', at_, ev, keep4, keep6, q, _, run, length, payload, then_, wrote, steps, after, aged, -, -, reasm, -⟩ :=
    here.wrap (header_ready.mpr ⟨header, rfl⟩) now size
  obtain ⟨mid, start, second⟩ := SentTwice.runs_last (log := [ev]) steps.runs
  obtain ⟨_, none_, first⟩ := SentTwice.runs_last (log := []) start
  obtain rfl := runs_none none_
  rw [← here.redirect] at wrote
  have each : ∀ e ∈ [ev, .evolved (.normal (.age (st.clock now) keep4 keep6))], ipMovesTo c₀ e = some (st.clock now) :=
    List.forall_mem_cons.mpr ⟨by cases wrote <;> rfl, List.forall_mem_singleton.mpr rfl⟩
  have timed := atSt.at_time each
  have sent : JudgedStep c₀ st ev mid := by
    cases wrote with
    | v4 => exact judgedStep_plain first (by rintro _ ⟨⟩; rfl)
    | v6 _ fits => exact judgedStep_plain first (by rintro _ ⟨⟩; rfl) ⟨rfl, rfl, nofun, by rintro _ _ ⟨⟩; exact fits⟩
  have judged : Machines.Rfc.Runs (· = st) (JudgedStep c₀) [ev, .evolved (.normal (.age (st.clock now) keep4 keep6))] _ :=
    .snoc (log := [ev]) (.snoc (log := []) (.nil rfl) sent) (judgedStep_plain second (by rintro _ ⟨⟩; rfl))
  have reached := atSt.goes_quietly (xs := [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)])
    here counted after steps (by
      cases wrote <;> refine ⟨?_, ?_, .nil, .cons ?_ .nil⟩ <;>
        simp [tookBelow, tookAbove, RfcFormIpReading.ipReading, ipNativeRoutedBelow, ipNativeRoutedAbove, ipEvolvedBelow,
          ipEvolvedAbove,
          Whole.whole, Machines.Rfc.ofSteps, ipSendOf_eq, ipWire_eq_ev, ipAddrOf_eq])
    (aged.trans (atSt.timed nofun each))
    (atSt.control.longer steps.runs
      (.inl (by cases wrote <;> simp [HandsNoneBack, ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps]))
      (controlRun_covered · judged (by
        cases wrote <;> exact List.forall_mem_cons.mpr ⟨by rintro _ _ ⟨⟩ ⟨⟩, List.forall_mem_singleton.mpr (by rintro _ _ ⟨⟩ ⟨⟩)⟩))
      (by cases wrote <;> rfl))
    (atSt.passed.append (by simp)) (by cases wrote <;> rfl) (by cases wrote <;> rfl)
    (loopback := runs_same_loopback steps.runs (by cases wrote <;> rfl))
  exact ⟨s', out', _, run, ⟨c, e4, e6, r4, r6, st, _, hd, at_, ev, _, keep4, keep6, atSt, header, then_, wrote, first, rfl⟩,
    length, payload, ⟨_, _, _, _, _, _, reached⟩, ipOwnClock_at timed, fun _ => atSt.onTime_from reached timed reasm⟩

#print axioms IpNativeUnifiedRel.wraps

end StackGlue.Poll
