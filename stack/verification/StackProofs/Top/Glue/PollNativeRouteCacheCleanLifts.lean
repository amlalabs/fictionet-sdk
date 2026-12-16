import StackProofs.Top.Glue.PollNativeRouteCacheCleanRel
import StackProofs.Top.Glue.PollEntryIpNativeCommitReplay
import StackProofs.Top.Glue.PollEntryIpNativePreparedUnsent
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuPackets

/-! Provenance-lifted transitions preserving `IpNativeCleanRel`:
configure commit (explicitly preserving reached IPv6 routes and cleared path
cache routes), IPv4 address acquisition, full-range `68..65535` arrival
(including `HeldThen` release, refusals, `.configuredReconfig6` link notices,
and control-only drops), prepare (including `.configuredExpire4`), prepared
unsent (`.configuredOutUnsent`), prepared deferred, call, pull, want,
unblocked, lower progress, and wake. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RouteCacheCleanLifts

variable {R MB : Usize}

private theorem runs_snoc_inv {S E : Type} {init : S → Prop} {step : S → E → S → Prop}
    {l : List E} {e : E} {st : S}
    (h : Machines.Rfc.Runs init step (l ++ [e]) st) :
    ∃ mid, Machines.Rfc.Runs init step l mid ∧ step mid e st := by
  generalize hEq : l ++ [e] = all at h
  cases h with
  | nil _ => exact False.elim (List.append_ne_nil_of_right_ne_nil l (List.cons_ne_nil e []) hEq)
  | @snoc log mid _ e' prev hstep =>
    have hLen : [e].length = [e'].length := rfl
    have hl : l = log := List.append_inj_left' hEq hLen
    have he : [e] = [e'] := List.append_inj_right' hEq hLen
    subst hl
    injection he with he'
    subst he'
    exact ⟨mid, prev, hstep⟩

/-- Configuration commit preserves the exact reached IPv6 routes and resets the
persistent path-cache routes, maintaining `IpNativeRoutes6CleanLog` explicitly. -/
theorem IpNativeCleanAt.commit_of_native_readback
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {before out : Stack R MB}
    {addrs6 : Array Cidr6 8#usize} {addrs6_len : Usize} {routing : Routing}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (atC : IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 before.ip l h st)
    (post : IpNativePostCommit before addrs6 addrs6_len routing out)
    (owed : Owes (StackEffect.Tx.ipMem R MB) out.ip.host.icmp
      (st.q.owed.filterMap (IpLayerDropTo.revalidate_frame6 (liveGateway6 out.ip) []))) :
    let c' : Config :=
      { c with gateway4 := routing.gateway4, gateway6 := IpLayerSix.gatewayOf out.ip.host.six }
    let six' : Whole.Six :=
      ⟨configuredOf out.ip.host.six, [], routerOf out.ip.host.six.gateway,
        routerOf out.ip.host.six.router⟩
    let ev : IpEvolvedEv := .commit routing.gateway4 (liveGateway6 out.ip)
      (liveAddrs4 out.ip) (liveRoutes4 out.ip) (liveRoutes6 out.ip) six'
    ∃ st', IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c' (liveAddrs4 out.ip) []
        (liveRoutes4 out.ip) (liveRoutes6 out.ip) out.ip (l ++ [ev]) h st' ∧
      st'.routes6 = liveRoutes6 out.ip ∧ st'.q.paths.routes = [] := by
  intro c' six' ev
  obtain ⟨st', atSt'⟩ := atC.atSt.commit_of_native_readback post owed
  have hClean' : IpNativeRoutes6CleanLog (l ++ [ev]) false :=
    ipNativeRoutes6CleanLog_append.mpr ⟨atC.cleanLog, ⟨trivial, trivial⟩⟩
  have hRoutesNil : st'.q.paths.routes = [] := by
    obtain ⟨_, _, _, _, hEq⟩ := runs_snoc_inv atSt'.runs
    rw [hEq]
  exact ⟨st', ⟨atSt', hClean'⟩, atSt'.routes6Eq, hRoutesNil⟩

theorem ipConfigureCommitStep_native_clean
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop} :
    IpConfigureCommitStep (R := R) (MB := MB) (IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor) := by
  intro before out addrs4 addrs4Len addrs6 addrs6Len routing log history related returned
  obtain ⟨c, e4, e6, r4, r6, st, atC⟩ := related
  obtain ⟨post, owed⟩ := stack_configure_native_readback atC.atSt.inv.nativeBounds atC.atSt.inv.owed returned
  obtain ⟨final, kept, _, _⟩ := atC.commit_of_native_readback post owed
  exact ⟨[_], _, _, [], _, _, final, kept⟩

theorem IpNativeCleanRel.set_acquiring4_step
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) (enabled : Bool) :
    ∃ s', Ip.set_acquiring4 (ipMem R MB) s enabled = ok s' ∧
      IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s'
        (l ++ [.normal (.setAcquiring4 enabled)]) (h ++ [.above (.call (.acquiring enabled))]) := by
  obtain ⟨s', hSet, hRel'⟩ := rel.toEvolvedRel.set_acquiring4_step enabled
  refine ⟨s', hSet, ipNativeCleanRel_lift_of_no_unit_delta rel hRel' ?_⟩
  intro ev hm
  simp only [List.mem_singleton] at hm
  subst hm
  exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩

theorem ipNativeCleanRel_acquireStep
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) :
    IpAcquireStep
      (fun (link : StackDriven.LinkState) (ip : StackDriven.IpState R MB) (active : Bool) =>
        Ip.set_acquiring4 (ipMem R MB) ip (acquiringEnabled link.medium active))
      (fun (link : StackDriven.LinkState) active => acquiringEnabled link.medium active)
      (fun active => IpEvolvedEv.normal (.setAcquiring4 active))
      RfcFormIpReading.IpCall.acquiring
      (IpNativeCleanRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor) :=
  fun link _ _ _ active rel => rel.set_acquiring4_step (acquiringEnabled link.medium active)

/-- Exact arrival clause on `IpNativeCleanRel` across `68..65535`, including
`HeldThen` release, refusals, link notices (`.configuredReconfig6`), and
control-only drops. -/
def IpNativeCleanArrives
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpEvolvedEv) (h : List IpEv)
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8)) : Prop :=
  let m := ipTakes R MB
  let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
  let Rel := IpNativeCleanRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
  ∃ a s', m.arrive s now b = ok (a, s') ∧ Hands RfcFormIpReading.ipBack b a ∧
    ((∃ es, (a ≠ .Held → Rel s' (l ++ es) (h ++ .below b :: answer a)) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      (a = .Held → HeldThen m r RfcFormIpReading.ipBackUp Rel s' (l ++ es) (h ++ [.below b]) now) ∧
      ∀ u, a = .Up u → ∀ why, RfcFormIpReading.ipBackUp why u →
        ∃ s'' es', m.refused s' now why = ok s'' ∧
          Rel s'' (l ++ es ++ es') (h ++ .below b :: answer a ++ [.above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∨
     (a = .Done ∧ (OwesPrepare m s now ∨ HeldBack m s now) ∧
      r.controlOnly l (RfcFormIpReading.ipReading.below (downs h) (.record b)) ∧
      ∃ es, Rel s' (l ++ es) (h ++ [.offered b]) ∧
        r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)))

private theorem ipEvDeltaNoUnit_answer (a : layer.Arrival
    (Up (Datagram (Slice U8)) (Errored (Slice U8))) Taken) :
    IpEvDeltaNoUnit (answer (Bl := ToIp (Slice U8)) (Rq := IpSend U32 Unit)
      (Ur := layer.PairRefusal (Up (Datagram (Slice U8)) (Errored (Slice U8)))
        (PortUnreachable (Datagram (Slice U8))))
      (Rd := Frame U32) (Rf := Taken) (Q := RfcFormIpReading.IpCall)
      (A := RfcFormIpReading.IpAnswer) (N := SendRefusal) a) := by
  cases a <;> intro ev hm <;> simp [answer] at hm
  · subst hm; exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩
  · subst hm; exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩

theorem ipNativeCleanRel_arrive_full_range
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64) (b : fictionet_interface_packets.ToIp (Slice U8))
    (atC : IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (ready : IpEvolvedArriveReady c e4 r4 r6 s st now)
    (hFit : (match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True)) :
    IpNativeCleanArrives c₀ e4₀ g4 g6 six₀ ctor s l h now b := by
  have relBefore : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h :=
    ⟨c, e4, e6, r4, r6, st, atC⟩
  obtain ⟨a, s', hArr, hHands, hBody⟩ :=
    ipNativeEvolvedRel_arrive_full_range now b atC.atSt ready hFit
      (fun _ => ipNativeLowMtuPacketObligation)
  refine ⟨a, s', hArr, hHands, ?_⟩
  rcases hBody with ⟨es, hNotHeld, hAt, hOnTime, hHeld, hRef⟩ | ⟨rfl, hOwes, hCtrl, es, hPost, hAt, hOnTime⟩
  · left
    refine ⟨es, ?_, hAt, hOnTime, ?_, ?_⟩
    · intro hne
      refine ipNativeCleanRel_lift_of_no_unit_delta relBefore (hNotHeld hne) ?_
      intro ev hm
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩
      · exact ipEvDeltaNoUnit_answer a ev hm'
    · intro ha
      have hH := hHeld ha
      refine ⟨?_, ?_⟩
      · obtain ⟨s'', es₂, hRel, hPost, hAt₂, hOn₂⟩ := hH.drop
        refine ⟨s'', es₂, hRel, ?_, hAt₂, hOn₂⟩
        have hPost' : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s''
            (l ++ (es ++ es₂)) (h ++ ([.below b] ++ [.released])) := by
          simpa [List.append_assoc] using hPost
        have hLift := ipNativeCleanRel_lift_of_no_unit_delta relBefore hPost' (by
          intro ev hm; simp at hm
          rcases hm with rfl | rfl <;>
            exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩)
        simpa [List.append_assoc] using hLift
      · obtain ⟨o, ho, hk⟩ := hH.held
        refine ⟨o, ho, fun x hx => ?_⟩
        obtain ⟨⟨s'', es₂, hRel, hPost, hAt₂, hOn₂⟩, hRefH⟩ := hk x hx
        refine ⟨⟨s'', es₂, hRel, ?_, hAt₂, hOn₂⟩, fun why hbu => ?_⟩
        · have hPost' : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s''
              (l ++ (es ++ es₂)) (h ++ ([.below b] ++ [.up (.record x)])) := by
            simpa [List.append_assoc] using hPost
          have hLift := ipNativeCleanRel_lift_of_no_unit_delta relBefore hPost' (by
            intro ev hm; simp at hm
            rcases hm with rfl | rfl <;>
              exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩)
          simpa [List.append_assoc] using hLift
        · obtain ⟨k', hk', s3, es3, hRel3, hPost3, hAt3, hOn3⟩ := hRefH why hbu
          refine ⟨k', hk', s3, es3, hRel3, ?_, hAt3, hOn3⟩
          have hPost3' : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s3
              (l ++ (es ++ es3)) (h ++ ([.below b] ++ [.up (.record x), .above (.refusal why)])) := by
            simpa [List.append_assoc] using hPost3
          have hLift3 := ipNativeCleanRel_lift_of_no_unit_delta relBefore hPost3' (by
            intro ev hm; simp at hm
            rcases hm with rfl | rfl | rfl <;>
              exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩)
          simpa [List.append_assoc] using hLift3
    · intro u hu why hbu
      obtain ⟨s'', es', hRefRun, hPost, hAt', hOn'⟩ := hRef u hu why hbu
      refine ⟨s'', es', hRefRun, ?_, hAt', hOn'⟩
      have hPost' : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s''
          (l ++ (es ++ es')) (h ++ (.below b :: answer a ++ [.above (.refusal why)])) := by
        simpa [List.append_assoc] using hPost
      have hLift := ipNativeCleanRel_lift_of_no_unit_delta relBefore hPost' (by
        intro ev hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩
        · rcases List.mem_append.mp hm' with hm1 | hm2
          · exact ipEvDeltaNoUnit_answer a ev hm1
          · simp only [List.mem_singleton] at hm2
            subst hm2
            exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩)
      simpa [List.append_assoc] using hLift
  · right
    refine ⟨rfl, hOwes, hCtrl, es, ?_, hAt, hOnTime⟩
    refine ipNativeCleanRel_lift_of_no_unit_delta relBefore hPost ?_
    intro ev hm
    simp only [List.mem_singleton] at hm
    subst hm
    exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩

theorem ipNativeCleanRel_prepare_spec
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atC : IpNativeCleanAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (clean4 : IpNativeStaticRoutes4Clean e4 r4 s st.q.paths)
    (clock : s.host.now.val ≤ callTime now) :
    let m := ipTakes R MB
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    let Rel := IpNativeCleanRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd →
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (1280 < s'.host.config.mtu.val → IpNativePreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h)) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) →
              QuietEnd true m s' (r.Finished (l ++ es)))) := by
  have relBefore : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h := ⟨c, e4, e6, r4, r6, st, atC⟩
  obtain ⟨o, s', es, hPrep, hPost, hAt, hSome, hNone⟩ :=
    ipNativeEvolvedCleanRel_prepare_spec now ⟨c, e4, e6, r4, r6, st, atC.atSt, clean4⟩ clock
  have hPost' : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ []) := by
    simpa using hPost.toNative
  have hLift : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h := by
    simpa using ipNativeCleanRel_lift_of_no_unit_delta relBefore hPost' (fun _ hm => by cases hm)
  exact ⟨o, s', es, hPrep, hLift, hAt, hSome, hNone⟩

theorem ipNativeCleanRel_prepared_unsent
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (why : SendRefusal)
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (front : icmp.Icmp.front (ipMem R MB) s.host.icmp = ok (some hd)) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.unsent s now why = ok s' ∧
      IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.down (.request hd.requested), .unsent why]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨s', es, hRun, hPost, hAt, hOn⟩ :=
    ipNativeEvolvedRel_prepared_unsent now why rel.toEvolvedRel front
  refine ⟨s', es, hRun, ipNativeCleanRel_lift_of_no_unit_delta rel hPost ?_, hAt, hOn⟩
  intro ev hm; simp at hm
  rcases hm with rfl | rfl <;>
    exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩

theorem ipNativeCleanRel_prepared_deferred
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (frame : fictionet_interface_packets.Frame U32)
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.deferred s now = ok s' ∧
      DeferredThen r RfcFormIpReading.ipReading (IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor)
        s' l es h frame now ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨s', es, hRun, ⟨hPost, hDef⟩, hAt, hOn⟩ :=
    ipNativeEvolvedRel_prepared_deferred now frame rel.toEvolvedRel
  refine ⟨s', es, hRun, ⟨?_, hDef⟩, hAt, hOn⟩
  refine ipNativeCleanRel_lift_of_no_unit_delta rel hPost ?_
  intro ev hm
  simp only [List.mem_singleton] at hm
  subst hm
  exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩

theorem ipNativeCleanRel_call_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (q : RfcFormIpReading.IpCall)
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (adm : (StackIpLessons.ipApi (ipMem R MB)).admits s q) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ a s' es, (StackIpLessons.ipApi (ipMem R MB)).call s now q = ok (a, s') ∧
      IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.call q), .up (.answer a)]) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨a, s', es, hCall, hPost, hAt, hOn⟩ :=
    ipNativeEvolvedRel_call_spec now q rel.toEvolvedRel adm
  refine ⟨a, s', es, hCall, ipNativeCleanRel_lift_of_no_unit_delta rel hPost ?_, hAt, hOn⟩
  intro ev hm; simp at hm
  rcases hm with rfl | rfl <;>
    exact ⟨(fun ⟨_, _, bad⟩ => nomatch bad), (fun ⟨_, _, bad⟩ => nomatch bad)⟩

theorem ipNativeCleanRel_pull_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ p s' es, (ipTakes R MB).pull s now = ok (p, s') ∧
      IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ Machines.Calls.pulled p) ∧
      r.At (r.clock l now) es ∧ Machines.Calls.OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ x, p = .Up x → ∀ why, RfcFormIpReading.ipBackUp why x →
        ∃ s'' es', (ipTakes R MB).refused s' now why = ok s'' ∧
          IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s'' (l ++ es ++ es')
            (h ++ [.up (.record x), .above (.refusal why)]) ∧
          r.At (r.clock (l ++ es) now) es' ∧
          Machines.Calls.OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now) :=
  ⟨.Nothing, s, [], pull_spec (ipMem R MB) s now,
    (by simpa [Machines.Calls.pulled] using rel), (fun _ hmem => by cases hmem),
    (fun hrec => by simpa using hrec), (fun _ h => by cases h)⟩

theorem ipNativeCleanRel_want_of_header
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (now : U64) (rq : IpSend U32 Unit)
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (header : ∃ o v, (ipTakes R MB).LayerInst.header s rq = ok (o, v)) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes R MB).LayerInst.want s now rq = ok s' ∧
      IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨s', es, hWant, hPost, hAt, hOn⟩ :=
    ipNativeEvolvedRel_want_of_header now rq rel.toEvolvedRel header
  have hPost' : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) (h ++ []) := by
    simpa using hPost
  have hLift : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h := by
    simpa using ipNativeCleanRel_lift_of_no_unit_delta rel hPost' (fun _ hm => by cases hm)
  exact ⟨s', es, hWant, hLift, hAt, hOn⟩

theorem ipNativeCleanRel_unblocked_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ s', (ipTakes R MB).LayerInst.unblocked s = ok s' ∧
      IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s' l h := by
  obtain ⟨s', hRun, hPost⟩ := ipNativeEvolvedRel_unblocked_spec rel.toEvolvedRel
  obtain ⟨c, e4, e6, r4, r6, st, atSt'⟩ := hPost
  exact ⟨s', hRun, c, e4, e6, r4, r6, st, ⟨atSt', rel.cleanLog⟩⟩

theorem ipNativeCleanRel_lower_progress
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ s', (ipTakes R MB).LayerInst.lower_progress s = ok s' ∧
      IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s' l h := by
  obtain ⟨s', hRun, hPost⟩ := ipNativeEvolvedRel_lower_progress rel.toEvolvedRel
  obtain ⟨c, e4, e6, r4, r6, st, atSt'⟩ := hPost
  exact ⟨s', hRun, c, e4, e6, r4, r6, st, ⟨atSt', rel.cleanLog⟩⟩

theorem ipNativeCleanRel_wake_spec
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀
    ∃ w, (ipTakes R MB).LayerInst.wake s = ok w ∧
      (r.Recoverable l (r.latest l) → ∀ t, ¬ r.Recoverable l t → w.val ≠ U64.max ∧ w.val < t) :=
  ipNativeEvolvedRel_wake_spec rel.toEvolvedRel

end RouteCacheCleanLifts

#print axioms IpNativeCleanAt.commit_of_native_readback
#print axioms ipConfigureCommitStep_native_clean
#print axioms IpNativeCleanRel.set_acquiring4_step
#print axioms ipNativeCleanRel_acquireStep
#print axioms ipNativeCleanRel_arrive_full_range
#print axioms ipNativeCleanRel_prepare_spec
#print axioms ipNativeCleanRel_prepared_unsent
#print axioms ipNativeCleanRel_prepared_deferred
#print axioms ipNativeCleanRel_call_spec
#print axioms ipNativeCleanRel_pull_spec
#print axioms ipNativeCleanRel_want_of_header
#print axioms ipNativeCleanRel_unblocked_spec
#print axioms ipNativeCleanRel_lower_progress
#print axioms ipNativeCleanRel_wake_spec

end StackGlue.Poll
