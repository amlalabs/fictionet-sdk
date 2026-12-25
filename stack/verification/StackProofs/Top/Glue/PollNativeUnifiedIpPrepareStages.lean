import StackProofs.Top.Control.Judged6
import StackProofs.Top.Glue.PollNativeUnifiedIpTimed
import StackProofs.Top.Glue.PollNativeRoutedStepSettings
import StackProofs.Top.Glue.PollNativeRoutedLiftPrepareStages
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepared

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV4 IpLayerV6 IpLayerReassemble
open IpLayerFrontFitting IpLayerExpire IpLayerPmtu
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The state with the held IPv6 addresses of `Ip` itself has the configuration of `Ip`. -/
theorem IpNativeUnifiedAt.shadow_config
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st) :
    let shadow : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
    st.q.six.held = shadow.q.six.held ∧ st.q.six.defaultRouter = shadow.q.six.defaultRouter ∧
      shadow.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 := by
  intro shadow
  have held : st.q.six.held = shadow.q.six.held := atSt.inv.six.held
  have router : st.q.six.defaultRouter = shadow.q.six.defaultRouter := by
    change st.q.six.defaultRouter = (shadowQSixOf e6 s.host.six).defaultRouter
    unfold Whole.Six.defaultRouter shadowQSixOf
    rw [atSt.inv.six.gateway, atSt.inv.six.router]
  exact ⟨held, router,
    (IpEvolvedState.hostConfig_withSix c₀ shadow st.q.six held router).symm.trans atSt.hostConfig_eq⟩

structure UnifiedPrepareStagesPost
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (st : IpEvolvedState) (now : U64)
    (o : Option (layer.Header (Frame U32))) (s3 : StackDriven.IpState R MB)
    (st1 st2 : IpEvolvedState) (E : List IpNativeRoutedEv) : Prop extends
    UnifiedTimedSteps c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l st now s3 st2 E where
  prep_ok : (ipTakes R MB).LayerInst.prepare s now = ok (o, s3)
  o_nil_if_owed_nil : st2.q.owed = [] → o = none
  owed_of_left : LeftOwed (ipMem R MB) s.host (callNow now) → st1.q.owed ≠ []
  some_of_owed : s.deferred_at = core.num.U64.MAX → s.retry = none → st2.q.owed ≠ [] → o.isSome
  owed_extra : ∃ extra, st2.q.owed = st1.q.owed ++ extra ∧ ∀ f ∈ extra, f.bytes.length ≤ 1280
  head_fit : ∀ f rest, st1.q.owed = f :: rest →
    ∃ (q1 : icmp.Icmp (IpArena R MB) (Std.Array Cidr4 4#usize) (Std.Array Cidr6 4#usize)
        (Std.Array routes.Route4 8#usize) (Std.Array routes.Route6 8#usize)
        (Std.Array reasm.Slot 4#usize) (Std.Array U8 R) (Std.Array icmp.Message 4#usize)
        (Std.Array U8 MB) (Std.Array PathMtu4 61#usize) (Std.Array Pmtu6 61#usize))
      (entries active : Slice Pmtu6),
      Owes (ipMem R MB) q1 (f :: rest) ∧
      (ipMem R MB).coreconvertAsRefSelf_PathMtu6SlicePmtu6Inst.as_ref s3.host.pmtu6 = ok entries ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Pmtu6)
        entries { «end» := owedCount s3.host } = ok active ∧
      IpHeadFitsAt (ipMem R MB) q1 active s3.host.payload_max.2 (callNow now) s3.host.config.path_mtu_expiry_ms.2 ∧
      (callNow now = s3.host.now ∨ active.length = 0)
  not_due : ∀ kr ∈ st2.q.reasm, (callNow now).val < kr.2.deadline

/-- Such a run is one over any IPv6 record with the same addresses and the same router. -/
theorem AccountedRun.lift_six {c₀ : Config} {st st' : IpEvolvedState} {es : List IpNativeRoutedEv}
    {realSix : Whole.Six} (kept : ∀ e ∈ es, e.PreservesSix) (held : realSix.held = st.q.six.held)
    (router : realSix.defaultRouter = st.q.six.defaultRouter) (run : AccountedRun c₀ st es st') :
    st'.q.six = st.q.six ∧ AccountedRun c₀ { st with q := { st.q with six := realSix } } es
      { st' with q := { st'.q with six := realSix } } := by
  induction run with
  | nil here => subst here; exact ⟨rfl, .nil rfl⟩
  | @snoc _ a b e _ one grown =>
    obtain ⟨same, before⟩ := grown fun x member => kept x (List.mem_append_left _ member)
    have heldA := held.trans (congrArg Whole.Six.held same.symm)
    have routerA := router.trans (congrArg Whole.Six.defaultRouter same.symm)
    obtain ⟨sameB, lifted⟩ := ipNativeRoutedStep_lift_six
      (kept e (List.mem_append_right _ (List.mem_singleton_self _))) heldA routerA one.1
    exact ⟨sameB.trans same, before.snoc ⟨lifted, fun past => (one.2 past).withSix realSix heldA routerA⟩⟩

/-- Run the routed native staging on the shadow and lift just its silent
suffix to the same reached public state and the actual native IPv6 capacity. -/
theorem ipNativeUnifiedAt_prepare_stages
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {r4 : List routes.Route4} {r6 : List routes.Route6}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    (now : U64)
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (hClk : s.host.now.val ≤ callTime now) :
    ∃ o s3 st1 st2 E,
      UnifiedPrepareStagesPost c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l st now o s3 st1 st2 E := by
  let stSh : IpEvolvedState := { st with q := withShadowQSix st.q s.host.six e6 }
  obtain ⟨hHeld, hRouter, hConfig⟩ := atSt.shadow_config
  have hSpecReal : IpLayerRuns.SpecInv st.q := ipNativeRoutedRuns_specInv atSt.runsInit
  have hSpec : IpLayerRuns.SpecInv stSh.q := hSpecReal
  obtain ⟨choice, postSh, firstSh, lastSh, events, sp⟩ :=
    ipNativeRouted_prepare_stages_from (st := stSh) (l := []) now
      atSt.inv.shadowRouted atSt.v6_entries hConfig atSt.cfgBase atSt.addrs4Eq atSt.routes4Eq atSt.routes6Eq
      hSpec (Machines.Rfc.Runs.nil (init := (· = stSh)) rfl) atSt.noStale4 atSt.clean6 hClk
  obtain ⟨post, run, hSix, hLim, hShadow⟩ := sixLim_transport
    (f := fun ip => (ipTakes R MB).LayerInst.prepare ip now)
    (fun s0 x lim => ip_layer_prepare_sixLim (ipMem R MB) s0 now x lim) sp.prep_ok
  have suffix : Machines.Rfc.Runs (· = stSh) (IpNativeRoutedStep c₀) events lastSh := by
    simpa only [List.nil_append] using sp.runs_E
  obtain ⟨hSixLast, suffixReal⟩ := ipNativeRoutedRuns_lift_six
    (fun ev member => IpNativeRoutedEv.preservesSix_of_time_some (c₀ := c₀) (sp.between ev member).timed)
    hHeld hRouter suffix
  let first : IpEvolvedState := { firstSh with q := { firstSh.q with six := st.q.six } }
  let last : IpEvolvedState := { lastSh with q := { lastSh.q with six := st.q.six } }
  have runReal : Machines.Rfc.Runs (ipEvolvedStart c₀ e4₀ g4 g6 six₀ ctor)
      (IpNativeRoutedStep c₀) (l ++ events) last :=
    ipNativeRouted_runs_append atSt.runs suffixReal
  have same : last.SameSettings st := by
    obtain ⟨a, b, c, d, e, f, g⟩ := ipNativeRoutedRuns_same suffixReal
      fun ev member => ⟨_, (sp.between ev member).timed⟩
    exact ⟨a, b, c, d, e, f, g⟩
  have inv : IpNativeUnifiedInv c e4 e6 r4 r6 st.groups4 st.groups6 post last.q :=
    atSt.inv.of_shadowStep hSix hLim hSixLast (hShadow.symm ▸ sp.inv3)
  have hHost : last.hostConfig c₀ = hostOf c e4 e6 st.groups4 st.groups6 :=
    (IpEvolvedState.hostConfig_withSix c₀ lastSh st.q.six
      (hHeld.trans (congrArg Whole.Six.held hSixLast.symm))
      (hRouter.trans (congrArg Whole.Six.defaultRouter hSixLast.symm))).trans sp.hostConfig2
  have sameNow : post.host.now = postSh.host.now := congrArg (·.host.now) hShadow
  have sameRedir : redirOf post.host = redirOf postSh.host :=
    congrArg (fun ip => redirOf ip.host) hShadow
  refine ⟨choice, post, first, last, events, {
    prep_ok := run
    fitted := SameFitted.of (IpLayerTop.prepare_reads StackDriven.ipMem_laws run)
    six_eq := hSix
    runs_E := runReal
    between := sp.between
    meta_eq := ⟨sp.meta_eq.1, sp.meta_eq.2.1, sp.meta_eq.2.2.1, sp.meta_eq.2.2.2.1, rfl,
      sp.meta_eq.2.2.2.2.2⟩
    same := same
    aged_nil := sp.aged_nil
    hostConfig2 := hHost
    inv3 := inv
    inv6_2 := sp.inv6_2
    redir_eq := sameRedir.trans sp.redir_eq
    now_or := by rw [sameNow]; exact sp.now_or
    moves_now := fun hne => sameNow.trans (sp.moves_now hne)
    not_due := sp.not_due
    o_nil_if_owed_nil := sp.o_nil_if_owed_nil
    owed_of_left := sp.owed_of_left
    some_of_owed := sp.some_of_owed
    owed_extra := sp.owed_extra
    head_fit := ?_
    explained := (AccountedRun.lift_six
      (fun ev member => IpNativeRoutedEv.preservesSix_of_time_some (c₀ := c₀) (sp.between ev member).timed)
      hHeld hRouter sp.explained).2 }⟩
  intro f rest hHead
  obtain ⟨ring, entries, active, owed, read, segment, fits, clock⟩ := sp.head_fit f rest hHead
  have samePmtu : post.host.pmtu6 = postSh.host.pmtu6 := congrArg (·.host.pmtu6) hShadow
  have sameCount : owedCount post.host = owedCount postSh.host :=
    congrArg (fun ip => owedCount ip.host) hShadow
  have sameValues : post.host.payload_max = postSh.host.payload_max := congrArg (·.host.payload_max) hShadow
  have sameConfig : post.host.config = postSh.host.config := congrArg (·.host.config) hShadow
  refine ⟨ring, entries, active, owed, ?_, ?_, ?_, ?_⟩
  · rw [samePmtu]; exact read
  · rw [sameCount]; exact segment
  · rw [sameValues, sameConfig]; exact fits
  · rw [sameNow]; exact clock

#print axioms IpNativeUnifiedAt.timed_tail
#print axioms ipNativeUnifiedAt_prepare_stages

end StackGlue.Poll
