import StackProofs.Top.Glue.PollNativeRouteCacheCleanOps
import StackProofs.Top.Glue.PollCursorFreshIpSpec

/-! Full-range `IpAdmittedClockSpec` assembly on `IpNativeCleanRel` with zero
`clean6` and zero `cleanSteps` premise, plus the direct bridge supplying the
`clean6` input to the unchanged `ipNativeCursorFreshClockSpec_full_range`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

section RouteCacheCleanSpec

variable {R MB : Usize}

/-- Arrival readiness, IPv6 capacity fit, and IPv4 route-cache preparation
obligations scoped over `IpNativeCleanAt`/`IpNativeCleanRel`. IPv6 route-cache
cleanliness (`IpNativeStaticRoutes6Clean`) is derived automatically from
`IpNativeCleanAt.routes6Clean` and is not a premise. -/
structure IpNativeCleanFlowObligations (R MB : Usize)
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop) : Prop where
  arriveReady : ∀ {c e4 e6 r4 r6 s l h st} (now : U64),
    IpNativeCleanAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
    s.host.now.val ≤ callTime now →
    IpEvolvedArriveReady c e4 r4 r6 s st now
  sixFit : ∀ {s l h},
    IpNativeCleanRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
    SixFitBounds s
  prepareClean : ∀ {c e4 e6 r4 r6 s l h st},
    IpNativeCleanAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
    IpNativeStaticRoutes4Clean e4 r4 s st.q.paths

/-- Coerce `IpNativeFullRangeFlowObligations` directly onto `IpNativeCleanRel`. -/
theorem IpNativeFullRangeFlowObligations.toClean
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    (flows : IpNativeFullRangeFlowObligations R MB c₀ e4₀ g4 g6 six₀ ctor) :
    IpNativeCleanFlowObligations R MB c₀ e4₀ g4 g6 six₀ ctor where
  arriveReady := fun now atC hclk => flows.arriveReady now atC.toEvolvedAt hclk
  sixFit := fun rel => flows.sixFit rel.toEvolvedRel
  prepareClean := fun atC => flows.prepareClean atC.toEvolvedAt

/-- Clock-free native header decision on `IpNativeCleanRel`. -/
theorem ipNativeCleanRel_header_decision
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpEvolvedEv} {h : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ o prepared, (ipTakes R MB).LayerInst.header s rq = ok (o, prepared) ∧
      IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor prepared l h ∧
      (ipTakes R MB).LayerInst.header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd →
        hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧
        hd.least.val ≤ RfcFormIpReading.ipMaxPacketLen) := by
  obtain ⟨o, ran⟩ := ipNativeEvolvedRel_header_totality rq rel.toEvolvedRel
  have decision := layer_header_of_host ran
  refine ⟨o, s, decision, rel, decision, fun hd isNow => ?_⟩
  subst o
  obtain ⟨headerBound, least, _⟩ := IpLayerPads.header_shape (ipMem R MB) _ rq hd ran
  exact ⟨headerBound.trans (by decide), by rw [least]; exact Nat.zero_le _⟩

/-- General `IpAdmittedClockSpec` assembly on `IpNativeCleanRel` with an
optional header guard, wiring all clean provenance-lifted and operative
transitions (`arrive`, `call`, `pull`, `header`, `want`, `prepare`, `emit`,
`unsent`, `deferred`, `unblocked`, `wake`). -/
theorem ipNativeCleanRel_admittedClockSpec_with_header_guard
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    {headerReady : Option (StackDriven.IpState R MB → Prop)}
    (flows : IpNativeCleanFlowObligations R MB c₀ e4₀ g4 g6 six₀ ctor)
    (header : ∀ {s l h} (rq : IpSend U32 Unit),
      IpNativeCleanRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor s l h →
      IpHeaderGuard headerReady s (IpNativeCleanHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq)) :
    IpAdmittedClockSpec R MB (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true none headerReady where
  kept := fun rel => rel.kept
  arriveAt := fun {s _ _} now b rel hclk => by
    have fit : match b with | .Parameters _ | .Address _ => SixFitBounds s | _ => True := by
      cases b with
      | Parameters _ | Address _ => exact flows.sixFit rel
      | Packet _ | Unreachable _ => trivial
    obtain ⟨c, e4, e6, r4, r6, st, atC⟩ := rel
    exact ipNativeCleanRel_arrive_full_range now b atC (flows.arriveReady now atC hclk) fit
  call := fun now q adm rel => ipNativeCleanRel_call_spec now q rel adm
  pull := fun now rel => ipNativeCleanRel_pull_spec now rel
  headerDecision := fun rq rel => ipNativeCleanRel_header_decision rq rel
  header := fun rq rel => IpHeaderGuard.map (fun raw => by
    obtain ⟨o, hHead, ready, later, never⟩ := raw
    have decision := layer_header_of_host hHead
    refine ⟨o, _, decision, rel, decision, ?_, later, never⟩
    intro hd isReady
    subst o
    obtain ⟨headerBound, least, bytes⟩ := IpLayerPads.header_shape (ipMem R MB) _ rq hd hHead
    refine ⟨headerBound.trans (by decide), by rw [least]; exact Nat.zero_le _, ?_, (ready hd rfl).2⟩
    intro now clock out fits sized
    obtain ⟨next, out', events, wrapped, payload, live, atTime, onTime⟩ :=
      (ready hd rfl).1 now clock out fits sized
    have length := ip_wrap_length wrapped
    have noPadding : pad hd.least.val out'.val = out'.val :=
      pad_of_le (by rw [least]; exact Nat.zero_le _)
    refine ⟨next, out', events, wrapped, length, payload, ?_, ?_, atTime, onTime⟩
    · rw [noPadding]
      change out'.length = hd.requested.bytes.val
      change out.length - hd.len.val = rq.payload.val at sized
      rw [length, bytes]
      omega
    · simpa only [noPadding] using live) (header rq rel)
  want := fun now rq rel => by
    obtain ⟨o, hHead⟩ := ipNativeEvolvedRel_header_totality rq rel.toEvolvedRel
    exact ipNativeCleanRel_want_of_header now rq rel ⟨o, _, layer_header_of_host hHead⟩
  prepareAt := fun {_ l h} now rel hclk => by
    obtain ⟨c, e4, e6, r4, r6, st, atC⟩ := rel
    obtain ⟨out, written, events, prepare, reached, atTime, ready, idle⟩ :=
      ipNativeCleanRel_prepare_spec (plain4 := (flows.arriveReady now atC hclk).plain4) now atC (flows.prepareClean atC) hclk
    refine ⟨out, written, events, prepare, reached, atTime, ?_, idle⟩
    intro hd isSome
    subst out
    have front := ip_prepare_some_front prepare
    have unsent := fun why => ipNativeCleanRel_prepared_unsent now why reached front
    have deferred := ipNativeCleanRel_prepared_deferred now hd.requested reached
    obtain ⟨timely, fitLarge⟩ := ready hd rfl
    have fits : IpNativePreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor written (l ++ events) h := by
      by_cases small : written.host.config.mtu.val ≤ 1280
      · exact ipNativePreparedFrameFits_of_mtu_le_1280 small
      · exact fitLarge (by omega)
    have emit := fun input inputLength =>
      ipNativeCleanRel_prepared_emit now input reached front fits inputLength
    obtain ⟨_, _, _, _, _, state, post⟩ := reached.toEvolvedRel
    obtain ⟨candidate, read, empty, nonempty⟩ :=
      front_spec (ipMem R MB) written.host.icmp state.q.owed post.inv.owed
    have candidateEq := Library.ok_inj (read.symm.trans front)
    cases queue : state.q.owed with
    | nil => rw [empty queue] at candidateEq; cases candidateEq
    | cons frame rest =>
      obtain ⟨actual, actualEq, size, bounded, _, bytes, _, _⟩ := nonempty frame rest queue
      have same := Option.some.inj (actualEq.symm.trans candidateEq)
      refine ⟨same ▸ bounded.trans post.inv.icmpSizeMax, same ▸ size.trans bytes.symm,
        timely, ?_, (by simpa only [List.append_assoc] using unsent), deferred⟩
      intro input inputLength
      obtain ⟨next, output, more, wrote, nextRel, moreAt, moreTime⟩ := emit input inputLength
      exact ⟨next, output, more, wrote, (ip_emit_length wrote).trans inputLength,
        (by simpa only [List.append_assoc] using nextRel), moreAt, moreTime⟩
  unblocked := fun rel => ipNativeCleanRel_unblocked_spec rel
  wake := fun rel => ipNativeCleanRel_wake_spec rel

/-- Headline full-range (`68..65535`) cursor-fresh `IpAdmittedClockSpec` on
`IpNativeCleanRel` with **zero `clean6` and zero `cleanSteps` premise**:
supplies IPv6 route-cache cleanliness directly from `IpNativeCleanAt.routes6Clean`
and reads headers at real reached-clock freshness `Last6Fresh (liveRoutes6 s) s`. -/
theorem ipNativeCleanRel_cursorFreshClockSpec_full_range
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (flows : IpNativeCleanFlowObligations R MB c₀ e4₀ g4 g6 six₀ ctor) :
    IpAdmittedClockSpec R MB (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeCleanRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true none
      (some (fun s => Last6Fresh (liveRoutes6 s) s)) :=
  ipNativeCleanRel_admittedClockSpec_with_header_guard c₀ e4₀ g4 g6 six₀ ctor flows
    (fun rq rel ready =>
      ipNativeCleanRel_header_at_last6Fresh rq rel (fun atC => flows.prepareClean atC) ready)

/-- Direct bridge supplying the `clean6` input to the unchanged
`ipNativeCursorFreshClockSpec_full_range` for any clean-log family. -/
theorem ipNativeCursorFreshClockSpec_full_range_of_cleanLog
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (flows : IpNativeFullRangeFlowObligations R MB c₀ e4₀ g4 g6 six₀ ctor)
    (cleanLog : ∀ {c e4 e6 r4 r6 s l h st},
      IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      IpNativeRoutes6CleanLog l false) :
    IpAdmittedClockSpec R MB (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true none
      (some (fun s => Last6Fresh (liveRoutes6 s) s)) :=
  ipNativeCursorFreshClockSpec_full_range c₀ e4₀ g4 g6 six₀ ctor flows
    (fun atSt => by
      rw [← atSt.routes6Eq]
      exact ipNativeEvolvedRuns_routes6Clean_of_cleanLog atSt.runs (cleanLog atSt))

end RouteCacheCleanSpec

#print axioms IpNativeFullRangeFlowObligations.toClean
#print axioms ipNativeCleanRel_header_decision
#print axioms ipNativeCleanRel_admittedClockSpec_with_header_guard
#print axioms ipNativeCleanRel_cursorFreshClockSpec_full_range
#print axioms ipNativeCursorFreshClockSpec_full_range_of_cleanLog

end StackGlue.Poll
