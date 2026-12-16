import StackProofs.Top.Glue.PollNativeIpEgressFixedClock
import StackProofs.Top.Glue.PollEntryIpNativeArrivalLowMtuPackets

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop Machines Machines.Calls
open StackDriven.Prepare (ipLayer ipTakes)
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- The RFC history and the native IP clock at the current egress cursor. -/
def IpRelAtFreshClock {E : Type}
    (Rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop)
    (tick : U64) (s : StackDriven.IpState R MB) (h : List PollIpEv) : Prop :=
  (∃ l, Rel s l h) ∧ IpEgressClockReadyAt tick s

theorem IpRelAtFreshClock.to_ceiling {E : Type}
    {Rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop}
    {tick : U64} {s : StackDriven.IpState R MB} {h : List PollIpEv}
    (rel : IpRelAtFreshClock Rel tick s h) : IpRelAtCeiling Rel tick s h :=
  ⟨rel.1, rel.2.ceiling⟩

/-- The native header decision leaves the state unchanged and fits the IP
packet bound everywhere that the ordinary native relation is reached. -/
theorem ipNativeEvolvedRel_header_decision
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {log : List IpEvolvedEv} {hist : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor s log hist) :
    ∃ o, (ipLayer R MB).header s rq = ok (o, s) ∧
      ∀ hd, o = .Now hd →
        hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧ hd.least.val ≤ RfcFormIpReading.ipMaxPacketLen := by
  obtain ⟨o, decision⟩ := ipNativeEvolvedRel_header_totality rq rel
  refine ⟨o, layer_header_of_host decision, ?_⟩
  intro hd ready
  subst o
  obtain ⟨bound, least, _⟩ := IpLayerPads.header_shape (ipMem R MB) _ rq hd decision
  exact ⟨bound.trans (by decide), by rw [least]; exact Nat.zero_le _⟩

/-- Full native RFC assembly with the IPv6 condition on the header replay.
Arrival capacity, ordered-route preparation and path-cache cleanliness
remain parameters of this intermediate specification. -/
theorem ipNativeCursorFreshClockSpec_full_range
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (flows : IpNativeFullRangeFlowObligations R MB c₀ e4₀ g4 g6 six₀ ctor)
    (clean6 : ∀ {c e4 e6 r4 r6 s l h st},
      IpNativeEvolvedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
      IpNativeStaticRoutes6Clean r6 st.q.paths) :
    IpAdmittedClockSpec R MB (ipNativeEvolvedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading
      RfcFormIpReading.ipMaxPacketLen RfcFormIpReading.ipBack RfcFormIpReading.ipBackUp
      (IpNativeEvolvedRel c₀ e4₀ g4 g6 six₀ ctor)
      (fun rq n => n = rq.payload.val) (fun rd n => n = rd.bytes.val) true none
      (some (fun s => Last6Fresh (liveRoutes6 s) s)) := by
  refine ipNativeEvolvedRel_admittedClockSpec_full_range_with_header_guard
    c₀ e4₀ g4 g6 six₀ ctor flows ?_
  intro s log hist request rel ready
  exact ipNativeEvolvedRel_header_of_static_obligation request rel
    (ipNativeStaticHeaderRouteObligation_of_clean
      (fun _ _ _ _ _ _ => flows.prepareClean) (fun _ _ _ _ _ _ => clean6) (fun _ => ready))

section HeaderAtCursor

variable {E B U W D : Type}
variable {r : Rfc E B U W D} {rd : PollIpReading B U W D} {bound : Nat}
variable {back : Taken → ToIp (Slice U8) → Prop}
variable {backUp : PollIpRefusal → PollIpUp → Prop}
variable {Rel : StackDriven.IpState R MB → List E → List PollIpEv → Prop}
variable {sized : IpSend U32 Unit → Nat → Prop} {sizedDown : Frame U32 → Nat → Prop}
variable {al : Bool} {ev : Option (ToIp (Slice U8) → Prop)}

theorem IpAdmittedClockSpec.at_ipv6_header_guard
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev) :
    IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev
      (some (fun s => Last6Fresh (liveRoutes6 s) s)) where
  kept := spec.kept
  arriveAt := spec.arriveAt
  call := spec.call
  pull := spec.pull
  header := fun rq rel _ => spec.header rq rel
  want := spec.want
  prepareAt := spec.prepareAt
  unblocked := spec.unblocked
  wake := spec.wake

/-- The header field of the fixed-tick IP call laws, supplied by the actual
egress cursor. All wrapping and refusal outcomes preserve the relation. -/
theorem IpAdmittedClockSpec.headerAtFresh
    (spec : IpAdmittedClockSpec R MB r rd bound back backUp Rel sized sizedDown al ev
      (some (fun s => Last6Fresh (liveRoutes6 s) s)))
    {tick : U64} (bounded : tick.val < U64.max)
    {s h} (rq : IpSend U32 Unit) (before : IpRelAtFreshClock Rel tick s h) :
    ∃ o prepared,
      (ipLayer R MB).header s rq = ok (o, prepared) ∧ IpRelAtFreshClock Rel tick prepared h ∧
      (ipLayer R MB).header prepared rq = ok (o, prepared) ∧
      (∀ hd, o = .Now hd → hd.len.val ≤ bound ∧ hd.least.val ≤ bound ∧
        (∀ now : U64, now = tick → ∀ out : Slice U8, hd.len.val ≤ out.length →
          sized rq (out.length - hd.len.val) →
          ∃ next out', (ipLayer R MB).wrap prepared now rq out = ok (next, out') ∧
            out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
            sizedDown hd.requested (pad hd.least.val out'.val).length ∧
            IpRelAtFreshClock Rel tick next (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
              .down (.unit hd.requested (pad hd.least.val out'.val))])) ∧
        ∀ (f : SendRefusal) (selected : Bool), ∃ g, headerRefusal (ipLayer R MB) prepared hd.len selected f =
          ok g ∧ ∀ now : U64, now = tick →
            IpRelAtFreshClock Rel tick prepared (h ++ [.above (.request rq), .down (.request hd.requested),
              .unsent f, .up (.never g)])) ∧
      ∀ f, o = .Never f → ∀ now : U64, now = tick →
        IpRelAtFreshClock Rel tick prepared (h ++ [.above (.request rq), .up (.never f)]) := by
  obtain ⟨⟨log, rel⟩, ready⟩ := before
  obtain ⟨o, prepared, native, kept, stable, onNow, _, onNever⟩ :=
    spec.header rq rel ready.last6Fresh
  have exactState := ip_header_keeps_ip native
  subst prepared
  refine ⟨o, s, native, ⟨⟨log, kept⟩, ready⟩, stable, ?_, ?_⟩
  · intro hd nowAnswer
    obtain ⟨headerBound, leastBound, wrap, refuse⟩ := onNow hd nowAnswer
    refine ⟨headerBound, leastBound, ?_, ?_⟩
    · intro now same out fits size
      subst now
      obtain ⟨next, out', events, ran, length, suffix, frameSize, nextRel, _, _⟩ :=
        wrap tick ready.ceiling out fits size
      exact ⟨next, out', ran, length, suffix, frameSize, ⟨⟨_, nextRel⟩, ready.of_wrap bounded ran⟩⟩
    · intro f selected
      obtain ⟨answer, ran, continued⟩ := refuse f selected
      refine ⟨answer, ran, fun now _ => ?_⟩
      obtain ⟨_, continued, _, _⟩ := continued now
      exact ⟨⟨_, continued⟩, ready⟩
  · intro f neverAnswer now _
    obtain ⟨_, nextRel, _, _⟩ := onNever f neverAnswer now
    exact ⟨⟨_, nextRel⟩, ready⟩

end HeaderAtCursor

#print axioms IpRelAtFreshClock.to_ceiling
#print axioms ipNativeEvolvedRel_header_decision
#print axioms ipNativeCursorFreshClockSpec_full_range
#print axioms IpAdmittedClockSpec.at_ipv6_header_guard
#print axioms IpAdmittedClockSpec.headerAtFresh

end StackGlue.Poll
