import UdpLayer.Top.CallForm
import UdpLayer.Top.Form.Pull

/-! A native addressed UDP report pull reads the same RFC events as the
layer's existing pull proof. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp UdpLayerSim
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

local notation "UdpTakes" =>
  Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple mem
local notation "History" => List (Calls.Ev Bl Ab layer.NoUnit Ur Rd Rf Qy An Nr)

/-- UDP's ordinary API plus an internal operation that drains one report
from UDP without invoking the preceding layers' pulls. A refit comes with
memory, which no call here has: `udp_meets_rfc_refits` is about it. -/
abbrev udpApiWithPull (mem : memory.Memory X M P R AD) (api : Api (Udp X M P R AD) Qy An) :
    Api (Udp X M P R AD) UdpPullCall UdpPullAnswer where
  call state now request :=
    match request with
    | .inl q => do
      let (answer, next) ← api.call state now q
      ok (.inl answer, next)
    | .inr (.refit ..) => fail .panic
    | .inr .report => do
      let (report, next) ← (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32LeadingSendRefusalTuple
        mem).pull state now
      ok (.inr (.pulled report), next)
  admits state request :=
    match request with
    | .inl q => api.admits state q
    | .inr ask => ask = .report

/-- The UDP report call's concrete result uses the existing UDP pull
events, including refusal delivery and any silent report-slot refill.
It takes nothing from above or below and makes no output down. -/
theorem udp_report_pull_readback
    {api : Api (Udp X M P R AD) Qy An} {c : Cfg} {facts : Udp.Host.Facts} {count : Usize}
    {bound : Nat} {back backUp sized sizedDown allowLowerWait arrivalEvidence}
    (meets : MeetsRfc UdpTakes api (Udp.Host.formWithResolution Msg facts)
      Udp.Host.udpResolutionReading bound back backUp
      (fun state log history => ∃ q tagged, StableCallRel mem c facts count state log history q tagged)
      sized sizedDown allowLowerWait arrivalEvidence)
    {state next : Udp X M P R AD} {log : List (Udp.Host.ResolutionEvent Msg)} {history : History}
    {now : U64} {report : layer.Pulled Ab}
    (related : ∃ q tagged, StableCallRel mem c facts count state log history q tagged)
    (read : (UdpTakes).pull state now = ok (report, next)) :
    let r := Udp.Host.formWithResolution Msg facts
    ∃ events q tagged,
      StableCallRel mem c facts count next (log ++ events) (history ++ pulled report) q tagged ∧
      events.flatMap r.below = [] ∧ events.flatMap r.above = [] ∧
      List.Forall₂ Udp.Host.udpResolutionReading.up (ups (pulled report : History)) (r.madeUp events) ∧
      r.madeDown events = [] ∧ r.At (r.clock log now) events ∧
      OnTime r log events (r.clock log now) (r.clock log now) := by
  intro r
  obtain ⟨result, state', events, ran, ⟨q, tagged, after⟩, timed, deadline, _⟩ := meets.pull now related
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans read)
  obtain ⟨_, _, before⟩ := related
  obtain ⟨below, above, up, down⟩ := Kept.step before.1.kept after.1.kept
  refine ⟨events, q, tagged, after, ?_, ?_, up, ?_, timed, deadline⟩
  · cases result <;> exact below
  · cases result <;> exact above
  · exact List.length_eq_zero_iff.mp (down.length_eq.symm.trans (by cases result <;> rfl))

#print axioms udp_report_pull_readback

end UdpLayerTop
