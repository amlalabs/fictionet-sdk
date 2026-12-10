import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Arrive.RfcCore.Endpoint
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.Reclaim.Core.ValidTraceUntimedSnocClosed
import TcpLayer.Lemmas.Data.Rfc.Rx.EndpointTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived

/-! # TcpLayerTopDataArriveRfcCore: ValidTraceUntimed and EndpointTraceUntimed for a non-process open arrival -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopDataRfc TcpLayerTopDataRfcRx
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveRfcCore
open TcpLayerAcceptable (lifted dist)
open TcpLayerArrive (ofNat32 ok_inj le32_nat lt32_nat)

/-! ## `ValidTraceUntimed` and `EndpointTraceUntimed` for non-process open arrival -/

theorem validTraceUntimed_snoc_nonProcess_open {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event} {x : Rx}
    (hvalid : ValidTraceUntimed cfgOf secret net tolPpm a p)
    (hend : ended p = false)
    (hnar : awaitingRstClose p = false)
    (hnpa : pendingAbort a p = false)
    (hnla : lastAck a p = true → ourFinAcked a p = false)
    (hntw : timeWait a p = false)
    (hports : ConnectionPortsOk (p ++ [.received x]))
    (hcap_none : (cfgOf secret).maxSndWndCap = none)
    (htime : ∀ last, p.getLast? = some last → last.time ≤ x.t)
    (hne : x.d.action ≠ .process)
    (hnc : crossingSynAck p x = false)
    (hrecv : RecvOk net (cfgOf secret) a p x) :
    ValidTraceUntimed cfgOf secret net tolPpm a (p ++ [.received x]) := by
  have hag0 : AgreedOk net.version (cfgOf secret).rcvShiftWanted p a :=
    TcpLayerTopDataReclaimCore.agreedOk_of_validUntimed hvalid
  have hev : EventOk net (cfgOf secret) a (p, .received x) :=
    ⟨agreedOk_snoc_nonProcess net.version (cfgOf secret).rcvShiftWanted p x a hne hnc hag0,
     hend,
     (fun h => by rw [hnar] at h; cases h),
     (fun h => by rw [hnpa] at h; cases h),
     (fun hla hofa => absurd hofa (by rw [hnla hla]; decide)),
     (fun h => by rw [hntw] at h; cases h),
     hrecv⟩
  exact validTraceUntimed_snoc_received hvalid hports
    (fun cap hc => by rw [hcap_none] at hc; cases hc) htime hev

theorem endpointTraceUntimed_snoc_nonProcess {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {x : Rx} {m : RecvMore}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hend : ended (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x)
    (htime : ∀ y ∈ tr, y.time ≤ x.t)
    (hValid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.received x]))
    (hlocal : m.localAddress = net.localAddress)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hno_abort : tr.any Entry.abortCall = false)
    (hne : x.d.action ≠ .process)
    (htsStart : phase a (proj tr) = .start → x.seg.isInitialSyn = true →
      x.d.action = .replyRst → x.d.timestampOffer = tsOfferSetting a tr reopened)
    (hflt : (sndState a (proj tr)).iss.isSome = true →
      ((sndState a (proj tr)).nxt - (sndState a (proj tr)).una).toNat ≤ 2147483648) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened
      staleOffer handedOff cookie := by
  have hno_adv : ∀ y, outstanding (sndState a (proj tr)) y = true →
      lt32 y (sndState a (proj tr ++ [.received x])).una = true → False := by
    intro y hout hlt
    rw [sndState_snoc_nonProcess a (proj tr) x hne] at hlt
    exact outstanding_lt32_una_false _ y hflt hout hlt
  exact endpointTraceUntimed_snoc_received htr hnp
    (fun
      | .inl ht => by rw [hntw] at ht; cases ht
      | .inr ⟨hp, hs, hr⟩ => htsStart hp hs hr)
    hchallenge hend htime hValid' hlocal hretRoute hno_abort
    (fun _ hp => absurd hp hne)
    (fun _ _ hp => absurd hp hne)
    (fun _ _ _ hi _ _ ⟨y, _, ho, hl⟩ => False.elim (hno_adv y (by have h := ho _ hi (Nat.le_refl _); rwa [List.take_of_length_le (Nat.le_refl _)] at h) hl))
    (fun _ _ _ _ _ _ _ _ _ _ hi _ _ ⟨y, _, ho, hl⟩ => False.elim (hno_adv y (by have h := ho _ hi (Nat.le_refl _); rwa [List.take_of_length_le (Nat.le_refl _)] at h) hl))
    (Or.inl (by simp [isTwSynDrop, hntw]))

theorem endpointTraceUntimed_snoc_nonProcess_open {Secret Message : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool} {x : Rx} {m : RecvMore}
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hnp : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hend : ended (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x)
    (hph : phase a (proj tr) ≠ .start)
    (htime : ∀ y ∈ tr, y.time ≤ x.t)
    (hValid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.received x]))
    (hlocal : m.localAddress = net.localAddress)
    (hretRoute : x.arrival.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hno_abort : tr.any Entry.abortCall = false)
    (hne : x.d.action ≠ .process)
    (hflt : (sndState a (proj tr)).iss.isSome = true →
      ((sndState a (proj tr)).nxt - (sndState a (proj tr)).una).toNat ≤ 2147483648) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened
      staleOffer handedOff cookie := by
  exact endpointTraceUntimed_snoc_nonProcess htr hnp hend hntw hchallenge htime hValid'
    hlocal hretRoute hno_abort hne (fun hp _ _ => absurd hp hph) hflt

end TcpLayerTopDataArriveRfcCore
