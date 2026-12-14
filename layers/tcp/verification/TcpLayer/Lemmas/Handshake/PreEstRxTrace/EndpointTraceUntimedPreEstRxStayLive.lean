import TcpSerialEquivalence
import TcpProtoSpec.SendStream
import RfcFormTcpHost
import RfcFormTcpHost.Facts4
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.EndpointTraceUntimedAndNoPendingPreEstRx
import TcpLayer.Lemmas.Handshake.PreEstRxTrace.ValidTraceUntimedSnocRx

open TcpProtoSpec
open TcpLayerTopHandshakeUserTrace
open TcpLayerTopHandshakeReclaim
open TcpLayerTopHandshakeIcmpTrace
open TcpLayerTopHandshakeTickTrace

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakePreEstRxTrace

/-! ## Public pre-`ESTABLISHED` `.received` trace preservation theorems -/

theorem endpointTraceUntimed_preEst_rx_stayLive
    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (x : Rx) (m : RecvMore)
    {staleOffer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened staleOffer handedOff cookie)
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x)
    (ht : ∀ e ∈ tr, e.time ≤ x.t)
    (hnest : established a (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hnest' : established a (proj tr ++ [.received x]) = false)
    (hnfin : ourFinSeq (proj tr) = none)
    (hsyn_req :
      (phase a (proj tr) = .start → x.d.action = .process →
        listening tr = true ∨ (reopened = true ∧ tr.all Entry.setting = true) ∨
        activeOpening tr = true) ∧
      ((peerSyn (proj tr)).isNone = true → x.seg.isSyn = true → x.d.action = .process →
        x.d.activeOpen = openedActively tr ∧ x.d.reopen = (reopened && tr.all Entry.setting)))
    (hts_start : phase a (proj tr) = .start → x.seg.isInitialSyn = true → x.d.action = .replyRst →
      x.d.timestampOffer = tsOfferSetting a tr reopened)
    (hnab : tr.any Entry.abortCall = false)
    (huna : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una)
    (hno_adv : ∀ y, outstanding (sndState a (proj tr)) y = true →
      lt32 y (sndState a (proj tr ++ [.received x])).una = false)
    (hloc : m.localAddress = net.localAddress)
    (hrr : x.arrival.returnRoute = none)
    (hnrst : x.d.action ≠ .reset)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.received x])) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a (tr ++ [.received x m]) reopened staleOffer handedOff cookie ∧
    NoPendingEndpointObligations cfg a (tr ++ [.received x m]) reopened (cookie := cookie) :=
  endpointTraceUntimed_and_noPending_preEst_rx cfgOf secret net tolPpm cfg a tr reopened x m .stayLive
    htr hno hchallenge ht hnest hntw hnest' hnfin hsyn_req hts_start hnab huna hno_adv hloc hrr
    ⟨(fun h => by cases h), fun _ => hnrst⟩ hvalid'

end TcpLayerTopHandshakePreEstRxTrace
