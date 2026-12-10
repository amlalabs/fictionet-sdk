import TcpSerialEquivalence
import TcpProtoSpec.SendStream
import RfcFormTcpHost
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

theorem no_adv_of_snd_len_lt {a : Agreed} {p : List Event} {x : Rx}
    (hlen : ((sndState a p).nxt - (sndState a p).una).toNat < 2147483648)
    (huna : (sndState a (p ++ [.received x])).una = (sndState a p).una) :
    ∀ y, outstanding (sndState a p) y = true →
      lt32 y (sndState a (p ++ [.received x])).una = false := by
  intro y hout
  rw [huna]
  unfold outstanding at hout
  simp only [Bool.and_eq_true] at hout
  have hir : (y - (sndState a p).una).toNat < ((sndState a p).nxt - (sndState a p).una).toNat := by
    have h0 := hout.2
    rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq] at h0
    unfold TcpProtoSpec.Before.inRange32 at h0
    exact of_decide_eq_true h0
  rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
  unfold TcpProtoSpec.Before.lt32
  have hdiff : ((sndState a p).una - y).toNat =
      if (y - (sndState a p).una).toNat = 0 then 0
      else 4294967296 - (y - (sndState a p).una).toNat := by
    have h1 := (sndState a p).una.toNat_lt
    have h2 := y.toNat_lt
    have hu : UInt32.size = 4294967296 := rfl
    simp only [UInt32.toNat_sub, hu]
    split <;> omega
  rw [hdiff]
  split
  · decide
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
    right; omega

theorem endpointTraceUntimed_preEst_rx_resetClose {cookie : Bool}    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (x : Rx) (m : RecvMore)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x)
    (ht : ∀ e ∈ tr, e.time ≤ x.t)
    (hnest : established a (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hnest' : established a (proj tr ++ [.received x]) = false)
    (hnfin : ourFinSeq (proj tr) = none)
    (_hphase_ns : phase a (proj tr) ≠ .start)
    (hnab : tr.any Entry.abortCall = false)
    (huna : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una)
    (hno_adv : ∀ y, outstanding (sndState a (proj tr)) y = true →
      lt32 y (sndState a (proj tr ++ [.received x])).una = false)
    (hloc : m.localAddress = net.localAddress)
    (hrr : x.arrival.returnRoute = none)
    (hact : x.d.action = .reset)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.received x])) :
    let tr' : List (Entry M) := tr ++ [.received x m, .report x.t (resetReport a (proj tr))]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr' reopened (cookie := cookie) ∧
    NoPendingEndpointObligations cfg a tr' reopened (cookie := cookie) ∧
    ended (proj tr') = true ∧
    owedReplies a (proj tr') = [] ∧
    pendingAbort a (proj tr') = false ∧
    RetransmittedOnExpiry a tr' ∧
    ActiveOpenSentOk net a tr' := by
  have hpair := endpointTraceUntimed_and_noPending_preEst_rx cfgOf secret net tolPpm cfg a tr reopened x m .resetClose
    htr hno hchallenge ht hnest hntw hnest' hnfin
    ⟨fun _ hp => (by rw [hact] at hp; cases hp), fun _ _ hp => (by rw [hact] at hp; cases hp)⟩
    (fun _ _ hr => by rw [hact] at hr; cases hr)
    hnab huna hno_adv hloc hrr
    ⟨fun _ => hact, fun h => absurd rfl h⟩ hvalid'
  have hproj : proj (tr ++ [.received x m, .report x.t (resetReport a (proj tr))]) = proj tr ++ [.received x] :=
    preEstRxKind_proj tr x m (resetReport a (proj tr)) .resetClose
  have hend : ended (proj (tr ++ [.received x m, .report x.t (resetReport a (proj tr))])) = true := by
    rw [hproj, ended_snoc_rx]; simp [hact]
  have howed : owedReplies a (proj (tr ++ [.received x m, .report x.t (resetReport a (proj tr))])) = [] := by
    rw [hproj, owedReplies_snoc_rx]; simp [owedStep, hact]
  have hpab : pendingAbort a (proj (tr ++ [.received x m, .report x.t (resetReport a (proj tr))])) = false := by
    rw [hproj, pendingAbort_snoc_rx]
  exact ⟨hpair.1, hpair.2, hend, howed, hpab,
    fun _ _ _ _ _ => Or.inr (Or.inr hend),
    fun _ _ _ _ _ _ _ => Or.inr hend⟩

theorem endpointTraceUntimed_preEst_rx_toListen {cookie : Bool}    {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (tolPpm : Nat) (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry M)) (reopened : Bool) (x : Rx) (m : RecvMore)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened (cookie := cookie))
    (hno : NoPendingEndpointObligations cfg a tr reopened (cookie := cookie))
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a tr x)
    (ht : ∀ e ∈ tr, e.time ≤ x.t)
    (hnest : established a (proj tr) = false)
    (hntw : timeWait a (proj tr) = false)
    (hnest' : established a (proj tr ++ [.received x]) = false)
    (hnfin : ourFinSeq (proj tr) = none)
    (_hphase_ns : phase a (proj tr) ≠ .start)
    (hnab : tr.any Entry.abortCall = false)
    (huna : (sndState a (proj tr ++ [.received x])).una = (sndState a (proj tr)).una)
    (hno_adv : ∀ y, outstanding (sndState a (proj tr)) y = true →
      lt32 y (sndState a (proj tr ++ [.received x])).una = false)
    (hloc : m.localAddress = net.localAddress)
    (hrr : x.arrival.returnRoute = none)
    (hact : x.d.action = .toListen)
    (hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a (proj tr ++ [.received x])) :
    let tr' : List (Entry M) := tr ++ [.received x m]
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr' reopened (cookie := cookie) ∧
    NoPendingEndpointObligations cfg a tr' reopened (cookie := cookie) ∧
    ended (proj tr') = true ∧
    owedReplies a (proj tr') = [] ∧
    pendingAbort a (proj tr') = false ∧
    RetransmittedOnExpiry a tr' ∧
    ActiveOpenSentOk net a tr' := by
  have hpair := endpointTraceUntimed_and_noPending_preEst_rx cfgOf secret net tolPpm cfg a tr reopened x m .toListen
    htr hno hchallenge ht hnest hntw hnest' hnfin
    ⟨fun _ hp => (by rw [hact] at hp; cases hp), fun _ _ hp => (by rw [hact] at hp; cases hp)⟩
    (fun _ _ hr => by rw [hact] at hr; cases hr)
    hnab huna hno_adv hloc hrr
    ⟨(fun h => by cases h), fun _ => by rw [hact]; intro h; cases h⟩ hvalid'
  have hproj : proj (tr ++ [.received x m]) = proj tr ++ [.received x] :=
    preEstRxKind_proj tr x m .aborted .toListen
  have hend : ended (proj (tr ++ [.received x m])) = true := by
    rw [hproj, ended_snoc_rx]; simp [hact]
  have howed : owedReplies a (proj (tr ++ [.received x m])) = [] := by
    rw [hproj, owedReplies_snoc_rx]; simp [owedStep, hact]
  have hpab : pendingAbort a (proj (tr ++ [.received x m])) = false := by
    rw [hproj, pendingAbort_snoc_rx]
  exact ⟨hpair.1, hpair.2, hend, howed, hpab,
    fun _ _ _ _ _ => Or.inr (Or.inr hend),
    fun _ _ _ _ _ _ _ => Or.inr hend⟩

theorem any_closeCall_snoc_rx {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    (tr ++ [Entry.received x m]).any Entry.closeCall = tr.any Entry.closeCall := by
  rw [List.any_append]; simp [Entry.closeCall]

theorem any_abortCall_snoc_rx {M : Type} (tr : List (Entry M)) (x : Rx) (m : RecvMore) :
    (tr ++ [Entry.received x m]).any Entry.abortCall = tr.any Entry.abortCall := by
  rw [List.any_append]; simp [Entry.abortCall]

end TcpLayerTopHandshakePreEstRxTrace
