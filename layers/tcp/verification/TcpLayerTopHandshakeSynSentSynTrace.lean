import TcpLayerTopHandshakeSynSentAgreed
import TcpLayerTopHandshakeSynSentAgreedOk
import TcpLayerArrive

/-! # SYN-SENT: the endpoint log after a crossing `<SYN>` (simultaneous open)

RFC 9293 section 3.10.7.3, SYN-SENT, fourth check: a `<SYN>` without an ACK
moves the connection to SYN-RECEIVED ("simultaneous open"). The log gains the
processed `.received x m`, and the incarnation's `Agreed` becomes the value the
peer's SYN fixes (`a'`), which may differ from the one chosen at the active
OPEN (`a`).

`endpointTraceUntimed_crossingSyn`: from the log's `EndpointTraceUntimed` and
`NoPendingEndpointObligations` under `a` (no peer SYN processed yet), the
extended log satisfies both under `a'`, given the new event's `RecvOk` and
`AgreedOk` (the latter from
`TcpLayerTopHandshakeSynSentAgreedOk.agreedOk_snoc_peerSyn`).

Helpers: `sndState_snoc_initialSyn` (a processed initial SYN sets only the
send window), `established_snoc_initialSyn`, and
`lt32_una_false_of_outstanding`.
-/

open TcpProtoSpec
open TcpLayerTopHandshakeSynSentAgreedBase
open TcpLayerTopHandshakeSynSentAgreedEventCommon
open TcpLayerTopHandshakeSynSentAgreed
open TcpLayerTopHandshakePreEstRxTrace (validTraceUntimed_snoc_rx endpointTraceUntimed_preEst_rx_stayLive)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynSentSynTrace

/-- A processed initial `<SYN>` (no ACK) changes only the send window
(RFC 9293 section 3.10.7.3: SND.WND from the SYN; SND.UNA is untouched). -/
theorem sndState_snoc_initialSyn (a : Agreed) (p : List Event) (x : Rx)
    (hinit : x.seg.isInitialSyn = true) :
    (sndState a (p ++ [.received x])).una = (sndState a p).una ∧
    (sndState a (p ++ [.received x])).synAcked = (sndState a p).synAcked ∧
    (sndState a (p ++ [.received x])).iss = (sndState a p).iss ∧
    (sndState a (p ++ [.received x])).nxt = (sndState a p).nxt := by
  have hack : x.seg.header.flags.ack = false := by
    unfold Segment.isInitialSyn at hinit
    cases hf : x.seg.header.flags.ack <;> simp_all
  unfold sndState
  rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize (withPrefix p).foldl (sndStep a) SndState.init = st
  unfold sndStep
  dsimp only
  simp only [hack, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split <;> simp

theorem established_snoc_initialSyn (a : Agreed) {p : List Event} (hp : NoProc p) (x : Rx)
    (hinit : x.seg.isInitialSyn = true) :
    established a (p ++ [.received x]) = false := by
  have h0 : (sndState a p).synAcked = false := by
    induction p using List.reverseRecOn with
    | nil => rfl
    | append_singleton q e ih =>
      have hq := noProc_append_left hp
      have ih' := ih hq
      unfold sndState at ih' ⊢
      rw [Progress.withPrefix_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize (withPrefix q).foldl (sndStep a) SndState.init = st at ih'
      cases e with
      | received r =>
        have hr := noProc_snoc_received hp
        have hb : (r.d.action == .process) = false := beq_false_of_ne hr
        simp [sndStep, hb, ih']
      | sent t =>
        simp only [sndStep]
        repeat' split
        all_goals exact ih'
      | _ => exact ih'
  unfold established
  rw [(sndState_snoc_initialSyn a p x hinit).2.1, h0]
  simp

/-- An outstanding sequence number is not before SND.UNA, while the flight
stays within half the sequence space. -/
theorem lt32_una_false_of_outstanding (st : SndState) (y : UInt32)
    (hflt : st.iss.isSome = true → (st.nxt - st.una).toNat ≤ 2147483648)
    (hout : outstanding st y = true) : lt32 y st.una = false := by
  cases hlt : lt32 y st.una with
  | false => rfl
  | true =>
    exfalso
    unfold outstanding inRange32 at hout
    simp only [Bool.and_eq_true, Option.any_eq_true] at hout
    have hf := hflt hout.1
    obtain ⟨d, hd, hdlt⟩ := hout.2
    have hy : y.toNat < 4294967296 := y.toBitVec.isLt
    have hu : st.una.toNat < 4294967296 := st.una.toBitVec.isLt
    simp only [SerialArithmetic.distance, SerialArithmetic.Valid, SerialArithmetic.modulus,
      SerialArithmetic.tcpBits, Nat.reducePow, hu, hy, show (0 : Nat) < 32 from by decide,
      and_self, ↓reduceIte, Option.some.injEq] at hd
    rw [TcpLayerArrive.lt32_nat] at hlt
    simp only [decide_eq_true_eq] at hdlt hlt
    omega

/-- The endpoint log after a crossing `<SYN>` in SYN-SENT, under the `Agreed`
the peer's SYN fixes. -/
theorem endpointTraceUntimed_crossingSyn {Secret M : Type} (cfgOf : Secret → LocalConfig)
    (secret : Secret) (net : Network) (tolPpm : Nat) (cfg : EndpointConfig)
    (a a' : Agreed) (tr : List (Entry M)) (reopened : Bool) (x : Rx) (m : RecvMore)
    (htr : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened)
    (hno : NoPendingEndpointObligations cfg a tr reopened)
    (hps : peerSyn (proj tr) = none)
    (hph : phase a (proj tr) = .synSent)
    (hended : ended (proj tr) = false)
    (hawait : awaitingRstClose (proj tr) = false)
    (hpab : pendingAbort a (proj tr) = false)
    (hnab : tr.any Entry.abortCall = false)
    (hflt : (sndState a (proj tr)).iss.isSome = true →
      ((sndState a (proj tr)).nxt - (sndState a (proj tr)).una).toNat ≤ 2147483648)
    (ht : ∀ e ∈ tr, e.time ≤ x.t)
    (hact : x.d.action = .process)
    (hchallenge : ChallengeArrivalOk (cfgOf secret) cfg a' tr x)
    (hinit : x.seg.isInitialSyn = true)
    (hloc : m.localAddress = net.localAddress)
    (hrr : x.arrival.returnRoute = none)
    (hports : ConnectionPortsOk (proj tr ++ [.received x]))
    (hcap : ∀ cap, (cfgOf secret).maxSndWndCap = some cap →
      (sndState a' (proj tr ++ [.received x])).maxWnd ≤ cap)
    (hag : AgreedOk net.version (cfgOf secret).rcvShiftWanted (proj tr ++ [.received x]) a')
    (hrecv : RecvOk net (cfgOf secret) a' (proj tr) x) :
    EndpointTraceUntimed cfgOf secret net tolPpm cfg a' (tr ++ [.received x m]) reopened ∧
    NoPendingEndpointObligations cfg a' (tr ++ [.received x m]) reopened := by
  have hnp : NoProc (proj tr) := noProc_of_peerSyn_none htr.2.2.2.2.1.2.2.2.2.2.2.2.2.2.2 hps
  obtain ⟨htr', hno'⟩ :=
    endpointTraceUntimed_agreed_of_peerSyn_none cfgOf secret net tolPpm cfg a a' reopened htr hno hps
  have hsnd : sndState a' (proj tr) = sndState a (proj tr) := sndState_agreed_noProc a' a _ hnp
  have hvalid' : ValidTraceUntimed cfgOf secret net tolPpm a' (proj tr ++ [.received x]) :=
    validTraceUntimed_snoc_rx cfgOf secret net tolPpm a' (proj tr) x htr'.2.2.2.2.1
      (TcpLayerTopHandshakeReclaim.entry_time_le_of_proj ht)
      hended hawait (by rw [pendingAbort_agreed a' a hnp]; exact hpab) (lastAck_false a' hnp)
      (timeWait_false a' hnp) hports hcap hag hrecv
  have hsi := sndState_snoc_initialSyn a' (proj tr) x hinit
  exact endpointTraceUntimed_preEst_rx_stayLive cfgOf secret net tolPpm cfg a' tr reopened x m
    htr' hno' hchallenge ht (established_false a' hnp) (timeWait_false a' hnp)
    (established_snoc_initialSyn a' hnp x hinit)
    (by rw [phase_agreed a' a hnp, hph]; decide) hnab hsi.1
    (fun y hy => by
      rw [hsi.1]
      exact lt32_una_false_of_outstanding _ y (by rw [hsnd]; exact hflt) hy)
    hloc hrr (by rw [hact]; decide) hvalid'

end TcpLayerTopHandshakeSynSentSynTrace
