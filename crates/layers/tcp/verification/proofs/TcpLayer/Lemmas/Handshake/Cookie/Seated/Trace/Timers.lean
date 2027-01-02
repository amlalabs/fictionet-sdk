import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.Base

/-!
# A seated cookie connection: the rules on retransmission, RTT samples, timers and reports

The seated log `tr ++ [R, S]` has no timer expiry, RTT sample, report,
close or loss entry, and its one sent segment, the rebuilt <SYN,ACK>, goes
out before this side has an ISS: nothing is outstanding before it, so it
retransmits nothing and is no keep-alive. The rebuilt <SYN,ACK> of a cookie
connection owes no RTT sample (`cookie := true`, RFC 4987 §3.6 with RFC 6298
§3).
-/

set_option autoImplicit false

namespace TcpLayerCookieTrace

open TcpProtoSpec

variable {Message : Type} {tr : List (Entry Message)} {r : Rx} {rm : RecvMore} {s : Tx}
  {sm : SendMore} {y : Rx}

theorem rttClear_seat (p : RtoProfile) (a : Agreed) (old : RttClearOk p a tr) :
    RttClearOk p a (tr ++ [Entry.received r rm, .sent s sm]) := by
  unfold RttClearOk at *
  refine prefixRule2 old ?_ ?_ <;> trivial

theorem timerExpiry_seat (p : RtoProfile) (a : Agreed) (old : TimerExpiryOk p a tr) :
    TimerExpiryOk p a (tr ++ [Entry.received r rm, .sent s sm]) := by
  unfold TimerExpiryOk at *
  refine prefixRule2 old ?_ ?_ <;> trivial

theorem retransmitTiming_seat (p : RtoProfile) (a : Agreed) (d : Bool) (clean : ∀ e ∈ tr, ListenEntry e)
    (old : RetransmitTimingOkFor p a tr d) :
    RetransmitTimingOkFor p a (tr ++ [Entry.received r rm, .sent s sm]) d := by
  unfold RetransmitTimingOkFor at *
  refine prefixRule2 old trivial ?_
  dsimp only [RetransmitTimingAtSend]
  intro _ z hz
  rw [proj_r clean r rm, retransmits_r] at hz
  cases hz

theorem timeoutResend_seat (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    TimeoutResendOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro i j t _ h
  split2 h using clean

theorem rttSamples_seat (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    RttSamplesOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro k t r' h
  split2 h using clean

/-- With `cookie := true` the rebuilt <SYN,ACK>, the one segment sent, owes
no sample. -/
theorem rttPerRtt_seat (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) (sh : Shape r s y) :
    RttPerRttOkWith true a (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro i j s' n x m _ _ hs _ hck
  rcases get2 hs with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
  · exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · cases hp
  · cases hp
    rcases hck with h | h
    · cases h
    · rw [s_syn sh] at h; cases h

theorem r1_seat (cfg : EndpointConfig) (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    R1Ok cfg a (tr ++ [Entry.received r rm, .sent s sm]) := by
  refine ⟨fun i j x m z n w hij hx hz => ?_, fun i j x m z n hij hx hz => ?_⟩ <;>
  rcases get2 hx with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hi, hp⟩
  all_goals first
    | exact absurd (listen_get clean hp) (by simp [ListenEntry])
    | (cases hp; done)
    | (rcases get2 hz with ⟨hj, hq⟩ | ⟨hj, hq⟩ | ⟨hj, hq⟩ <;> omega)

theorem r2_seat (cfg : EndpointConfig) (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e)
    (sh : Shape r s y) (old : R2Ok cfg a tr) :
    R2Ok cfg a (tr ++ [Entry.received r rm, .sent s sm]) := by
  obtain ⟨-, -, old3, -, -⟩ := old
  refine ⟨fun j z n hz _ w _ hout => ?_, fun i t h => ?_, ?_, fun j z n hz hprobe => ?_,
    fun i t h => ?_⟩
  · rcases get2 hz with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨rfl, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp
    · cases hp
      rw [take2_b, proj_r clean r rm, sndState_r, outstanding_init] at hout
      cases hout
  · split2 h using clean
  · refine prefixRule2 old3 trivial ?_
    dsimp only
    unfold RetryAckThresholdOk
    dsimp only
    intro hform
    rw [retryAckForm_syn _ _ (s_syn sh)] at hform
    cases hform
  · rcases get2 hz with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨rfl, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp
    · cases hp
      rw [take2_b] at hprobe
      simp [isWindowProbe, proj_r clean r rm, sndState_r, keepAliveForm_init] at hprobe
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> split2 h using clean

theorem timeoutClose_seat (cfg : EndpointConfig) (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    TimeoutCloseOk cfg a (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro i t c _ h
  split2 h using clean

theorem keepAlive_seat (cfg : EndpointConfig) (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e)
    (old : KeepAliveOk cfg a tr) :
    KeepAliveOk cfg a (tr ++ [Entry.received r rm, .sent s sm]) := by
  unfold KeepAliveOk at *
  refine prefixRule2 old trivial ?_
  dsimp only
  intro hk
  rw [proj_r clean r rm, sndState_r, keepAliveForm_init] at hk
  cases hk

theorem userTimeout_seat (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    UserTimeoutOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  refine ⟨fun i t h => ?_, fun i t h => ?_⟩
  · rcases h with h | h
    · split2 h using clean
    · split2 h using clean
  · split2 h using clean

theorem orphanClose_seat (cfg : EndpointConfig) (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    OrphanCloseOk cfg a (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro i t h
  split2 h using clean

theorem reportSound_seat (cfg : EndpointConfig) (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    ReportSoundOk cfg a (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro i t r' h
  split2 h using clean

theorem abortClose_seat {lcfg : TcpProtoSpec.LocalConfig} (net : Network) (a : Agreed) (k : Option EndpointConfig)
    (clean : ∀ e ∈ tr, ListenEntry e) :
    AbortCloseOk net lcfg a (tr ++ [Entry.received r rm, .sent s sm]) k := by
  intro i t h
  split2 h using clean

theorem lossDetected_seat (a : Agreed) (old : LossDetectedOk a tr) :
    LossDetectedOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  unfold LossDetectedOk at *
  refine prefixRule2 old ?_ ?_ <;> trivial

theorem icmp_seat (cfg : EndpointConfig) (lcfg : LocalConfig) (a : Agreed)
    (clean : ∀ e ∈ tr, ListenEntry e) :
    IcmpOk cfg a (tr ++ [Entry.received r rm, .sent s sm]) ∧
      IcmpPathMtuOk lcfg a (tr ++ [Entry.received r rm, .sent s sm]) := by
  refine ⟨⟨fun i t c h => ?_, fun i t e h => ?_⟩, fun i t e h => ?_, fun i t limit h => ?_⟩
  · split2 h using clean
  · split2 h using clean
  · split2 h using clean
  · split2 h using clean

/-- A cookie connection's ISS is the cookie: `IsnClockDrivenOkWith` asks
nothing of it. -/
theorem isnClockDriven_seat (handedOff : Bool) (net : Network) (lcfg : LocalConfig) (a : Agreed)
    (tr' : List (Entry Message)) (reopened : Bool) :
    IsnClockDrivenOkWith handedOff true net lcfg a tr' reopened :=
  fun _ hc => absurd hc (by decide)

end TcpLayerCookieTrace
