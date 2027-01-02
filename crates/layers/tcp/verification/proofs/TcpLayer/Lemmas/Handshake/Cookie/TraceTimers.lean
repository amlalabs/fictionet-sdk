import TcpLayer.Lemmas.Handshake.Cookie.TraceFacts

/-!
# A cookie open: the rules on retransmission, RTT samples, timers and reports

The opened log `tr ++ [R, S, Y]` has no timer expiry, RTT sample, report,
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
  {sm : SendMore} {y : Rx} {ym : RecvMore}

theorem rttClear_open (p : RtoProfile) (a : Agreed) (old : RttClearOk p a tr) :
    RttClearOk p a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  unfold RttClearOk at *
  refine prefixRule old ?_ ?_ ?_ <;> trivial

theorem timerExpiry_open (p : RtoProfile) (a : Agreed) (old : TimerExpiryOk p a tr) :
    TimerExpiryOk p a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  unfold TimerExpiryOk at *
  refine prefixRule old ?_ ?_ ?_ <;> trivial

theorem retransmitTiming_open (p : RtoProfile) (a : Agreed) (d : Bool) (clean : ∀ e ∈ tr, ListenEntry e)
    (old : RetransmitTimingOkFor p a tr d) :
    RetransmitTimingOkFor p a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) d := by
  unfold RetransmitTimingOkFor at *
  refine prefixRule old trivial ?_ trivial
  dsimp only [RetransmitTimingAtSend]
  intro _ z hz
  rw [proj_r clean r rm, retransmits_r] at hz
  cases hz

theorem timeoutResend_open (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    TimeoutResendOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro i j t _ h
  split3 h using clean

theorem rttSamples_open (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    RttSamplesOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro k t r' h
  split3 h using clean

/-- With `cookie := true` the rebuilt <SYN,ACK>, the one segment sent, owes
no sample. -/
theorem rttPerRtt_open (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) (sh : Shape r s y) :
    RttPerRttOkWith true a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro i j s' n x m _ _ hs _ hck
  rcases get3 hs with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
  · exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · cases hp
  · cases hp
    rcases hck with h | h
    · cases h
    · rw [s_syn sh] at h; cases h
  · cases hp

theorem r1_open (cfg : EndpointConfig) (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    R1Ok cfg a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  refine ⟨fun i j x m z n w hij hx hz => ?_, fun i j x m z n hij hx hz => ?_⟩ <;>
  rcases get3 hx with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hi, hp⟩ | ⟨_, hp⟩
  all_goals first
    | exact absurd (listen_get clean hp) (by simp [ListenEntry])
    | (cases hp; done)
    | (rcases get3 hz with ⟨hj, hq⟩ | ⟨hj, hq⟩ | ⟨hj, hq⟩ | ⟨hj, hq⟩ <;>
        first | omega | cases hq)

theorem r2_open (cfg : EndpointConfig) (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e)
    (sh : Shape r s y) (old : R2Ok cfg a tr) :
    R2Ok cfg a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  obtain ⟨-, -, old3, -, -⟩ := old
  refine ⟨fun j z n hz _ w _ hout => ?_, fun i t h => ?_, ?_, fun j z n hz hprobe => ?_,
    fun i t h => ?_⟩
  · rcases get3 hz with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨rfl, hp⟩ | ⟨_, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp
    · cases hp
      rw [take3_b, proj_r clean r rm, sndState_r, outstanding_init] at hout
      cases hout
    · cases hp
  · split3 h using clean
  · refine prefixRule old3 trivial ?_ trivial
    dsimp only
    unfold RetryAckThresholdOk
    dsimp only
    intro hform
    rw [retryAckForm_syn _ _ (s_syn sh)] at hform
    cases hform
  · rcases get3 hz with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨rfl, hp⟩ | ⟨_, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp
    · cases hp
      rw [take3_b] at hprobe
      simp [isWindowProbe, proj_r clean r rm, sndState_r, keepAliveForm_init] at hprobe
    · cases hp
  · rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> split3 h using clean

theorem timeoutClose_open (cfg : EndpointConfig) (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    TimeoutCloseOk cfg a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro i t c _ h
  split3 h using clean

theorem keepAlive_open (cfg : EndpointConfig) (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e)
    (old : KeepAliveOk cfg a tr) :
    KeepAliveOk cfg a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  unfold KeepAliveOk at *
  refine prefixRule old trivial ?_ trivial
  dsimp only
  intro hk
  rw [proj_r clean r rm, sndState_r, keepAliveForm_init] at hk
  cases hk

theorem userTimeout_open (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    UserTimeoutOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  refine ⟨fun i t h => ?_, fun i t h => ?_⟩
  · rcases h with h | h
    · split3 h using clean
    · split3 h using clean
  · split3 h using clean

theorem orphanClose_open (cfg : EndpointConfig) (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    OrphanCloseOk cfg a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro i t h
  split3 h using clean

theorem reportSound_open (cfg : EndpointConfig) (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    ReportSoundOk cfg a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro i t r' h
  split3 h using clean

theorem abortClose_open {lcfg : TcpProtoSpec.LocalConfig} (net : Network) (a : Agreed) (k : Option EndpointConfig)
    (clean : ∀ e ∈ tr, ListenEntry e) :
    AbortCloseOk net lcfg a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) k := by
  intro i t h
  split3 h using clean

theorem lossDetected_open (a : Agreed) (old : LossDetectedOk a tr) :
    LossDetectedOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  unfold LossDetectedOk at *
  refine prefixRule old ?_ ?_ ?_ <;> trivial

theorem icmp_open (cfg : EndpointConfig) (lcfg : LocalConfig) (a : Agreed)
    (clean : ∀ e ∈ tr, ListenEntry e) :
    IcmpOk cfg a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) ∧
      IcmpPathMtuOk lcfg a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  refine ⟨⟨fun i t c h => ?_, fun i t e h => ?_⟩, fun i t e h => ?_, fun i t limit h => ?_⟩
  · split3 h using clean
  · split3 h using clean
  · split3 h using clean
  · split3 h using clean

/-- A cookie connection's ISS is the cookie: `IsnClockDrivenOkWith` asks
nothing of it. -/
theorem isnClockDriven_open (handedOff : Bool) (net : Network) (lcfg : LocalConfig) (a : Agreed)
    (tr' : List (Entry Message)) (reopened : Bool) :
    IsnClockDrivenOkWith handedOff true net lcfg a tr' reopened :=
  fun _ hc => absurd hc (by decide)

end TcpLayerCookieTrace
