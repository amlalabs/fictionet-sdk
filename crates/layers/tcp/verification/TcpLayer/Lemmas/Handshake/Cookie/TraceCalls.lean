import TcpLayer.Lemmas.Handshake.Cookie.TraceFacts

/-!
# A cookie open: the rules on calls, addresses, routes and options

The endpoint rules that read the application's calls, the local address,
the IP route and TTL, the passive OPEN and the Timestamps offer hold on the
opened log `tr ++ [R, S, Y]` when they held on the log in LISTEN `tr`: the
calls are all in `tr`, and the three segments are a received <SYN> taken in
LISTEN, a <SYN,ACK> with no Timestamps option and the <ACK>.
-/

set_option autoImplicit false

namespace TcpLayerCookieTrace

open TcpProtoSpec

variable {Message : Type} {tr : List (Entry Message)} {r : Rx} {rm : RecvMore} {s : Tx}
  {sm : SendMore} {y : Rx} {ym : RecvMore}

theorem shape_open (old : ShapeOk tr) :
    ShapeOk (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro e he
  rcases mem3.mp he with h | rfl | rfl | rfl
  · exact old e h
  all_goals trivial

theorem times_open (old : EntryTimesOk tr) (before : ∀ e ∈ tr, e.time ≤ y.t) (synAt : r.t = y.t)
    (synAckAt : s.t = y.t) : EntryTimesOk (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  have hT : ∀ i (e : Entry Message), (tr ++ [Entry.received r rm, .sent s sm, .received y ym])[i]? = some e →
      (i < tr.length ∧ tr[i]? = some e) ∨ (tr.length ≤ i ∧ e.time = y.t) := by
    intro i e h
    rcases get3 h with ⟨hi, hp⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩
    · exact Or.inl ⟨hi, hp⟩
    · exact Or.inr ⟨by omega, synAt⟩
    · exact Or.inr ⟨by omega, synAckAt⟩
    · exact Or.inr ⟨by omega, rfl⟩
  intro i j hij x z hx hz
  rcases hT i x hx with ⟨hi, hpx⟩ | ⟨hi, htx⟩ <;> rcases hT j z hz with ⟨hj, hpz⟩ | ⟨hj, htz⟩
  · exact old i j hij x z hpx hpz
  · rw [htz]; exact before x (List.mem_of_getElem? hpx)
  · omega
  · rw [htx, htz]

theorem userCalls_open (a : Agreed) (old : UserCallsStateOk a tr false) :
    UserCallsStateOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) false := by
  unfold UserCallsStateOk at *
  refine prefixRule old ?_ ?_ ?_ <;> trivial

theorem sendAfterClose_open (old : SendAfterCloseOk tr) :
    SendAfterCloseOk (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  unfold SendAfterCloseOk at *
  refine prefixRule old ?_ ?_ ?_ <;> trivial

theorem receiveData_open (a : Agreed) (old : ReceiveDataOk a tr) :
    ReceiveDataOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  unfold ReceiveDataOk at *
  refine prefixRule old ?_ ?_ ?_ <;> trivial

theorem refused_open (net : Network) (a : Agreed) (old : RefusedOk net a tr false) :
    RefusedOk net a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) false := by
  unfold RefusedOk at *
  refine prefixRule old ?_ ?_ ?_ <;> trivial

theorem closeCall_open (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    CloseCallOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) false := by
  refine ⟨fun i t h => ?_, fun i t h => ?_⟩
  · split3 h using clean
  · split3 h using clean

theorem abortCall_open (clean : ∀ e ∈ tr, ListenEntry e) (old : AbortCallOk tr) :
    AbortCallOk (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  unfold AbortCallOk at *
  refine prefixRule old ?_ ?_ ?_ <;> intro habort <;> exfalso <;> revert habort <;>
    simp [List.any_append, any_abortCall_listen clean, Entry.abortCall]

theorem openOk_open (net : Network) (clean : ∀ e ∈ tr, ListenEntry e) (old : OpenOk net tr)
    (synAddr : rm.localAddress = net.localAddress) (synAckAddr : sm.localAddress = net.localAddress)
    (ackAddr : ym.localAddress = net.localAddress) :
    OpenOk net (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  obtain ⟨old1, -⟩ := old
  refine ⟨fun i t c h => ?_, fun i t c e h => ?_⟩
  · rcases get3 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · obtain ⟨o1, -, -⟩ := old1 i t c hp
      have hle := listen_get clean hp
      refine ⟨fun l hl => ?_, fun b r' hc => ?_, fun l b r' hc => ?_⟩
      · obtain ⟨hnet, -, -⟩ := o1 l hl
        refine ⟨hnet, fun x m hx => ?_, fun x m hx => ?_⟩
        · rcases mem3.mp hx with hx | hx | hx | hx
          · exact absurd (clean _ hx) (by simp [ListenEntry])
          · cases hx
          · cases hx; exact synAckAddr.trans hnet
          · cases hx
        · rcases mem3.mp hx with hx | hx | hx | hx
          · exact absurd (clean _ hx) (by simp [ListenEntry])
          · cases hx; exact synAddr.trans hnet
          · cases hx
          · cases hx; exact ackAddr.trans hnet
      · subst hc; simp [ListenEntry, UserCall.isSetting] at hle
      · subst hc; simp [ListenEntry, UserCall.isSetting] at hle
    all_goals cases hp
  · intro l b r' hc
    subst hc
    rcases get3 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · have hle := listen_get clean hp
      simp [ListenEntry] at hle
    all_goals cases hp

theorem localAddress_open (net : Network) (clean : ∀ e ∈ tr, ListenEntry e)
    (synAddr : rm.localAddress = net.localAddress) (synAckAddr : sm.localAddress = net.localAddress) :
    LocalAddressOk (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro i j x m hij h
  rcases get3 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hj, hp⟩ | ⟨_, hp⟩
  · exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · cases hp
  · cases hp
    refine ⟨fun z n hz => ?_, fun z n hz => ?_⟩
    · rcases get3 hz with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨hi, hq⟩ | ⟨hi, hq⟩
      · exact absurd (listen_get clean hq) (by simp [ListenEntry])
      · cases hq
      · omega
      · omega
    · rcases get3 hz with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨hi, hq⟩ | ⟨hi, hq⟩
      · exact absurd (listen_get clean hq) (by simp [ListenEntry])
      · cases hq; exact synAckAddr.trans synAddr.symm
      · cases hq
      · omega
  · cases hp

theorem returnRoute_open (clean : ∀ e ∈ tr, ListenEntry e) (synRoute : r.arrival.returnRoute = none)
    (ackRoute : y.arrival.returnRoute.isSome = true → ym.ipOptions.any ipOptionUnderstood = true) :
    ReturnRouteFromOptionOk (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro x m hx hr
  rcases mem3.mp hx with hx | hx | hx | hx
  · exact absurd (clean _ hx) (by simp [ListenEntry])
  · cases hx; rw [synRoute] at hr; cases hr
  · cases hx
  · cases hx; exact ackRoute hr

theorem ipFields_open (cfg : EndpointConfig) (clean : ∀ e ∈ tr, ListenEntry e) (old : IpFieldsOk cfg tr)
    (synRoute : r.arrival.returnRoute = none) (ttl : sm.ttl = ttlNow cfg tr) :
    IpFieldsOk cfg (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  unfold IpFieldsOk at *
  refine prefixRule old trivial ?_ trivial
  dsimp only
  refine ⟨by rw [ttlNow_received]; exact ttl, ?_⟩
  rw [userRoute_listen clean r rm]
  intro _ hne
  exact absurd (returnRoutes_listen clean rm synRoute) hne

theorem synRequiresOpen_open (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e)
    (old : SynRequiresOpenOk a tr false) (sh : Shape r s y) (awaiting : listening tr = true)
    (synPassive : r.d.activeOpen = false) (synFresh : r.d.reopen = false) :
    SynRequiresOpenOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) false := by
  unfold SynRequiresOpenOk at *
  refine prefixRule old ?_ ?_ ?_
  · dsimp only
    refine ⟨fun _ _ => Or.inl awaiting, fun _ _ _ => ⟨?_, ?_⟩⟩
    · rw [synPassive, openedActively_of_listening awaiting]
    · rw [synFresh]; rfl
  · dsimp only
    intro h
    rw [s_isInitialSyn sh] at h
    cases h
  · dsimp only
    rw [proj_rs clean r rm s sm]
    refine ⟨fun hph => ?_, fun hn => ?_⟩
    · rw [phase_rs a sh] at hph; cases hph
    · rw [peerSyn_rs sh] at hn; cases hn

theorem challenge_open (lcfg : LocalConfig) (cfg : EndpointConfig) (a : Agreed)
    (clean : ∀ e ∈ tr, ListenEntry e)
    (synThrottle : r.d.hostThrottled = false ∧ r.d.throttled = false)
    (ackThrottle : y.d.hostThrottled = false ∧ y.d.throttled = false) :
    ChallengeThrottleOk lcfg cfg a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro i x m h
  rcases get3 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
  · exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · cases hp
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · simp [synThrottle.1] at h'
    · simp [synThrottle.2] at h'
  · cases hp
  · cases hp
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · simp [ackThrottle.1] at h'
    · simp [ackThrottle.2] at h'

theorem timestampOffer_open (a : Agreed) {staleOffer : Nat → List (Option Bool)}
    (clean : ∀ e ∈ tr, ListenEntry e) (sh : Shape r s y) :
    TimestampOfferOkWith staleOffer a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) false := by
  refine ⟨fun j x m h _ _ s' hs => ?_, fun i x m h hcond => ?_⟩
  · rcases get3 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨rfl, hp⟩ | ⟨_, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp
    · cases hp
      rw [take3_b, proj_r clean r rm] at hs ⊢
      rw [peerInitialSyn_r sh] at hs
      cases hs
      rw [txs_r]
      simp [sh.s_ts, sh.r_ts]
    · cases hp
  · rcases get3 h with ⟨_, hp⟩ | ⟨rfl, hp⟩ | ⟨_, hp⟩ | ⟨rfl, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp
      rw [take3_a, proj_listen clean] at hcond
      exfalso
      rcases hcond with htw | ⟨_, _, hact⟩
      · rw [timeWait_nil] at htw; cases htw
      · rw [sh.r_taken] at hact; cases hact
    · cases hp
    · cases hp
      rw [take3_c, proj_rs clean r rm s sm] at hcond
      exfalso
      rcases hcond with htw | ⟨hph, _⟩
      · rw [timeWait_rs a sh] at htw; cases htw
      · rw [phase_rs a sh] at hph; cases hph

end TcpLayerCookieTrace
