import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.Base

/-!
# A seated cookie connection: the rules on calls, addresses, routes and options

The endpoint rules that read the application's calls, the local address,
the IP route and TTL, the passive OPEN and the Timestamps offer hold on the
seated log `tr ++ [R, S]` when they held on the log in LISTEN `tr`: the
calls are all in `tr`, and the two segments are a received <SYN> taken in
LISTEN and a <SYN,ACK> with no Timestamps option.
-/

set_option autoImplicit false

namespace TcpLayerCookieTrace

open TcpProtoSpec

variable {Message : Type} {tr : List (Entry Message)} {r : Rx} {rm : RecvMore} {s : Tx}
  {sm : SendMore} {y : Rx}

theorem shape_seat (old : ShapeOk tr) :
    ShapeOk (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro e he
  rcases mem2.mp he with h | rfl | rfl
  · exact old e h
  all_goals trivial

theorem times_seat (old : EntryTimesOk tr) (before : ∀ e ∈ tr, e.time ≤ y.t) (synAt : r.t = y.t)
    (synAckAt : s.t = y.t) : EntryTimesOk (tr ++ [Entry.received r rm, .sent s sm]) := by
  have hT : ∀ i (e : Entry Message), (tr ++ [Entry.received r rm, .sent s sm])[i]? = some e →
      (i < tr.length ∧ tr[i]? = some e) ∨ (tr.length ≤ i ∧ e.time = y.t) := by
    intro i e h
    rcases get2 h with ⟨hi, hp⟩ | ⟨hi, rfl⟩ | ⟨hi, rfl⟩
    · exact Or.inl ⟨hi, hp⟩
    · exact Or.inr ⟨by omega, synAt⟩
    · exact Or.inr ⟨by omega, synAckAt⟩
  intro i j hij x z hx hz
  rcases hT i x hx with ⟨hi, hpx⟩ | ⟨hi, htx⟩ <;> rcases hT j z hz with ⟨hj, hpz⟩ | ⟨hj, htz⟩
  · exact old i j hij x z hpx hpz
  · rw [htz]; exact before x (List.mem_of_getElem? hpx)
  · omega
  · rw [htx, htz]

theorem userCalls_seat (a : Agreed) (old : UserCallsStateOk a tr false) :
    UserCallsStateOk a (tr ++ [Entry.received r rm, .sent s sm]) false := by
  unfold UserCallsStateOk at *
  refine prefixRule2 old ?_ ?_ <;> trivial

theorem sendAfterClose_seat (old : SendAfterCloseOk tr) :
    SendAfterCloseOk (tr ++ [Entry.received r rm, .sent s sm]) := by
  unfold SendAfterCloseOk at *
  refine prefixRule2 old ?_ ?_ <;> trivial

theorem receiveData_seat (a : Agreed) (old : ReceiveDataOk a tr) :
    ReceiveDataOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  unfold ReceiveDataOk at *
  refine prefixRule2 old ?_ ?_ <;> trivial

theorem refused_seat (net : Network) (a : Agreed) (old : RefusedOk net a tr false) :
    RefusedOk net a (tr ++ [Entry.received r rm, .sent s sm]) false := by
  unfold RefusedOk at *
  refine prefixRule2 old ?_ ?_ <;> trivial

theorem closeCall_seat (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    CloseCallOk a (tr ++ [Entry.received r rm, .sent s sm]) false := by
  refine ⟨fun i t h => ?_, fun i t h => ?_⟩
  · split2 h using clean
  · split2 h using clean

theorem abortCall_seat (clean : ∀ e ∈ tr, ListenEntry e) (old : AbortCallOk tr) :
    AbortCallOk (tr ++ [Entry.received r rm, .sent s sm]) := by
  unfold AbortCallOk at *
  refine prefixRule2 old ?_ ?_ <;> intro habort <;> exfalso <;> revert habort <;>
    simp [List.any_append, any_abortCall_listen clean, Entry.abortCall]

theorem openOk_seat (net : Network) (clean : ∀ e ∈ tr, ListenEntry e) (old : OpenOk net tr)
    (synAddr : rm.localAddress = net.localAddress) (synAckAddr : sm.localAddress = net.localAddress) :
    OpenOk net (tr ++ [Entry.received r rm, .sent s sm]) := by
  obtain ⟨old1, -⟩ := old
  refine ⟨fun i t c h => ?_, fun i t c e h => ?_⟩
  · rcases get2 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · obtain ⟨o1, -, -⟩ := old1 i t c hp
      have hle := listen_get clean hp
      refine ⟨fun l hl => ?_, fun b r' hc => ?_, fun l b r' hc => ?_⟩
      · obtain ⟨hnet, -, -⟩ := o1 l hl
        refine ⟨hnet, fun x m hx => ?_, fun x m hx => ?_⟩
        · rcases mem2.mp hx with hx | hx | hx
          · exact absurd (clean _ hx) (by simp [ListenEntry])
          · cases hx
          · cases hx; exact synAckAddr.trans hnet
        · rcases mem2.mp hx with hx | hx | hx
          · exact absurd (clean _ hx) (by simp [ListenEntry])
          · cases hx; exact synAddr.trans hnet
          · cases hx
      · subst hc; simp [ListenEntry, UserCall.isSetting] at hle
      · subst hc; simp [ListenEntry, UserCall.isSetting] at hle
    all_goals cases hp
  · intro l b r' hc
    subst hc
    rcases get2 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · have hle := listen_get clean hp
      simp [ListenEntry] at hle
    all_goals cases hp

theorem localAddress_seat (net : Network) (clean : ∀ e ∈ tr, ListenEntry e)
    (synAddr : rm.localAddress = net.localAddress) (synAckAddr : sm.localAddress = net.localAddress) :
    LocalAddressOk (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro i j x m hij h
  rcases get2 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hj, hp⟩
  · exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · cases hp
  · cases hp
    refine ⟨fun z n hz => ?_, fun z n hz => ?_⟩
    · rcases get2 hz with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨hi, hq⟩
      · exact absurd (listen_get clean hq) (by simp [ListenEntry])
      · cases hq
      · omega
    · rcases get2 hz with ⟨_, hq⟩ | ⟨_, hq⟩ | ⟨hi, hq⟩
      · exact absurd (listen_get clean hq) (by simp [ListenEntry])
      · cases hq; exact synAckAddr.trans synAddr.symm
      · cases hq

theorem returnRoute_seat (clean : ∀ e ∈ tr, ListenEntry e) (synRoute : r.arrival.returnRoute = none) :
    ReturnRouteFromOptionOk (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro x m hx hr
  rcases mem2.mp hx with hx | hx | hx
  · exact absurd (clean _ hx) (by simp [ListenEntry])
  · cases hx; rw [synRoute] at hr; cases hr
  · cases hx

theorem ipFields_seat (cfg : EndpointConfig) (clean : ∀ e ∈ tr, ListenEntry e) (old : IpFieldsOk cfg tr)
    (synRoute : r.arrival.returnRoute = none) (ttl : sm.ttl = ttlNow cfg tr) :
    IpFieldsOk cfg (tr ++ [Entry.received r rm, .sent s sm]) := by
  unfold IpFieldsOk at *
  refine prefixRule2 old trivial ?_
  dsimp only
  refine ⟨by rw [ttlNow_received]; exact ttl, ?_⟩
  rw [userRoute_listen clean r rm]
  intro _ hne
  exact absurd (returnRoutes_listen clean rm synRoute) hne

theorem synRequiresOpen_seat (a : Agreed)
    (old : SynRequiresOpenOk a tr false) (sh : Shape r s y) (awaiting : listening tr = true)
    (synPassive : r.d.activeOpen = false) (synFresh : r.d.reopen = false) :
    SynRequiresOpenOk a (tr ++ [Entry.received r rm, .sent s sm]) false := by
  unfold SynRequiresOpenOk at *
  refine prefixRule2 old ?_ ?_
  · dsimp only
    refine ⟨fun _ _ => Or.inl awaiting, fun _ _ _ => ⟨?_, ?_⟩⟩
    · rw [synPassive, openedActively_of_listening awaiting]
    · rw [synFresh]; rfl
  · dsimp only
    intro h
    rw [s_isInitialSyn sh] at h
    cases h

theorem challenge_seat (lcfg : LocalConfig) (cfg : EndpointConfig) (a : Agreed)
    (clean : ∀ e ∈ tr, ListenEntry e)
    (synThrottle : r.d.hostThrottled = false ∧ r.d.throttled = false) :
    ChallengeThrottleOk lcfg cfg a (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro i x m h
  rcases get2 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
  · exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · cases hp
    refine ⟨fun h' => ?_, fun h' => ?_⟩
    · simp [synThrottle.1] at h'
    · simp [synThrottle.2] at h'
  · cases hp

theorem timestampOffer_seat (a : Agreed) {staleOffer : Nat → List (Option Bool)}
    (clean : ∀ e ∈ tr, ListenEntry e) (sh : Shape r s y) :
    TimestampOfferOkWith staleOffer a (tr ++ [Entry.received r rm, .sent s sm]) false := by
  refine ⟨fun j x m h _ _ s' hs => ?_, fun i x m h hcond => ?_⟩
  · rcases get2 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨rfl, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp
    · cases hp
      rw [take2_b, proj_r clean r rm] at hs ⊢
      rw [peerInitialSyn_r sh] at hs
      cases hs
      rw [txs_r]
      simp [sh.s_ts, sh.r_ts]
  · rcases get2 h with ⟨_, hp⟩ | ⟨rfl, hp⟩ | ⟨_, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp
      rw [take2_a, proj_listen clean] at hcond
      exfalso
      rcases hcond with htw | ⟨_, _, hact⟩
      · rw [timeWait_nil] at htw; cases htw
      · rw [sh.r_taken] at hact; cases hact
    · cases hp

end TcpLayerCookieTrace
