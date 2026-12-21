import TcpLayer.Lemmas.Handshake.Cookie.TraceFacts

/-!
# A cookie open: the rules on congestion, ECN, loss, urgent data and sending

The opened log `tr ++ [R, S, Y]` has no congestion record and no loss
entry; its one sent segment, the rebuilt <SYN,ACK>, carries no text, no FIN
and SYN, so it sends no new octet, is no bare ACK and needs no PSH or urgent
pointer. The connection is not established before the <ACK>, and nothing
follows the <ACK> in this log.
-/

set_option autoImplicit false

namespace TcpLayerCookieTrace

open TcpProtoSpec

variable {Message : Type} {tr : List (Entry Message)} {r : Rx} {rm : RecvMore} {s : Tx}
  {sm : SendMore} {y : Rx} {ym : RecvMore}

theorem congestion_open (lcfg : LocalConfig) (p : RtoProfile) (net : Network) (a : Agreed)
    (clean : ∀ e ∈ tr, ListenEntry e) (old : CongestionRecordsOk lcfg p net a tr) :
    CongestionRecordsOk lcfg p net a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  obtain ⟨old1, -, -, -⟩ := old
  refine ⟨prefixRule old1 trivial trivial trivial, fun i t h => ?_, fun i x m h _ hrec => ?_,
    fun i t n h => ?_⟩
  · split3 h using clean
  · rw [inRecovery_false a _ (noCongestion_take clean r rm s sm y ym i)] at hrec
    cases hrec
  · split3 h using clean

/-- No congestion record: the congestion-avoidance growth after any ACK is 0. -/
theorem caPerRtt_open (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    CaPerRttOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro i j s' n x m _ _ _ _ _
  dsimp only
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
  apply sum_map_zero
  intro k _
  cases hk : (tr ++ [Entry.received r rm, .sent s sm, .received y ym])[k]? with
  | none => rfl
  | some e =>
    cases e
    case congestion t c =>
      exact absurd (List.mem_of_getElem? hk)
        (fun hm => noCongestion_take clean r rm s sm y ym (tr.length + 3) t c (by
          rw [take3_all _ _ _ _ (Nat.le_refl _)]; exact hm))
    all_goals rfl

theorem cwndBound_open (a : Agreed) (sh : Shape r s y) (old : CwndBoundOk a tr) :
    CwndBoundOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  unfold CwndBoundOk at *
  refine prefixRule old trivial ?_ trivial
  dsimp only
  intro _ hd
  exact absurd sh.s_data hd

theorem eceTimer_open (p : RtoProfile) (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e)
    (sh : Shape r s y) :
    EceTimerOk p a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  refine ⟨fun i x m h _ hece => ?_, fun i x m h _ hece => ?_⟩
  · rcases get3 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hi, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp; rw [r_ece sh] at hece; cases hece
    · cases hp
    · intro _ _ c _ _ j s' n hij hj
      rw [get3_none _ _ _ _ (by omega)] at hj
      cases hj
  · rcases get3 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨hi, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp; rw [r_ece sh] at hece; cases hece
    · cases hp
    · intro _ _ c _ _ k t hik hk
      rw [get3_none _ _ _ _ (by omega)] at hk
      cases hk

theorem ecnResponse_open (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) (sh : Shape r s y) :
    EcnResponseOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro i x m pc h _ hece hest
  rcases get3 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨rfl, hp⟩
  · exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · cases hp; rw [r_ece sh] at hece; cases hece
  · cases hp
  · rw [take3_c, proj_rs clean r rm s sm, established_rs a sh] at hest
    cases hest

theorem cwndReduced_open (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) (sh : Shape r s y) :
    CwndReducedOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  refine ⟨fun i t c pc h => ?_, fun i t h => ?_, fun i x m pc h _ hece hest => ?_, fun i t h => ?_⟩
  · split3 h using clean
  · split3 h using clean
  · rcases get3 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨rfl, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp; rw [r_ece sh] at hece; cases hece
    · cases hp
    · rw [take3_c, proj_rs clean r rm s sm, established_rs a sh] at hest
      cases hest
  · split3 h using clean

theorem lossRecovery_open (a : Agreed) (rto : RtoProfile) (clean : ∀ e ∈ tr, ListenEntry e) :
    LossRecoveryOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) rto := by
  refine ⟨fun i t z h => ?_, ?_, fun i x m h hrep => ?_, fun i x m h hrep => ?_,
    fun i j s' n x m h hrep => ?_, fun i t z h => ?_, fun i s' n e r' h _ hloss => ?_⟩
  · split3 h using clean
  · unfold RecoveryRoundOk
    rw [List.all_eq_true]
    intro i _
    unfold recoveryRoundBound
    rw [lossEpisode_fst_none a _ (noLoss_take clean r rm s sm y ym i)]
    split
    · rename_i heq; cases heq
    · rfl
  · rw [repairs_false a _ x (noLoss_take clean r rm s sm y ym i)] at hrep; cases hrep
  · rw [repairs_false a _ x (noLoss_take clean r rm s sm y ym i)] at hrep; cases hrep
  · rw [repairs_false a _ x (noLoss_take clean r rm s sm y ym i)] at hrep; cases hrep
  · split3 h using clean
  · rw [lossEpisode_fst_none a _ (noLoss_take clean r rm s sm y ym i)] at hloss; cases hloss

theorem closeReport_open (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) (sh : Shape r s y) (taken : y.d.action = .process) :
    CloseReportOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro i _
  refine ⟨fun x m h hreset => ?_, fun t c h _ => ?_⟩
  · rcases get3 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp; rw [sh.r_taken] at hreset; cases hreset
    · cases hp
    · cases hp; rw [taken] at hreset; cases hreset
  · split3 h using clean

theorem urgentReport_open (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) (sh : Shape r s y) :
    UrgentReportOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro i x m h hend _
  dsimp only
  intro hph
  rcases get3 h with ⟨_, hp⟩ | ⟨rfl, hp⟩ | ⟨_, hp⟩ | ⟨rfl, hp⟩
  · exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · cases hp
    rw [take3_a, proj_listen clean, List.nil_append, phase_r a sh] at hph
    cases hph
  · cases hp
  · rw [reactionEnd_last, length3] at hend
    omega

theorem sendUrgent_open (a : Agreed) (sh : Shape r s y) (old : SendUrgentOk a tr) :
    SendUrgentOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  unfold SendUrgentOk at *
  refine prefixRule old trivial ?_ trivial
  dsimp only
  intro _ hsyn
  rw [s_syn sh] at hsyn
  cases hsyn

theorem windowUpdate_open (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) (sh : Shape r s y) :
    WindowUpdateBackedOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  intro i x m h
  rcases get3 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
  · exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · cases hp
  · cases hp
    dsimp only
    intro hbare
    rw [bareAck_syn _ _ (s_syn sh)] at hbare
    cases hbare
  · cases hp

theorem push_open (cfg : EndpointConfig) (a : Agreed) (sh : Shape r s y) (old : PushOk cfg a tr) :
    PushOk cfg a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  unfold PushOk at *
  intro hpf
  refine prefixRule (old hpf) trivial ?_ trivial
  dsimp only
  intro hpos
  rw [newOctets_noData _ _ sh.s_data] at hpos
  exact absurd hpos (Nat.lt_irrefl 0)

theorem sendData_open (a : Agreed) (sh : Shape r s y) (old : SendDataOk a tr) :
    SendDataOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  unfold SendDataOk at *
  refine prefixRule old trivial ?_ trivial
  dsimp only
  intro _ i hi
  rw [sh.s_data] at hi
  exact absurd hi (Nat.not_lt_zero i)

theorem finAfterClose_open (a : Agreed) (sh : Shape r s y) (old : FinAfterCloseOk a tr) :
    FinAfterCloseOk a (tr ++ [Entry.received r rm, .sent s sm, .received y ym]) := by
  unfold FinAfterCloseOk at *
  refine prefixRule old trivial ?_ trivial
  dsimp only
  intro hfin
  rw [s_fin sh] at hfin
  cases hfin

end TcpLayerCookieTrace
