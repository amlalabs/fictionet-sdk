import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.Base

/-!
# A seated cookie connection: the rules on congestion, ECN, loss, urgent data and sending

The seated log `tr ++ [R, S]` has no congestion record and no loss
entry; its one sent segment, the rebuilt <SYN,ACK>, carries no text, no FIN
and SYN, so it sends no new octet, is no bare ACK and needs no PSH or urgent
pointer. The connection is not established, and nothing follows the
<SYN,ACK> in this log.
-/

set_option autoImplicit false

namespace TcpLayerCookieTrace

open TcpProtoSpec

variable {Message : Type} {tr : List (Entry Message)} {r : Rx} {rm : RecvMore} {s : Tx}
  {sm : SendMore} {y : Rx}

theorem congestion_seat (lcfg : LocalConfig) (p : RtoProfile) (net : Network) (a : Agreed)
    (clean : ∀ e ∈ tr, ListenEntry e) (old : CongestionRecordsOk lcfg p net a tr) :
    CongestionRecordsOk lcfg p net a (tr ++ [Entry.received r rm, .sent s sm]) := by
  obtain ⟨old1, -, -, -⟩ := old
  refine ⟨prefixRule2 old1 trivial trivial, fun i t h => ?_, fun i x m h _ hrec => ?_,
    fun i t n h => ?_⟩
  · split2 h using clean
  · rw [inRecovery_false a _ (noCongestion_take2 clean r rm s sm i)] at hrec
    cases hrec
  · split2 h using clean

/-- No congestion record: the congestion-avoidance growth after any ACK is 0. -/
theorem caPerRtt_seat (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) :
    CaPerRttOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro i j s' n x m _ _ _ _ _
  dsimp only
  refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
  apply sum_map_zero
  intro k _
  cases hk : (tr ++ [Entry.received r rm, .sent s sm])[k]? with
  | none => rfl
  | some e =>
    cases e
    case congestion t c =>
      exact absurd (List.mem_of_getElem? hk)
        (fun hm => noCongestion_take2 clean r rm s sm (tr.length + 2) t c (by
          rw [List.take_of_length_le (by simp)]; exact hm))
    all_goals rfl

theorem cwndBound_seat (a : Agreed) (sh : Shape r s y) (old : CwndBoundOk a tr) :
    CwndBoundOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  unfold CwndBoundOk at *
  refine prefixRule2 old trivial ?_
  dsimp only
  intro _ hd
  exact absurd sh.s_data hd

theorem eceTimer_seat (p : RtoProfile) (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e)
    (sh : Shape r s y) :
    EceTimerOk p a (tr ++ [Entry.received r rm, .sent s sm]) := by
  refine ⟨fun i x m h _ hece => ?_, fun i x m h _ hece => ?_⟩
  · rcases get2 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp; rw [r_ece sh] at hece; cases hece
    · cases hp
  · rcases get2 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp; rw [r_ece sh] at hece; cases hece
    · cases hp

theorem ecnResponse_seat (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) (sh : Shape r s y) :
    EcnResponseOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro i x m pc h _ hece hest
  rcases get2 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
  · exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · cases hp; rw [r_ece sh] at hece; cases hece
  · cases hp

theorem cwndReduced_seat (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) (sh : Shape r s y) :
    CwndReducedOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  refine ⟨fun i t c pc h => ?_, fun i t h => ?_, fun i x m pc h _ hece hest => ?_, fun i t h => ?_⟩
  · split2 h using clean
  · split2 h using clean
  · rcases get2 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp; rw [r_ece sh] at hece; cases hece
    · cases hp
  · split2 h using clean

theorem lossRecovery_seat (a : Agreed) (rto : RtoProfile) (clean : ∀ e ∈ tr, ListenEntry e) :
    LossRecoveryOk a (tr ++ [Entry.received r rm, .sent s sm]) rto := by
  refine ⟨fun i t z h => ?_, ?_, fun i x m h hrep => ?_, fun i x m h hrep => ?_,
    fun i j s' n x m h hrep => ?_, fun i t z h => ?_, fun i s' n e r' h _ hloss => ?_⟩
  · split2 h using clean
  · unfold RecoveryRoundOk
    rw [List.all_eq_true]
    intro i _
    unfold recoveryRoundBound
    rw [lossEpisode_fst_none a _ (noLoss_take2 clean r rm s sm i)]
    split
    · rename_i heq; cases heq
    · rfl
  · rw [repairs_false a _ x (noLoss_take2 clean r rm s sm i)] at hrep; cases hrep
  · rw [repairs_false a _ x (noLoss_take2 clean r rm s sm i)] at hrep; cases hrep
  · rw [repairs_false a _ x (noLoss_take2 clean r rm s sm i)] at hrep; cases hrep
  · split2 h using clean
  · rw [lossEpisode_fst_none a _ (noLoss_take2 clean r rm s sm i)] at hloss; cases hloss

theorem closeReport_seat (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) (sh : Shape r s y) :
    CloseReportOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro i _
  refine ⟨fun x m h hreset => ?_, fun t c h _ => ?_⟩
  · rcases get2 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
    · exact absurd (listen_get clean hp) (by simp [ListenEntry])
    · cases hp; rw [sh.r_taken] at hreset; cases hreset
    · cases hp
  · split2 h using clean

theorem urgentReport_seat (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) (sh : Shape r s y) :
    UrgentReportOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro i x m h hend _
  dsimp only
  intro hph
  rcases get2 h with ⟨_, hp⟩ | ⟨rfl, hp⟩ | ⟨_, hp⟩
  · exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · cases hp
    rw [take2_a, proj_listen clean, List.nil_append, phase_r a sh] at hph
    cases hph
  · cases hp

theorem sendUrgent_seat (a : Agreed) (sh : Shape r s y) (old : SendUrgentOk a tr) :
    SendUrgentOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  unfold SendUrgentOk at *
  refine prefixRule2 old trivial ?_
  dsimp only
  intro _ hsyn
  rw [s_syn sh] at hsyn
  cases hsyn

theorem windowUpdate_seat (a : Agreed) (clean : ∀ e ∈ tr, ListenEntry e) (sh : Shape r s y) :
    WindowUpdateBackedOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  intro i x m h
  rcases get2 h with ⟨_, hp⟩ | ⟨_, hp⟩ | ⟨_, hp⟩
  · exact absurd (listen_get clean hp) (by simp [ListenEntry])
  · cases hp
  · cases hp
    dsimp only
    intro hbare
    rw [bareAck_syn _ _ (s_syn sh)] at hbare
    cases hbare

theorem push_seat (cfg : EndpointConfig) (a : Agreed) (sh : Shape r s y) (old : PushOk cfg a tr) :
    PushOk cfg a (tr ++ [Entry.received r rm, .sent s sm]) := by
  unfold PushOk at *
  intro hpf
  refine prefixRule2 (old hpf) trivial ?_
  dsimp only
  intro hpos
  rw [newOctets_noData _ _ sh.s_data] at hpos
  exact absurd hpos (Nat.lt_irrefl 0)

theorem sendData_seat (a : Agreed) (sh : Shape r s y) (old : SendDataOk a tr) :
    SendDataOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  unfold SendDataOk at *
  refine prefixRule2 old trivial ?_
  dsimp only
  intro _ i hi
  rw [sh.s_data] at hi
  exact absurd hi (Nat.not_lt_zero i)

theorem finAfterClose_seat (a : Agreed) (sh : Shape r s y) (old : FinAfterCloseOk a tr) :
    FinAfterCloseOk a (tr ++ [Entry.received r rm, .sent s sm]) := by
  unfold FinAfterCloseOk at *
  refine prefixRule2 old trivial ?_
  dsimp only
  intro hfin
  rw [s_fin sh] at hfin
  cases hfin

end TcpLayerCookieTrace
