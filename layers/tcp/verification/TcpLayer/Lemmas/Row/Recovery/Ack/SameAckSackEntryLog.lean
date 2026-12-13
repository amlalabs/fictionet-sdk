import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.General.Go.React.Inputs.AdvReactionOkOpenAll
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Row.Recovery.Ack.AdvEnterSyncs
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Recovery.RetransOriginSyncSame
import TcpLayer.Lemmas.Row.Recovery.RtoSyncReceived
import TcpLayer.Lemmas.Row.Recovery.TimeoutsOfPartialEpisode
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowRecoveryAck

open TcpLayerTopRowRecovery

/-- A processed row in fast recovery needs a loss detection in its receive
reactions when the log had no episode immediately after the receive. -/
theorem lossDetected_of_fast_after_receive {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc') (four : HasFourTuple row.state)
    (establishedRow : established inc'.agreed inc'.proto = true)
    (fast : row.congestion.recovery = .Fast)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (noEpisode : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none) :
    ∃ t y, Entry.lossDetected t y ∈ es := by
  obtain ⟨_, _, _, _, _, fastSync, inRecoveryEpisode, _⟩ := matched.cong_sync four establishedRow
  have finalOpen := (fastSync.mp fast).elim inRecoveryEpisode id
  by_contra missing
  have kept := lossEpisode_none_append inc.agreed (entries inc.log ++ [.received x m]) es
    noEpisode (fun e member t y equal => missing ⟨t, y, equal ▸ member⟩)
  have finalLog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  rw [agreed, finalLog, kept] at finalOpen
  cases finalOpen

/-- **A recovery entry on an arrival that acknowledges nothing new**: the third
duplicate ACK passing the fast retransmit entry test (RFC 5681 section 3.2, RFC
6582 section 3.2 step 1), or a SACK loss entry, a loss detection among the
reactions with no episode open after the arrival (RFC 6675 section 5, native
`enter_sack_recovery`, which needs `recover` below SND.UNA). Native `recover`
becomes SND.MAX - 1 (`duplicate` with `Resend::First`, `enter_sack_recovery`),
which is NewReno's end at SND.MAX. The Limited Transmit clause holds vacuously:
the third duplicate or the open episode. -/
theorem enter_syncs {Bf Rn : Type} {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (h : RowRecovery row inc)
    (four' : HasFourTuple row'.state → HasFourTuple row.state)
    (hiss : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true)
    (hu : (sndState inc.agreed (proj (entries inc.log))).una = UInt32.ofNat row.send.una.val)
    (hu' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una =
      UInt32.ofNat row'.send.una.val)
    (hnxt : (sndState inc.agreed (proj (entries inc.log))).nxt = UInt32.ofNat row.send.max.val)
    (hiss' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).iss.isSome = true)
    (hnxt' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).nxt =
      UInt32.ofNat row.send.max.val)
    (hack : acksNew inc.agreed (proj (entries inc.log)) x = false)
    (entry : entersFastRecovery inc.agreed (entries inc.log) x = true ∨
      ((lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none ∧
        (∃ t y, Entry.lossDetected t y ∈ es) ∧
        row.congestion.recover.val < row.send.una.val))
    (una : row'.send.una = row.send.una) (una_le : row.send.una.val ≤ row.send.max.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826)
    (iss : row'.send.iss = row.send.iss) (smax : row'.send.max = row.send.max)
    (recover : row'.congestion.recover.val + 1 = row.send.max.val)
    (zw : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = true →
      row'.retrans.retry_since.val = x.t ∧ row'.retrans.retransmissions.val = 0)
    (same : (x.seg.header.flags.ack && x.d.action == .process &&
        (zeroWindowRegime inc.agreed (proj (entries inc.log)) ||
          zeroWindowRegime inc.agreed (proj (entries inc.log) ++ [.received x]))) = false →
      row'.retrans.retry_since = row.retrans.retry_since ∧
        row'.retrans.retransmissions = row.retrans.retransmissions)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es)
    (react : ∀ e ∈ es, Reaction e) :
    (HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      (∀ e, newRenoRecoveryEnd inc'.agreed (entries inc'.log) = some e →
        e = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        (row'.congestion.recover.val + 1 ≤ row'.send.max.val ∨
          (row'.send.una.val = row'.send.max.val ∧ row'.congestion.recover.val = row'.send.una.val ∧
            row'.congestion.recovery ≠ .Fast))) ∧
      (newRenoRecoveryEnd inc'.agreed (entries inc'.log) = none →
        row'.congestion.recover.val + 1 < row'.send.una.val)) ∧
    (HasFourTuple row'.state → established inc'.agreed inc'.proto = true →
      (lossEpisode inc'.agreed (entries inc'.log)).1 = none →
      dupAcks inc'.agreed (entries inc'.log) < 3 →
      limitedSent inc'.agreed (entries inc'.log) ≤ row'.send_cold.limited_sent.val) ∧
    (HasFourTuple row'.state → row'.send.una.val < row'.send.max.val →
      earliestRtoPosition inc'.agreed (entries inc'.log) = some (UInt32.ofNat row'.send.una.val) ∧
      ordinaryRtoStallSince inc'.agreed (entries inc'.log) (UInt32.ofNat row'.send.una.val) =
        some row'.retrans.retry_since.val ∧
      row'.retrans.retransmissions.val =
        min (retransmissionTimeouts inc'.agreed (entries inc'.log)
          (UInt32.ofNat row'.send.una.val)) U8.max) ∧
    (HasFourTuple row'.state → row'.send.iss.val < row'.send.max.val →
      ∀ rp, rtoRecoveryPoint inc'.agreed (entries inc'.log) = some rp →
        rp = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        row'.send.una.val ≤ row'.congestion.recover.val ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val) := by
  have hlog : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [log]; simp
  have mono : row.send.una.val ≤ row'.send.una.val := by rw [una]
  have una_le' : row'.send.una.val ≤ row.send.max.val := by rw [una]; exact una_le
  have hmidNxt : (sndState inc.agreed (proj (entries inc.log ++ [.received x m]))).nxt =
      UInt32.ofNat row.send.max.val := by
    rw [proj_snoc_received]; exact hnxt'
  -- NewReno's end is at SND.MAX after the step
  have hend : newRenoRecoveryEnd inc'.agreed (entries inc'.log) =
      some (UInt32.ofNat row.send.max.val) := by
    rw [agreed, hlog]
    rcases entry with henter | ⟨hnone, hl, _⟩
    · have hmid : newRenoRecoveryEnd inc.agreed (entries inc.log ++ [.received x m]) =
          some (sndState inc.agreed (proj (entries inc.log ++ [.received x m]))).nxt := by
        rw [hmidNxt, newRenoRecoveryEnd_snoc_received, hack, ← hnxt]
        have hc : ((newRenoRecoveryEnd inc.agreed (entries inc.log)).isNone &&
            (lossEpisode inc.agreed (entries inc.log)).1.isNone &&
            isDuplicateAck inc.agreed (proj (entries inc.log)) x &&
            decide (dupAcks inc.agreed (entries inc.log) = 2)) = true := by
          simp only [entersFastRecovery, Bool.and_eq_true] at henter
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := henter
          simp only [Bool.and_eq_true]
          exact ⟨⟨⟨h4, h3⟩, h1⟩, h2⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ite_eq_left_of_eq_true _ _ (eq_true hc)]
      rw [newRenoRecoveryEnd_append_reaction_atNxt _ _ es react hmid, hmidNxt]
    · rw [newRenoRecoveryEnd_append_reaction_loss _ _ es react hnone hl, hmidNxt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- NewReno's recovery end moved to SND.MAX with `recover`
    exact newreno_sync_received h four' hu hu' hnxt hnxt' mono una_le' flight iss smax
      (Or.inr ⟨recover, hend⟩) (fun _ _ _ _ => recover) (fun _ _ => recover) (fun _ _ => Or.inr recover)
      agreed log react
  · -- Limited Transmit: the third duplicate or the open episode
    intro _ _ hep hdup
    exfalso
    rcases entry with henter | ⟨_, hl, _⟩
    · simp only [entersFastRecovery, Bool.and_eq_true, decide_eq_true_eq] at henter
      obtain ⟨⟨⟨hd, h2⟩, _⟩, _⟩ := henter
      rw [agreed, hlog, append_reaction_of_snoc _ (dupAcks_snoc_reaction inc.agreed) _ _ react,
        dupAcks_snoc_received, hack, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true), ite_eq_left_of_eq_true _ _ (eq_true hd), h2] at hdup
      omega
    · have hs := lossEpisode_isSome_of_lossDetected inc.agreed
        (entries inc.log ++ [.received x m]) es react hl
      rw [← hlog, ← agreed, hep] at hs
      cases hs
  · -- the RTO origin is kept (or restarts under a zero window)
    intro hf hlt
    rw [smax, una] at hlt
    rw [una] at hu'
    exact retrans_origin_sync_same h four' hlt
      (earliest_of_snd hiss hu hnxt hlt (by omega))
      (earliest_of_snd hiss' hu' hnxt' hlt (by omega)) una zw same agreed log react hf
  · -- the post-RTO RecoveryPoint: none stands at an entry
    intro hf hsyn
    have hsyn0 : row.send.iss.val < row.send.max.val := by rw [← iss, ← smax]; exact hsyn
    have hguard : row.congestion.recover.val < row.send.una.val := by
      rcases entry with henter | ⟨_, _, hg⟩
      · have := guard_of_enter h (four' hf) hsyn0 henter
        omega
      · exact hg
    refine rto_sync_received h four' hu hu' mono una_le' flight iss smax ?_ agreed log react hf hsyn
    intro hrp
    exfalso
    cases hr0 : rtoRecoveryPoint inc.agreed (entries inc.log) with
    | none => exact hrp hr0
    | some rp =>
      have := (h.rto_sync (four' hf) hsyn0 rp hr0).2.1
      omega

/-- **No loss episode is open on a row outside fast recovery.** Once the
connection is established, `cong_sync` reads fast recovery as an open episode
(or NewReno recovery); before it, the log has no loss episode
(`lossEpisode_none_before_establishment`: a FIN-WAIT-1 or CLOSING row whose SYN
is not yet acknowledged). -/
theorem noEp_of_cong {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {lcfg : LocalConfig} {p : RtoProfile} {net : Network}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hf : HasFourTuple row.state)
    (records : CongestionRecordsOk lcfg p net inc.agreed (entries inc.log))
    (notFast : established inc.agreed inc.proto = true → row.congestion.recovery ≠ .Fast) :
    (lossEpisode inc.agreed (entries inc.log)).1 = none := by
  cases hest : established inc.agreed inc.proto with
  | true =>
    obtain ⟨-, -, -, -, -, o6, -⟩ := hm.cong_sync hf hest
    cases hl : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some ep =>
      exact absurd (o6.mpr (Or.inr (by rw [hl]; rfl))) (notFast hest)
  | false =>
    exact TcpLayerTopDataGeneralGoReactInputs.lossEpisode_none_before_establishment records hest
      hm.no_pending_obl

/-- On a same or old ACK, a SACK entry starts from an empty episode and
opens one through the receive's loss detection. -/
theorem same_ack_sack_entry_log {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg}
    {lcfg : LocalConfig} {p : RtoProfile} {net : Network}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.state)
    (records : CongestionRecordsOk lcfg p net inc.agreed (entries inc.log))
    (matchedAfter : RowMatchesInc deviceMtu lwB lwE l' nm' row' inc') (fourAfter : HasFourTuple row'.state)
    (establishedAfter : established inc'.agreed inc'.proto = true)
    (idle : row.congestion.recovery = .None) (fast : row'.congestion.recovery = .Fast)
    (sameAck : acksNew inc.agreed inc.proto x = false)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .received x m :: es) :
    (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none ∧
    (∃ t y, Entry.lossDetected t y ∈ es) := by
  have before : (lossEpisode inc.agreed (entries inc.log)).1 = none :=
    noEp_of_cong matched four records (fun _ entered => by rw [idle] at entered; cases entered)
  have received : (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1 = none := by
    rw [lossEpisode_fst_snoc_received_old _ _ _ _ sameAck]
    exact before
  exact ⟨received, lossDetected_of_fast_after_receive matchedAfter fourAfter establishedAfter
    fast agreed log received⟩

#print axioms same_ack_sack_entry_log

/-- **The episode stays open on a partial ACK** (`loss_of_open`'s `hopen`): an
established row in an open episode, with the new SND.UNA at or below `recover`,
the episode's recover point less one (`cong_sync`). -/
theorem hopen_of_partial {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hf : HasFourTuple row.state)
    (hest : established inc.agreed inc.proto = true)
    (hep : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true)
    (hu' : (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una =
      UInt32.ofNat row'.send.una.val)
    (mono : row.send.una.val ≤ row'.send.una.val)
    (hpart : row'.send.una.val ≤ row.congestion.recover.val)
    (flight : row.send.max.val - row.send.una.val ≤ 1073741826) :
    (lossEpisode inc.agreed (entries inc.log ++ [.received x m])).1.isSome = true := by
  obtain ⟨ep, hep'⟩ := Option.isSome_iff_exists.mp hep
  obtain ⟨-, -, -, -, -, -, -, o8, -⟩ := hm.cong_sync hf hest
  obtain ⟨hrec, -, -, h2, -⟩ := o8 ep hep'
  rw [lossEpisode_open_of_partial inc.agreed (entries inc.log) x m hep' (by
    rw [hu', hrec]
    exact TcpLayerTopDataProcPos.le32_ofNat_false (by omega) (by omega))]
  rfl

end TcpLayerTopRowRecoveryAck
