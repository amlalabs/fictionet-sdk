import TcpLayerTopDataGeneralGoAdvCongRecovery
import TcpLayerTopHandshakeSynSentEstFields
import TcpLayerTopRowRecovery

/-! # The congestion state of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoCong`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing".
RFC 5681 section 3.1: the connection starts with no duplicate ACK counted and
outside recovery; RFC 6675 section 5.1: a post-RTO RecoveryPoint clears once
SND.UNA reaches it.

In SYN-RECEIVED nothing but our SYN,ACK has been sent (SND.MAX <= ISS + 1,
`RowReads.synrecv_max`), so the ACK that establishes the connection covers
everything sent: SND.UNA = SND.MAX = ISS + 1 after it. What `cong_sync` needs
of the row before that ACK is `SynRecvFresh`:

* no `lossDetected` entry on the log (`no_loss`), and no congestion entry
  (`no_congestion`);
* the congestion SMSS is the effective send MSS (`mss_eq`): `agree`
  (`arrive.rs`, the SYN of the peer) and `accept_syn` open the congestion
  state with the send MSS, and the two later writes in SYN-RECEIVED lower both
  together (`path_mtu`, `icmp.rs`; `crossing_syn_ack`, `arrive.rs`, the
  Timestamps of a crossed SYN,ACK);
* no fast recovery (`not_fast`), no duplicate ACK counted (`dup_zero`) and no
  previous loss window (`prev_loss_zero`): in SYN-RECEIVED an ACK at or below
  SND.UNA is answered with a reset (`arrive_ack_with`), so `duplicate` never
  runs, and only fast recovery opens a previous loss window.

The post-RTO RecoveryPoint (an RTO of our SYN or SYN,ACK) is ISS + 1 or none:
that follows from `RowRecovery.rto_sync` with SND.UNA = ISS and
SND.MAX <= ISS + 1 (`synRecv_rtoRecoveryPoint`).

What the ACK stage leaves of the congestion state is named in
`SynRecvGoCongNative`: SMSS and the previous loss window kept, no duplicate
ACK counted and no fast recovery.

* `synRecv_go_cong_sync`: `RowMatchesInc.cong_sync` of the processed row
  against the record's new last log
  `procInc inc (.received x m :: (headEs t optRtt optUrg ++ [.congestion t cv]))`,
  `cv` the processed row's congestion state, the shape of the advancing ACK's
  log (`TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_full`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvGoCong

open TcpLayerTopFrame (Fld rowMatchesInc_field)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoAdvCong (headEs Quiet3 headEs_quiet3)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A SYN-RECEIVED row before the ACK of our SYN,ACK: no loss or congestion
entry on the log, the congestion SMSS the send MSS, no fast recovery, no
duplicate ACK counted and no previous loss window. -/
structure SynRecvFresh (row : conn.Conn Bf Rn) (inc : Inc Msg) : Prop where
  no_loss : ∀ e ∈ entries inc.log, ∀ t y, e ≠ Entry.lossDetected t y
  no_congestion : congestionNow (entries inc.log) = none
  mss_eq : row.congestion.mss = row.agreed.send_mss
  not_fast : row.congestion.recovery ≠ .Fast
  dup_zero : row.congestion.duplicate_acks = 0#u64
  prev_loss_zero : row.send_cold.prev_loss_end = 0#u64

/-- What the ACK stage of the processed SYN-RECEIVED row leaves of the
congestion state of the old row `c`. -/
structure SynRecvGoCongNative (c c' : conn.Conn Bf Rn) : Prop where
  mss : c'.congestion.mss = c.congestion.mss
  dup_zero : c'.congestion.duplicate_acks = 0#u64
  not_fast : c'.congestion.recovery ≠ .Fast
  prev_loss : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end

/-- The post-RTO RecoveryPoint of a SYN-RECEIVED row before the ACK of our
SYN,ACK is ISS + 1 (`RowRecovery.rto_sync`: SND.UNA = ISS <= `recover` and
`recover` + 1 <= SND.MAX <= ISS + 1). -/
theorem synRecv_rtoRecoveryPoint {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hrec : TcpLayerTopRowRecovery.RowRecovery c inc) (hst : c.state = .SynReceived)
    (hsent : c.send.iss.val < c.send.max.val) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (hui : c.send.una = c.send.iss) :
    ∀ rp, rtoRecoveryPoint inc.agreed (entries inc.log) = some rp →
      rp = UInt32.ofNat (c.send.iss.val + 1) := by
  intro rp hrp
  have h4t : HasFourTuple c.state := by rw [hst]; trivial
  obtain ⟨hrp', hle, hle2⟩ := hrec.rto_sync h4t hsent rp hrp
  rw [hui] at hle
  have : c.congestion.recover.val = c.send.iss.val := by omega
  rw [hrp', this]

/-- **`cong_sync` of the processed SYN-RECEIVED row** (RFC 5681 section 3.1,
RFC 6675 section 5.1). The ACK covers our SYN,ACK, everything sent: no
duplicate ACK is counted, no recovery latched, no loss episode or previous
loss window on the log, and the post-RTO RecoveryPoint (ISS + 1, if any) is
reached. The SMSS is the send MSS the old row's `agreed_sync` bounds; the
congestion record is the processed row's state. `hm`, `hrec` and `fresh` are
the old row's; `hk_*`, `hagreed` and `hends` are `SynRecvGoKeep`'s; `nat` is
the ACK stage's. -/
theorem synRecv_go_cong_sync
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hrec : TcpLayerTopRowRecovery.RowRecovery c inc)
    (hst : c.state = .SynReceived) (fresh : SynRecvFresh c inc)
    (hui : c.send.una = c.send.iss) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = true)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hk_una : c.send.una.val < c'.send.una.val) (hk_le : c'.send.una.val ≤ c'.send.max.val)
    (hk_max : c'.send.max = c.send.max) (hagreed : c'.agreed = c.agreed)
    (hends : c'.ends = c.ends)
    (nat : SynRecvGoCongNative c c')
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
          c'.congestion.mss.val⟩]))) := by
  dsimp only [Fld.holds]
  intro _ _
  obtain ⟨hdupE, hrecE, hlossE0, hrtoE0⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.adv_head_observers inc x m t optRtt optUrg
      ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ hnew
  set cv : CongestionVars := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
    c'.congestion.mss.val⟩
  set tr := entries inc.log with htr
  set hs : List (Entry Msg) := headEs t optRtt optUrg
  -- SND.UNA = SND.MAX = ISS + 1 after the ACK
  have hiss_lt : c.send.iss.val < c.send.max.val := by
    have := congrArg UScalar.val hui
    have := congrArg UScalar.val hk_max
    omega
  have hu1 : c'.send.una.val = c.send.iss.val + 1 := by
    have := congrArg UScalar.val hui
    have := congrArg UScalar.val hk_max
    omega
  have hum : c'.send.una.val = c'.send.max.val := by
    have := congrArg UScalar.val hk_max
    omega
  have hent : entries (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).log =
      (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] := by
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries, htr]; simp
  have hagr : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).agreed =
      inc.agreed := rfl
  have hq3 : ∀ e ∈ hs ++ [Entry.congestion t cv], Quiet3 e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_quiet3 t optRtt optUrg e he).1
    · rw [List.mem_singleton] at he; exact Or.inr (Or.inr ⟨t, cv, he⟩)
  have hprojE : proj (hs ++ [Entry.congestion t cv]) = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases hq3 e he with ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hproto : (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))).proto =
      inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, hprojE, List.append_nil]
  -- no loss entry before or after the ACK
  have hnoloss1 : ∀ e ∈ tr ++ [Entry.received x m], ∀ ti y, e ≠ Entry.lossDetected ti y := by
    intro e he ti y
    rcases List.mem_append.mp he with he | he
    · exact fresh.no_loss e he ti y
    · rw [List.mem_singleton] at he; subst he; intro h; cases h
  have hnoloss' : ∀ e ∈ (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv],
      ∀ ti y, e ≠ Entry.lossDetected ti y := by
    intro e he ti y
    rw [show (tr ++ Entry.received x m :: hs) ++ [Entry.congestion t cv] =
      (tr ++ [Entry.received x m]) ++ (hs ++ [Entry.congestion t cv]) by simp] at he
    rcases List.mem_append.mp he with he | he
    · exact hnoloss1 e he ti y
    · rcases hq3 e he with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> (subst h; intro h'; cases h')
  have hle1 := TcpLayerTopHandshakeSynSentEstFields.lossEpisode_none_none inc.agreed _ hnoloss1
  have hlossE : lossEpisode inc.agreed ((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv]) = (none, none) := by
    rw [hlossE0, hle1]
  have hlossE1 : (lossEpisode inc.agreed ((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv])).1 = none := by
    rw [hlossE]
  -- the post-RTO recovery point clears
  have hrp := synRecv_rtoRecoveryPoint hrec hst hiss_lt hmax1 hui
  have hrp1 : rtoRecoveryPoint inc.agreed (tr ++ [Entry.received x m]) = none := by
    apply TcpLayerTopHandshakeSynSentEstFields.rtoRecoveryPoint_snoc_received_none
    intro rp h0
    have hp : proj (tr ++ [Entry.received x m]) = inc.proto ++ [.received x] := by
      rw [TcpLayerTopDataRfc.proj_append]; rfl
    have hproj : proj tr = inc.proto := rfl
    simp only [hp, huna', hrp rp h0, hu1, hproj, hnew, Bool.true_and,
      TcpLayerTopHandshakeSynSentEstLog.le32_self]
  have hrpE : rtoRecoveryPoint inc.agreed ((tr ++ Entry.received x m :: hs) ++
      [Entry.congestion t cv]) = none := by
    rw [hrtoE0, hrp1]
  -- the old row's send MSS bound
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hagr_old := (rowMatchesInc_field hm .agreed_sync)
  simp only [Fld.holds] at hagr_old
  have hsm := (hagr_old hft (by rw [hst]; intro h; cases h)).1
  have hmss' : c'.congestion.mss = c'.agreed.send_mss := by
    rw [nat.mss, fresh.mss_eq, hagreed]
  have hrxs : (rxs (inc.proto ++ [.received x])).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  have hrc : rowCongestionHistory c'
      (procInc inc (Entry.received x m :: (hs ++ [Entry.congestion t cv]))) := by
    refine ⟨?_, ?_, ?_⟩
    · unfold rowPreviousLoss
      rw [hagr, hent, hlossE]
      show c'.send_cold.prev_loss_end = 0#u64
      rw [nat.prev_loss, fresh.prev_loss_zero]
    · dsimp only [rowAvoidanceHistory]
      intro _ _ _ _ _ _ y hy hlt
      rw [hum] at hy
      exact absurd (Nat.lt_of_le_of_lt hy hlt) (Nat.lt_irrefl _)
    · dsimp only [rowRepairHistory]
      intro i x0 _ _ _ hrep
      exfalso
      rw [hagr, hent] at hrep
      unfold repairs at hrep
      rw [TcpLayerTopHandshakeSynSentEstFields.lossEpisode_none_none _ _
        (fun e he => hnoloss' e (List.mem_of_mem_take he))] at hrep
      cases hrep
  rw [hent, hproto, hagr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hrc⟩
  · exact ⟨cv, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion _ _ _, rfl, rfl, rfl⟩
  · exact Nat.le_of_eq (by rw [hmss'])
  · rw [hmss', hagreed, hends]; exact hsm
  · rw [hdupE, nat.dup_zero]; exact Iff.rfl
  · intro _; rw [hdupE, nat.dup_zero]; rfl
  · rw [hrecE, hlossE1]
    constructor
    · intro h; exact absurd h nat.not_fast
    · intro h; simp at h
  · rw [hrecE]; intro h; cases h
  · rw [hlossE1]; intro ep h; cases h
  · rw [hrpE]
    exact ⟨fun hne => absurd rfl hne, fun rp h => by cases h⟩
  · rw [hwin, hrxs]; simp
  · intro r hr
    rw [hrxs] at hr
    simp at hr
    subst hr; exact hlast

#print axioms synRecv_rtoRecoveryPoint
#print axioms synRecv_go_cong_sync

end TcpLayerTopHandshakeSynRecvGoCong
