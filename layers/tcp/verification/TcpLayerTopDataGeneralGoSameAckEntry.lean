import TcpLayerTopDataArriveQuietResidual

/-! # The SACK entry on a same ACK: `cong_sync` (`TcpLayerTopDataGeneralGoSameAckEntry`)

On an ACK at SND.UNA the ACK check's SACK step can enter fast recovery (RFC 6675
section 5: `IsLost(SND.UNA + 1)` on the scoreboard, `enter_sack_recovery`). The
record's reaction is then `lossSuffix`: the loss of the octet at SND.UNA, the
congestion record of the processed row's values, and `cwndReduced` when `reduced`.

* `same_ack_entry_cong_sync`: `RowMatchesInc.cong_sync` of the processed row for that
  log, in any of the six open states, for an arrival `duplicate` does not count (with
  text, with a `<FIN>`, with nothing in flight, or with another window). The row facts
  come from `same_ack_congestion`'s entry disjunct and `same_ack_entry_facts`, the new
  episode's budget against the log's outstanding segments from `RowRecovery.flight_cover`;
  the log side is `same_ack_cong_sync_third`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckEntry

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **`cong_sync` after the SACK entry on a same ACK** (RFC 6675 section 5, RFC 5681
section 4.3): the ACK check on the row `c` (any open state) returns `c2` whose recovery
state changed (`hentered`), the arrival is not one `duplicate` counts (`hnodup`, and
not an RFC 5681 duplicate ACK, `hisdup`), and the receive tail keeps the ACK check's
congestion and cold send state and SND.UNA and SND.MAX (`hcong`, `hcold`, `huna`,
`hmax`). Then the record's new log `inc.log ++ .received x m :: (ur ++ lossSuffix)`,
with the optional urgent report `ur`, keeps `cong_sync`. -/
theorem same_ack_entry_cong_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {t : Nat} {reduced : Bool} {ur : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hrec : TcpLayerTopRowRecovery.RowRecovery c inc)
    (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hseg : SegRel seg x.seg)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hnodup : ¬ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
      c.last_rx_ack_window = seg.window))
    (hisdup : isDuplicateAck inc.agreed inc.proto x = false)
    (hentered : c2.congestion.recovery ≠ c.congestion.recovery)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hcong : c'.congestion = c2.congestion) (hcold : c'.send_cold = c2.send_cold)
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hur : ur = [] ∨ ∃ tu n, ur = [Entry.report tu (.urgent n)]) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        (ur ++ TcpLayerTopDataGeneralGoReact.lossSuffix c c' t reduced))) := by
  have hft : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  -- the ACK check: the duplicate stage keeps the congestion values, then the SACK entry
  obtain ⟨_, lifted, _, same⟩ := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg
    (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  rw [same.mp hak] at lifted
  obtain ⟨cg, c3, hframe, hround, -, hnod, hentry, -⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion lwE env.sacked hlim env.cong
      env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim) env.state hgo
      lifted le_rfl
  obtain ⟨fmss, frec, frecov, fdup, -, -, -⟩ := hframe
  obtain ⟨hc3, -⟩ := hnod (fun _ _ => hnodup)
  have hr3 : c3.recovery = c.congestion.recovery := by rw [hc3, frecov]
  have hv3 : c3.recover = c.congestion.recover := by rw [hc3, frec]
  have hm3 : c3.mss = c.congestion.mss := by rw [hc3, fmss]
  have hd3 : c3.duplicate_acks = c.congestion.duplicate_acks := by rw [hc3, fdup]
  have hre3 : c3.round_end = cg.round_end := by rw [hc3]
  rcases hentry with ⟨hsame, -⟩ | ⟨r3, -, pre, sec, d, ece, run, hc2cong, hc2cold⟩
  · exact absurd (by rw [hsame, hr3]) hentered
  have pcong : r3.congestion = c3 := pre.2.2.2.1
  obtain ⟨enone, ecover, -, -, efast, emss, erec, -⟩ := id sec
  have hmss3 : r3.congestion.mss.val ≤ 65535 := by rw [pcong, hm3]; exact env.cong.1
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ :=
    TcpLayerTopDataGeneralGoAdvCongCc.same_ack_entry_facts hmss3 pre sec run hc2cong hc2cold
  -- the row was outside fast recovery, with no post-RTO recovery point
  have hnf : c.congestion.recovery ≠ .Fast := by
    rw [← hr3, ← pcong, enone]; intro h; cases h
  have hnoRto : rtoRecoveryPoint inc.agreed (entries inc.log) = none := by
    by_contra hne
    have h1 := hrec.rtoStrict hft (Nat.lt_of_lt_of_le hiu env.una_le_max) hne
    have h2 := ecover
    rw [pcong, hv3, pre.1] at h2
    omega
  -- the log after the arrival: nothing new acknowledged, no duplicate counted
  have hack_una : x.seg.header.ack = (sndState inc.agreed inc.proto).una :=
    hak.trans env.snd_una.symm
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x
    (TcpLayerTopDataGeneralGo.not_lt32_of_eq hack_una)
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  have hold : Fld.cong_sync.holds lwB lwE l nm c inc := hm.cong_sync
  dsimp only [Fld.holds] at hold
  obtain ⟨-, -, -, o4, o5, -⟩ := hold hft hestL
  have hdupL : dupAcks inc.agreed (entries inc.log ++ [Entry.received x m]) =
      dupAcks inc.agreed (entries inc.log) := by
    rw [TcpLayerTopDataProcSnd.dupAcks_snoc_rx, show proj (entries inc.log) = inc.proto from rfl,
      hnew, hisdup]
    rfl
  have hdupC : c'.congestion.duplicate_acks = c.congestion.duplicate_acks := by
    rw [hcong, k1, hd3]
  -- the new episode's budget against the log's outstanding segments
  have hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1 := by
    refine TcpLayerTopDataArriveQuietResidual.third_budget_of_gt_one (fun hgt => ?_)
    rw [hcold] at hgt ⊢
    obtain ⟨hpos, hb⟩ := k7 hgt
    have hissSome : (sndState inc.agreed (proj (entries inc.log))).iss.isSome = true := by
      change (sndState inc.agreed inc.proto).iss.isSome = true
      simp only [(TcpLayerTopDataGeneralGoAckSeq.snd_una_nxt hm hft
        (Nat.lt_of_lt_of_le hiu env.una_le_max)).1, Option.isSome_some]
    have hcov := TcpLayerTopDataArriveQuietResidual.flight_le_outstandingSegments
      (tr := entries inc.log) (u := c.send.una)
      hrec.flight_cover hft ⟨[], (List.append_nil _).symm⟩ hissSome env.snd_una env.snd_nxt le_rfl
      (by have := env.flight_le; omega) env.iss_le_una
    rw [TcpLayerTopDataArriveQuietResidual.outstandingSegments_snoc_received_at_una inc.agreed
      (entries inc.log) x m hack_una]
    exact Nat.le_trans hb (TcpProtoSpec.recovery_budget_le_of_segment_coverage hpos hcov)
  exact TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_third env hm hft hestL hiu hact
    hack hnew hnf hnoRto huna hmax hagreed hends (by rw [hcong, emss, pcong, hm3])
    (by rw [hcong]; exact efast) (by rw [hcong, erec, pre.2.1])
    ⟨by rw [hdupC, hdupL]; exact o4, by rw [hdupC, hdupL]; exact o5⟩
    (by rw [hcong, k2, hre3]; exact hround)
    (by rw [hcold]; exact k3) (by rw [hcold]; exact k4) (by rw [hcold]; exact k5)
    (by rw [hcold]; exact k6) hwin hlast hbudget hak hur

#print axioms same_ack_entry_cong_sync

end TcpLayerTopDataGeneralGoSameAckEntry
