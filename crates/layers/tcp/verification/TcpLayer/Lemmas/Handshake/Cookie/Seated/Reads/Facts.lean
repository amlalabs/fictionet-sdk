import TcpLayer.Lemmas.Handshake.Cookie.Seated.Accepted
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Opening
import TcpLayer.Lemmas.Handshake.Conn.Ops.AcceptSynFullSpec
import TcpLayer.Lemmas.Dispatch.AcceptSynZero
import TcpLayer.Lemmas.Handshake.Cookie.Seated.SendMssPos
import TcpLayer.Lemmas.Cookie.Advertised
import TcpLayer.Effect.Conn.ChallengeLimitDefault

/-!
# The seated cookie row's fields the row reads read

`SeatedFacts c` names the fields of the seated row (`cookieSynAckSent
seatedRow sent`, before the confirming <ACK> is taken) that the
`RowReads` clauses read: SYN-RECEIVED, ISS seated (`isn = Seated`) with
SND.UNA = ISS and SND.MAX = ISS + 1, the cold send fields `start_sending`
clears (`SendCold::EMPTY`: no awaited crossing, `first_syn_ack = Gone`, no
previous loss window), no probe, no ECN, the congestion state `accept_syn`
opens with a positive SMSS, `recover` at the ISS (`seat_iss`).

The SMSS is positive because the cookie's MSS is one of the four table
values (`Cookie.mssTable`, all positive) and the rebuilt <SYN> carries no
Timestamps (`accept_syn_zero`: only a zero MSS, or one of at most 12 with
Timestamps, agrees a zero send MSS).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}

/-- The fields of the seated row that the row reads read. -/
structure SeatedFacts (c : conn.Conn Bf Rn) : Prop where
  state : c.state = .SynReceived
  una : c.send.una = c.send.iss
  max : c.send.max.val = c.send.iss.val + 1
  isn : c.isn = .Seated
  sendFin : c.send.fin = .None
  recvFin : c.recv.fin = false
  probeSeen : c.retrans.probe_seen = false
  probeAt : c.retrans.probe_at = seq.FAR
  probeAnswered : c.probe_answered = .No
  probes : c.probes_unanswered = 0#u8
  firstSynAck : c.send_cold.first_syn_ack = .Gone
  crossing : c.incarnation.send_cold.crossing ≠ .Awaited
  prevLoss : c.send_cold.prev_loss_end = 0#u64
  timerHold : c.ecn.timer_hold = false
  eceOwed : c.ecn.ece_owed = false
  ecn : c.agreed.ecn = .Off
  timerAck : c.timers.ack = seq.FAR
  timerPersist : c.timers.persist = seq.FAR
  timerRetransmit : c.timers.retransmit = core.num.U64.saturating_add c.now (TcpEffect.rtoMs c)
  rto : c.rtt.rto.val = 1000
  recovery : c.congestion.recovery = .None
  congMss : c.congestion.mss = c.agreed.send_mss
  cwnd : c.congestion.cwnd.val = initialWindow c.congestion.mss.val
  ssthresh : c.congestion.ssthresh.val = 65535 * 2 ^ 14
  mssLe : c.congestion.mss.val ≤ c.agreed.receive_mss.val
  receiveMssLt : c.agreed.receive_mss.val < 65536
  mssPos : 0 < c.congestion.mss.val
  earlyFin : c.recv_cold.early_fin = seq.FAR
  recover : c.congestion.recover = c.send.iss
  scaling : c.agreed.scaling = .Off
  sendShift : c.agreed.send_shift.val = 0
  challengeWindow : c.challenge.window_ms.val ≤ c.now.val
  challengeCount : c.challenge.count = 0#u32
  fromTw : c.reopen.from_tw = false

/-- Every MSS a cookie can carry is positive. -/
theorem mssTable_pos (v : IpVersion) (i : Nat) (hi : i < 4) : 0 < (Cookie.mssTable v).getD i 0 := by
  match i, hi with
  | 0, _ => cases v <;> decide
  | 1, _ => cases v <;> decide
  | 2, _ => cases v <;> decide
  | 3, _ => cases v <;> decide
  | n + 4, h => exact absurd h (by omega)

/-- The MSS a confirmation confirms is positive. -/
theorem confirms_pos {tag : Cookie.Tag} {net : Network} {t : Nat} {x : Segment} {m : Nat}
    {irs : UInt32} (h : Cookie.confirms tag net t x = some (m, irs)) : 0 < m := by
  unfold Cookie.confirms at h
  dsimp only at h
  split at h
  · split at h
    · cases h
      exact mssTable_pos _ _ (Nat.mod_lt _ (by decide))
    · split at h
      · cases h
        exact mssTable_pos _ _ (Nat.mod_lt _ (by decide))
      · cases h
  · cases h

section
variable {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32} {s0 : Tcp M Bf Rn Rw Ow}
  {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {at_ : Usize} {row : conn.Conn Bf Rn} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends}
  {peerMss : U16} {peerIsn : U32} {accepted : conn.Conn Bf Rn} {ackOwed : Bool} {seatedRow : conn.Conn Bf Rn}
  {sent : U64} {nm : Nat} {inc : Inc Msg} {net : Network} {tag : Cookie.Tag} {localMss : Nat}
  {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore} {s : Tx} {sm : SendMore} {y : Rx}

/-- The accepted row has the cold send fields `start_sending` clears. -/
theorem Run.acceptedCold
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    accepted.send_cold = conn.SendCold.EMPTY := by
  obtain ⟨c', ⟨hrun, -⟩, -, hcold, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) { row with now := eff } (some peerMss)
      none fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends eff deviceMtu
  obtain rfl := Library.ok_inj (hrun.symm.trans run.accept)
  exact hcold

/-- The accepted row agrees a positive send MSS. -/
theorem Run.sendMssNeZero
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    accepted.agreed.send_mss ≠ 0#u64 := by
  intro zero
  exact accept_syn_with_mtu_ne_zero_unstamped mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst _ _ _ _ _ _ _ _ _ run.accept rfl
    (TcpLayerCookieAdvertised.deviceMss_pos ends.network deviceMtu run.range) zero

/-- The accepted row has ECN off: the rebuilt <SYN> carries no CWR. -/
theorem Run.ecnOff
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    accepted.agreed.ecn = .Off := by
  cases h : accepted.agreed.ecn with
  | Off => rfl
  | On =>
    obtain ⟨-, cwr⟩ := run.acceptedFacts.ecn h
    rw [TcpLayerArrive.has_cwr] at cwr
    have hv : (TcpEffect.rebuiltSynSeg sg peerIsn).flags = arrive.SYN := rfl
    rw [hv] at cwr
    simp [arrive.SYN_eq] at cwr
    exact absurd cwr (by decide)

/-- The seated row's fields. -/
theorem Run.seatedFacts
    (run : Run mem laws config key cookieKey deviceMtu s0 cs l at_ row eff sg ends peerMss peerIsn accepted ackOwed
      seatedRow sent) :
    SeatedFacts (TcpEffect.cookieSynAckSent seatedRow sent eff) := by
  obtain ⟨start, -, hsent, hc⟩ := run.closed
  rw [hc]
  have facts := run.rowFacts
  have acc := run.acceptedFacts
  have cold := run.acceptedCold
  obtain ⟨-, timerPersist, -, timerAck, -, -, -, -, -, fromTw, -⟩ := facts.timers
  have mssNe := run.sendMssNeZero
  have mssLe : accepted.agreed.send_mss.val ≤ accepted.agreed.receive_mss.val := by
    have h := acc.sendMss
    rw [acc.receiveMss]
    rcases hs : accepted.agreed.stamps with _ | _ <;> simp only [hs] at h <;> omega
  have mssPos : 0 < accepted.agreed.send_mss.val := by
    rcases Nat.eq_zero_or_pos accepted.agreed.send_mss.val with h0 | h0
    · exact absurd (UScalar.eq_of_val_eq (by rw [h0]; rfl)) mssNe
    · exact h0
  exact
    { state := facts.state
      una := rfl
      max := hsent
      isn := rfl
      sendFin := acc.fin
      recvFin := acc.rfin
      probeSeen := acc.probeSeen
      probeAt := acc.probeAt
      probeAnswered := acc.probeAnswered
      probes := acc.probes
      firstSynAck := by
        change accepted.send_cold.first_syn_ack = .Gone
        rw [cold]; simp [conn.SendCold.EMPTY_eq]
      crossing := by
        change accepted.send_cold.crossing ≠ .Awaited
        rw [cold]; simp [conn.SendCold.EMPTY_eq]
      prevLoss := by
        change accepted.send_cold.prev_loss_end = 0#u64
        rw [cold]; simp [conn.SendCold.EMPTY_eq]
      timerHold := facts.ecnHoldOff
      eceOwed := acc.eceOwed
      ecn := run.ecnOff
      timerAck := timerAck
      timerPersist := timerPersist
      timerRetransmit := by
        show core.num.U64.saturating_add eff (TcpEffect.rtoMs accepted) =
          core.num.U64.saturating_add accepted.now (TcpEffect.rtoMs accepted)
        rw [facts.now_eq]
      rto := acc.rto
      recovery := acc.recovery
      congMss := acc.congestionMss
      cwnd := acc.cwnd
      ssthresh := acc.ssthresh
      mssLe := by
        show accepted.congestion.mss.val ≤ accepted.agreed.receive_mss.val
        rw [acc.congestionMss]; exact mssLe
      receiveMssLt := by
        show accepted.agreed.receive_mss.val < 65536
        rw [acc.receiveMss]; exact TcpEffect.deviceMss_lt_65536 _ _
      mssPos := by
        show 0 < accepted.congestion.mss.val
        rw [acc.congestionMss]; exact mssPos
      earlyFin := acc.earlyFin
      recover := rfl
      scaling := acc.scaling
      sendShift := acc.sendShift
      challengeWindow := by
        show accepted.challenge.window_ms.val ≤ accepted.now.val
        rw [acc.challenge, conn.ChallengeLimit.DEFAULT_eq]
        exact Nat.zero_le _
      challengeCount := by
        show accepted.challenge.count = 0#u32
        rw [acc.challenge, conn.ChallengeLimit.DEFAULT_eq]
      fromTw := fromTw }

end

end TcpLayerCookieSeatedPremises
