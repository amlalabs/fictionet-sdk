import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.Ctx
import TcpLayer.Lemmas.Handshake.Cookie.TraceFacts

/-!
# The seated row's match: ECN

A cookie connection agrees no ECN (DEVIATIONS 3): the rebuilt <SYN> carries
SYN only, the rebuilt <SYN,ACK> SYN and ACK only and no ECT, and the rebuilt
<SYN> was not CE-marked. So nothing is owed, marked or reduced:
`RowMatchesInc.ecn_sync` of the seated row against the seated log.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)} {nm : Nat} {row accepted : conn.Conn Bf Rn}
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {net : Network}
  {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
  {s : Tx} {sm : SendMore} {y : Rx} {start sent : U64} {ackOwed : Bool}

local notation "SEAT" => Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y start sent

theorem seat_ecn_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .ecn_sync := by
  intro _
  have hp := h.op.proto
  have sh := h.op.shape
  have hece : accepted.ecn.ece_owed = false := h.acc.eceOwed
  have hcwr : accepted.ecn.cwr_owed = false := h.acc.cwrOwed
  have hru : accepted.ecn.reduced_until = 0#u64 := h.acc.reducedUntil
  have hs_ecn : s.seg.isEcnSetup = false := by
    simp [Segment.isEcnSetup, Segment.isEcnSetupSyn, Segment.isEcnSetupSynAck, sh.s_flags,
      Cookie.synAckOnly]
  have hpos : ¬ (start.val < 0 ∨ sent.val ≤ 0) := by
    have := h.sentVal; omega
  refine ⟨fun he => ?_, fun he => ?_, fun he _ => ?_, ?_, fun he => ?_, fun he => ?_,
    fun hr => ?_, fun _ => ?_, fun hr => ?_, ?_, fun hg => ?_⟩
  · change ectEver (seatInc inc p a r rm s sm).proto = true at he
    rw [hp, ectEver_rs h.op.synAckEct] at he; cases he
  · change ecnMayMark (seatInc inc p a r rm s sm).proto = true at he
    rw [hp] at he
    simp [ecnMayMark, txs_rs, hs_ecn] at he
  · change ecnRequired (seatInc inc p a r rm s sm).proto = true at he
    rw [hp] at he
    simp [ecnRequired, txs_rs, hs_ecn] at he
  · intro _
    show eceOn (seatInc inc p a r rm s sm).proto = true ↔ accepted.ecn.ece_owed = true
    rw [hp, eceOn_rs h.op.synCe, hece]
  · change cwrPending a (seatInc inc p a r rm s sm).proto = true at he
    rw [hp] at he
    simp [cwrPending, TcpLayerCookieTrace.withPrefix_rs, TcpLayerCookieTrace.s_syn sh] at he
  · change accepted.ecn.cwr_owed = true at he
    rw [hcwr] at he; cases he
  · exfalso
    change start.val < accepted.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd (seatRow accepted ackOwed start sent eff).send).val ≤
        accepted.ecn.reduced_until.val at hr
    rw [TcpLayerTier1.eceDataEnd_of_fin_none (show (seatRow accepted ackOwed start sent eff).send.fin = .None
      from h.acc.fin), hru] at hr
    exact hpos hr
  · dsimp only
    intro i x m hx _ hxe
    exfalso
    rw [seatInc_entries] at hx
    by_cases hlt : i < (entries inc.log).length
    · rw [List.getElem?_append_left hlt] at hx
      have hok := h.op.clean.2.2.1 _ (List.mem_of_getElem? hx)
      simp [TcpLayerTopHandshakeListenSynTrace.ListenEntryOk] at hok
    · rw [List.getElem?_append_right (by omega)] at hx
      have hi : i - (entries inc.log).length = 0 ∨ i - (entries inc.log).length = 1 ∨
          2 ≤ i - (entries inc.log).length := by omega
      rcases hi with e | e | e
      · rw [e] at hx
        simp at hx
        obtain ⟨rfl, -⟩ := hx
        rw [TcpLayerCookieTrace.r_ece sh] at hxe; cases hxe
      · rw [e] at hx; simp at hx
      · rw [List.getElem?_eq_none (by simp; omega)] at hx; cases hx
  · exfalso
    change start.val < accepted.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd (seatRow accepted ackOwed start sent eff).send).val ≤
        accepted.ecn.reduced_until.val at hr
    rw [TcpLayerTier1.eceDataEnd_of_fin_none (show (seatRow accepted ackOwed start sent eff).send.fin = .None
      from h.acc.fin), hru] at hr
    exact hpos hr
  · show accepted.ecn.reduced_until.val ≤ _
    rw [hru]; exact Nat.zero_le _
  · exfalso
    rcases hg with hg | hg
    · change accepted.agreed.ecn = .On at hg
      rw [h.ecnOff] at hg; cases hg
    · rw [h.state] at hg; cases hg

end TcpLayerCookieSeatedPremises
