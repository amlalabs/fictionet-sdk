import TcpLayerTopStreamClosed
import TcpLayerTopEceCutReaction

/-! # TcpLayerTopStreamClosedRx: an arrival's own closures on an established row

The pieces of `TcpLayerTopStreamClosed.RxClosed` every processed arrival on a synchronized row
shares:

* `eceCut_of_trigger`: an ECN-Echo that triggers `ecn` or `cwndEce` (ECN set up, the window not
  yet reduced, our SYN acknowledged) makes `handle_ece` cut (RFC 3168 section 6.1.2): the
  native guard holding would mean a reduced window (`RowMatchesInc.ecn_sync`, its clause on
  `reduced_until`).
* `rxClosed_noCut`: an arrival that does not cut opens neither ECN closure, and opens no `ack`
  closure: on an established row fast recovery comes with a loss episode
  (`RowMatchesInc.cong_sync`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRxBridge (SegRel)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut eceBlock eceGuard ece_bit)

set_option autoImplicit false

namespace TcpLayerTopStreamClosedRx

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row c : conn.Conn Bf Rn} {inc : Inc Msg}
  {sg : arrive.Seg} {seg : Segment}

/-- **An ECN-Echo trigger is a cut.** -/
theorem eceCut_of_trigger (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hag : c.agreed.ecn = row.agreed.ecn) (hs : c.send = row.send) (he : c.ecn = row.ecn)
    (hseg : SegRel sg seg) (hiss : row.send.iss.val < row.send.una.val)
    (hece : seg.header.flags.ece = true) (hmay : ecnMayMark inc.proto = true)
    (hred : reducedThisWindow inc.agreed (entries inc.log) = false) : eceCut c sg := by
  obtain ⟨_, h2, _, _, _, _, h7, _⟩ := hm.ecn_sync hft
  have hon : row.agreed.ecn = .On := h2 hmay
  refine ⟨?_, ?_⟩
  · unfold eceBlock
    have h1 : ecnOn c = true := by unfold ecnOn; rw [hag, hon]
    have h3 : ((sg.flags &&& arrive.ECE) != 0#u8) = true := by
      rw [ece_bit, ← hseg.flags]; exact hece
    rw [h1, h3]; rfl
  · intro hg
    unfold eceGuard at hg
    rw [hs, he] at hg
    rcases hg with h | h | h
    · omega
    · rw [h7 (Or.inl h)] at hred; cases hred
    · rw [h7 (Or.inr h)] at hred; cases hred

/-- **A processed arrival that does not cut closes its own closures**, on a row established
before it with its SYN acknowledged. -/
theorem rxClosed_noCut (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hest : established inc.agreed inc.proto = true)
    (hag : c.agreed.ecn = row.agreed.ecn) (hs : c.send = row.send) (he : c.ecn = row.ecn)
    (hseg : SegRel sg seg) (hiss : row.send.iss.val < row.send.una.val)
    (hnocut : ¬ eceCut c sg) {x : Rx} {m : RecvMore} (hx : x.seg = seg)
    (sfx : List (Entry Msg)) :
    TcpLayerTopStreamClosed.RxClosed inc.agreed (entries inc.log)
      (.received x m :: sfx) 0 (.received x m) := by
  have htake : (entries inc.log ++ Entry.received x m :: sfx).take
      ((entries inc.log).length + 0) = entries inc.log := by simp
  have hp : proj (entries inc.log) = inc.proto := rfl
  refine ⟨x, m, rfl, ?_, ?_, ?_⟩
  · intro _ hrec hlep pc _
    rw [htake] at hrec hlep
    have hsome := (hm.cong_sync hft hest).2.2.2.2.2.2.1 hrec
    revert hsome hlep
    cases (lossEpisode inc.agreed (entries inc.log)).1 <;> simp
  · intro pc _ hece _ _ hmay _ hred
    rw [htake, hp] at hmay
    rw [htake] at hred
    exact absurd (eceCut_of_trigger hm hft hag hs he hseg hiss (by rw [← hx]; exact hece) hmay hred)
      hnocut
  · intro pc _ hece _ _ hmay _ _ _ hred
    rw [htake, hp] at hmay
    rw [htake] at hred
    exact absurd (eceCut_of_trigger hm hft hag hs he hseg hiss (by rw [← hx]; exact hece) hmay hred)
      hnocut

end TcpLayerTopStreamClosedRx
