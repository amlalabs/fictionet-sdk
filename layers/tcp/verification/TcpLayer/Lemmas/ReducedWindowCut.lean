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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec

/-! # A cut comes in a window not yet reduced (`TcpLayerTopReducedWindowCut`)

RFC 3168 section 6.1.2: "the TCP sender's congestion window should be reduced only once in
response to a series of dropped and/or CE packets from a single window of data". When
`handle_ece` cuts (`eceCut`: ECN-Echo with ECN on, its guard failing), the log's window is not
yet reduced (`reducedThisWindow = false`): a reduced window has the guard hold
(`RowMatchesInc.reduced_window_guard`).

* `RowMatchesInc.cut_not_reduced`: the consumer form, given the data sent is at most the data
  acknowledged plus the octets from SND.UNA to the data end.
* `RowMatchesInc.sentNew_le_of_una_iss`: that bound with SND.UNA = ISS (SYN-RECEIVED, or a
  CLOSING row entered from it), from `written_eq` and `send_buf_bytes`.
* `sentNew_le_of_trace`: that bound on any open row once our SYN is out, from the log's send
  sequence state (`TcpLayerTopDataSend.seqState_ackedStreamOffset`) and `snd_sync`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut eceBlock eceGuard)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopReducedWindowCut

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}

/-- With SND.UNA = ISS, the data sent is at most the octets from SND.UNA to the data end
(`written_eq`, `send_buf_bytes`: nothing of the send stream is acknowledged). -/
theorem sentNew_le_of_una_iss (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (hft : HasFourTuple row.state) (hui : row.send.una = row.send.iss) :
    sentNew inc.agreed (entries inc.log) ≤ ackedStreamOffset inc.agreed inc.proto +
      ((TcpLayerTier1.eceDataEnd row.send).val - row.send.una.val) := by
  have huv : row.send.una.val = row.send.iss.val := congrArg UScalar.val hui
  have hts : textStart row = row.send.iss.val + 1 := by unfold textStart; omega
  have hw := hm.written_eq hft
  have hwr : written (entries inc.log) = (sendStream (entries inc.log)).length := rfl
  have hb := (hm.send_buf_bytes hft).1
  have h0 : textStart row - (row.send.iss.val + 1) = 0 := by omega
  simp only [h0, Nat.zero_sub, Nat.zero_add] at hb
  rw [hts] at hw
  have hsn : sentNew inc.agreed (entries inc.log) ≤
      max row.send.max.val (row.send.iss.val + 1) - (row.send.iss.val + 1) := by
    rcases Nat.le_total row.send.max.val (row.send.iss.val + 1) with hle | hle
    · rw [Nat.max_eq_right hle] at hw ⊢; omega
    · rw [Nat.max_eq_left hle] at hw ⊢; omega
  have hde : row.send.max.val - 1 ≤ (TcpLayerTier1.eceDataEnd row.send).val := by
    cases hf : row.send.fin with
    | Sent x => rw [TcpLayerTier1.eceDataEnd_val_of_sent hf]
    | None => rw [TcpLayerTier1.eceDataEnd_of_fin_none hf]; omega
    | Queued => rw [TcpLayerTier1.eceDataEnd_of_fin_queued hf]; omega
  rcases Nat.le_total row.send.max.val (row.send.iss.val + 1) with hle | hle
  · rw [Nat.max_eq_right hle] at hsn; omega
  · rw [Nat.max_eq_left hle] at hsn; omega

/-- On any row with our SYN sent, the data sent is at most the data acknowledged plus the octets
from SND.UNA to the data end: the log's SND.NXT - SND.UNA is SND.MAX - SND.UNA (`snd_sync`), the
new data, the SYN and the FIN past the acknowledged offset
(`TcpLayerTopDataSend.seqState_ackedStreamOffset`), and the data end is SND.MAX less the FIN. -/
theorem sentNew_le_of_trace {config : memory.Config} {key : Std.Array U8 32#usize} {net : Network}
    {staleOffer : Nat → List (Option Bool)} {handedOff : Bool}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes deviceMtu) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened staleOffer handedOff (cookie := inc.own.any Ev.isRebuilt))
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hism : row.send.iss.val < row.send.max.val)
    (huna_le : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826) :
    sentNew inc.agreed (entries inc.log) ≤ ackedStreamOffset inc.agreed inc.proto +
      ((TcpLayerTier1.eceDataEnd row.send).val - row.send.una.val) := by
  have hlp : proj (entries inc.log) = inc.proto := rfl
  have hss := hm.snd_sync hft hism
  dsimp only at hss
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries inc.log)
      htr.1 htr.events_ok with
    ⟨hiss0, -, -, -⟩ | ⟨s, U, -, hi, hU⟩
  · rw [hlp] at hiss0
    have h1 := hss.1
    rw [hiss0] at h1
    cases h1
  · rw [hlp] at hi hU
    have hnxt := hi.nxt
    have huLe := hi.uLe
    have hspan := hi.span
    have hua := hi.una
    have hf1 : (ourFinSeq inc.proto).isSome.toNat ≤ 1 := by
      cases (ourFinSeq inc.proto).isSome <;> decide
    generalize hfv : (ourFinSeq inc.proto).isSome.toNat = f at hnxt huLe hf1
    have hdiff_sub : ((sndState inc.agreed inc.proto).nxt -
        (sndState inc.agreed inc.proto).una).toNat =
        1 + sentNew inc.agreed (entries inc.log) + f - U := by
      rw [hnxt, hua]
      exact TcpProtoSpec.SendStream.sub_pos_le s huLe (by omega)
    have hdiff_row : ((sndState inc.agreed inc.proto).nxt -
        (sndState inc.agreed inc.proto).una).toNat = row.send.max.val - row.send.una.val := by
      rw [hss.2.2.1, hss.2.1, UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
      have h1 : row.send.max.val % 4294967296 =
          (row.send.una.val + (row.send.max.val - row.send.una.val)) % 4294967296 := by
        congr 1; omega
      omega
    have hde : (f = 1 ∧ (TcpLayerTier1.eceDataEnd row.send).val = row.send.max.val - 1) ∨
        (f = 0 ∧ (TcpLayerTier1.eceDataEnd row.send).val = row.send.max.val) := by
      cases hf : row.send.fin with
      | Sent at' =>
        rw [(hm.fin_sent_iff hft).1 at' hf] at hfv
        exact Or.inl ⟨by simpa using hfv.symm, TcpLayerTier1.eceDataEnd_val_of_sent hf⟩
      | None =>
        rw [(hm.fin_sent_iff hft).2 (Or.inl hf)] at hfv
        exact Or.inr ⟨by simpa using hfv.symm,
          congrArg UScalar.val (TcpLayerTier1.eceDataEnd_of_fin_none hf)⟩
      | Queued =>
        rw [(hm.fin_sent_iff hft).2 (Or.inr hf)] at hfv
        exact Or.inr ⟨by simpa using hfv.symm,
          congrArg UScalar.val (TcpLayerTier1.eceDataEnd_of_fin_queued hf)⟩
    have hsa_eq := hss.2.2.2.1
    by_cases hsa : row.send.iss.val < row.send.una.val
    · rw [hsa_eq, decide_eq_true hsa] at hU
      simp only [↓reduceIte] at hU
      omega
    · have hU0 := hi.uZero (by rw [hsa_eq]; exact decide_eq_false hsa)
      rw [hsa_eq, decide_eq_false hsa] at hU
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hU
      omega

/-- **A cut comes in a window not yet reduced** (RFC 3168 section 6.1.2): `handle_ece` cutting on
the row `c` (the matched row `row` with another clock: same agreed ECN, send and ECN state) has
`reducedThisWindow = false`, since a reduced window has its guard hold
(`RowMatchesInc.reduced_window_guard`). -/
theorem cut_not_reduced {c : conn.Conn Bf Rn} {sg : arrive.Seg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hag : c.agreed.ecn = row.agreed.ecn) (hs : c.send = row.send) (he : c.ecn = row.ecn)
    (hsent : sentNew inc.agreed (entries inc.log) ≤ ackedStreamOffset inc.agreed inc.proto +
      ((TcpLayerTier1.eceDataEnd row.send).val - row.send.una.val))
    (hcut : eceCut c sg) :
    reducedThisWindow inc.agreed (entries inc.log) = false := by
  cases hred : reducedThisWindow inc.agreed (entries inc.log) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨hb, hng⟩ := hcut
    have hon : row.agreed.ecn = .On := by
      unfold eceBlock at hb
      have h1 : ecnOn c = true := (Bool.and_eq_true_iff.mp hb).1
      unfold ecnOn at h1
      rw [hag] at h1
      cases h2 : row.agreed.ecn with
      | On => rfl
      | Off => rw [h2] at h1; cases h1
    apply hng
    unfold eceGuard
    rw [hs, he]
    exact Or.inr (hm.reduced_window_guard hft hon hsent hred)

/-- `cut_not_reduced` with SND.UNA = ISS (`sentNew_le_of_una_iss`). -/
theorem cut_not_reduced_of_una_iss {c : conn.Conn Bf Rn} {sg : arrive.Seg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hag : c.agreed.ecn = row.agreed.ecn) (hs : c.send = row.send) (he : c.ecn = row.ecn)
    (hui : row.send.una = row.send.iss) (hcut : eceCut c sg) :
    reducedThisWindow inc.agreed (entries inc.log) = false :=
  cut_not_reduced hm hft hag hs he (sentNew_le_of_una_iss hm hft hui) hcut

#print axioms cut_not_reduced_of_una_iss
#print axioms sentNew_le_of_trace

end TcpLayerTopReducedWindowCut

namespace TcpLayerTopReducedWindowCut

/-- **An ECN-Echo in fast recovery is no cut** (RFC 3168 section 6.1.2: at most one
reduction per window). An ECN-Echo needs ECN on (`eceBlock`), and in fast recovery
SND.UNA is at most `recover` (`RowReads.fast_una_le`), which is below `reduced_until`
with ECN on (`RowReads.fast_recover_lt_ru`): `handle_ece`'s guard holds. -/
theorem not_eceCut_of_fast {Bf Rn : Type} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {sg : arrive.Seg} (reads : TcpLayerTopRowReads.RowReads deviceMtu c inc)
    (hft : HasFourTuple c.state) (hf : c.congestion.recovery = .Fast) : ¬ eceCut c sg := by
  intro ⟨hblock, hguard⟩
  have on : c.agreed.ecn = conn.Ecn.On := by
    unfold eceBlock ecnOn at hblock
    cases h : c.agreed.ecn
    · rw [h] at hblock; simp at hblock
    · rfl
  have hle := reads.fast_una_le hft hf
  have hlt := reads.fast_recover_lt_ru hft on hf
  exact hguard (Or.inr (Or.inl (Nat.lt_of_le_of_lt hle hlt)))

end TcpLayerTopReducedWindowCut

#print axioms TcpLayerTopReducedWindowCut.not_eceCut_of_fast
