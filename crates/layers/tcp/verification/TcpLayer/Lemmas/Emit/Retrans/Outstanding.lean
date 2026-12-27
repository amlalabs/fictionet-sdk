import TcpProtoSpec.SendStream
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Frame.Trans
import TcpLayer.Lemmas.Timers.Send.Rfc

/-! # A send keeps SND.UNA outstanding

`outstanding_snoc_sent_una`: with the row's SND.UNA outstanding in the specification's send state
(`RowMatchesInc.snd_sync`, SND.UNA < SND.MAX, at most 2^30 + 2 octets in flight), it stays
outstanding after one more sent segment: a send only moves SND.NXT forward. -/

open TcpProtoSpec

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopEmitRetransOutstanding

/-- A send keeps an outstanding position outstanding while less than half the sequence space is
in flight. -/
theorem outstanding_sndStep_sent (a : Agreed) (st : SndState) (p : List Event)
    (x : Tx) (y : UInt32)
    (flight : (st.nxt - st.una).toNat < 2147483648)
    (old : outstanding st y = true) :
    outstanding (sndStep a st (p, .sent x)) y = true := by
  simp only [sndStep, Prod.snd]
  split
  · exact old
  · cases selected : st.iss with
    | none => simp [outstanding, selected] at old
    | some iss =>
      simp only [selected]
      split
      · rename_i forward
        have hop := (TcpProtoSpec.SendStream.lt32_iff _ _).mp forward
        have split := TcpProtoSpec.SendStream.u32_sub_add_split st.una st.nxt
          (x.seg.header.seq + UInt32.ofNat x.seg.segLen)
        have grows : (st.nxt - st.una).toNat ≤
            (x.seg.header.seq + UInt32.ofNat x.seg.segLen - st.una).toNat := by
          rw [Nat.mod_eq_of_lt (by omega)] at split
          omega
        simp only [outstanding, selected, Option.isSome_some, Bool.true_and] at old ⊢
        rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at old ⊢
        exact lt_of_lt_of_le old grows
      · simpa only [outstanding, selected] using old

/-- The distance between two lifted positions within the window. -/
theorem ofNat_sub_toNat (u m : Nat) (hle : u ≤ m) (hdiff : m - u ≤ 1073741826) :
    (UInt32.ofNat m - UInt32.ofNat u).toNat = m - u := by
  have hm : (UInt32.ofNat m).toNat = m % 4294967296 := by simp
  have hu : (UInt32.ofNat u).toNat = u % 4294967296 := by simp
  rw [UInt32.toNat_sub, hm, hu]
  have h1 : m % 4294967296 = (u + (m - u)) % 4294967296 := by congr 1; omega
  omega

/-- **SND.UNA stays outstanding across a send.** -/
theorem outstanding_snoc_sent_una (a : Agreed) (p : List Event) (x : Tx) (u m : Nat)
    (hiss : (sndState a p).iss.isSome = true) (huna : (sndState a p).una = UInt32.ofNat u)
    (hnxt : (sndState a p).nxt = UInt32.ofNat m) (hlt : u < m) (hdiff : m - u ≤ 1073741826) :
    outstanding (sndState a (p ++ [.sent x])) (UInt32.ofNat u) = true := by
  have old := TcpLayerTopFrame.outstanding_una_of _ u m hiss huna hnxt hlt hdiff
  have flight : ((sndState a p).nxt - (sndState a p).una).toNat < 2147483648 := by
    rw [huna, hnxt, ofNat_sub_toNat u m (by omega) hdiff]
    omega
  rw [TcpLayerTopTimersSendRfc.sndState_snoc_sent]
  exact outstanding_sndStep_sent a _ p x _ flight old

end TcpLayerTopEmitRetransOutstanding
