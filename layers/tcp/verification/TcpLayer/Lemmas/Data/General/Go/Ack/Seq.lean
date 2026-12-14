import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import FictionetLayerTcp
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Scoreboard

/-! # The ACK of an open-row arrival in sequence space (`TcpLayerTopDataGeneralGoAckSeq`)

`arrive_ack_with` lifts SEG.ACK against SND.UNA (`seq::lift_seq`) and
processes it when it lies in `[SND.UNA - MAX.SND.WND, SND.MAX]`. The log
compares the 32-bit SEG.ACK with the 32-bit SND.UNA and SND.NXT of its send
state (`sndState`). On a row whose `RowMatchesInc.snd_sync` holds and whose
send space is at most a quarter cycle wide, the two agree:

* `lifted_ack_cmp`: the 32-bit comparisons of SEG.ACK against SND.UNA and
  SND.NXT, as the 64-bit comparisons of the lifted ACK.
* `outstanding_nat`: a position the log calls outstanding is the low 32 bits
  of a 64-bit position in `[SND.UNA, SND.MAX)` of the row.
* `snd_una_nxt`: the log's SND.UNA, SND.NXT and ISS from `snd_sync`.
-/

open Aeneas Aeneas.Std Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerAcceptable (lifted)
open TcpLayerArrive (lt32_nat le32_nat ofNat32)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataGeneralGoAckSeq

/-- The lifted ACK `lifted U w` against SND.UNA `U` and SND.MAX `N` (the send
space at most `2^30 + 2` wide, the window below SND.UNA at most `2^30`), as
the 32-bit comparisons the log makes. -/
theorem lifted_ack_cmp (U N M w : Nat) (hU : 4294967296 ≤ U) (hN : U ≤ N)
    (hN2 : N ≤ U + 1073741826) (hM : M ≤ 1073725440) (hw : w < 4294967296)
    (hlo : U - M ≤ lifted U w) (hhi : lifted U w ≤ N) :
    UInt32.ofNat (lifted U w) = UInt32.ofNat w ∧
    lt32 (UInt32.ofNat U) (UInt32.ofNat w) = decide (U < lifted U w) ∧
    le32 (UInt32.ofNat U) (UInt32.ofNat w) = decide (U ≤ lifted U w) ∧
    le32 (UInt32.ofNat w) (UInt32.ofNat N) = true ∧
    (UInt32.ofNat w = UInt32.ofNat U ↔ lifted U w = U) := by
  have hwv : w % 4294967296 = w := Nat.mod_eq_of_lt hw
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply UInt32.toNat_inj.mp
    rw [ofNat32, ofNat32, hwv]
    unfold lifted TcpLayerAcceptable.dist at *
    split <;> omega
  · rw [lt32_nat, ofNat32, ofNat32, hwv]
    unfold lifted TcpLayerAcceptable.dist at *
    apply decide_eq_decide.mpr
    split <;> omega
  · rw [le32_nat, ofNat32, ofNat32, hwv]
    unfold lifted TcpLayerAcceptable.dist at *
    apply decide_eq_decide.mpr
    split <;> omega
  · rw [le32_nat, ofNat32, ofNat32, hwv]
    unfold lifted TcpLayerAcceptable.dist at *
    simp only [decide_eq_true_eq]
    by_cases hd : (w + 4294967296 - U % 4294967296) % 4294967296 < 2147483648 <;>
      simp only [hd, ↓reduceIte] at hlo hhi <;> omega
  · rw [TcpLayerAcceptable.at_next U w hU hw]
    constructor
    · intro h
      have := congrArg UInt32.toNat h
      rw [ofNat32, ofNat32, hwv] at this
      exact this
    · intro h
      apply UInt32.toNat_inj.mp
      rw [ofNat32, ofNat32, hwv, h]

/-- A position the log calls outstanding, with SND.UNA and SND.NXT the low
32 bits of `U ≤ N` (`N - U < 2^32`), is the low 32 bits of a position in
`[U, N)`. -/
theorem outstanding_nat (st : SndState) (U N : Nat) (y : UInt32)
    (hU : st.una = UInt32.ofNat U) (hN : st.nxt = UInt32.ofNat N) (hle : U ≤ N)
    (hspan : N - U < 4294967296) (hout : outstanding st y = true) :
    ∃ yN : Nat, U ≤ yN ∧ yN < N ∧ UInt32.ofNat yN = y := by
  unfold outstanding at hout
  rw [Bool.and_eq_true] at hout
  have hin := hout.2
  rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq, hU, hN, UInt32.toNat_sub] at hin
  simp only [ofNat32, Nat.reducePow] at hin
  have hy := y.toNat_lt
  refine ⟨U + (y.toNat + 4294967296 - U % 4294967296) % 4294967296, by omega, ?_, ?_⟩
  · have h1 : (4294967296 - U % 4294967296 + N % 4294967296) % 4294967296 = N - U := by omega
    omega
  · apply UInt32.toNat_inj.mp
    rw [ofNat32]
    omega

/-- The log's SND.UNA, SND.NXT and ISS on a row whose SYN was sent
(`snd_sync`). -/
theorem snd_una_nxt {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (hm : RowMatchesInc deviceMtu lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hsyn : row.send.iss.val < row.send.max.val) :
    (sndState inc.agreed inc.proto).iss = some (UInt32.ofNat row.send.iss.val) ∧
    (sndState inc.agreed inc.proto).una = UInt32.ofNat row.send.una.val ∧
    (sndState inc.agreed inc.proto).nxt = UInt32.ofNat row.send.max.val := by
  obtain ⟨h1, h2, h3, -⟩ := hm.snd_sync hft hsyn
  exact ⟨h1, h2, h3⟩

end TcpLayerTopDataGeneralGoAckSeq
