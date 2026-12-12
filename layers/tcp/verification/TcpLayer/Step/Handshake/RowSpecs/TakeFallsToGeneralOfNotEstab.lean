import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.Handshake.RowSpecs.SettingPreservesArmAfterSettle
import TcpLayer.Lemmas.Handshake.Specs.MatchesPeerSpec
import TcpLayer.Lemmas.Handshake.Specs.RowMatchesIncOfToHostLogEq
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Tcp.FindFor
import TcpLayer.Effect.Seq.Reached
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Tcp.Take
import TcpLayer.Lemmas.Flow.TakeByFindFor

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopHandshakeSpecs

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeRowSpecs

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

theorem take_falls_to_general_of_not_estab {mem : memory.Memory M Bf Rn Rw Ow}
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s : Tcp M Bf Rn Rw Ow) (net : fictionet_proto_tcp.segment.Network)
    (bytes : Slice U8) (syns : Syns) (now : U64)
    (hnot : ∀ (sp dp : U16) (i : Usize),
      Tcp.find_for mem s net sp dp = ok (some i) →
      ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
        row.state ≠ .Established ∧ row.state ≠ .SynReceived ∧ row.state ≠ .FinWait1 ∧
          row.state ≠ .CloseWait ∧ row.state ≠ .Closing ∧ row.state ≠ .LastAck)
    (hcnt : ∃ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok n)
    (one : ∀ sp dp, TcpLayerFlow.OneConnection mem s.rows net sp dp := by one_connection) :
    ∃ eff s0, Tcp.step_clock mem s now = ok (eff, { s with clock := eff }) ∧
      TcpRowsEquiv mem s0 { s with clock := eff } ∧
      Tcp.take mem s net bytes syns now =
        Tcp.take_general mem s0 net bytes syns false eff := by
  have counted := hcnt
  obtain ⟨n, hn⟩ := hcnt
  obtain ⟨eff, hclk, -, -, -⟩ := TcpLayerStepClock.step_clock_spec mem s now
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := eff }
  suffices h : ∃ s0, TcpRowsEquiv mem s0 s1 ∧
      Tcp.take mem s net bytes syns now = Tcp.take_general mem s0 net bytes syns false eff by
    obtain ⟨s0, heq, htk⟩ := h
    exact ⟨eff, s0, hclk, heq, htk⟩
  rw [TcpLayerFlow.take_by_find_for hRows counted net one bytes syns now,
    TcpLayerFlow.takeWith_of_clock _ hclk]
  simp only [TcpLayerFlow.takeAfterClock, TcpLayerFlow.scanPredicted]
  by_cases h20 : Slice.len bytes >= 20#usize
  · simp only [h20, ↓reduceIte]
    have hge : 20 ≤ bytes.length := by
      have : 20 ≤ (Slice.len bytes).val := h20; rwa [Slice.len_val] at this
    have hbe : ∀ (at' : Usize), at'.val + 4 ≤ bytes.length → ∃ w, be32 bytes at' = ok w := by
      intro at' hlt'
      have eq : be32 bytes at' = fictionet_proto_tcp.segment.be32 bytes at' := rfl
      rw [eq]
      obtain ⟨w, hw, -⟩ := ok_of_spec (TcpSegmentRfc.be32_spec bytes at' hlt')
      exact ⟨w, hw⟩
    obtain ⟨w0, hw0⟩ := hbe 0#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨i2, hi2, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w0 16#i32 (by decide) (by decide))
    obtain ⟨w1, hw1⟩ := hbe 4#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨w2, hw2⟩ := hbe 8#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨w3, hw3⟩ := hbe 12#usize (by simp [Slice.length] at hge ⊢; omega)
    obtain ⟨i4, hi4, hi4v, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 28#i32 (by decide) (by decide))
    obtain ⟨i5, hi5, -⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec w3 16#i32 (by decide) (by decide))
    obtain ⟨w4, hw4⟩ := hbe 16#usize (by simp [Slice.length] at hge ⊢; omega)
    have hi4_le : (UScalar.cast .Usize i4).val * 4 ≤ UScalar.max .Usize := by
      rw [usize_max_eq]
      have hw3b : w3.val < 2 ^ 32 := by have := w3.hBounds; simpa using this
      have hi4_lt : i4.val < 16 := by
        rw [hi4v, Nat.shiftRight_eq_div_pow]; simp; omega
      have hcast : (UScalar.cast .Usize i4).val = i4.val := by
        rw [UScalar.cast_val_eq]
        rcases System.Platform.numBits_eq with h | h <;> (simp [UScalarTy.numBits, h]; try omega)
      rw [Usize.max_def]
      rcases System.Platform.numBits_eq with h | h <;> (simp [Usize.numBits, h]; omega)
    obtain ⟨hlen, hhlen, -⟩ := ok_of_spec (UScalar.mul_spec (x := UScalar.cast .Usize i4) (y := 4#usize)
      (by simpa using hi4_le))
    rw [hw0, bind_ok, hi2, bind_ok]
    simp only [lift, bind_ok]
    rw [hw1, bind_ok, hw2, bind_ok, hw3, bind_ok, hi4, bind_ok, hi5, bind_ok, hw4, bind_ok, hhlen, bind_ok]
    by_cases hfast : ((((UScalar.cast .Usize i4 = 5#usize) || (UScalar.cast .Usize i4 = 8#usize)) &&
        (hlen <= Slice.len bytes)) &&
        ((UScalar.cast .U8 (i5 &&& 255#u32) &&&
          ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) ||| arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) =
          arrive.ACK)) = true
    · simp only [hfast, ↓reduceIte]
      obtain ⟨o, hfind, -, -⟩ := find_for_spec hRows s1 n hn net _ _
      have hfind_s : Tcp.find_for mem s net (UScalar.cast .U16 i2) (UScalar.cast .U16 (w0 &&& 65535#u32)) = ok o := by
        rw [← TcpLayerFindFor.find_for_of_rows (show s1.rows = s.rows from rfl)]; exact hfind
      rw [hfind, bind_ok]
      cases o with
      | none => exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩
      | some at_ =>
        dsimp only
        obtain ⟨o1, back, ho1, hmut1⟩ := hRows.1 s1.rows at_
        rw [TcpEffect.Tcp.take_predicted_eq, hmut1, bind_ok]
        simp only [uncurry_apply_pair]
        cases o1 with
        | none =>
          have hb := hRows.2.2.2 s1.rows at_ back hmut1
          simp only [bind_ok, uncurry_apply_pair]
          rw [hb]
          exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩
        | some row =>
          dsimp only
          have hne := hnot _ _ at_ hfind_s row ho1
          obtain ⟨w_rx, hwire⟩ : ∃ w, seq.wire row.recv.next = ok w := by
            exact ⟨_, TcpEffect.wire_eq _⟩
          obtain ⟨b_rch, hb_rch⟩ : ∃ b, seq.reached row.timers.wake eff = ok b := by
            exact TcpLayerTier1.reached_ok _ _
          obtain ⟨hcnt', hrow'⟩ := hRows.2.1 s1.rows at_ row back hmut1 row
          have heq_row : TcpRowsEquiv mem { s1 with rows := back (some row) } s1 := by
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcnt', fun j => ?_, rfl, rfl, rfl, rfl⟩
            rw [hrow' j]
            by_cases hja : j = at_
            · subst hja; simp [ho1]
            · simp [hja]
          refine ⟨{ s1 with rows := back (some row) }, heq_row, ?_⟩
          obtain ⟨hne, hsr, hfw1, hcw, hcl, hla⟩ := hne
          cases hst : row.state with
          | Established => exact absurd hst hne
          | SynReceived => exact absurd hst hsr
          | FinWait1 => exact absurd hst hfw1
          | CloseWait => exact absurd hst hcw
          | Closing => exact absurd hst hcl
          | LastAck => exact absurd hst hla
          | Closed | Listen | SynSent | FinWait2 | TimeWait =>
            simp only [hst, bind_ok, uncurry_apply_pair, hwire]
            cases hfin : row.send.fin <;> (
              simp only [hfin, bind_ok, uncurry_apply_pair]
              cases hidl : row.idle <;> (
                simp only [hidl, bind_ok, uncurry_apply_pair, hb_rch,
                  Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
                rw [← hst, ← hfin, ← hidl]))
    · simp only [hfast, ↓reduceIte]
      exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩
  · simp only [h20, ↓reduceIte]
    exact ⟨s1, tcpRowsEquiv_refl mem s1, rfl⟩

end TcpLayerTopHandshakeRowSpecs
