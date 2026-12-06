import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs
import TcpLayer.Lemmas.Close.User.Rfc.ValidTraceUntimedSnocAbortRst
import TcpLayer.Lemmas.Handshake.Reclaim.AgreedOkSnocClosed
import TcpLayer.Lemmas.Recoverable.Entry
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Effect.Conn.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopCloseUserRfc
open TcpLayerTopHandshakeReclaim

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseHelpers

/-! ## Bitwise, ring, runs, `endsToPair`, and `sndState` helpers -/

theorem coldMask_clear_deferred (m : U8) :
    (((m &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) = 0) ∧
    ((m.val &&& conn.COLD_TX.val) ≠ 0 →
      ((m &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0) ∧
    ((m.val &&& conn.COLD_RX.val) ≠ 0 →
      ((m &&& ~~~conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0) := by
  have h1 : conn.COLD_TX = 1#u8 := by rewrite [conn.COLD_TX_eq]; rfl
  have h2 : conn.COLD_RX = 2#u8 := by rewrite [conn.COLD_RX_eq]; rfl
  have h4 : conn.COLD_DEFERRED = 4#u8 := by rewrite [conn.COLD_DEFERRED_eq]; rfl
  rw [h1, h2, h4]
  have h1v : (1#u8).val = 1 := rfl
  have h2v : (2#u8).val = 2 := rfl
  have h4v : (4#u8).val = 4 := rfl
  have hbv : (m &&& ~~~4#u8).val = m.val &&& 251 := by
    have : (~~~4#u8 : U8) = 251#u8 := by decide
    rw [this]; exact UScalar.val_and m 251#u8
  rw [hbv, h1v, h2v, h4v]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.and_assoc]; have : (251 &&& 4) = 0 := by decide
    rw [this, Nat.and_zero]
  · intro hne
    rw [Nat.and_assoc]; have : (251 &&& 1) = 1 := by decide
    rw [this]; exact hne
  · intro hne
    rw [Nat.and_assoc]; have : (251 &&& 2) = 2 := by decide
    rw [this]; exact hne

theorem runsInv_clear {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (lo hi : Nat) :
    TcpLayerSackInv.RunsInv lw { r with len := 0#usize } lo hi := by
  refine ⟨Nat.zero_le _, ?_, ?_⟩
  · simp [TcpLayerSackInv.boardOf, TcpProtoSpec.SackRecovery.Apart]
  · intro x hx; simp [TcpLayerSackInv.boardOf] at hx

theorem ended_false_snoc_user {M : Type} (c : Inc M) (t : Nat) (u : UserCall)
    (hne : ended c.proto = false) :
    ended (TcpLayerTopRecoverable.extendLast c (.entry (.user t u))).proto = false := by
  by_cases hcl : u = .close
  · subst hcl
    have hp : (TcpLayerTopRecoverable.extendLast c (.entry (.user t .close))).proto =
        c.proto ++ [.closeRequested t] := by
      show proj (entries (TcpLayerTopRecoverable.extendLast c (.entry (.user t .close))).log) = _
      rw [entries_extendLast_entry, TcpLayerTopCloseUserRfc.proj_snoc_close_user]
      rfl
    rw [hp]
    unfold ended at hne ⊢
    rw [withPrefix_snoc, List.any_append]
    simp [hne]
  · have hp : (TcpLayerTopRecoverable.extendLast c (.entry (.user t u))).proto = c.proto := by
      show proj (entries (TcpLayerTopRecoverable.extendLast c (.entry (.user t u))).log) = c.proto
      rw [entries_extendLast_entry, TcpLayerTopCloseUserRfc.proj_snoc_user _ _ _ hcl]
      rfl
    rw [hp]; exact hne

end TcpLayerTopCloseHelpers
