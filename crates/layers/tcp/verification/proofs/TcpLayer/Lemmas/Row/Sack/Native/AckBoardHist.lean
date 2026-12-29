import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksHist
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

namespace TcpLayerTopRowSackNative

open TcpLayerTopRowSack

variable {E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
  {eM : core.convert.AsMut E (Slice assemble.Run)}

open TcpLayerTopRowSackMerge (seqOff seqOff_eq)
open TcpProtoSpec.SackRecovery (Apart)

variable {B : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))

/-- A move of SND.UNA from `U` to `ack`: the scoreboard pruned there, or empty and left as it is, meets the clause
against the blocks that end past `ack`. -/
private theorem prune_hist (lwE : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E} {ack : U64} {U M : Nat}
    {H counted : List SackBlock} (inv : RunsInv lwE r (U + 1) M)
    (hist : HistOk U M r.dropped.val (boardOf (lwE.view r.rows) r.len) H counted) (le : U ≤ ack.val) (inside : ack.val ≤ M)
    (span : M - U < 2147483648)
    (moved : assemble.Runs.prune_below eR eM r ack = ok r' ∨ (r' = r ∧ r.len.val = 0)) :
    RunsInv lwE r' (ack.val + 1) M ∧ HistOk ack.val M r'.dropped.val (boardOf (lwE.view r'.rows) r'.len)
      (H.filter fun b => lt32 (UInt32.ofNat ack.val) b.right)
      (counted.filter fun run => lt32 (UInt32.ofNat ack.val) run.left) ∧
      (lwE.view r'.rows).length = (lwE.view r.rows).length := by
  have ends := fun q member => (inv.within q member).imp_left Nat.le_of_succ_le
  rcases moved with prune | ⟨rfl, none⟩
  · obtain ⟨runs, marker, keep, fate⟩ := runs_prune_board lwE inv (by omega) prune
    exact ⟨runs, histOk_prune le inside span hist ends inv.apart runs.apart marker keep fate,
      (TcpLayerSackInv.runs_prune_below_inv_above lwE _ _ _ _ _ inv prune).2⟩
  · have empty : boardOf (lwE.view r'.rows) r'.len = [] := by simp [boardOf, none]
    have runs : RunsInv lwE r' (ack.val + 1) M := ⟨inv.len_le, inv.apart, by simp [empty]⟩
    exact ⟨runs, histOk_prune le inside span hist ends inv.apart runs.apart (Nat.le_refl _) (by simp [empty])
      (fun _ => .inl), rfl⟩

/-- **The scoreboard after the SACK blocks and the new SND.UNA of an ACK.** It meets the history clause against the
blocks that end past the new SND.UNA and `added`, the segment's blocks that are valid there when they are read. -/
theorem ack_board_hist (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (r r' : assemble.Runs E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ack : U64) {H counted added : List SackBlock}
    (hr : (added = [] ∧ r = c.sacked) ∨ ∃ (row c1 : conn.Conn B E) (inspect learned : Bool),
      row.sacked = c.sacked ∧ row.send.una = c.send.una ∧ row.send.max = c.send.max ∧
        arrive.Conn.ingest_sack_blocks iR iM eR eM row sack sack_len inspect ack = ok (learned, c1) ∧ r = c1.sacked ∧
        ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
          (specValid (max c.send.una.val ack.val) c.send.max.val) = added)
    (hsame : ¬ c.send.una.val < ack.val → r' = r)
    (hmoved : c.send.una.val < ack.val →
      assemble.Runs.prune_below eR eM r ack = ok r' ∨ (r' = r ∧ r.len.val = 0))
    (hlen : sack_len.val ≤ 4)
    (hinv : RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hU : 4294967296 ≤ c.send.una.val) (hulim : c.send.una.val < seq.LIMIT.val)
    (hUM : c.send.una.val ≤ c.send.max.val) (hNM : ack.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 2147483648)
    (hok : HistOk c.send.una.val c.send.max.val c.sacked.dropped.val
      (boardOf (lwE.view c.sacked.rows) c.sacked.len) H counted) :
    RunsInv lwE r' (max c.send.una.val ack.val + 1) c.send.max.val ∧
      HistOk (max c.send.una.val ack.val) c.send.max.val r'.dropped.val (boardOf (lwE.view r'.rows) r'.len)
        (H.filter (fun b => lt32 (UInt32.ofNat (max c.send.una.val ack.val)) b.right) ++ added)
        (added.foldl (sackRunsAdd (lwE.view r'.rows).length)
          (counted.filter fun run => lt32 (UInt32.ofNat (max c.send.una.val ack.val)) run.left)) ∧
      (lwE.view r'.rows).length = (lwE.view c.sacked.rows).length := by
  -- runs that begin above SND.UNA stay as they are when it moves no further
  have stays {r : assemble.Runs E} {una : Nat} {H counted : List SackBlock} (inv : RunsInv lwE r (una + 1) c.send.max.val)
      (at_ : c.send.una.val ≤ una ∧ una ≤ c.send.max.val)
      (hist : HistOk una c.send.max.val r.dropped.val (boardOf (lwE.view r.rows) r.len) H counted) :
      (counted.filter fun run => lt32 (UInt32.ofNat una) run.left) = counted :=
    hist.counted.kept (by omega) inv.apart (fun q member => (inv.within q member).imp_left Nat.le_of_succ_le)
      ⟨Nat.le_refl _, at_.2⟩ fun q member => (inv.within q member).1
  rcases hr with ⟨rfl, rfl⟩ | ⟨row, c1, inspect, learned, sacked, una, mx, run, rfl, rfl⟩
  · rw [List.append_nil]
    by_cases advances : c.send.una.val < ack.val
    · rw [Nat.max_eq_right advances.le]
      exact prune_hist lwE hinv hok advances.le hNM hspan (hmoved advances)
    · rw [Nat.max_eq_left (Nat.not_lt.mp advances), hsame advances, hok.kept hspan, stays hinv ⟨Nat.le_refl _, hUM⟩ hok]
      exact ⟨hinv, hok, rfl⟩
  · obtain ⟨-, inv, hist, size, -⟩ := ingest_sack_blocks_hist iR iM lwE row c1 sack sack_len inspect ack run hlen
      (by rwa [sacked, una, mx]) (by rwa [una]) (by rwa [una]) (by rwa [una, mx]) (by rwa [mx]) (by rwa [una, mx])
      (H := H) (counted := counted) (by rwa [sacked, una, mx])
    rw [una, mx] at inv hist
    rw [sacked] at size
    by_cases advances : c.send.una.val < ack.val
    · rw [Nat.max_eq_right advances.le] at inv hist ⊢
      have moved := prune_hist lwE inv hist (Nat.le_refl _) hNM (by omega) (hmoved advances)
      rw [hist.kept (by omega), stays inv ⟨advances.le, hNM⟩ hist] at moved
      exact ⟨moved.1, by rw [moved.2.2]; exact moved.2.1, moved.2.2.trans size⟩
    · rw [hsame advances]
      exact ⟨inv, hist, size⟩

end TcpLayerTopRowSackNative

#print axioms TcpLayerTopRowSackNative.ack_board_hist
