import StorageLaws
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Inv.RunsAddAtInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.EpRoundCheck
import TcpLayer.Effect.Arrive.IngestSackBlocks
import TcpLayer.Effect.Assemble.RunsAdd
import TcpLayer.Effect.Conn.RefreshColdMask

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerSackInv

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

theorem runs_add_inv {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r r' : assemble.Runs E) (b : Bool)
    (start stop : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi) (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi)
    (h : assemble.Runs.add eR eM r start stop = ok (b, r')) :
    RunsInv lw r' lo hi ∧
    (lw.view r'.rows).length = (lw.view r.rows).length := by
  match (TcpEffect.runs_add_effect _ _ _ _ _ _).mp h with
  | .mk (addAt := added) =>
    exact runs_add_at_inv lw r r' _ start stop lo hi hinv hlo hhi added

/-- Frame: a step that keeps the scoreboard and SND.UNA and does not lower SND.MAX keeps
the invariant. -/
theorem SackBoardInv.frame {B B' E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {c : conn.Conn B E} {c' : conn.Conn B' E}
    (h : SackBoardInv lw c) (hs : c'.sacked = c.sacked)
    (hU : c'.incarnation.send.una = c.incarnation.send.una)
    (hM : c.incarnation.send.max.val ≤ c'.incarnation.send.max.val) : SackBoardInv lw c' := by
  unfold SackBoardInv
  rw [hs, hU]
  exact runsInv_mono h (Nat.le_refl _) hM

/-- An empty board holds the invariant at any SND.UNA and SND.MAX. -/
theorem SackBoardInv.of_len_zero {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {c : conn.Conn B E}
    (hcap : c.sacked.len.val ≤ (lw.view c.sacked.rows).length) (h0 : c.sacked.len.val = 0) :
    SackBoardInv lw c :=
  have hb : boardOf (lw.view c.sacked.rows) c.sacked.len = [] := by simp [boardOf, h0]
  ⟨hcap, by rw [hb]; trivial, fun _ hx => by rw [hb] at hx; cases hx⟩

private theorem ingest_sack_step_inv {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM)
    {s : conn.Sending} {a : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {inspectNew : Bool} {last : U64} {i : Usize}
    {r r' : assemble.Runs E} {covered learned covered' learned' : Bool}
    (hinv : RunsInv lw r (s.una.val + 1) s.max.val)
    (hstep : TcpEffect.IngestSackStep eR eM s a inspectNew last i
      (r, covered, learned) (r', covered', learned')) :
    RunsInv lw r' (s.una.val + 1) s.max.val ∧
      (lw.view r'.rows).length = (lw.view r.rows).length := by
  cases hstep with
  | skip => exact ⟨hinv, rfl⟩
  | add_plain _ _ _ above_una _ le_max _ add_ok =>
    exact runs_add_inv lw r r' _ _ _ (s.una.val + 1) s.max.val hinv
      (by exact above_una) le_max add_ok
  | add_inspect _ _ _ above_una _ le_max _ _ _ add_ok =>
    exact runs_add_inv lw r r' _ _ _ (s.una.val + 1) s.max.val hinv
      (by exact above_una) le_max add_ok

private theorem ingest_sack_fold_inv {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM)
    {n : Usize} {s : conn.Sending}
    {a : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {inspectNew : Bool} {last : U64} {i : Usize}
    {acc out : assemble.Runs E × Bool × Bool}
    (hinv : RunsInv lw acc.1 (s.una.val + 1) s.max.val)
    (hfold : Loop.LoopFold n (TcpEffect.IngestSackStep eR eM s a inspectNew last) i acc out) :
    RunsInv lw out.1 (s.una.val + 1) s.max.val ∧
      (lw.view out.1.rows).length = (lw.view acc.1.rows).length := by
  induction hfold with
  | done => exact ⟨hinv, rfl⟩
  | @step i i1 acc acc' out _ st _ _ ih =>
    rcases acc with ⟨r, cov, lrn⟩
    rcases acc' with ⟨r', cov', lrn'⟩
    obtain ⟨hinv', hlen'⟩ := ingest_sack_step_inv lw hinv st
    obtain ⟨hinv'', hlen''⟩ := ih hinv'
    exact ⟨hinv'', hlen''.trans hlen'⟩

private theorem refresh_cold_mask_preserves {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    c'.sacked = c.sacked ∧ c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.recv = c.incarnation.recv ∧ c'.incarnation.state = c.incarnation.state := by
  simp only [conn.Conn.refresh_cold_mask_eq] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨state, _⟩, selected, h⟩ := bind_ok_inv h
  have same : state = c.incarnation.state := by
    cases st : c.incarnation.state <;> rw [st] at selected <;>
      exact (Prod.mk.inj (ok_inj selected)).1.symm
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  cases (ok_inj h)
  exact ⟨rfl, rfl, rfl, same⟩

private theorem ep_round_check_preserves {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (covered : Bool)
    (h : arrive.Conn.ep_round_check iR iM eR eM c covered = ok c') :
    c'.sacked = c.sacked ∧ c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.recv = c.incarnation.recv ∧ c'.incarnation.state = c.incarnation.state := by
  rw [TcpEffect.ep_round_check_eq] at h
  rw [← ok_inj h]
  unfold TcpEffect.epRoundCheck
  split <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- `arrive.Conn.ingest_sack_blocks` preserves `SackBoardInv` (`RunsInv lw c.sacked
c.incarnation.send.una.val c.incarnation.send.max.val`) and leaves `send`, `recv`, `state`, and the
scoreboard backing capacity unchanged. -/
theorem ingest_sack_inv {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM)
    (c c' : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (inspectNew learned : Bool)
    (hinv : SackBoardInv lw c)
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM c sack sack_len inspectNew =
      ok (learned, c')) :
    SackBoardInv lw c' ∧
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.recv = c.incarnation.recv ∧ c'.incarnation.state = c.incarnation.state ∧
    (lw.view c'.sacked.rows).length = (lw.view c.sacked.rows).length := by
  cases (TcpEffect.ingest_sack_blocks_effect iR iM eR eM c sack sack_len inspectNew (learned, c')).mp h with
  | @run r covered _ _ fold refresh_ok =>
    obtain ⟨hinv1, hcap⟩ := ingest_sack_fold_inv lw hinv fold
    obtain ⟨hr2, hs2, hrecv2, hstate2⟩ := refresh_cold_mask_preserves iR iM eR eM _ _ refresh_ok
    have hpre : (TcpEffect.ingestSackPreRefresh c r covered).sacked = r ∧
        (TcpEffect.ingestSackPreRefresh c r covered).incarnation.send = c.incarnation.send ∧
        (TcpEffect.ingestSackPreRefresh c r covered).incarnation.recv = c.incarnation.recv ∧
        (TcpEffect.ingestSackPreRefresh c r covered).incarnation.state = c.incarnation.state := by
      unfold TcpEffect.ingestSackPreRefresh TcpEffect.epRoundCheck
      cases c.incarnation.congestion.recovery
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · by_cases hres : TcpEffect.epRoundCheckResets { c with sacked := r } covered = true <;>
          simp [hres]
      · exact ⟨rfl, rfl, rfl, rfl⟩
    have hr : c'.sacked = r := hr2.trans hpre.1
    have hs : c'.incarnation.send = c.incarnation.send := hs2.trans hpre.2.1
    exact ⟨by unfold SackBoardInv; rw [hr, hs]; exact hinv1,
      hs, hrecv2.trans hpre.2.2.1, hstate2.trans hpre.2.2.2, by rw [hr]; exact hcap⟩

#print axioms SackBoardInv.frame
#print axioms runs_add_inv
#print axioms ingest_sack_inv
end TcpLayerSackInv
