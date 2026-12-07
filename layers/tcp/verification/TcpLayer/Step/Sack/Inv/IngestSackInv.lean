import StorageLaws
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Inv.RunsAddAtInv
import TcpLayer.Lemmas.Scoreboard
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

private theorem ingest_sack_loop_inv {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM)
    (a : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (limit : Usize) (fuel : Nat) (s s' : conn.Sending) (r r' : assemble.Runs E)
    (inspectNew : Bool) (last : U64) (covered learned covered' learned' : Bool)
    (i : Usize) (hfuel : limit.val - i.val ≤ fuel)
    (hinv : RunsInv lw r (s.una.val + 1) s.max.val)
    (h : arrive.Conn.ingest_sack_blocks_loop eR eM s r a inspectNew limit last
      covered i learned = ok (s', r', covered', learned')) :
    s' = s ∧ RunsInv lw r' (s.una.val + 1) s.max.val ∧
      (lw.view r'.rows).length = (lw.view r.rows).length := by
  induction fuel generalizing r covered learned i with
  | zero =>
    unfold arrive.Conn.ingest_sack_blocks_loop at h
    have hge : ¬ (i < limit) := fun hlt => by
      have : i.val < limit.val := hlt
      omega
    simp only [hge, ↓reduceIte] at h
    have hs := Prod.mk.inj (ok_inj h)
    have hr := (Prod.mk.inj hs.2).1
    rw [← hr]
    exact ⟨hs.1.symm, hinv, rfl⟩
  | succ fuel ih =>
    unfold arrive.Conn.ingest_sack_blocks_loop at h
    split at h
    · rename_i hlt
      have hltv : i.val < limit.val := hlt
      obtain ⟨blk, -, h⟩ := bind_ok_inv h
      obtain ⟨left, -, h⟩ := bind_ok_inv h
      obtain ⟨right, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨next, seen, new⟩, hnext, h⟩ := bind_ok_inv h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      have hi1v : i1.val = i.val + 1 := add_ok i 1#usize i1 hi1
      have hnext_inv : RunsInv lw next (s.una.val + 1) s.max.val ∧
          (lw.view next.rows).length = (lw.view r.rows).length := by
        split at hnext
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨hgt, _⟩, hle_max⟩ := hcond
          have hgtv : s.una.val < left.val := hgt
          have hle_maxv : right.val ≤ s.max.val := hle_max
          obtain ⟨isNew, hisNew, hnext⟩ := bind_ok_inv hnext
          have hkeep : isNew.1 = r := by
            split at hisNew
            · split at hisNew
              · exact congrArg Prod.fst (ok_inj hisNew).symm
              · obtain ⟨m, -, hisNew⟩ := bind_ok_inv hisNew
                obtain ⟨⟨h0, h1⟩, -, hisNew⟩ := bind_ok_inv hisNew
                exact congrArg Prod.fst (ok_inj hisNew).symm
            · exact congrArg Prod.fst (ok_inj hisNew).symm
          obtain ⟨⟨added, nextRuns⟩, hadd, hnext⟩ := bind_ok_inv hnext
          rw [hkeep] at hadd
          have hrows : nextRuns = next := (Prod.mk.inj (ok_inj hnext)).1
          rw [← hrows]
          exact runs_add_inv lw r nextRuns added left right (s.una.val + 1) s.max.val
            hinv (by omega) hle_maxv hadd
        · have hrows : r = next := (Prod.mk.inj (ok_inj hnext)).1
          rw [← hrows]
          exact ⟨hinv, rfl⟩
      obtain ⟨hs, hnext', hcap⟩ :=
        ih (r := next) (covered := seen) (learned := new) (i := i1)
          (by omega) hnext_inv.1 h
      exact ⟨hs, hnext', hcap.trans hnext_inv.2⟩
    · have hs := Prod.mk.inj (ok_inj h)
      have hr := (Prod.mk.inj hs.2).1
      rw [← hr]
      exact ⟨hs.1.symm, hinv, rfl⟩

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
  unfold arrive.Conn.ep_round_check at h
  cases hrp : c.incarnation.congestion.repair <;> simp only [hrp, bind_ok, uncurry_apply_pair] at h <;>
  split at h <;> obtain rfl := ok_inj h <;> exact ⟨rfl, rfl, rfl, rfl⟩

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
  unfold arrive.Conn.ingest_sack_blocks at h
  obtain ⟨cnt, -, h⟩ := bind_ok_inv h
  obtain ⟨limit, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s, r, covered, wasLearned⟩, hloop, h⟩ := bind_ok_inv h
  obtain ⟨rfl, hinv1, hcap⟩ :=
    ingest_sack_loop_inv lw sack limit limit.val c.incarnation.send s c.sacked r inspectNew
      c.incarnation.send_cold.ep_last_seq false false covered wasLearned
      0#usize (by simp) hinv hloop
  cases hc : c.incarnation.congestion.recovery <;> simp [hc] at h
  · obtain ⟨out, hout, h⟩ := bind_ok_inv h
    have hEq := (Prod.mk.inj (ok_inj h)).2
    subst out
    obtain ⟨hr, hs, hrecv, hstate⟩ := refresh_cold_mask_preserves iR iM eR eM _ _ hout
    exact ⟨by unfold SackBoardInv; rw [hr, hs]; exact hinv1,
      hs, hrecv, hstate, by rw [show c'.sacked = r from hr]; exact hcap⟩
  · obtain ⟨round, hround, h⟩ := bind_ok_inv h
    obtain ⟨out, hout, h⟩ := bind_ok_inv h
    have hEq := (Prod.mk.inj (ok_inj h)).2
    subst out
    obtain ⟨hr1, hs1, hrecv1, hstate1⟩ := ep_round_check_preserves iR iM eR eM _ _ covered hround
    obtain ⟨hr2, hs2, hrecv2, hstate2⟩ := refresh_cold_mask_preserves iR iM eR eM _ _ hout
    have hr : c'.sacked = r := hr2.trans hr1
    have hs : c'.incarnation.send = c.incarnation.send := hs2.trans hs1
    exact ⟨by unfold SackBoardInv; rw [hr, hs]; exact hinv1, hs, hrecv2.trans hrecv1, hstate2.trans hstate1,
      by rw [hr]; exact hcap⟩
  · obtain ⟨out, hout, h⟩ := bind_ok_inv h
    have hEq := (Prod.mk.inj (ok_inj h)).2
    subst out
    obtain ⟨hr, hs, hrecv, hstate⟩ := refresh_cold_mask_preserves iR iM eR eM _ _ hout
    exact ⟨by unfold SackBoardInv; rw [hr, hs]; exact hinv1,
      hs, hrecv, hstate, by rw [show c'.sacked = r from hr]; exact hcap⟩

#print axioms SackBoardInv.frame
#print axioms runs_add_inv
#print axioms ingest_sack_inv
end TcpLayerSackInv
