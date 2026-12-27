import FictionetLayerUdp.Groups.Udp_sender_loop
import UdpLayer.Effect.BoundTo
import UdpLayer.Effect.MatchesRemote
import CoreProofs.Lemmas.Loop.For
import Library

/-! # `Udp.sender`, the one place proofs read it

`Udp.sender mem self port source destination dst_port` scans the socket table
from index `0` up to `count`, returning the first socket index whose bound port,
local address (`bound_to`), and connected remote (`matches_remote`) match the
quoted datagram.

`sender_effect` states its run as `SenderRun`, using `Loop.LoopFirst` for
`Udp.sender_loop`. This is the only file that unfolds `Udp.sender` or
`Udp.sender_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- A table row at `at_` skipped by `Udp.sender_loop`: either empty or occupied by a
socket that does not match (`bound_to` + `matches_remote`). -/
inductive SenderSkip {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (t : R) (port : U16) (source destination : fictionet_core.addresses.Address) (dst_port : U16) :
    Usize → Prop
  /-- Empty table slot. -/
  | empty {at_ : Usize}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok none) :
      SenderSkip mem t port source destination dst_port at_
  /-- Occupied slot whose socket does not match the quoted datagram. -/
  | mismatch {at_ : Usize} {sk : Socket M P} {b b1 : Bool}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok (some sk))
      (bound : bound_to sk.address source = ok b)
      (remote_run : MatchesRemoteRun sk.remote destination dst_port b1)
      (no_hit : ((((sk.port = port) && (port != 0#u16)) && b) && b1) = false) :
      SenderSkip mem t port source destination dst_port at_

/-- A table row at `at_` matched by `Udp.sender_loop` (`bound_to` + `matches_remote`). -/
inductive SenderHit {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (t : R) (port : U16) (source destination : fictionet_core.addresses.Address) (dst_port : U16) :
    Usize → Option Usize → Prop
  /-- Occupied slot whose socket matches the quoted datagram. -/
  | found {at_ : Usize} {sk : Socket M P} {b b1 : Bool}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok (some sk))
      (bound : bound_to sk.address source = ok b)
      (remote_run : MatchesRemoteRun sk.remote destination dst_port b1)
      (hit : ((((sk.port = port) && (port != 0#u16)) && b) && b1) = true) :
      SenderHit mem t port source destination dst_port at_ (some at_)

/-- What a run of `Udp.sender` answers. -/
inductive SenderRun {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (port : U16)
    (source destination : fictionet_core.addresses.Address) (dst_port : U16) :
    Option Usize → Prop
  /-- Reads `count` and runs `Udp.sender_loop` from `0`. -/
  | mk {count : Usize} {out : Option Usize}
      (count_ok : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok count)
      (loop_run : Loop.LoopFirst count
        (SenderSkip mem self.rows port source destination dst_port)
        (SenderHit mem self.rows port source destination dst_port)
        none 0#usize out) :
      SenderRun mem self port source destination dst_port out

private theorem sender_hit_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {source destination : fictionet_core.addresses.Address} {dst_port : U16}
    {count i : Usize} {r : Option Usize}
    (hlt : i < count)
    (hh : SenderHit mem t port source destination dst_port i r) :
    Udp.sender_loop mem t port source destination dst_port count i = ok r := by
  rw [Udp.sender_loop]
  simp only [hlt, ↓reduceIte]
  match hh with
  | .found (row := hrow) (bound := hb) (remote_run := hmr) (hit := hhit) =>
    rw [hrow, bind_ok]
    dsimp only
    rw [hb, bind_ok, matches_remote_of_run hmr, bind_ok]
    simp only [hhit, ↓reduceIte]

private theorem sender_skip_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {source destination : fictionet_core.addresses.Address} {dst_port : U16}
    {count i i1 : Usize} {r : Option Usize}
    (hlt : i < count) (hi1 : i + 1#usize = ok i1)
    (hs : SenderSkip mem t port source destination dst_port i)
    (hrest : Udp.sender_loop mem t port source destination dst_port count i1 = ok r) :
    Udp.sender_loop mem t port source destination dst_port count i = ok r := by
  rw [Udp.sender_loop]
  simp only [hlt, ↓reduceIte]
  match hs with
  | .empty (row := hrow) =>
    rw [hrow, bind_ok]
    dsimp only
    rw [hi1, bind_ok]
    exact hrest
  | .mismatch (row := hrow) (bound := hb) (remote_run := hmr) (no_hit := hno) =>
    rw [hrow, bind_ok]
    dsimp only
    rw [hb, bind_ok, matches_remote_of_run hmr, bind_ok]
    simp only [hno, Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
    exact hrest

private theorem sender_loop_iff {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (t : R) (port : U16) (source destination : fictionet_core.addresses.Address) (dst_port : U16)
    (count : Usize) :
    ∀ at_ out, Udp.sender_loop mem t port source destination dst_port count at_ = ok out ↔
      Loop.LoopFirst count
        (SenderSkip mem t port source destination dst_port)
        (SenderHit mem t port source destination dst_port) none at_ out :=
  Loop.loopSearch_iff
    (fun at_ => Udp.sender_loop mem t port source destination dst_port count at_)
    count
    (SenderSkip mem t port source destination dst_port)
    (SenderHit mem t port source destination dst_port)
    none
    (fun i r hge => by
      have hlt : ¬ i < count := by scalar_tac
      rw [Udp.sender_loop]
      simp only [hlt, ↓reduceIte, Result.ok.injEq]
      exact eq_comm)
    (fun i i1 r hlt hi1 => by
      have hlt' : i < count := by scalar_tac
      constructor
      · intro hr
        rw [Udp.sender_loop] at hr
        simp only [hlt', ↓reduceIte] at hr
        obtain ⟨o, hrow, h1⟩ := Library.bind_ok_inv hr
        cases o with
        | none =>
          obtain ⟨at1, hat1, hrest⟩ := Library.bind_ok_inv h1
          cases Library.ok_inj (hi1.symm.trans hat1)
          exact Or.inr ⟨.empty hrow, hrest⟩
        | some sk =>
          obtain ⟨b, hb, h2⟩ := Library.bind_ok_inv h1
          obtain ⟨b1, hb1, h3⟩ := Library.bind_ok_inv h2
          have hmr := matches_remote_to_run hb1
          cases hcond : (((sk.port = port) && (port != 0#u16)) && b) && b1 with
          | true =>
            simp only [hcond, ↓reduceIte, Result.ok.injEq] at h3
            subst h3
            exact Or.inl (.found hrow hb hmr hcond)
          | false =>
            simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h3
            obtain ⟨at1, hat1, hrest⟩ := Library.bind_ok_inv h3
            cases Library.ok_inj (hi1.symm.trans hat1)
            exact Or.inr ⟨.mismatch hrow hb hmr hcond, hrest⟩
      · intro hstep
        exact hstep.elim
          (fun hh => sender_hit_of_run hlt' hh)
          (fun hsk => sender_skip_of_run hlt' hi1 hsk.1 hsk.2))

theorem sender_loop_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {source destination : fictionet_core.addresses.Address} {dst_port : U16}
    {count at_ : Usize} {out : Option Usize}
    (run : Loop.LoopFirst count
      (SenderSkip mem t port source destination dst_port)
      (SenderHit mem t port source destination dst_port) none at_ out) :
    Udp.sender_loop mem t port source destination dst_port count at_ = ok out :=
  (sender_loop_iff mem t port source destination dst_port count at_ out).mpr run

theorem sender_to_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {port : U16}
    {source destination : fictionet_core.addresses.Address} {dst_port : U16}
    {out : Option Usize}
    (h : Udp.sender mem self port source destination dst_port = ok out) :
    SenderRun mem self port source destination dst_port out := by
  unfold Udp.sender at h
  obtain ⟨count, hcnt, hloop⟩ := Library.bind_ok_inv h
  exact .mk hcnt ((sender_loop_iff mem self.rows port source destination dst_port count 0#usize out).mp hloop)

theorem sender_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {port : U16}
    {source destination : fictionet_core.addresses.Address} {dst_port : U16}
    {out : Option Usize}
    (run : SenderRun mem self port source destination dst_port out) :
    Udp.sender mem self port source destination dst_port = ok out := by
  unfold Udp.sender
  match run with
  | .mk (count_ok := hcnt) (loop_run := hloop) =>
    rw [hcnt, bind_ok]
    exact sender_loop_of_run hloop

/-- `Udp.sender` returns `out` if and only if a `SenderRun` yields `out`. -/
theorem sender_effect {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (port : U16)
    (source destination : fictionet_core.addresses.Address) (dst_port : U16)
    (out : Option Usize) :
    Udp.sender mem self port source destination dst_port = ok out ↔
      SenderRun mem self port source destination dst_port out :=
  ⟨sender_to_run, sender_of_run⟩

end UdpEffect
