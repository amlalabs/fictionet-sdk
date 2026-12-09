import FictionetLayerUdp.Groups.Udp_find_loop
import UdpLayer.Effect.Takes
import UdpLayer.Effect.FromRemote
import CoreProofs.Lemmas.Loop.For
import Library

/-! # `Udp::find`, the one place proofs read it

`Udp::find` walks socket rows `0 .. count - 1` and returns the lowest index
holding a socket bound to nonzero `port` whose `takes` and `from_remote` checks
both succeed, or `none` if no row matches.

`find_effect` states its run as `FindRun`, using `Loop.LoopFirst` for
`Udp.find_loop`. This
is the only file that unfolds `Udp.find` or `Udp.find_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- A table row at `at_` skipped by `Udp.find_loop`: either empty or occupied by a
socket that does not match (`takes` + `from_remote`). -/
inductive FindSkip {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (t : R) (port : U16) (specific1 : Option fictionet_core.addresses.Address)
    (source : fictionet_core.addresses.Address) (source_port : U16) :
    Usize → Prop
  /-- Empty table slot. -/
  | empty {at_ : Usize}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok none) :
      FindSkip mem t port specific1 source source_port at_
  /-- Occupied slot whose socket does not take the datagram. -/
  | mismatch {at_ : Usize} {sk : Socket M P} {bt br : Bool}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok (some sk))
      (takes_run : TakesRun sk.address specific1 bt)
      (remote_run : FromRemoteRun sk.remote source source_port br)
      (no_hit : ((((sk.port = port) && (port != 0#u16)) && bt) && br) = false) :
      FindSkip mem t port specific1 source source_port at_

/-- A table row at `at_` matched by `Udp.find_loop` (`takes` + `from_remote`). -/
inductive FindHit {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (t : R) (port : U16) (specific1 : Option fictionet_core.addresses.Address)
    (source : fictionet_core.addresses.Address) (source_port : U16) :
    Usize → Option Usize → Prop
  /-- Occupied slot whose socket takes the datagram. -/
  | found {at_ : Usize} {sk : Socket M P} {bt br : Bool}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok (some sk))
      (takes_run : TakesRun sk.address specific1 bt)
      (remote_run : FromRemoteRun sk.remote source source_port br)
      (hit : ((((sk.port = port) && (port != 0#u16)) && bt) && br) = true) :
      FindHit mem t port specific1 source source_port at_ (some at_)

/-- What a run of `Udp.find` answers. -/
inductive FindRun {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (port : U16)
    (specific1 : Option fictionet_core.addresses.Address)
    (source : fictionet_core.addresses.Address) (source_port : U16) :
    Option Usize → Prop
  /-- Reads `count` and runs `Udp.find_loop` from `0`. -/
  | mk {count : Usize} {out : Option Usize}
      (count_ok : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok count)
      (loop_run : Loop.LoopFirst count
        (FindSkip mem self.rows port specific1 source source_port)
        (FindHit mem self.rows port specific1 source source_port)
        none 0#usize out) :
      FindRun mem self port specific1 source source_port out

private theorem find_hit_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {specific1 : Option fictionet_core.addresses.Address}
    {source : fictionet_core.addresses.Address} {source_port : U16}
    {count i : Usize} {r : Option Usize}
    (hlt : i < count)
    (hh : FindHit mem t port specific1 source source_port i r) :
    Udp.find_loop mem t port specific1 source source_port count i = ok r := by
  rw [Udp.find_loop]
  simp only [hlt, ↓reduceIte]
  match hh with
  | .found (row := hrow) (takes_run := htr) (remote_run := hfr) (hit := hhit) =>
    rw [hrow, bind_ok]
    dsimp only
    rw [takes_of_run htr, bind_ok, from_remote_of_run hfr, bind_ok]
    simp only [hhit, ↓reduceIte]

private theorem find_skip_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {specific1 : Option fictionet_core.addresses.Address}
    {source : fictionet_core.addresses.Address} {source_port : U16}
    {count i i1 : Usize} {r : Option Usize}
    (hlt : i < count) (hi1 : i + 1#usize = ok i1)
    (hs : FindSkip mem t port specific1 source source_port i)
    (hrest : Udp.find_loop mem t port specific1 source source_port count i1 = ok r) :
    Udp.find_loop mem t port specific1 source source_port count i = ok r := by
  rw [Udp.find_loop]
  simp only [hlt, ↓reduceIte]
  match hs with
  | .empty (row := hrow) =>
    rw [hrow, bind_ok]
    dsimp only
    rw [hi1, bind_ok]
    exact hrest
  | .mismatch (row := hrow) (takes_run := htr) (remote_run := hfr) (no_hit := hno) =>
    rw [hrow, bind_ok]
    dsimp only
    rw [takes_of_run htr, bind_ok, from_remote_of_run hfr, bind_ok]
    simp only [hno, Bool.false_eq_true, ↓reduceIte, hi1, bind_ok]
    exact hrest

private theorem find_loop_iff {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (t : R) (port : U16) (specific1 : Option fictionet_core.addresses.Address)
    (source : fictionet_core.addresses.Address) (source_port : U16)
    (count : Usize) :
    ∀ at_ out, Udp.find_loop mem t port specific1 source source_port count at_ = ok out ↔
      Loop.LoopFirst count
        (FindSkip mem t port specific1 source source_port)
        (FindHit mem t port specific1 source source_port) none at_ out :=
  Loop.loopSearch_iff
    (fun at_ => Udp.find_loop mem t port specific1 source source_port count at_)
    count
    (FindSkip mem t port specific1 source source_port)
    (FindHit mem t port specific1 source source_port)
    none
    (fun i r hge => by
      have hlt : ¬ i < count := by scalar_tac
      rw [Udp.find_loop]
      simp only [hlt, ↓reduceIte, Result.ok.injEq]
      exact eq_comm)
    (fun i i1 r hlt hi1 => by
      have hlt' : i < count := by scalar_tac
      constructor
      · intro hr
        rw [Udp.find_loop] at hr
        simp only [hlt', ↓reduceIte] at hr
        obtain ⟨o, hrow, h1⟩ := Library.bind_ok_inv hr
        cases o with
        | none =>
          obtain ⟨at1, hat1, hrest⟩ := Library.bind_ok_inv h1
          cases Library.ok_inj (hi1.symm.trans hat1)
          exact Or.inr ⟨.empty hrow, hrest⟩
        | some sk =>
          obtain ⟨bt, hbt, h2⟩ := Library.bind_ok_inv h1
          obtain ⟨br, hbr, h3⟩ := Library.bind_ok_inv h2
          have htr := takes_to_run hbt
          have hfr := from_remote_to_run hbr
          cases hcond : (((sk.port = port) && (port != 0#u16)) && bt) && br with
          | true =>
            simp only [hcond, ↓reduceIte, Result.ok.injEq] at h3
            subst h3
            exact Or.inl (.found hrow htr hfr hcond)
          | false =>
            simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h3
            obtain ⟨at1, hat1, hrest⟩ := Library.bind_ok_inv h3
            cases Library.ok_inj (hi1.symm.trans hat1)
            exact Or.inr ⟨.mismatch hrow htr hfr hcond, hrest⟩
      · intro hstep
        exact hstep.elim
          (fun hh => find_hit_of_run hlt' hh)
          (fun hsk => find_skip_of_run hlt' hi1 hsk.1 hsk.2))

theorem find_loop_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {specific1 : Option fictionet_core.addresses.Address}
    {source : fictionet_core.addresses.Address} {source_port : U16}
    {count at_ : Usize} {out : Option Usize}
    (run : Loop.LoopFirst count
      (FindSkip mem t port specific1 source source_port)
      (FindHit mem t port specific1 source source_port) none at_ out) :
    Udp.find_loop mem t port specific1 source source_port count at_ = ok out :=
  (find_loop_iff mem t port specific1 source source_port count at_ out).mpr run

theorem find_to_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {port : U16}
    {specific1 : Option fictionet_core.addresses.Address}
    {source : fictionet_core.addresses.Address} {source_port : U16}
    {out : Option Usize}
    (h : Udp.find mem self port specific1 source source_port = ok out) :
    FindRun mem self port specific1 source source_port out := by
  unfold Udp.find at h
  obtain ⟨count, hcnt, hloop⟩ := Library.bind_ok_inv h
  exact .mk hcnt ((find_loop_iff mem self.rows port specific1 source source_port count 0#usize out).mp hloop)

theorem find_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {port : U16}
    {specific1 : Option fictionet_core.addresses.Address}
    {source : fictionet_core.addresses.Address} {source_port : U16}
    {out : Option Usize}
    (run : FindRun mem self port specific1 source source_port out) :
    Udp.find mem self port specific1 source source_port = ok out := by
  unfold Udp.find
  match run with
  | .mk (count_ok := hcnt) (loop_run := hloop) =>
    rw [hcnt, bind_ok]
    exact find_loop_of_run hloop

/-- `Udp.find` returns `out` if and only if a `FindRun` yields `out`. -/
theorem find_effect {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (port : U16)
    (specific1 : Option fictionet_core.addresses.Address)
    (source : fictionet_core.addresses.Address) (source_port : U16)
    (out : Option Usize) :
    Udp.find mem self port specific1 source source_port = ok out ↔
      FindRun mem self port specific1 source source_port out :=
  ⟨find_to_run, find_of_run⟩

end UdpEffect
