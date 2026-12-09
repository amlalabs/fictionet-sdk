import FictionetLayerUdp.Groups.Udp_find_acquiring_loop
import UdpLayer.Effect.BootstrapModeAcquiring
import CoreProofs.Lemmas.Loop.For
import Library

/-! # `Udp::find_acquiring`, the one place proofs read it

`Udp::find_acquiring` checks `BootstrapMode::acquiring`; when acquiring is off
it returns `none`, and otherwise it walks socket rows `0 .. count - 1` for the
lowest acquiring socket bound to nonzero `port`.

`find_acquiring_effect` states its run as `FindAcquiringRun`, using
`Loop.LoopFirst` for `Udp.find_acquiring_loop`.acquiring`. This is the only file that unfolds
`Udp.find_acquiring` or `Udp.find_acquiring_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- A table row at `at_` skipped by `Udp.find_acquiring_loop`: either empty or
occupied by a socket that is not acquiring on nonzero `port`. -/
inductive FindAcquiringSkip {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (t : R) (port : U16) : Usize → Prop
  /-- Empty table slot. -/
  | empty {at_ : Usize}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok none) :
      FindAcquiringSkip mem t port at_
  /-- Occupied slot that is not acquiring on nonzero `port`. -/
  | mismatch {at_ : Usize} {sk : Socket M P}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok (some sk))
      (no_hit : (((sk.port = port) && (port != 0#u16)) &&
        isBootstrapAcquiring sk.bootstrap) = false) :
      FindAcquiringSkip mem t port at_

/-- A table row at `at_` matched by `Udp.find_acquiring_loop`. -/
inductive FindAcquiringHit {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (t : R) (port : U16) : Usize → Option Usize → Prop
  /-- Occupied slot holding an acquiring socket on nonzero `port`. -/
  | found {at_ : Usize} {sk : Socket M P}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok (some sk))
      (hit : (((sk.port = port) && (port != 0#u16)) &&
        isBootstrapAcquiring sk.bootstrap) = true) :
      FindAcquiringHit mem t port at_ (some at_)

/-- What a run of `Udp.find_acquiring` answers. -/
inductive FindAcquiringRun {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (port : U16) :
    Option Usize → Prop
  /-- Bootstrap acquiring mode is off: returns `none`. -/
  | off
      (boot_run : BootstrapModeAcquiringRun mem self.bootstrap false) :
      FindAcquiringRun mem self port none
  /-- Bootstrap acquiring mode is on: reads `count` and searches rows `0 .. count - 1`. -/
  | on {count : Usize} {out : Option Usize}
      (boot_run : BootstrapModeAcquiringRun mem self.bootstrap true)
      (count_ok : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok count)
      (loop_run : Loop.LoopFirst count
        (FindAcquiringSkip mem self.rows port)
        (FindAcquiringHit mem self.rows port)
        none 0#usize out) :
      FindAcquiringRun mem self port out

private theorem find_acquiring_hit_of_run {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {t : R} {port : U16}
    {count i : Usize} {r : Option Usize}
    (hlt : i < count)
    (hh : FindAcquiringHit mem t port i r) :
    Udp.find_acquiring_loop mem t port count i = ok r := by
  rw [Udp.find_acquiring_loop]
  simp only [hlt, ↓reduceIte]
  match hh with
  | .found (sk := sk) (row := hrow) (hit := hhit) =>
    rw [hrow, bind_ok]
    dsimp only
    cases hb : sk.bootstrap <;> simp only [hb, isBootstrapAcquiring] at hhit ⊢ <;>
      simp only [bind_ok, hhit, ↓reduceIte]

private theorem find_acquiring_skip_of_run {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {t : R} {port : U16}
    {count i i1 : Usize} {r : Option Usize}
    (hlt : i < count) (hi1 : i + 1#usize = ok i1)
    (hs : FindAcquiringSkip mem t port i)
    (hrest : Udp.find_acquiring_loop mem t port count i1 = ok r) :
    Udp.find_acquiring_loop mem t port count i = ok r := by
  rw [Udp.find_acquiring_loop]
  simp only [hlt, ↓reduceIte]
  match hs with
  | .empty (row := hrow) =>
    rw [hrow, bind_ok]
    dsimp only
    rw [hi1, bind_ok]
    exact hrest
  | .mismatch (sk := sk) (row := hrow) (no_hit := hno) =>
    rw [hrow, bind_ok]
    dsimp only
    cases hb : sk.bootstrap <;> simp only [hb, isBootstrapAcquiring] at hno ⊢ <;>
      simp only [bind_ok, hno, Bool.false_eq_true, ↓reduceIte, hi1] <;>
      exact hrest

private theorem find_acquiring_loop_iff {X M P R AD : Type}
    (mem : memory.Memory X M P R AD) (t : R) (port : U16) (count : Usize) :
    ∀ at_ out, Udp.find_acquiring_loop mem t port count at_ = ok out ↔
      Loop.LoopFirst count
        (FindAcquiringSkip mem t port) (FindAcquiringHit mem t port) none at_ out :=
  Loop.loopSearch_iff
    (fun at_ => Udp.find_acquiring_loop mem t port count at_)
    count
    (FindAcquiringSkip mem t port)
    (FindAcquiringHit mem t port)
    none
    (fun i r hge => by
      have hlt : ¬ i < count := by scalar_tac
      rw [Udp.find_acquiring_loop]
      simp only [hlt, ↓reduceIte, Result.ok.injEq]
      exact eq_comm)
    (fun i i1 r hlt hi1 => by
      have hlt' : i < count := by scalar_tac
      constructor
      · intro hr
        rw [Udp.find_acquiring_loop] at hr
        simp only [hlt', ↓reduceIte] at hr
        obtain ⟨o, hrow, h1⟩ := Library.bind_ok_inv hr
        cases o with
        | none =>
          obtain ⟨at1, hat1, hrest⟩ := Library.bind_ok_inv h1
          cases Library.ok_inj (hi1.symm.trans hat1)
          exact Or.inr ⟨.empty hrow, hrest⟩
        | some sk =>
          dsimp only at h1
          have h1' : (if (((sk.port = port) && (port != 0#u16)) &&
              isBootstrapAcquiring sk.bootstrap) = true then ok (some i) else do
              let at1 ← i + 1#usize
              Udp.find_acquiring_loop mem t port count at1) = ok r := by
            cases hb : sk.bootstrap <;> simp only [hb, isBootstrapAcquiring, bind_ok] at h1 ⊢ <;>
              exact h1
          cases hcond : ((sk.port = port) && (port != 0#u16)) && isBootstrapAcquiring sk.bootstrap with
          | true =>
            simp only [hcond, ↓reduceIte, Result.ok.injEq] at h1'
            subst h1'
            exact Or.inl (.found hrow hcond)
          | false =>
            simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h1'
            obtain ⟨at1, hat1, hrest⟩ := Library.bind_ok_inv h1'
            cases Library.ok_inj (hi1.symm.trans hat1)
            exact Or.inr ⟨.mismatch hrow hcond, hrest⟩
      · intro hstep
        exact hstep.elim
          (fun hh => find_acquiring_hit_of_run hlt' hh)
          (fun hsk => find_acquiring_skip_of_run hlt' hi1 hsk.1 hsk.2))

theorem find_acquiring_loop_of_run {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {t : R} {port : U16}
    {count at_ : Usize} {out : Option Usize}
    (run : Loop.LoopFirst count
      (FindAcquiringSkip mem t port) (FindAcquiringHit mem t port) none at_ out) :
    Udp.find_acquiring_loop mem t port count at_ = ok out :=
  (find_acquiring_loop_iff mem t port count at_ out).mpr run

theorem find_acquiring_to_run {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {self : Udp X M P R AD} {port : U16}
    {out : Option Usize}
    (h : Udp.find_acquiring mem self port = ok out) :
    FindAcquiringRun mem self port out := by
  unfold Udp.find_acquiring at h
  obtain ⟨b, hb, h1⟩ := Library.bind_ok_inv h
  have hbr := bootstrap_mode_acquiring_to_run hb
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h1
    subst h1
    exact .off hbr
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨count, hcnt, hloop⟩ := Library.bind_ok_inv h1
    exact .on hbr hcnt ((find_acquiring_loop_iff mem self.rows port count 0#usize out).mp hloop)

theorem find_acquiring_of_run {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {self : Udp X M P R AD} {port : U16}
    {out : Option Usize}
    (run : FindAcquiringRun mem self port out) :
    Udp.find_acquiring mem self port = ok out := by
  unfold Udp.find_acquiring
  match run with
  | .off (boot_run := hb) =>
    rw [bootstrap_mode_acquiring_of_run hb, bind_ok]
    rfl
  | .on (boot_run := hb) (count_ok := hcnt) (loop_run := hloop) =>
    rw [bootstrap_mode_acquiring_of_run hb, bind_ok]
    simp only [↓reduceIte, hcnt, bind_ok]
    exact find_acquiring_loop_of_run hloop

/-- `Udp.find_acquiring` returns `out` if and only if a `FindAcquiringRun` yields `out`. -/
theorem find_acquiring_effect {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (port : U16) (out : Option Usize) :
    Udp.find_acquiring mem self port = ok out ↔
      FindAcquiringRun mem self port out :=
  ⟨find_acquiring_to_run, find_acquiring_of_run⟩

end UdpEffect
