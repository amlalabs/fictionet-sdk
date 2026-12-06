import FictionetLayerUdp.Groups.Udp_find_acquiring_loop
import UdpLayer.Effect.BootstrapModeAcquiring
import CoreProofs.Lemmas.Loop.Steps
import Library

/-! # `Udp::find_acquiring`, the one place proofs read it

`Udp::find_acquiring` checks `BootstrapMode::acquiring`; when acquiring is off
it returns `none`, and otherwise it walks socket rows `0 .. count - 1` for the
lowest acquiring socket bound to nonzero `port`.

`find_acquiring_effect` states its run as `FindAcquiringRun`, using
`Loop.LoopSearchSteps` for `Udp.find_acquiring_loop` and summing the call steps
with `BootstrapMode.acquiring`. This is the only file that unfolds
`Udp.find_acquiring` or `Udp.find_acquiring_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- A table row at `at_` skipped by `Udp.find_acquiring_loop`: either empty or
occupied by a socket that is not acquiring on nonzero `port`. -/
inductive FindAcquiringSkip {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (t : R) (port : U16) : Usize → Nat → Prop
  /-- Empty table slot. -/
  | empty {at_ : Usize}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok none) :
      FindAcquiringSkip mem t port at_ 0
  /-- Occupied slot that is not acquiring on nonzero `port`. -/
  | mismatch {at_ : Usize} {sk : Socket M P}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok (some sk))
      (no_hit : (((sk.port = port) && (port != 0#u16)) &&
        isBootstrapAcquiring sk.bootstrap) = false) :
      FindAcquiringSkip mem t port at_ 0

/-- A table row at `at_` matched by `Udp.find_acquiring_loop`. -/
inductive FindAcquiringHit {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (t : R) (port : U16) : Usize → Option Usize → Nat → Prop
  /-- Occupied slot holding an acquiring socket on nonzero `port`. -/
  | found {at_ : Usize} {sk : Socket M P}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok (some sk))
      (hit : (((sk.port = port) && (port != 0#u16)) &&
        isBootstrapAcquiring sk.bootstrap) = true) :
      FindAcquiringHit mem t port at_ (some at_) 0

/-- What a run of `Udp.find_acquiring` answers and the steps it takes. -/
inductive FindAcquiringRun {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (port : U16) :
    Option Usize → Nat → Prop
  /-- Bootstrap acquiring mode is off: returns `none`. -/
  | off {w_boot : Nat}
      (boot_run : BootstrapModeAcquiringRun mem self.bootstrap false w_boot) :
      FindAcquiringRun mem self port none (1 + w_boot)
  /-- Bootstrap acquiring mode is on: reads `count` and searches rows `0 .. count - 1`. -/
  | on {count : Usize} {out : Option Usize} {w_boot w_loop : Nat}
      (boot_run : BootstrapModeAcquiringRun mem self.bootstrap true w_boot)
      (count_ok : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok count)
      (loop_run : Loop.LoopSearchSteps count
        (FindAcquiringSkip mem self.rows port)
        (FindAcquiringHit mem self.rows port)
        none 0#usize out w_loop) :
      FindAcquiringRun mem self port out (1 + w_boot + w_loop)

private theorem find_acquiring_skip_det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {at_ : Usize} {w1 w2 : Nat}
    (s1 : FindAcquiringSkip mem t port at_ w1)
    (s2 : FindAcquiringSkip mem t port at_ w2) :
    w1 = w2 := by
  cases s1 <;> cases s2 <;> rfl

private theorem find_acquiring_hit_det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {at_ : Usize} {o1 o2 : Option Usize} {w1 w2 : Nat}
    (h1 : FindAcquiringHit mem t port at_ o1 w1)
    (h2 : FindAcquiringHit mem t port at_ o2 w2) :
    o1 = o2 ∧ w1 = w2 := by
  cases h1; cases h2; exact ⟨rfl, rfl⟩

private theorem find_acquiring_skip_hit_contra {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {t : R} {port : U16}
    {at_ : Usize} {out : Option Usize} {w1 w2 : Nat}
    (hs : FindAcquiringSkip mem t port at_ w1)
    (hh : FindAcquiringHit mem t port at_ out w2) :
    False := by
  match hh with
  | .found (row := hr2) (hit := hhit) =>
    match hs with
    | .empty (row := hr1) => cases Library.ok_inj (hr1.symm.trans hr2)
    | .mismatch (row := hr1) (no_hit := hno) =>
      cases Option.some.inj (Library.ok_inj (hr1.symm.trans hr2))
      rw [hno] at hhit
      cases hhit

/-- Every run of `Udp.find_acquiring` produces the same result and step count. -/
theorem FindAcquiringRun.det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {port : U16} {o1 o2 : Option Usize} {s1 s2 : Nat}
    (r1 : FindAcquiringRun mem self port o1 s1)
    (r2 : FindAcquiringRun mem self port o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1 with
  | .off (boot_run := hb1) =>
    match r2 with
    | .off (boot_run := hb2) =>
      obtain ⟨_, rfl⟩ := BootstrapModeAcquiringRun.det hb1 hb2
      exact ⟨rfl, rfl⟩
    | .on (boot_run := hb2) .. =>
      obtain ⟨heq, _⟩ := BootstrapModeAcquiringRun.det hb1 hb2
      cases heq
  | .on (boot_run := hb1) (count_ok := hc1) (loop_run := hl1) =>
    match r2 with
    | .off (boot_run := hb2) =>
      obtain ⟨heq, _⟩ := BootstrapModeAcquiringRun.det hb1 hb2
      cases heq
    | .on (boot_run := hb2) (count_ok := hc2) (loop_run := hl2) =>
      obtain ⟨_, rfl⟩ := BootstrapModeAcquiringRun.det hb1 hb2
      cases Library.ok_inj (hc1.symm.trans hc2)
      obtain ⟨rfl, rfl⟩ := Loop.LoopSearchSteps.det hl1 hl2
        (fun _ _ _ s1 s2 => find_acquiring_skip_det s1 s2)
        (fun _ _ _ _ _ h1 h2 => find_acquiring_hit_det h1 h2)
        (fun _ _ _ _ hs hh => find_acquiring_skip_hit_contra hs hh)
      exact ⟨rfl, rfl⟩

/-- Exact step count of `Udp.find_acquiring` from its inputs. -/
noncomputable def findAcquiringSteps {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (port : U16) : Nat :=
  open Classical in
  if h : ∃ out w, FindAcquiringRun mem self port out w then
    h.choose_spec.choose
  else 0

private theorem find_acquiring_hit_of_run {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {t : R} {port : U16}
    {count i : Usize} {r : Option Usize} {w : Nat}
    (hlt : i < count)
    (hh : FindAcquiringHit mem t port i r w) :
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
    {count i i1 : Usize} {r : Option Usize} {w : Nat}
    (hlt : i < count) (hi1 : i + 1#usize = ok i1)
    (hs : FindAcquiringSkip mem t port i w)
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
      ∃ w, Loop.LoopSearchSteps count
        (FindAcquiringSkip mem t port) (FindAcquiringHit mem t port) none at_ out w :=
  Loop.loopSearchSteps_iff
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
          exact Or.inr ⟨⟨0, .empty hrow⟩, hrest⟩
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
            exact Or.inl ⟨0, .found hrow hcond⟩
          | false =>
            simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h1'
            obtain ⟨at1, hat1, hrest⟩ := Library.bind_ok_inv h1'
            cases Library.ok_inj (hi1.symm.trans hat1)
            exact Or.inr ⟨⟨0, .mismatch hrow hcond⟩, hrest⟩
      · intro hstep
        exact hstep.elim
          (fun hhit => hhit.elim fun _ hh => find_acquiring_hit_of_run hlt' hh)
          (fun hsk => hsk.1.elim fun _ hs => find_acquiring_skip_of_run hlt' hi1 hs hsk.2))

theorem find_acquiring_loop_of_run {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {t : R} {port : U16}
    {count at_ : Usize} {out : Option Usize} {w : Nat}
    (run : Loop.LoopSearchSteps count
      (FindAcquiringSkip mem t port) (FindAcquiringHit mem t port) none at_ out w) :
    Udp.find_acquiring_loop mem t port count at_ = ok out :=
  (find_acquiring_loop_iff mem t port count at_ out).mpr ⟨w, run⟩

theorem find_acquiring_to_run {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {self : Udp X M P R AD} {port : U16}
    {out : Option Usize}
    (h : Udp.find_acquiring mem self port = ok out) :
    FindAcquiringRun mem self port out (findAcquiringSteps mem self port) := by
  unfold Udp.find_acquiring at h
  obtain ⟨b, hb, h1⟩ := Library.bind_ok_inv h
  have hbr := bootstrap_mode_acquiring_to_run hb
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h1
    subst h1
    have run : FindAcquiringRun mem self port none (1 + 1) := .off hbr
    have hst : findAcquiringSteps mem self port = 1 + 1 := by
      unfold findAcquiringSteps
      have hex : ∃ o s, FindAcquiringRun mem self port o s := ⟨none, 1 + 1, run⟩
      rw [dite_eq_left hex]
      exact (FindAcquiringRun.det hex.choose_spec.choose_spec run).2
    rwa [hst]
  | true =>
    simp only [↓reduceIte] at h1
    obtain ⟨count, hcnt, hloop⟩ := Library.bind_ok_inv h1
    obtain ⟨w_loop, hrun⟩ := (find_acquiring_loop_iff mem self.rows port count 0#usize out).mp hloop
    have run : FindAcquiringRun mem self port out (1 + 1 + w_loop) := .on hbr hcnt hrun
    have hst : findAcquiringSteps mem self port = 1 + 1 + w_loop := by
      unfold findAcquiringSteps
      have hex : ∃ o s, FindAcquiringRun mem self port o s := ⟨out, 1 + 1 + w_loop, run⟩
      rw [dite_eq_left hex]
      exact (FindAcquiringRun.det hex.choose_spec.choose_spec run).2
    rwa [hst]

theorem find_acquiring_of_run {X M P R AD : Type}
    {mem : memory.Memory X M P R AD} {self : Udp X M P R AD} {port : U16}
    {out : Option Usize} {steps : Nat}
    (run : FindAcquiringRun mem self port out steps) :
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
      FindAcquiringRun mem self port out (findAcquiringSteps mem self port) :=
  ⟨find_acquiring_to_run, find_acquiring_of_run⟩

end UdpEffect
