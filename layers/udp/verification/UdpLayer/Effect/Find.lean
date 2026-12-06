import FictionetLayerUdp.Groups.Udp_find_loop
import UdpLayer.Effect.Takes
import UdpLayer.Effect.FromRemote
import CoreProofs.Lemmas.Loop.Steps
import Library

/-! # `Udp::find`, the one place proofs read it

`Udp::find` walks socket rows `0 .. count - 1` and returns the lowest index
holding a socket bound to nonzero `port` whose `takes` and `from_remote` checks
both succeed, or `none` if no row matches.

`find_effect` states its run as `FindRun`, using `Loop.LoopSearchSteps` for
`Udp.find_loop` and summing the call steps with `takes` and `from_remote`. This
is the only file that unfolds `Udp.find` or `Udp.find_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- A table row at `at_` skipped by `Udp.find_loop` and the helper steps it
took: either empty (`0` helper steps) or occupied by a socket that does not
match (`takes` + `from_remote`). -/
inductive FindSkip {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (t : R) (port : U16) (specific1 : Option fictionet_core.addresses.Address)
    (source : fictionet_core.addresses.Address) (source_port : U16) :
    Usize → Nat → Prop
  /-- Empty table slot. -/
  | empty {at_ : Usize}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok none) :
      FindSkip mem t port specific1 source source_port at_ 0
  /-- Occupied slot whose socket does not take the datagram. -/
  | mismatch {at_ : Usize} {sk : Socket M P} {bt br : Bool} {w_takes w_remote : Nat}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok (some sk))
      (takes_run : TakesRun sk.address specific1 bt w_takes)
      (remote_run : FromRemoteRun sk.remote source source_port br w_remote)
      (no_hit : ((((sk.port = port) && (port != 0#u16)) && bt) && br) = false) :
      FindSkip mem t port specific1 source source_port at_ (w_takes + w_remote)

/-- A table row at `at_` matched by `Udp.find_loop` and the helper steps it
took (`takes` + `from_remote`). -/
inductive FindHit {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (t : R) (port : U16) (specific1 : Option fictionet_core.addresses.Address)
    (source : fictionet_core.addresses.Address) (source_port : U16) :
    Usize → Option Usize → Nat → Prop
  /-- Occupied slot whose socket takes the datagram. -/
  | found {at_ : Usize} {sk : Socket M P} {bt br : Bool} {w_takes w_remote : Nat}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok (some sk))
      (takes_run : TakesRun sk.address specific1 bt w_takes)
      (remote_run : FromRemoteRun sk.remote source source_port br w_remote)
      (hit : ((((sk.port = port) && (port != 0#u16)) && bt) && br) = true) :
      FindHit mem t port specific1 source source_port at_ (some at_) (w_takes + w_remote)

/-- What a run of `Udp.find` answers and the steps it takes. -/
inductive FindRun {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (port : U16)
    (specific1 : Option fictionet_core.addresses.Address)
    (source : fictionet_core.addresses.Address) (source_port : U16) :
    Option Usize → Nat → Prop
  /-- Reads `count` and runs `Udp.find_loop` from `0`. -/
  | mk {count : Usize} {out : Option Usize} {w_loop : Nat}
      (count_ok : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok count)
      (loop_run : Loop.LoopSearchSteps count
        (FindSkip mem self.rows port specific1 source source_port)
        (FindHit mem self.rows port specific1 source source_port)
        none 0#usize out w_loop) :
      FindRun mem self port specific1 source source_port out (1 + w_loop)

private theorem find_skip_det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {specific1 : Option fictionet_core.addresses.Address}
    {source : fictionet_core.addresses.Address} {source_port : U16}
    {at_ : Usize} {w1 w2 : Nat}
    (s1 : FindSkip mem t port specific1 source source_port at_ w1)
    (s2 : FindSkip mem t port specific1 source source_port at_ w2) :
    w1 = w2 := by
  match s1 with
  | .empty (row := hr1) =>
    match s2 with
    | .empty .. => rfl
    | .mismatch (row := hr2) .. => cases Library.ok_inj (hr1.symm.trans hr2)
  | .mismatch (row := hr1) (takes_run := ht1) (remote_run := hfr1) .. =>
    match s2 with
    | .empty (row := hr2) => cases Library.ok_inj (hr1.symm.trans hr2)
    | .mismatch (row := hr2) (takes_run := ht2) (remote_run := hfr2) .. =>
      cases Option.some.inj (Library.ok_inj (hr1.symm.trans hr2))
      obtain ⟨_, rfl⟩ := TakesRun.det ht1 ht2
      obtain ⟨_, rfl⟩ := FromRemoteRun.det hfr1 hfr2
      rfl

private theorem find_hit_det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {specific1 : Option fictionet_core.addresses.Address}
    {source : fictionet_core.addresses.Address} {source_port : U16}
    {at_ : Usize} {o1 o2 : Option Usize} {w1 w2 : Nat}
    (h1 : FindHit mem t port specific1 source source_port at_ o1 w1)
    (h2 : FindHit mem t port specific1 source source_port at_ o2 w2) :
    o1 = o2 ∧ w1 = w2 := by
  match h1 with
  | .found (row := hr1) (takes_run := ht1) (remote_run := hfr1) .. =>
    match h2 with
    | .found (row := hr2) (takes_run := ht2) (remote_run := hfr2) .. =>
      cases Option.some.inj (Library.ok_inj (hr1.symm.trans hr2))
      obtain ⟨_, rfl⟩ := TakesRun.det ht1 ht2
      obtain ⟨_, rfl⟩ := FromRemoteRun.det hfr1 hfr2
      exact ⟨rfl, rfl⟩

private theorem find_skip_hit_contra {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {specific1 : Option fictionet_core.addresses.Address}
    {source : fictionet_core.addresses.Address} {source_port : U16}
    {at_ : Usize} {out : Option Usize} {w1 w2 : Nat}
    (hs : FindSkip mem t port specific1 source source_port at_ w1)
    (hh : FindHit mem t port specific1 source source_port at_ out w2) :
    False := by
  match hh with
  | .found (row := hr2) (takes_run := ht2) (remote_run := hfr2) (hit := hhit) =>
    match hs with
    | .empty (row := hr1) => cases Library.ok_inj (hr1.symm.trans hr2)
    | .mismatch (row := hr1) (takes_run := ht1) (remote_run := hfr1) (no_hit := hno) =>
      cases Option.some.inj (Library.ok_inj (hr1.symm.trans hr2))
      obtain ⟨rfl, _⟩ := TakesRun.det ht1 ht2
      obtain ⟨rfl, _⟩ := FromRemoteRun.det hfr1 hfr2
      rw [hno] at hhit
      cases hhit

/-- Every run of `Udp.find` produces the same result and step count. -/
theorem FindRun.det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {port : U16}
    {specific1 : Option fictionet_core.addresses.Address}
    {source : fictionet_core.addresses.Address} {source_port : U16}
    {o1 o2 : Option Usize} {s1 s2 : Nat}
    (r1 : FindRun mem self port specific1 source source_port o1 s1)
    (r2 : FindRun mem self port specific1 source source_port o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1 with
  | .mk (count_ok := hc1) (loop_run := hl1) =>
    match r2 with
    | .mk (count_ok := hc2) (loop_run := hl2) =>
      cases Library.ok_inj (hc1.symm.trans hc2)
      obtain ⟨rfl, rfl⟩ := Loop.LoopSearchSteps.det hl1 hl2
        (fun _ _ _ s1 s2 => find_skip_det s1 s2)
        (fun _ _ _ _ _ h1 h2 => find_hit_det h1 h2)
        (fun _ _ _ _ hs hh => find_skip_hit_contra hs hh)
      exact ⟨rfl, rfl⟩

/-- Exact step count of `Udp.find` from its inputs. -/
noncomputable def findSteps {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (port : U16)
    (specific1 : Option fictionet_core.addresses.Address)
    (source : fictionet_core.addresses.Address) (source_port : U16) : Nat :=
  open Classical in
  if h : ∃ out w, FindRun mem self port specific1 source source_port out w then
    h.choose_spec.choose
  else 0

private theorem find_hit_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {specific1 : Option fictionet_core.addresses.Address}
    {source : fictionet_core.addresses.Address} {source_port : U16}
    {count i : Usize} {r : Option Usize} {w : Nat}
    (hlt : i < count)
    (hh : FindHit mem t port specific1 source source_port i r w) :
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
    {count i i1 : Usize} {r : Option Usize} {w : Nat}
    (hlt : i < count) (hi1 : i + 1#usize = ok i1)
    (hs : FindSkip mem t port specific1 source source_port i w)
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
      ∃ w, Loop.LoopSearchSteps count
        (FindSkip mem t port specific1 source source_port)
        (FindHit mem t port specific1 source source_port) none at_ out w :=
  Loop.loopSearchSteps_iff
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
          exact Or.inr ⟨⟨0, .empty hrow⟩, hrest⟩
        | some sk =>
          obtain ⟨bt, hbt, h2⟩ := Library.bind_ok_inv h1
          obtain ⟨br, hbr, h3⟩ := Library.bind_ok_inv h2
          have htr := takes_to_run hbt
          have hfr := from_remote_to_run hbr
          cases hcond : (((sk.port = port) && (port != 0#u16)) && bt) && br with
          | true =>
            simp only [hcond, ↓reduceIte, Result.ok.injEq] at h3
            subst h3
            exact Or.inl ⟨_, .found hrow htr hfr hcond⟩
          | false =>
            simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h3
            obtain ⟨at1, hat1, hrest⟩ := Library.bind_ok_inv h3
            cases Library.ok_inj (hi1.symm.trans hat1)
            exact Or.inr ⟨⟨_, .mismatch hrow htr hfr hcond⟩, hrest⟩
      · intro hstep
        exact hstep.elim
          (fun hhit => hhit.elim fun _ hh => find_hit_of_run hlt' hh)
          (fun hsk => hsk.1.elim fun _ hs => find_skip_of_run hlt' hi1 hs hsk.2))

theorem find_loop_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {specific1 : Option fictionet_core.addresses.Address}
    {source : fictionet_core.addresses.Address} {source_port : U16}
    {count at_ : Usize} {out : Option Usize} {w : Nat}
    (run : Loop.LoopSearchSteps count
      (FindSkip mem t port specific1 source source_port)
      (FindHit mem t port specific1 source source_port) none at_ out w) :
    Udp.find_loop mem t port specific1 source source_port count at_ = ok out :=
  (find_loop_iff mem t port specific1 source source_port count at_ out).mpr ⟨w, run⟩

theorem find_to_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {port : U16}
    {specific1 : Option fictionet_core.addresses.Address}
    {source : fictionet_core.addresses.Address} {source_port : U16}
    {out : Option Usize}
    (h : Udp.find mem self port specific1 source source_port = ok out) :
    FindRun mem self port specific1 source source_port out
      (findSteps mem self port specific1 source source_port) := by
  unfold Udp.find at h
  obtain ⟨count, hcnt, hloop⟩ := Library.bind_ok_inv h
  obtain ⟨w_loop, hrun⟩ :=
    (find_loop_iff mem self.rows port specific1 source source_port count 0#usize out).mp hloop
  have run : FindRun mem self port specific1 source source_port out (1 + w_loop) :=
    .mk hcnt hrun
  have hst : findSteps mem self port specific1 source source_port = 1 + w_loop := by
    unfold findSteps
    have hex : ∃ o s, FindRun mem self port specific1 source source_port o s :=
      ⟨out, 1 + w_loop, run⟩
    rw [dite_eq_left hex]
    exact (FindRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem find_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {port : U16}
    {specific1 : Option fictionet_core.addresses.Address}
    {source : fictionet_core.addresses.Address} {source_port : U16}
    {out : Option Usize} {steps : Nat}
    (run : FindRun mem self port specific1 source source_port out steps) :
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
      FindRun mem self port specific1 source source_port out
        (findSteps mem self port specific1 source source_port) :=
  ⟨find_to_run, find_of_run⟩

end UdpEffect
