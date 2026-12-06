import FictionetLayerUdp.Groups.Udp_sender_loop
import UdpLayer.Effect.BoundTo
import UdpLayer.Effect.MatchesRemote
import CoreProofs.Lemmas.Loop.Steps
import Library

/-! # `Udp.sender`, the one place proofs read it

`Udp.sender mem self port source destination dst_port` scans the socket table
from index `0` up to `count`, returning the first socket index whose bound port,
local address (`bound_to`), and connected remote (`matches_remote`) match the
quoted datagram.

`sender_effect` states its run as `SenderRun`, using `Loop.LoopSearchSteps` for
`Udp.sender_loop` and summing the call steps with `bound_to` and
`matches_remote`. This is the only file that unfolds `Udp.sender` or
`Udp.sender_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_udp

set_option autoImplicit false

namespace UdpEffect

/-- A table row at `at_` skipped by `Udp.sender_loop` and the helper steps it
took: either empty (`0` helper steps) or occupied by a socket that does not
match (`bound_to` + `matches_remote`). -/
inductive SenderSkip {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (t : R) (port : U16) (source destination : fictionet_core.addresses.Address) (dst_port : U16) :
    Usize → Nat → Prop
  /-- Empty table slot. -/
  | empty {at_ : Usize}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok none) :
      SenderSkip mem t port source destination dst_port at_ 0
  /-- Occupied slot whose socket does not match the quoted datagram. -/
  | mismatch {at_ : Usize} {sk : Socket M P} {b b1 : Bool} {w_mr : Nat}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok (some sk))
      (bound : bound_to sk.address source = ok b)
      (remote_run : MatchesRemoteRun sk.remote destination dst_port b1 w_mr)
      (no_hit : ((((sk.port = port) && (port != 0#u16)) && b) && b1) = false) :
      SenderSkip mem t port source destination dst_port at_ (1 + w_mr)

/-- A table row at `at_` matched by `Udp.sender_loop` and the helper steps it
took (`bound_to` + `matches_remote`). -/
inductive SenderHit {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (t : R) (port : U16) (source destination : fictionet_core.addresses.Address) (dst_port : U16) :
    Usize → Option Usize → Nat → Prop
  /-- Occupied slot whose socket matches the quoted datagram. -/
  | found {at_ : Usize} {sk : Socket M P} {b b1 : Bool} {w_mr : Nat}
      (row : mem.fictionet_corelayerRowsSelf_RowsSocketInst.row t at_ = ok (some sk))
      (bound : bound_to sk.address source = ok b)
      (remote_run : MatchesRemoteRun sk.remote destination dst_port b1 w_mr)
      (hit : ((((sk.port = port) && (port != 0#u16)) && b) && b1) = true) :
      SenderHit mem t port source destination dst_port at_ (some at_) (1 + w_mr)

/-- What a run of `Udp.sender` answers and the steps it takes. -/
inductive SenderRun {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (port : U16)
    (source destination : fictionet_core.addresses.Address) (dst_port : U16) :
    Option Usize → Nat → Prop
  /-- Reads `count` and runs `Udp.sender_loop` from `0`. -/
  | mk {count : Usize} {out : Option Usize} {w_loop : Nat}
      (count_ok : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count self.rows = ok count)
      (loop_run : Loop.LoopSearchSteps count
        (SenderSkip mem self.rows port source destination dst_port)
        (SenderHit mem self.rows port source destination dst_port)
        none 0#usize out w_loop) :
      SenderRun mem self port source destination dst_port out (1 + w_loop)

private theorem sender_skip_det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {source destination : fictionet_core.addresses.Address} {dst_port : U16}
    {at_ : Usize} {w1 w2 : Nat}
    (s1 : SenderSkip mem t port source destination dst_port at_ w1)
    (s2 : SenderSkip mem t port source destination dst_port at_ w2) :
    w1 = w2 := by
  match s1 with
  | .empty (row := hr1) =>
    match s2 with
    | .empty .. => rfl
    | .mismatch (row := hr2) .. => cases Library.ok_inj (hr1.symm.trans hr2)
  | .mismatch (row := hr1) (bound := hb1) (remote_run := hmr1) .. =>
    match s2 with
    | .empty (row := hr2) => cases Library.ok_inj (hr1.symm.trans hr2)
    | .mismatch (row := hr2) (bound := hb2) (remote_run := hmr2) .. =>
      cases Option.some.inj (Library.ok_inj (hr1.symm.trans hr2))
      obtain ⟨_, rfl⟩ := MatchesRemoteRun.det hmr1 hmr2
      rfl

private theorem sender_hit_det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {source destination : fictionet_core.addresses.Address} {dst_port : U16}
    {at_ : Usize} {o1 o2 : Option Usize} {w1 w2 : Nat}
    (h1 : SenderHit mem t port source destination dst_port at_ o1 w1)
    (h2 : SenderHit mem t port source destination dst_port at_ o2 w2) :
    o1 = o2 ∧ w1 = w2 := by
  match h1 with
  | .found (row := hr1) (bound := hb1) (remote_run := hmr1) .. =>
    match h2 with
    | .found (row := hr2) (bound := hb2) (remote_run := hmr2) .. =>
      cases Option.some.inj (Library.ok_inj (hr1.symm.trans hr2))
      obtain ⟨_, rfl⟩ := MatchesRemoteRun.det hmr1 hmr2
      exact ⟨rfl, rfl⟩

private theorem sender_skip_hit_contra {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {source destination : fictionet_core.addresses.Address} {dst_port : U16}
    {at_ : Usize} {out : Option Usize} {w1 w2 : Nat}
    (hs : SenderSkip mem t port source destination dst_port at_ w1)
    (hh : SenderHit mem t port source destination dst_port at_ out w2) :
    False := by
  match hh with
  | .found (row := hr2) (bound := hb2) (remote_run := hmr2) (hit := hhit) =>
    match hs with
    | .empty (row := hr1) => cases Library.ok_inj (hr1.symm.trans hr2)
    | .mismatch (row := hr1) (bound := hb1) (remote_run := hmr1) (no_hit := hno) =>
      cases Option.some.inj (Library.ok_inj (hr1.symm.trans hr2))
      cases Library.ok_inj (hb1.symm.trans hb2)
      obtain ⟨rfl, _⟩ := MatchesRemoteRun.det hmr1 hmr2
      rw [hno] at hhit
      cases hhit

/-- Every run of `Udp.sender` produces the same result and step count. -/
theorem SenderRun.det {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {port : U16}
    {source destination : fictionet_core.addresses.Address} {dst_port : U16}
    {o1 o2 : Option Usize} {s1 s2 : Nat}
    (r1 : SenderRun mem self port source destination dst_port o1 s1)
    (r2 : SenderRun mem self port source destination dst_port o2 s2) :
    o1 = o2 ∧ s1 = s2 := by
  match r1 with
  | .mk (count_ok := hc1) (loop_run := hl1) =>
    match r2 with
    | .mk (count_ok := hc2) (loop_run := hl2) =>
      cases Library.ok_inj (hc1.symm.trans hc2)
      obtain ⟨rfl, rfl⟩ := Loop.LoopSearchSteps.det hl1 hl2
        (fun _ _ _ s1 s2 => sender_skip_det s1 s2)
        (fun _ _ _ _ _ h1 h2 => sender_hit_det h1 h2)
        (fun _ _ _ _ hs hh => sender_skip_hit_contra hs hh)
      exact ⟨rfl, rfl⟩

/-- Exact step count of `Udp.sender` from its inputs. -/
noncomputable def senderSteps {X M P R AD : Type} (mem : memory.Memory X M P R AD)
    (self : Udp X M P R AD) (port : U16)
    (source destination : fictionet_core.addresses.Address) (dst_port : U16) : Nat :=
  open Classical in
  if h : ∃ out w, SenderRun mem self port source destination dst_port out w then
    h.choose_spec.choose
  else 0

private theorem sender_hit_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {source destination : fictionet_core.addresses.Address} {dst_port : U16}
    {count i : Usize} {r : Option Usize} {w : Nat}
    (hlt : i < count)
    (hh : SenderHit mem t port source destination dst_port i r w) :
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
    {count i i1 : Usize} {r : Option Usize} {w : Nat}
    (hlt : i < count) (hi1 : i + 1#usize = ok i1)
    (hs : SenderSkip mem t port source destination dst_port i w)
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
      ∃ w, Loop.LoopSearchSteps count
        (SenderSkip mem t port source destination dst_port)
        (SenderHit mem t port source destination dst_port) none at_ out w :=
  Loop.loopSearchSteps_iff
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
          exact Or.inr ⟨⟨0, .empty hrow⟩, hrest⟩
        | some sk =>
          obtain ⟨b, hb, h2⟩ := Library.bind_ok_inv h1
          obtain ⟨b1, hb1, h3⟩ := Library.bind_ok_inv h2
          have hmr := matches_remote_to_run hb1
          cases hcond : (((sk.port = port) && (port != 0#u16)) && b) && b1 with
          | true =>
            simp only [hcond, ↓reduceIte, Result.ok.injEq] at h3
            subst h3
            exact Or.inl ⟨_, .found hrow hb hmr hcond⟩
          | false =>
            simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h3
            obtain ⟨at1, hat1, hrest⟩ := Library.bind_ok_inv h3
            cases Library.ok_inj (hi1.symm.trans hat1)
            exact Or.inr ⟨⟨_, .mismatch hrow hb hmr hcond⟩, hrest⟩
      · intro hstep
        exact hstep.elim
          (fun hhit => hhit.elim fun _ hh => sender_hit_of_run hlt' hh)
          (fun hsk => hsk.1.elim fun _ hs => sender_skip_of_run hlt' hi1 hs hsk.2))

theorem sender_loop_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {t : R} {port : U16} {source destination : fictionet_core.addresses.Address} {dst_port : U16}
    {count at_ : Usize} {out : Option Usize} {w : Nat}
    (run : Loop.LoopSearchSteps count
      (SenderSkip mem t port source destination dst_port)
      (SenderHit mem t port source destination dst_port) none at_ out w) :
    Udp.sender_loop mem t port source destination dst_port count at_ = ok out :=
  (sender_loop_iff mem t port source destination dst_port count at_ out).mpr ⟨w, run⟩

theorem sender_to_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {port : U16}
    {source destination : fictionet_core.addresses.Address} {dst_port : U16}
    {out : Option Usize}
    (h : Udp.sender mem self port source destination dst_port = ok out) :
    SenderRun mem self port source destination dst_port out
      (senderSteps mem self port source destination dst_port) := by
  unfold Udp.sender at h
  obtain ⟨count, hcnt, hloop⟩ := Library.bind_ok_inv h
  obtain ⟨w_loop, hrun⟩ :=
    (sender_loop_iff mem self.rows port source destination dst_port count 0#usize out).mp hloop
  have run : SenderRun mem self port source destination dst_port out (1 + w_loop) :=
    .mk hcnt hrun
  have hst : senderSteps mem self port source destination dst_port = 1 + w_loop := by
    unfold senderSteps
    have hex : ∃ o s, SenderRun mem self port source destination dst_port o s :=
      ⟨out, 1 + w_loop, run⟩
    rw [dite_eq_left hex]
    exact (SenderRun.det hex.choose_spec.choose_spec run).2
  rwa [hst]

theorem sender_of_run {X M P R AD : Type} {mem : memory.Memory X M P R AD}
    {self : Udp X M P R AD} {port : U16}
    {source destination : fictionet_core.addresses.Address} {dst_port : U16}
    {out : Option Usize} {steps : Nat}
    (run : SenderRun mem self port source destination dst_port out steps) :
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
      SenderRun mem self port source destination dst_port out
        (senderSteps mem self port source destination dst_port) :=
  ⟨sender_to_run, sender_of_run⟩

end UdpEffect
