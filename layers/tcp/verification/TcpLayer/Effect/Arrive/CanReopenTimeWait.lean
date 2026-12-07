import FictionetLayerTcp.Groups.seq_lt32
import Library

/-! # `Conn::can_reopen_time_wait`, the one place proofs read it

`Conn::can_reopen_time_wait self seg` asks `Conn::time_wait_syn_freshness`
whether `seg` is a SYN eligible to reopen a `TIME-WAIT` row:

- `none`: not an eligible SYN on a `TIME-WAIT` row -> `false`.
- `fresh`: eligible SYN that is fresh (`some true`) -> `true`.
- `stale`: eligible SYN that is stale (`some false`) -> `false`.

`can_reopen_time_wait_effect` states a run as `CanReopenTimeWaitRun`. This is
the only file that unfolds `arrive.Conn.can_reopen_time_wait`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- What a run of `arrive.Conn.can_reopen_time_wait` answers. -/
inductive CanReopenTimeWaitRun (self : conn.Conn B E) (seg : arrive.Seg) : Bool → Prop
  /-- Not an eligible SYN on a `TIME-WAIT` row: returns `false`. -/
  | none
      (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM self seg = ok Option.none) :
      CanReopenTimeWaitRun self seg false
  /-- Eligible fresh SYN: may reopen the `TIME-WAIT` row. -/
  | fresh
      (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM self seg = ok (some true)) :
      CanReopenTimeWaitRun self seg true
  /-- Eligible stale SYN: must not reopen the `TIME-WAIT` row. -/
  | stale
      (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM self seg = ok (some false)) :
      CanReopenTimeWaitRun self seg false

/-- Forward direction of `can_reopen_time_wait_effect`. -/
theorem can_reopen_time_wait_to_run {self : conn.Conn B E} {seg : arrive.Seg} {out : Bool}
    (h : arrive.Conn.can_reopen_time_wait iR iM eR eM self seg = ok out) :
    CanReopenTimeWaitRun iR iM eR eM self seg out := by
  unfold arrive.Conn.can_reopen_time_wait at h
  obtain ⟨o, ho, h⟩ := Library.bind_ok_inv h
  cases o with
  | none =>
    cases Library.ok_inj h
    exact .none ho
  | some b =>
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Library.ok_inj h
      exact .stale ho
    | true =>
      simp only [↓reduceIte] at h
      cases Library.ok_inj h
      exact .fresh ho

/-- Backward direction of `can_reopen_time_wait_effect`. -/
theorem can_reopen_time_wait_of_run {self : conn.Conn B E} {seg : arrive.Seg} {out : Bool}
    (run : CanReopenTimeWaitRun iR iM eR eM self seg out) :
    arrive.Conn.can_reopen_time_wait iR iM eR eM self seg = ok out := by
  unfold arrive.Conn.can_reopen_time_wait
  cases run with
  | none fresh =>
    simp only [fresh, bind_ok]
  | fresh fresh =>
    simp only [fresh, bind_ok, ↓reduceIte]
  | stale fresh =>
    simp only [fresh, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- Every run of `arrive.Conn.can_reopen_time_wait` produces the same answer. -/
theorem CanReopenTimeWaitRun.det {self : conn.Conn B E} {seg : arrive.Seg} {b1 b2 : Bool}
    (h1 : CanReopenTimeWaitRun iR iM eR eM self seg b1)
    (h2 : CanReopenTimeWaitRun iR iM eR eM self seg b2) :
    b1 = b2 :=
  Library.ok_inj ((can_reopen_time_wait_of_run iR iM eR eM h1).symm.trans
    (can_reopen_time_wait_of_run iR iM eR eM h2))

/-- `arrive.Conn.can_reopen_time_wait` succeeds with `out` iff
`CanReopenTimeWaitRun` holds. -/
theorem can_reopen_time_wait_effect (self : conn.Conn B E) (seg : arrive.Seg) (out : Bool) :
    arrive.Conn.can_reopen_time_wait iR iM eR eM self seg = ok out ↔
      CanReopenTimeWaitRun iR iM eR eM self seg out :=
  ⟨can_reopen_time_wait_to_run iR iM eR eM, can_reopen_time_wait_of_run iR iM eR eM⟩

/-- When `time_wait_syn_freshness` returns `none`, `can_reopen_time_wait`
answers `false`. -/
theorem can_reopen_time_wait_none_eq {self : conn.Conn B E} {seg : arrive.Seg}
    (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM self seg = ok Option.none) :
    arrive.Conn.can_reopen_time_wait iR iM eR eM self seg = ok false :=
  can_reopen_time_wait_of_run iR iM eR eM (.none fresh)

/-- When `time_wait_syn_freshness` returns `some true`, `can_reopen_time_wait`
answers `true`. -/
theorem can_reopen_time_wait_fresh_eq {self : conn.Conn B E} {seg : arrive.Seg}
    (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM self seg = ok (some true)) :
    arrive.Conn.can_reopen_time_wait iR iM eR eM self seg = ok true :=
  can_reopen_time_wait_of_run iR iM eR eM (.fresh fresh)

/-- When `time_wait_syn_freshness` returns `some false`, `can_reopen_time_wait`
answers `false`. -/
theorem can_reopen_time_wait_stale_eq {self : conn.Conn B E} {seg : arrive.Seg}
    (fresh : arrive.Conn.time_wait_syn_freshness iR iM eR eM self seg = ok (some false)) :
    arrive.Conn.can_reopen_time_wait iR iM eR eM self seg = ok false :=
  can_reopen_time_wait_of_run iR iM eR eM (.stale fresh)

/-- `can_reopen_time_wait` answers `true` iff `time_wait_syn_freshness` returns
`some true`. -/
theorem can_reopen_time_wait_true_iff (self : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.can_reopen_time_wait iR iM eR eM self seg = ok true ↔
      arrive.Conn.time_wait_syn_freshness iR iM eR eM self seg = ok (some true) := by
  constructor
  · intro h
    have run := (can_reopen_time_wait_effect iR iM eR eM self seg true).mp h
    match run with
    | .fresh hf => exact hf
  · exact can_reopen_time_wait_fresh_eq iR iM eR eM

/-- `can_reopen_time_wait` answers `false` iff `time_wait_syn_freshness`
returns `none` or `some false`. -/
theorem can_reopen_time_wait_false_iff (self : conn.Conn B E) (seg : arrive.Seg) :
    arrive.Conn.can_reopen_time_wait iR iM eR eM self seg = ok false ↔
      arrive.Conn.time_wait_syn_freshness iR iM eR eM self seg = ok Option.none ∨
        arrive.Conn.time_wait_syn_freshness iR iM eR eM self seg = ok (some false) := by
  constructor
  · intro h
    have run := (can_reopen_time_wait_effect iR iM eR eM self seg false).mp h
    match run with
    | .none hf => exact Or.inl hf
    | .stale hf => exact Or.inr hf
  · rintro (hf | hf)
    · exact can_reopen_time_wait_none_eq iR iM eR eM hf
    · exact can_reopen_time_wait_stale_eq iR iM eR eM hf

end TcpEffect
