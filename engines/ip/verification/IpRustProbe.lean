import IpRustRoutes
import IpRustQueries

/-! # Path MTU probes confirmed (`probeSucceeded`)

`engine.Ip.probe_succeeded` (`src/engine.rs`) checks the confirmation
against `IpSpec.ProbeSucceeded` (`probe_confirms`), queues the
`PathMtuChanged` notice and raises every entry of the path
(`raise_paths`). This file proves its leaves under `Rel`:

* `path_on_spec`: the engine's path test is the spec's `PathMtu.on` of the
  entry's view, for an entry whose addresses are of one family
  (`Rel.pathFamily`).
* `probe_pending_spec`: the scan for a pending probe is the second conjunct
  of `ProbeSucceeded`.

Still open (next round): `blocks_probe`/`probe_allowed` against
`ProbeAllowed` on the state with the path's own probe cleared,
`raise_paths` against the map of `Machine.probeSucceeded`, and the
two-sided `probe_succeeded_refines` in the `UpperStep` shape. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

variable {B : Type}

theorem length_addr (a : types.Address) : (addr a).length = if isV6 a then 16 else 4 := by
  cases a <;> simp [addr, isV6, length_a4, length_a16]

/-- Two addresses with the same octets are of one family. -/
theorem isV6_of_addr {a b : types.Address} (h : addr a = addr b) : isV6 a = isV6 b := by
  have la := length_addr a
  have lb := length_addr b
  rw [h] at la
  cases ha : isV6 a <;> cases hb : isV6 b <;> simp_all

/-- `same` is octet equality. -/
theorem same_eq (a b : types.Address) :
    (isV6 a == isV6 b && addr a == addr b) = (addr a == addr b) := by
  by_cases e : addr a = addr b
  · simp [e, isV6_of_addr e]
  · simp [e]

/-- The engine's path test is the spec's on the entry's view, for an entry
whose two addresses are of one family. -/
theorem path_on_spec (e : engine.PathMtu) (fam : isV6 e.source = isV6 e.destination)
    (src dst : types.Address) (tos : U8) :
    engine.path_on e src dst tos = ok ((path e).on (isV6 dst) (addr src) (addr dst) tos.val) := by
  unfold engine.path_on
  simp only [is_v6_spec, same_spec, bind_ok, same_eq, engine.route_tos]
  simp only [path, IpSpec.PathMtu.on, IpSpec.routeTos]
  rw [fam]
  by_cases v : isV6 e.destination = isV6 dst
  · rw [v]
    cases isV6 dst
    · by_cases t : e.tos = tos
      · simp [t]
      · have : ¬ e.tos.val = tos.val := fun h => t (UScalar.eq_of_val_eq h)
        simp [t, this]
    · by_cases t : e.tos = 0#u8
      · simp [t]
      · have : ¬ e.tos.val = 0 := fun h => t (UScalar.eq_of_val_eq h)
        simp [t, this]
  · simp [v]

/-- Under `Rel`, every row of the Path MTU table has addresses of one family. -/
theorem paths_family {Q S F H : Usize} {bytes : B → List U8} {s : engine.Ip B Q S F H}
    {m : IpSpec.Machine} (rel : Rel bytes s m) {xs : List engine.PathMtu}
    (hm : m.pathMtu = xs.map path) : ∀ e ∈ xs, isV6 e.source = isV6 e.destination := by
  intro e mem
  have h := rel.pathFamily (path e) (by rw [hm]; exact List.mem_map_of_mem mem)
  simp only [path, length_addr] at h
  cases a : isV6 e.source <;> cases b : isV6 e.destination <;> simp_all

/-- The pending-probe test of one entry, as the spec states it. -/
def pendingOn (v : Bool) (src dst : List UInt8) (tos mtu : Nat) (p : IpSpec.PathMtu) : Bool :=
  p.on v src dst tos && p.probeMtu == some mtu && decide (p.mtu < mtu)

/-- The scan for a pending probe from row `i`. -/
theorem probe_pending_loop_spec {Q S F H : Usize} (s : engine.Ip B Q S F H)
    {xs : List engine.PathMtu} (h : RowsHolds s.paths xs)
    (fam : ∀ e ∈ xs, isV6 e.source = isV6 e.destination)
    (src dst : types.Address) (tos : U8) (mtu : U32) :
    ∀ n (i : Usize), xs.length - i.val = n → i.val ≤ xs.length →
      engine.Ip.probe_pending_loop s src dst tos mtu i =
        ok (((xs.drop i.val).map path).any
          (pendingOn (isV6 dst) (addr src) (addr dst) tos.val mtu.val))
  | n, i, hn, hi => by
    rw [engine.Ip.probe_pending_loop]
    have hl := h.1
    by_cases lt : i < s.paths.len
    · have lt' : i.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have get := rows_get_spec h i
      rw [List.getElem?_eq_getElem lt'] at get
      have drop : xs.drop i.val = xs[i.val] :: xs.drop (i.val + 1) := List.drop_eq_getElem_cons lt'
      obtain ⟨i2, hi2, hv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp at hv
      have rest := probe_pending_loop_spec s h fam src dst tos mtu (n - 1) i2 (by omega)
        (by omega)
      rw [hv] at rest
      have fe := fam xs[i.val] (List.getElem_mem lt')
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, get, drop, List.map_cons,
        List.any_cons, hi2, rest]
      generalize xs[i.val] = e at fe ⊢
      have pv : ∀ p : U32, p.val = mtu.val ↔ p = mtu :=
        fun p => ⟨UScalar.eq_of_val_eq, fun h => h ▸ rfl⟩
      have lv : e.mtu < mtu ↔ e.mtu.val < mtu.val := UScalar.lt_equiv _ _
      have pm : (path e).probeMtu = e.probe_mtu.map (·.val) := rfl
      have pmt : (path e).mtu = e.mtu.val := rfl
      have po : ∀ o : Option U32, engine.path_on ⟨e.source, e.destination, e.tos, e.mtu,
          e.last_error, e.last_increase, e.last_probe, o⟩ src dst tos =
          ok ((path e).on (isV6 dst) (addr src) (addr dst) tos.val) := by
        intro o
        rw [path_on_spec ⟨e.source, e.destination, e.tos, e.mtu, e.last_error, e.last_increase,
          e.last_probe, o⟩ fe]
        simp [path, IpSpec.PathMtu.on]
      generalize hon : (path e).on (isV6 dst) (addr src) (addr dst) tos.val = on at po
      cases hp : e.probe_mtu with
      | none => cases on <;> simp [hp, po, pendingOn, hon, pm]
      | some p =>
        by_cases hq : p = mtu <;> by_cases hm : e.mtu.val < mtu.val <;> cases on <;>
          simp [pendingOn, hp, hq, pv, lv, hm, hon, po, pm, pmt]
    · have ge : xs.length ≤ i.val := by
        have : ¬ s.paths.len.val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, List.drop_eq_nil_of_le ge,
        List.map_nil, List.any_nil]
  termination_by n => n
  decreasing_by omega

/-- The scan for a pending probe is `ProbeSucceeded`'s pending entry: some
entry of the path holds a probe of `mtu` above its estimate. -/
theorem probe_pending_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : types.Address) (tos : U8) (mtu : U32) :
    engine.Ip.probe_pending inst s src dst tos mtu =
      ok (decide (∃ e ∈ m.pathMtu, e.on (isV6 dst) (addr src) (addr dst) tos.val = true ∧
        e.probeMtu = some mtu.val ∧ e.mtu < mtu.val)) := by
  obtain ⟨xs, h, hm⟩ := rel.paths
  unfold engine.Ip.probe_pending
  rw [probe_pending_loop_spec s h (paths_family rel hm) src dst tos mtu _ 0#usize rfl (by simp),
    show (0#usize : Usize).val = 0 from rfl, List.drop_zero, ← hm]
  congr 1
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff]
  simp [pendingOn, and_assoc]

end IpRust
