import IpRustRoutes
import IpRustQueries
import IpRustStep

/-! # Path MTU probes confirmed (`probeSucceeded`)

`engine.Ip.probe_succeeded` (`src/engine.rs`) checks the confirmation
against `IpSpec.ProbeSucceeded` (`probe_confirms`), queues the
`PathMtuChanged` notice and raises every entry of the path
(`raise_paths`); a confirmation that does not hold queues
`RefusedSetting`. Under `Rel`:

* `path_on_spec`: the engine's path test is the spec's `PathMtu.on` of the
  entry's view, for an entry whose addresses are of one family
  (`Rel.pathFamily`).
* `probe_pending_spec`: the scan for a pending probe is the second conjunct
  of `ProbeSucceeded`.
* `blocks_probe_spec`, `probe_allowed_spec`: the probe test is
  `ProbeAllowed`, on the state with the path's own probes cleared when
  asked (`clearOn`). The interval sums fit 64 bits by `Rel.pathTimes`.
* `probe_confirms_spec`: the confirmation test is `ProbeSucceeded`.
* `raise_paths_spec`, `raise_rel`: the raised rows are the map of
  `Machine.probeSucceeded`, and the state after is related.
* `probe_succeeded_refines`: two-sided, in the `UpperStep` shape;
  `CallStep.of_probe_succeeded` makes a taken confirmation a call of a run.

No reachable state yet holds a pending probe: `send::probe` is a stub that
refuses, so no Path MTU row has `probe_mtu` set. The taken branch of
`probe_succeeded_refines` gets its witness once the Rust `probe4`/`probe6`
exist (brief step 2) and `probe_refines` concludes a pending row. The refused
branch is reached from the constructor (`IpRustRun.run_probe_refused`); the
spec's taken and refused confirmations on a concrete probed path are
`IpSatisfiable.ProbeRuns`. -/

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

/-! ## Whether a probe may be sent (`IpSpec.ProbeAllowed`) -/

/-- `ProbeAllowed`'s clause for one entry `p`: an entry that counts for the
path (IPv6: the path itself; IPv4: any entry for the destination) holds no
Too Big in the last five minutes, no probe in the last probe interval and,
for IPv4, no increase in the last minute (RFC 1191 3, RFC 8201 4). -/
def Unblocked (interval now : Nat) (ipv6 : Bool) (src dst : List UInt8) (tos : Nat)
    (p : IpSpec.PathMtu) : Prop :=
  (if ipv6 then p.on true src dst tos = true else p.ipv6 = false ∧ p.destination = dst) →
    (∀ t, p.lastError = some t → t + 300000 ≤ now) ∧
    (∀ t, p.lastProbe = some t → t + interval ≤ now) ∧
    (ipv6 = false → ∀ t, p.lastIncrease = some t → t + 60000 ≤ now)

theorem probeAllowed_iff (cfg : IpSpec.Config) (m : IpSpec.Machine) (ipv6 : Bool)
    (src dst : List UInt8) (tos : Nat) :
    IpSpec.ProbeAllowed cfg m ipv6 src dst tos ↔
      (if ipv6 then cfg.discover6 else cfg.discover4) = true ∧
        ∀ e ∈ m.pathMtu, Unblocked cfg.probeInterval m.now ipv6 src dst tos e := Iff.rfl

/-- The entry with its own probe cleared, when `cleared` and it is on the
path: `ProbeSucceeded` asks `ProbeAllowed` of the state where the probe
being confirmed does not count. -/
def clearOn (cleared ipv6 : Bool) (src dst : List UInt8) (tos : Nat) (p : IpSpec.PathMtu) :
    IpSpec.PathMtu :=
  if cleared && p.on ipv6 src dst tos then { p with lastProbe := none } else p

theorem clearOn_fields (c v : Bool) (s d : List UInt8) (t : Nat) (p : IpSpec.PathMtu) :
    (clearOn c v s d t p).ipv6 = p.ipv6 ∧ (clearOn c v s d t p).source = p.source ∧
    (clearOn c v s d t p).destination = p.destination ∧ (clearOn c v s d t p).tos = p.tos ∧
    (clearOn c v s d t p).lastError = p.lastError ∧
    (clearOn c v s d t p).lastIncrease = p.lastIncrease ∧
    (clearOn c v s d t p).lastProbe = (if c && p.on v s d t then none else p.lastProbe) := by
  unfold clearOn; split <;> simp_all

theorem clearOn_on (c v : Bool) (s d : List UInt8) (t : Nat) (p : IpSpec.PathMtu)
    (v' : Bool) (s' d' : List UInt8) (t' : Nat) :
    (clearOn c v s d t p).on v' s' d' t' = p.on v' s' d' t' := by
  obtain ⟨h1, h2, h3, h4, -⟩ := clearOn_fields c v s d t p
  simp only [IpSpec.PathMtu.on, h1, h2, h3, h4]

/-- What `blocks_probe` computes for one entry, on the spec's view. -/
def blocked (interval now : Nat) (ipv6 : Bool) (src dst : List UInt8) (tos : Nat)
    (cleared : Bool) (p : IpSpec.PathMtu) : Bool :=
  (if ipv6 then p.on ipv6 src dst tos else !p.ipv6 && p.destination == dst) &&
    ((match p.lastError with
      | some t => decide (now < t + 300000)
      | none => false) ||
     (match p.lastProbe with
      | some t => !(cleared && p.on ipv6 src dst tos) && decide (now < t + interval)
      | none => false) ||
     (match p.lastIncrease with
      | some t => !ipv6 && decide (now < t + 60000)
      | none => false))

theorem blocked_iff (interval now : Nat) (ipv6 : Bool) (src dst : List UInt8) (tos : Nat)
    (cleared : Bool) (p : IpSpec.PathMtu) :
    blocked interval now ipv6 src dst tos cleared p = false ↔
      Unblocked interval now ipv6 src dst tos (clearOn cleared ipv6 src dst tos p) := by
  obtain ⟨h1, -, h3, -, h5, h6, h7⟩ := clearOn_fields cleared ipv6 src dst tos p
  unfold blocked Unblocked
  rw [clearOn_on, h1, h3, h5, h6, h7]
  cases ipv6
  · generalize p.on false src dst tos = on
    cases cleared <;> cases on <;> cases p.lastError <;> cases p.lastProbe <;>
      cases p.lastIncrease <;> simp
  · generalize p.on true src dst tos = on
    cases cleared <;> cases on <;> cases p.lastError <;> cases p.lastProbe <;>
      cases p.lastIncrease <;> simp

/-- `blocks_probe` on an entry whose addresses are of one family and whose
times were read from the clock. -/
theorem blocks_probe_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (self : engine.Ip B Q S F H) (e : engine.PathMtu)
    (fam : isV6 e.source = isV6 e.destination) (times : TimesBelow (path e))
    (src dst : types.Address) (tos : U8) (cleared : Bool) :
    engine.Ip.blocks_probe inst self e src dst tos cleared =
      ok (blocked self.config.probe_interval.val self.now.val (isV6 dst) (addr src) (addr dst)
        tos.val cleared (path e)) := by
  obtain ⟨tE, tI, tP⟩ := times
  have err : ∀ t : U64, e.last_error = some t →
      ∃ z, t + 300000#u64 = ok z ∧ z.val = t.val + 300000 :=
    fun t h => add_ok t _ (by have := tE t.val (by simp [path, h]); simp; omega)
  have inc : ∀ t : U64, e.last_increase = some t →
      ∃ z, t + 60000#u64 = ok z ∧ z.val = t.val + 60000 :=
    fun t h => add_ok t _ (by have := tI t.val (by simp [path, h]); simp; omega)
  have small : (UScalar.cast .U64 self.config.probe_interval).val =
      self.config.probe_interval.val := by
    have : self.config.probe_interval.val < 2 ^ 32 := by scalar_tac
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simp; omega)]
  have prb : ∀ t : U64, e.last_probe = some t →
      ∃ z, t + UScalar.cast .U64 self.config.probe_interval = ok z ∧
        z.val = t.val + self.config.probe_interval.val := fun t h => by
    have := tP t.val (by simp [path, h])
    have : self.config.probe_interval.val < 2 ^ 32 := by scalar_tac
    obtain ⟨z, hz, hzv⟩ := add_ok t (UScalar.cast .U64 self.config.probe_interval)
      (by rw [small]; simp; omega)
    exact ⟨z, hz, by rw [hzv, small]⟩
  have pv : (path e).lastError = e.last_error.map (·.val) := rfl
  have pi : (path e).lastIncrease = e.last_increase.map (·.val) := rfl
  have pp : (path e).lastProbe = e.last_probe.map (·.val) := rfl
  have p6 : (path e).ipv6 = isV6 e.destination := rfl
  have pd : (path e).destination = addr e.destination := rfl
  unfold engine.Ip.blocks_probe blocked
  simp only [is_v6_spec, path_on_spec e fam, same_spec, same_eq, bind_ok, pv, pi, pp, p6, pd]
  generalize (path e).on (isV6 dst) (addr src) (addr dst) tos.val = on
  cases hE : e.last_error with
  | none =>
    cases hP : e.last_probe with
    | none =>
      cases hI : e.last_increase with
      | none => (cases isV6 dst <;> simp_all [lift, UScalar.lt_equiv])
      | some v =>
        obtain ⟨z, hz, hzv⟩ := inc v hI
        (cases isV6 dst <;> simp_all [lift, UScalar.lt_equiv]; split_ifs <;> simp_all)
    | some u =>
      obtain ⟨y, hy, hyv⟩ := prb u hP
      cases hI : e.last_increase with
      | none => (cases isV6 dst <;> simp_all [lift, UScalar.lt_equiv] <;> split_ifs <;> simp_all)
      | some v =>
        obtain ⟨z, hz, hzv⟩ := inc v hI
        (cases isV6 dst <;> simp_all [lift, UScalar.lt_equiv] <;> split_ifs <;> simp_all)
  | some w =>
    obtain ⟨x, hx, hxv⟩ := err w hE
    cases hP : e.last_probe with
    | none =>
      cases hI : e.last_increase with
      | none => (cases isV6 dst <;> simp_all [lift, UScalar.lt_equiv] <;> split_ifs <;> simp_all)
      | some v =>
        obtain ⟨z, hz, hzv⟩ := inc v hI
        (cases isV6 dst <;> simp_all [lift, UScalar.lt_equiv] <;> split_ifs <;> simp_all)
    | some u =>
      obtain ⟨y, hy, hyv⟩ := prb u hP
      cases hI : e.last_increase with
      | none => (cases isV6 dst <;> simp_all [lift, UScalar.lt_equiv] <;> split_ifs <;> simp_all)
      | some v =>
        obtain ⟨z, hz, hzv⟩ := inc v hI
        (cases isV6 dst <;> simp_all [lift, UScalar.lt_equiv] <;> split_ifs <;> simp_all)

/-- Under `Rel`, every time a Path MTU row holds was read from the clock. -/
theorem paths_times {Q S F H : Usize} {bytes : B → List U8} {s : engine.Ip B Q S F H}
    {m : IpSpec.Machine} (rel : Rel bytes s m) {xs : List engine.PathMtu}
    (hm : m.pathMtu = xs.map path) : ∀ e ∈ xs, TimesBelow (path e) :=
  fun e mem => rel.pathTimes (path e) (by rw [hm]; exact List.mem_map_of_mem mem)

/-- The probe test's scan from row `j`: no row from `j` on blocks the probe. -/
theorem probe_allowed_loop_spec {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft)
    (i i1 : U64) (i2 i3 : U8)
    (s : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (i4 i5 : U64)
    (q : fictionet_core.queue.Queue (engine.Output B) Q)
    (q1 : fictionet_core.queue.Queue (engine.Frame B) Q)
    (f : types.Fifo (engine.IcmpOutgoing B) Q)
    (l : types.Links (engine.Delivery B) Q) (c : types.Chain)
    (a : Array U64 Q) (i6 : U64)
    (l1 : types.Links (engine.Reassembly B) S) (c1 : types.Chain)
    (l2 : types.Links (engine.Fragment B) F) (f1 : types.Fifo engine.Recent H)
    (f2 : types.Fifo (engine.Sent B) H) (r : types.Rows engine.PathMtu H)
    (r1 : types.Rows engine.Route H) (r2 : types.Rows types.Address H)
    (l3 : config.List config.Local4) (l4 l5 : config.List U32)
    (l6 l7 l8 : config.List U128)
    (l9 : config.List config.Prefix6) (l10 : config.List U32)
    (l11 : config.List U128) (s1 s2 s3 : config.Set256)
    (i7 i8 i9 i10 i11 i12 i13 : U32) (i14 i15 : U8) (i16 i17 i18 : U32)
    (b b1 b2 : Bool) (o : Option U32) (i19 : U64) (a1 : Array U8 32#usize)
    (source destination : types.Address) (tos : U8) (cleared : Bool)
    {xs : List engine.PathMtu} (h : RowsHolds r xs)
    (fam : ∀ e ∈ xs, isV6 e.source = isV6 e.destination)
    (times : ∀ e ∈ xs, TimesBelow (path e)) :
    ∀ n (j : Usize), xs.length - j.val = n → j.val ≤ xs.length →
      engine.Ip.probe_allowed_loop inst i i1 i2 i3 s i4 i5 q q1 f l c a i6 l1 c1 l2 f1 f2 r r1
        r2 l3 l4 l5 l6 l7 l8 l9 l10 l11 s1 s2 s3 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18
        b b1 b2 o i19 a1 source destination tos cleared j =
        ok (((xs.drop j.val).map path).all (fun p => !blocked i18.val i.val (isV6 destination)
          (addr source) (addr destination) tos.val cleared p))
  | n, j, hn, hj => by
    rw [engine.Ip.probe_allowed_loop]
    have hl := h.1
    by_cases lt : j < r.len
    · have lt' : j.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have get := rows_get_spec h j
      rw [List.getElem?_eq_getElem lt'] at get
      have drop : xs.drop j.val = xs[j.val] :: xs.drop (j.val + 1) :=
        List.drop_eq_getElem_cons lt'
      obtain ⟨j2, hj2, hv⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      simp at hv
      have rest := probe_allowed_loop_spec inst i i1 i2 i3 s i4 i5 q q1 f l c a i6 l1 c1 l2 f1
        f2 r r1 r2 l3 l4 l5 l6 l7 l8 l9 l10 l11 s1 s2 s3 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16
        i17 i18 b b1 b2 o i19 a1 source destination tos cleared h fam times (n - 1) j2
        (by omega) (by omega)
      have fe := fam xs[j.val] (List.getElem_mem lt')
      have te := times xs[j.val] (List.getElem_mem lt')
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, get,
        blocks_probe_spec inst _ _ fe te, drop, List.map_cons, List.all_cons]
      cases hb : blocked i18.val i.val (isV6 destination) (addr source) (addr destination)
        tos.val cleared (path xs[j.val])
      · simp only [Bool.false_eq_true, ↓reduceIte, hj2, bind_ok, rest, hv, Bool.not_false,
          Bool.true_and]
      · simp
    · have ge : xs.length ≤ j.val := by
        have : ¬ r.len.val > j.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, List.drop_eq_nil_of_le ge,
        List.map_nil, List.all_nil]
  termination_by n => n
  decreasing_by omega

/-- `probe_allowed` is `ProbeAllowed` of the related state, with the
path's own probes cleared when `cleared` (the state `ProbeSucceeded` asks it
of). -/
theorem probe_allowed_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : types.Address) (tos : U8) (cleared : Bool) :
    ∃ b, engine.Ip.probe_allowed inst s src dst tos cleared = ok b ∧
      (b = true ↔ IpSpec.ProbeAllowed (conf s.config Q S F H)
        { m with pathMtu := m.pathMtu.map (clearOn cleared (isV6 dst) (addr src) (addr dst)
          tos.val) } (isV6 dst) (addr src) (addr dst) tos.val) := by
  obtain ⟨xs, h, hm⟩ := rel.paths
  unfold engine.Ip.probe_allowed
  simp only [is_v6_spec, bind_ok]
  rw [probeAllowed_iff]
  have en : (if isV6 dst then (conf s.config Q S F H).discover6
      else (conf s.config Q S F H).discover4) =
      (if isV6 dst then s.config.discover6 else s.config.discover4) := rfl
  rw [en]
  have each : (∀ e ∈ (m.pathMtu.map (clearOn cleared (isV6 dst) (addr src) (addr dst) tos.val)),
      Unblocked (conf s.config Q S F H).probeInterval m.now (isV6 dst) (addr src) (addr dst)
        tos.val e) ↔
      ((xs.map path).all (fun p => !blocked s.config.probe_interval.val s.now.val (isV6 dst)
        (addr src) (addr dst) tos.val cleared p)) = true := by
    rw [List.all_eq_true, hm, List.forall_mem_map]
    simp only [List.forall_mem_map, Bool.not_eq_eq_eq_not, Bool.not_true, blocked_iff]
    rw [rel.now]
    rfl
  have loop := probe_allowed_loop_spec inst s.now s.storage s.ttl s.hop_limit s.ids
    s.error_credit s.error_send_credit s.received s.transmitted s.icmp s.delivered
    s.delivered_chain s.serials s.next_serial s.slots s.slot_chain s.fragments s.recent s.sent
    s.paths s.routes s.failed s.config.local4 s.config.broadcast4 s.config.groups4
    s.config.own6 s.config.anycast6 s.config.groups6 s.config.on_link6 s.config.gateways4
    s.config.gateways6 s.config.upper4 s.config.upper6 s.config.known_option6 s.config.mtu4
    s.config.mtu6 s.config.emtu4 s.config.emtu6 s.config.timeout4 s.config.slots
    s.config.mdl_beyond_minute s.config.default_ttl s.config.default_hop_limit
    s.config.error_rate s.config.error_burst s.config.probe_interval s.config.unreachable6
    s.config.discover4 s.config.discover6 s.config.pmtu_age s.config.state_budget
    s.config.id_seed src dst tos cleared h (paths_family rel hm)
    (paths_times rel hm) _ 0#usize rfl (by simp)
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at loop
  cases hv : isV6 dst
  · rw [hv] at each loop
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
    cases hd : s.config.discover4
    · exact ⟨false, by simp, by simp⟩
    · rw [hd] at loop
      exact ⟨_, by simp only [↓reduceIte]; exact loop, by simp only [true_and, each]⟩
  · rw [hv] at each loop
    simp only [↓reduceIte, bind_ok]
    cases hd : s.config.discover6
    · exact ⟨false, by simp, by simp⟩
    · rw [hd] at loop
      exact ⟨_, by simp only [↓reduceIte]; exact loop, by simp only [true_and, each]⟩

/-! ## The confirmation (`IpSpec.ProbeSucceeded`) -/

theorem clearOn_true (v : Bool) (src dst : List UInt8) (tos : Nat) :
    clearOn true v src dst tos =
      fun p => if p.on v src dst tos then { p with lastProbe := none } else p := by
  funext p
  simp [clearOn]

/-- Under `Rel` no Path MTU entry is on a path whose two addresses are of
different families. -/
theorem no_mixed_path {Q S F H : Usize} {bytes : B → List U8} {s : engine.Ip B Q S F H}
    {m : IpSpec.Machine} (rel : Rel bytes s m) {src dst : types.Address}
    (mixed : isV6 src ≠ isV6 dst) (v : Bool) (tos : Nat) :
    ∀ e ∈ m.pathMtu, e.on v (addr src) (addr dst) tos = false := by
  intro e mem
  cases hon : e.on v (addr src) (addr dst) tos
  · rfl
  · exfalso
    have len := rel.pathFamily e mem
    simp only [IpSpec.PathMtu.on, Bool.and_eq_true, beq_iff_eq] at hon
    rw [hon.1.1.2, hon.1.2] at len
    rw [length_addr, length_addr] at len
    cases ha : isV6 src <;> cases hb : isV6 dst <;> simp_all

/-- `probe_confirms` is `ProbeSucceeded` of the related state: the estimate
is a valid MTU for the family, a Path MTU entry of the path holds a pending
probe of it above its estimate, and a probe would be allowed but for the
path's own last probe. -/
theorem probe_confirms_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : types.Address) (tos : U8) (mtu : U32) :
    ∃ b, engine.Ip.probe_confirms inst s src dst tos mtu = ok b ∧
      (b = true ↔ IpSpec.ProbeSucceeded (conf s.config Q S F H) m (isV6 dst) (addr src)
        (addr dst) tos.val mtu.val) := by
  unfold engine.Ip.probe_confirms IpSpec.ProbeSucceeded
  simp only [is_v6_spec, bind_ok]
  by_cases mixed : isV6 src = isV6 dst
  · have same : (isV6 src != isV6 dst) = false := by simp [mixed]
    simp only [same, Bool.false_eq_true, ↓reduceIte]
    have pend := probe_pending_spec inst bytes s m rel src dst tos mtu
    obtain ⟨a, ha, aiff⟩ := probe_allowed_spec inst bytes s m rel src dst tos true
    rw [clearOn_true] at aiff
    have valid : IpSpec.PathMtuValid (conf s.config Q S F H) (isV6 dst) mtu.val ↔
        ¬ mtu < (if isV6 dst then 1280#u32 else 68#u32) ∧
          ¬ mtu > (if isV6 dst then s.config.mtu6 else s.config.mtu4) := by
      unfold IpSpec.PathMtuValid
      cases isV6 dst <;> simp [UScalar.lt_equiv, conf]
    cases hv : isV6 dst
    · rw [hv] at valid pend aiff
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at valid ⊢
      by_cases lo : mtu < 68#u32
      · exact ⟨false, by simp [lo], by simp [valid, lo]⟩
      by_cases hi : mtu > s.config.mtu4
      · exact ⟨false, by simp [lo, hi], by simp [valid, hi]⟩
      simp only [lo, hi, ↓reduceIte, pend, bind_ok]
      by_cases ex : ∃ e ∈ m.pathMtu, e.on false (addr src) (addr dst) tos.val = true ∧
          e.probeMtu = some mtu.val ∧ e.mtu < mtu.val
      · simp only [ex, decide_true, ↓reduceIte, ha]
        refine ⟨a, rfl, ?_⟩
        rw [aiff]
        constructor
        · intro allowed
          obtain ⟨e, mem, on, pm, lt⟩ := ex
          exact ⟨valid.mpr ⟨lo, hi⟩, e, mem, on, pm, lt, allowed⟩
        · rintro ⟨-, e, -, -, -, -, allowed⟩
          exact allowed
      · simp only [ex, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨-, e, mem, on, pm, lt, -⟩
        exact ex ⟨e, mem, on, pm, lt⟩
    · rw [hv] at valid pend aiff
      simp only [↓reduceIte, bind_ok] at valid ⊢
      by_cases lo : mtu < 1280#u32
      · exact ⟨false, by simp [lo], by simp [valid, lo]⟩
      by_cases hi : mtu > s.config.mtu6
      · exact ⟨false, by simp [lo, hi], by simp [valid, hi]⟩
      simp only [lo, hi, ↓reduceIte, pend, bind_ok]
      by_cases ex : ∃ e ∈ m.pathMtu, e.on true (addr src) (addr dst) tos.val = true ∧
          e.probeMtu = some mtu.val ∧ e.mtu < mtu.val
      · simp only [ex, decide_true, ↓reduceIte, ha]
        refine ⟨a, rfl, ?_⟩
        rw [aiff]
        constructor
        · intro allowed
          obtain ⟨e, mem, on, pm, lt⟩ := ex
          exact ⟨valid.mpr ⟨lo, hi⟩, e, mem, on, pm, lt, allowed⟩
        · rintro ⟨-, e, -, -, -, -, allowed⟩
          exact allowed
      · simp only [ex, decide_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_iff]
        rintro ⟨-, e, mem, on, pm, lt, -⟩
        exact ex ⟨e, mem, on, pm, lt⟩
  · have diff : (isV6 src != isV6 dst) = true := by simp [mixed]
    simp only [diff, ↓reduceIte]
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨-, e, mem, on, -⟩
    rw [no_mixed_path rel mixed _ _ e mem] at on
    cases on

/-! ## Raising the estimate (`Machine.probeSucceeded`'s map) -/

/-- Setting a row inside the table. -/
theorem rows_set_spec {T : Type} {N : Usize} {r : types.Rows T N} {xs : List T}
    (h : RowsHolds r xs) (j : Usize) (hj : j.val < xs.length) (x : T) :
    ∃ r', types.Rows.set r j x = ok (true, r') ∧ RowsHolds r' (xs.set j.val x) := by
  obtain ⟨hl, hn, hk⟩ := h
  have jN : j.val < N.val := by omega
  have past : ¬ j ≥ r.len := fun e => by have := (UScalar.le_equiv _ _).mp e; omega
  have inN : ¬ j ≥ N := fun e => by have := (UScalar.le_equiv _ _).mp e; omega
  have ltN : j < N := (UScalar.lt_equiv _ _).mpr jN
  obtain ⟨o, ho, -⟩ := index_mut_ok r.rows j jN
  unfold types.Rows.set
  simp only [past, inN, ltN, decide_false, decide_true, Bool.or_true, massert,
    ↓reduceIte, ho, bind_ok, update_ok _ _ _ jN]
  refine ⟨_, rfl, by simp [hl], by simp; omega, fun k hk' => ?_⟩
  simp only [Aeneas.Std.Array.set_val_eq, List.getElem?_set]
  by_cases e : j.val = k
  · subst e
    simp [hj, hk']
  · simp [e, hk k hk']

/-- `path_at` reads a row of the table. -/
theorem path_at_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (self : engine.Ip B Q S F H) {ys : List engine.PathMtu} (h : RowsHolds self.paths ys)
    (j : Usize) (hj : j.val < ys.length) : engine.Ip.path_at inst self j = ok (true, ys[j.val]) := by
  unfold engine.Ip.path_at
  rw [rows_get_spec h j, List.getElem?_eq_getElem hj]
  simp [engine.copy_path]

/-- A row after a confirmation: on the path, it takes the confirmed estimate,
the time of the increase, and no pending probe. -/
def raised (now : U64) (src dst : types.Address) (tos : U8) (mtu : U32) (e : engine.PathMtu) :
    engine.PathMtu :=
  if (path e).on (isV6 dst) (addr src) (addr dst) tos.val then
    { e with mtu := mtu, last_increase := some now, probe_mtu := none } else e

/-- The spec's map in `Machine.probeSucceeded`. -/
def raise (now : Nat) (ipv6 : Bool) (src dst : List UInt8) (tos mtu : Nat)
    (e : IpSpec.PathMtu) : IpSpec.PathMtu :=
  if e.on ipv6 src dst tos then { e with mtu := mtu, lastIncrease := some now, probeMtu := none }
  else e

theorem path_raised (now : U64) (src dst : types.Address) (tos : U8) (mtu : U32)
    (e : engine.PathMtu) :
    path (raised now src dst tos mtu e) =
      raise now.val (isV6 dst) (addr src) (addr dst) tos.val mtu.val (path e) := by
  unfold raised raise
  split <;> rfl

theorem take_drop_cons {T : Type} (f : T → T) (xs : List T) (j : Nat) (hj : j < xs.length) :
    (xs.take j).map f ++ xs.drop j = (xs.take j).map f ++ xs[j] :: xs.drop (j + 1) ∧
      (xs.take (j + 1)).map f ++ xs.drop (j + 1) = (xs.take j).map f ++ f xs[j] :: xs.drop (j + 1) := by
  refine ⟨by rw [List.drop_eq_getElem_cons hj], ?_⟩
  rw [List.take_succ_eq_append_getElem hj, List.map_append, List.append_assoc]
  simp only [List.map_cons, List.map_nil, List.singleton_append]

theorem set_middle {T : Type} (a b : List T) (x y : T) :
    (a ++ x :: b).set a.length y = a ++ y :: b := by
  simp [List.set_append_right]

/-- The raising scan from row `j`, with the rows before `j` raised. -/
theorem raise_paths_loop_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (now : U64) (i : U64) (i1 i2 : U8)
    (s : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20)
    (i3 i4 : U64)
    (q : fictionet_core.queue.Queue (engine.Output B) Q)
    (q1 : fictionet_core.queue.Queue (engine.Frame B) Q)
    (f : types.Fifo (engine.IcmpOutgoing B) Q)
    (l : types.Links (engine.Delivery B) Q) (c : types.Chain)
    (a : Array U64 Q) (i5 : U64)
    (l1 : types.Links (engine.Reassembly B) S) (c1 : types.Chain)
    (l2 : types.Links (engine.Fragment B) F) (f1 : types.Fifo engine.Recent H)
    (f2 : types.Fifo (engine.Sent B) H)
    (r1 : types.Rows engine.Route H) (r2 : types.Rows types.Address H)
    (c2 : config.Config) (source destination : types.Address)
    (tos : U8) (mtu : U32) (now1 : U64) {xs : List engine.PathMtu}
    (fam : ∀ e ∈ xs, isV6 e.source = isV6 e.destination) :
    ∀ n (j : Usize) (r : types.Rows engine.PathMtu H),
      RowsHolds r ((xs.take j.val).map (raised now1 source destination tos mtu) ++
        xs.drop j.val) →
      xs.length - j.val = n → j.val ≤ xs.length →
      ∃ r', engine.Ip.raise_paths_loop inst now i i1 i2 s i3 i4 q q1 f l c a i5 l1 c1 l2 f1 f2
          r r1 r2 c2 source destination tos mtu now1 j = ok r' ∧
        RowsHolds r' (xs.map (raised now1 source destination tos mtu))
  | n, j, r, h, hn, hj => by
    rw [engine.Ip.raise_paths_loop]
    have hl := h.1
    simp only [List.length_append, List.length_map, List.length_take, List.length_drop] at hl
    by_cases lt : j < r.len
    · have lt' : j.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have pos : 0 < n := by omega
      obtain ⟨now', next⟩ := take_drop_cons (raised now1 source destination tos mtu) xs j.val lt'
      have h0 := h
      rw [now'] at h0
      have len : ((xs.take j.val).map (raised now1 source destination tos mtu)).length =
          j.val := by simp; omega
      have at_ : ((xs.take j.val).map (raised now1 source destination tos mtu) ++
          xs[j.val] :: xs.drop (j.val + 1))[j.val]'(by simp; omega) = xs[j.val] := by
        rw [List.getElem_append_right (by omega)]
        simp [Nat.min_eq_left lt'.le]
      have pa := path_at_spec inst
        { now, storage := i, ttl := i1, hop_limit := i2, ids := s, error_credit := i3,
          error_send_credit := i4, received := q, transmitted := q1, icmp := f, delivered := l,
          delivered_chain := c, serials := a, next_serial := i5, slots := l1, slot_chain := c1,
          fragments := l2, recent := f1, sent := f2, paths := r, routes := r1, failed := r2,
          config := c2 } h0 j (by simp; omega)
      rw [at_] at pa
      obtain ⟨j2, hj2, hv⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
      simp at hv
      have fe := fam xs[j.val] (List.getElem_mem lt')
      simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, pa]
      by_cases on : (path xs[j.val]).on (isV6 destination) (addr source) (addr destination)
          tos.val = true
      · obtain ⟨r4, hr4, h4⟩ := rows_set_spec h0 j (by simp; omega)
          { xs[j.val] with mtu, last_increase := some now1, probe_mtu := none }
        have hraise : raised now1 source destination tos mtu xs[j.val] =
            { xs[j.val] with mtu, last_increase := some now1, probe_mtu := none } := by
          simp [raised, on]
        have sm := set_middle ((xs.take j.val).map (raised now1 source destination tos mtu))
          (xs.drop (j.val + 1)) xs[j.val]
          { xs[j.val] with mtu, last_increase := some now1, probe_mtu := none }
        rw [len] at sm
        rw [sm, ← hraise, ← next] at h4
        obtain ⟨r', run, holds⟩ := raise_paths_loop_spec inst now i i1 i2 s i3 i4 q q1 f l c a
          i5 l1 c1 l2 f1 f2 r1 r2 c2 source destination tos mtu now1 fam (n - 1) j2 r4
          (by rw [hv]; exact h4) (by omega) (by omega)
        refine ⟨r', ?_, holds⟩
        simpa [path_on_spec _ fe, on, hr4, hj2] using run
      · have hraise : raised now1 source destination tos mtu xs[j.val] = xs[j.val] := by
          simp [raised, on]
        have h5 := h0
        rw [← hraise, ← next] at h5
        obtain ⟨r', run, holds⟩ := raise_paths_loop_spec inst now i i1 i2 s i3 i4 q q1 f l c a
          i5 l1 c1 l2 f1 f2 r1 r2 c2 source destination tos mtu now1 fam (n - 1) j2 r
          (by rw [hv]; exact h5) (by omega) (by omega)
        refine ⟨r', ?_, holds⟩
        simpa [path_on_spec _ fe, on, hj2] using run
    · have ge : xs.length ≤ j.val := by
        have : ¬ r.len.val > j.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      refine ⟨r, by simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte], ?_⟩
      rw [List.take_of_length_le ge, List.drop_eq_nil_of_le ge, List.append_nil] at h
      exact h
  termination_by n => n
  decreasing_by all_goals omega

/-- `raise_paths` raises every row of the path. -/
theorem raise_paths_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) {xs : List engine.PathMtu} (h : RowsHolds s.paths xs)
    (fam : ∀ e ∈ xs, isV6 e.source = isV6 e.destination)
    (src dst : types.Address) (tos : U8) (mtu : U32) :
    ∃ r', engine.Ip.raise_paths inst s src dst tos mtu = ok { s with paths := r' } ∧
      RowsHolds r' (xs.map (raised s.now src dst tos mtu)) := by
  obtain ⟨r', run, holds⟩ := raise_paths_loop_spec inst s.now s.storage s.ttl s.hop_limit s.ids
    s.error_credit s.error_send_credit s.received s.transmitted s.icmp s.delivered
    s.delivered_chain s.serials s.next_serial s.slots s.slot_chain s.fragments s.recent s.sent
    s.routes s.failed s.config src dst tos mtu s.now fam _ 0#usize s.paths
    (by simpa using h) rfl (by simp)
  refine ⟨r', ?_, holds⟩
  unfold engine.Ip.raise_paths
  rw [run, bind_ok]

theorem raise_fields (now : Nat) (v : Bool) (src dst : List UInt8) (t mtu : Nat)
    (e : IpSpec.PathMtu) :
    (raise now v src dst t mtu e).ipv6 = e.ipv6 ∧ (raise now v src dst t mtu e).source = e.source ∧
      (raise now v src dst t mtu e).destination = e.destination ∧
      (raise now v src dst t mtu e).tos = e.tos ∧
      (raise now v src dst t mtu e).lastError = e.lastError ∧
      ((raise now v src dst t mtu e).lastIncrease = e.lastIncrease ∨
        (raise now v src dst t mtu e).lastIncrease = some now) ∧
      ((raise now v src dst t mtu e).lastProbe = e.lastProbe) := by
  unfold raise
  split <;> simp

/-- The raised table keeps every path's addresses, so the storage and the
row counts are those before. -/
theorem raise_storage (m : IpSpec.Machine) (now : Nat) (v : Bool) (src dst : List UInt8)
    (t mtu : Nat) :
    { m with pathMtu := m.pathMtu.map (raise now v src dst t mtu) }.storage = m.storage := by
  have keep : ∀ e, (raise now v src dst t mtu e).source.length +
      (raise now v src dst t mtu e).destination.length = e.source.length + e.destination.length :=
    fun e => by rw [(raise_fields now v src dst t mtu e).2.1, (raise_fields now v src dst t mtu e).2.2.1]
  simp only [IpSpec.Machine.storage, IpSpec.storageList, Admission.charge, List.map_map,
    Function.comp_def, keep]

theorem raise_fits (cfg : IpSpec.Config) (m : IpSpec.Machine) (now : Nat) (v : Bool)
    (src dst : List UInt8) (t mtu : Nat) :
    { m with pathMtu := m.pathMtu.map (raise now v src dst t mtu) }.Fits cfg ↔ m.Fits cfg := by
  have st := raise_storage m now v src dst t mtu
  unfold IpSpec.Machine.Fits at st ⊢
  simp only [List.length_map] at st ⊢
  rw [st]

/-- The spec's confirmation is the notice, then the raised table. -/
theorem probeSucceeded_eq (m : IpSpec.Machine) (v : Bool) (src dst : List UInt8) (t mtu : Nat) :
    m.probeSucceeded v src dst t mtu =
      { m.emit (.pathMtuChanged v src dst (IpSpec.routeTos v t) mtu) with
        pathMtu := m.pathMtu.map (raise m.now v src dst t mtu) } := rfl

/-- `raise_paths` from a related state: the spec's raised table, every
other part of the state kept. -/
theorem raise_rel {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : types.Address) (tos : U8) (mtu : U32) :
    ∃ r', engine.Ip.raise_paths inst s src dst tos mtu = ok { s with paths := r' } ∧
      Rel bytes { s with paths := r' }
        { m with pathMtu := (m.pathMtu.map
          (raise m.now (isV6 dst) (addr src) (addr dst) tos.val mtu.val)) } := by
  obtain ⟨xs, h, hm⟩ := rel.paths
  obtain ⟨r', run, holds⟩ := raise_paths_spec inst s h (paths_family rel hm) src dst tos mtu
  refine ⟨r', run, ?_⟩
  have fields := raise_fields m.now (isV6 dst) (addr src) (addr dst) tos.val mtu.val
  have view : (xs.map (raised s.now src dst tos mtu)).map path =
      m.pathMtu.map (raise m.now (isV6 dst) (addr src) (addr dst) tos.val mtu.val) := by
    rw [hm, List.map_map, List.map_map, rel.now]
    exact List.map_congr_left (fun e _ => path_raised s.now src dst tos mtu e)
  have mem : ∀ e ∈ m.pathMtu.map (raise m.now (isV6 dst) (addr src) (addr dst) tos.val mtu.val),
      ∃ e0 ∈ m.pathMtu, e = raise m.now (isV6 dst) (addr src) (addr dst) tos.val mtu.val e0 := by
    intro e he
    obtain ⟨e0, h0, rfl⟩ := List.mem_map.mp he
    exact ⟨e0, h0, rfl⟩
  exact
    { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
      errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
      sizes := rel.sizes, received := rel.received, transmitted := rel.transmitted
      icmp := rel.icmp, delivered := rel.delivered, slots := rel.slots, recent := rel.recent
      sent := rel.sent, paths := ⟨_, holds, view.symm⟩, routes := rel.routes
      failed := rel.failed, controls := rel.controls, errors := rel.errors
      storage := by rw [raise_storage]; exact rel.storage
      fits := (raise_fits _ m _ _ _ _ _ _).mpr rel.fits
      distinct := rel.distinct, oneRoute := rel.oneRoute
      onePath := by
        rw [List.map_map]
        have : ((fun e : IpSpec.PathMtu => (e.ipv6, e.source, e.destination, e.tos)) ∘
            raise m.now (isV6 dst) (addr src) (addr dst) tos.val mtu.val) =
            fun e => (e.ipv6, e.source, e.destination, e.tos) := by
          funext e
          obtain ⟨a, b, c, d, -⟩ := fields e
          simp [a, b, c, d]
        rw [this]
        exact rel.onePath
      pathFamily := fun e he => by
        obtain ⟨e0, h0, rfl⟩ := mem e he
        obtain ⟨-, b, c, -⟩ := fields e0
        rw [b, c]
        exact rel.pathFamily e0 h0
      pathTimes := fun e he => by
        obtain ⟨e0, h0, rfl⟩ := mem e he
        obtain ⟨-, -, -, -, le, li, lp⟩ := fields e0
        obtain ⟨tE, tI, tP⟩ := rel.pathTimes e0 h0
        refine ⟨fun t ht => tE t (le ▸ ht), fun t ht => ?_, fun t ht => tP t (lp ▸ ht)⟩
        rcases li with li | li
        · exact tI t (li ▸ ht)
        · rw [li] at ht
          cases ht
          exact rel.clock
      routeFamily := rel.routeFamily, oneFailed := rel.oneFailed
      clock := rel.clock, recentDeadline := rel.recentDeadline, sentDeadline := rel.sentDeadline, freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid, ids := rel.ids, issued := rel.issued }

theorem route_tos_spec (v : Bool) (t : U8) :
    engine.route_tos v t = ok (if v then 0#u8 else t) := by
  cases v <;> rfl

/-- No `probeSucceeded` step is admitted when the confirmation holds and its
notice does not fit, nor when it does not hold and the refusal does not fit. -/
theorem probeSucceeded_none {cfg : IpSpec.Config} {m : IpSpec.Machine} {v : Bool}
    {src dst : List UInt8} {t mtu : Nat}
    (cases_ : (IpSpec.ProbeSucceeded cfg m v src dst t mtu ∧
        ¬ (m.emit (.pathMtuChanged v src dst (IpSpec.routeTos v t) mtu)).Fits cfg) ∨
      (¬ IpSpec.ProbeSucceeded cfg m v src dst t mtu ∧
        ¬ (m.emit (.refusedSetting mtu)).Fits cfg)) :
    ¬ ∃ m', IpSpec.Admitted cfg m (.probeSucceeded v src dst t mtu) m' := by
  rintro ⟨m', h⟩
  cases h with
  | accept tr room =>
    cases tr with
    | probeSucceeded _ _ _ _ _ ok =>
      rcases cases_ with ⟨-, full⟩ | ⟨bad, -⟩
      · rw [probeSucceeded_eq] at room
        exact full ((raise_fits _ _ _ _ _ _ _ _).mp room)
      · exact bad ok
    | probeSucceededRefused _ _ _ _ _ bad =>
      rcases cases_ with ⟨ok, -⟩ | ⟨-, full⟩
      · exact bad ok
      · exact full room
  | congested lower => exact (lower : False)

/-- A transport's confirmation of a Path MTU probe (RFC 1191 3, RFC 8201 4),
two-sided (`UpperStep`): the engine raises the path's estimate and queues
the notice exactly when the spec admits `probeSucceeded` from the related
state; otherwise nothing changes and no step is admitted. -/
theorem probe_succeeded_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (bytes : B → List U8) (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : types.Address) (tos : U8) (mtu : U32) :
    ∃ r s', engine.Ip.probe_succeeded inst s src dst tos mtu = ok (r, s') ∧
      UpperStep bytes s m (.probeSucceeded (isV6 dst) (addr src) (addr dst) tos.val mtu.val)
        r s' := by
  obtain ⟨b, hb, biff⟩ := probe_confirms_spec inst bytes s m rel src dst tos mtu
  unfold engine.Ip.probe_succeeded
  rw [hb, bind_ok]
  by_cases yes : b = true
  · have succ := biff.mp yes
    simp only [yes, ↓reduceIte, is_v6_spec, route_tos_spec, bind_ok]
    let notice : engine.Output B := .PathMtuChanged
      { source := src, destination := dst, tos := (if isV6 dst then 0#u8 else tos), mtu }
    have nview : output bytes notice = .pathMtuChanged (isV6 dst) (addr src) (addr dst)
        (IpSpec.routeTos (isV6 dst) tos.val) mtu.val := by
      simp only [notice, output, IpSpec.routeTos]
      cases isV6 dst <;> rfl
    have small : (addr src).length + (addr dst).length < 2 ^ 32 := by
      rw [length_addr, length_addr]; split <;> split <;> simp
    obtain ⟨c, hc, hcv⟩ := address_pair src dst (by omega)
    have charge : engine.output_storage inst.coreconvertAsRefSelfSliceU8Inst notice = ok c := by
      simp only [notice, engine.output_storage]; exact hc
    obtain ⟨r, s1, run, cfg, hs, out⟩ := emit_spec bytes inst s m rel notice c charge
      (by rw [nview]; simp only [IpSpec.Output.storage]; exact hcv) (by omega) trivial trivial
    rw [nview] at out
    rw [show engine.Ip.emit inst s (.PathMtuChanged ⟨src, dst, (if isV6 dst then 0#u8 else tos),
      mtu⟩) = ok (r, s1) from run,
      bind_ok]
    by_cases taken : r = true
    · rw [ite_yes taken] at out
      obtain ⟨fit, rel1⟩ := out
      obtain ⟨r', hr', rel2⟩ := raise_rel inst bytes s1 _ rel1 src dst tos mtu
      refine ⟨true, { s1 with paths := r' }, by simp [hr', taken], cfg, hs, ?_⟩
      · simp only [↓reduceIte]
        refine ⟨m.probeSucceeded (isV6 dst) (addr src) (addr dst) tos.val mtu.val,
          .accept (.probeSucceeded m _ _ _ _ _ succ) ?_, ?_⟩
        · rw [probeSucceeded_eq]; exact (raise_fits _ _ _ _ _ _ _ _).mpr fit
        · rw [probeSucceeded_eq]; exact rel2
    · rw [ite_no taken] at out
      obtain ⟨same, full⟩ := out
      have rf : r = false := by simpa using taken
      subst rf
      refine ⟨false, s1, by simp, cfg, hs, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨same, probeSucceeded_none (.inl ⟨succ, full⟩)⟩
  · have fail : ¬ IpSpec.ProbeSucceeded (conf s.config Q S F H) m (isV6 dst) (addr src)
        (addr dst) tos.val mtu.val := fun h => yes (biff.mpr h)
    have bf : b = false := by simpa using yes
    simp only [bf, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, s', e, cfg, kept, out⟩ := emit_refused bytes inst s m rel mtu
    refine ⟨r, s', e, cfg, kept, ?_⟩
    by_cases taken : r = true
    · rw [ite_yes taken] at out ⊢
      exact ⟨_, .accept (.probeSucceededRefused m _ _ _ _ _ fail) out.1, out.2⟩
    · rw [ite_no taken] at out ⊢
      exact ⟨out.1, probeSucceeded_none (.inr ⟨fail, out.2⟩)⟩

/-- `step` runs `probe_succeeded` for its message. -/
theorem step_probe_succeeded {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (src dst : types.Address) (tos : U8) (mtu : U32) :
    engine.Ip.step inst s (.ProbeSucceeded src dst tos mtu) =
      engine.Ip.probe_succeeded inst s src dst tos mtu := rfl

/-- A confirmation the engine took is a call of a run. -/
theorem CallStep.of_probe_succeeded {Draft : Type} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} {bytes : B → List U8} {s s' : engine.Ip B Q S F H}
    {m : IpSpec.Machine} (rel : Rel bytes s m) {src dst : types.Address} {tos : U8} {mtu : U32}
    (runs : engine.Ip.probe_succeeded inst s src dst tos mtu = ok (true, s')) :
    ∃ m', CallStep bytes inst (.step (.ProbeSucceeded src dst tos mtu))
      (.probeSucceeded (isV6 dst) (addr src) (addr dst) tos.val mtu.val) s m s' m' := by
  obtain ⟨r, s2, go, up⟩ := probe_succeeded_refines inst bytes s m rel src dst tos mtu
  rw [runs] at go
  simp only [ok.injEq, Prod.mk.injEq] at go
  obtain ⟨hr, hs⟩ := go
  subst hr hs
  exact CallStep.of_upper bytes rel
    (Call.next_step (by rw [step_probe_succeeded]; exact runs)) up

end IpRust
