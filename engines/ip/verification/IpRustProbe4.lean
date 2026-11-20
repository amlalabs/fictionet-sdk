import IpRustEngine
import IpRustSendJumbo6
import IpRustSend6
import IpRustSend4
import IpRustProbe
import IpRustFail
import IpGood

/-! # A Path MTU probe to an IPv4 destination

`send.Ip.probe` (`src/send.rs`) on a probe of size `mtu` (RFC 1191 3).

Spec side:

* `probe_has_entry`: a probe that may go (`ProbeSendable`) has an entry for
  its path, since with none the path's estimate is the first-hop MTU, which
  bounds the probe. So no premise on the path's row is needed.
* `admitted_probe4`: every admitted step of a probe to an IPv4 destination
  is `Transition.probe4` or `Transition.probeRefused`.
* `putPath_at`: putting an entry for a path that has a row replaces that row
  (the Path MTU table holds one row per path).

Engine side, under `Rel`:

* `path_index_spec`: `path_index` is the row of the path's entry, or a row
  past the table when it has none: the row read there is
  `Machine.pathMtu.find?` of the path.
* `probe_path_rel`: `probe_path` on the path's row is `Machine.putPath` of
  the entry with the probe recorded (`probeEntry`).
* `probe_sendable4_spec`: for an IPv4 destination, `probe_sendable` decides
  `ProbeSendable`.
* `probe_refused_spec`: when `probe_sendable` says no, the refusal is the
  spec's `Transition.probeRefused` when it fits, and otherwise nothing
  changes and nothing is admitted.
* `probe4_refines`: the engine's `probe` on any request to an IPv4
  destination, clipped to its buffers as `step` does, is the spec's
  `UpperStep` for `Message.probe`, under `Rel` only.
-/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

set_option linter.unusedSimpArgs false

namespace IpSpec

/-- A probe that may go has an entry for its path: with none, the path's
estimate is the first-hop MTU, which bounds the probe's size. -/
theorem probe_has_entry {cfg : Config} {s : Machine} {r : Send} {mtu : Nat}
    (h : ProbeSendable cfg s r mtu) :
    ∃ e, s.pathMtu.find? (·.on r.ipv6 r.source r.destination r.tos) = some e := by
  rcases h with ⟨_, cap, raised, _⟩
  cases f : s.pathMtu.find? (·.on r.ipv6 r.source r.destination r.tos) with
  | some e => exact ⟨e, rfl⟩
  | none =>
    simp only [Machine.pathEntry, f, Option.getD_none] at raised
    cases hv : r.ipv6 <;> simp [hv] at raised cap <;> omega

/-- `ProbeSendable` for a request to an IPv4 destination. -/
theorem probeSendable4_iff {cfg : Config} {s : Machine} {req : Send} {mtu : Nat}
    (v4 : req.ipv6 = false) :
    ProbeSendable cfg s req mtu ↔
      ProbeAllowed cfg s false req.source req.destination req.tos ∧ mtu ≤ cfg.mtu4 ∧
        (s.pathEntry false req.source req.destination req.tos cfg.mtu4).mtu < mtu ∧
        Sendable4 cfg (s.setPathMtu false req.source req.destination req.tos mtu) req ∧
        req.dontFragment = true ∧
        mtu = 20 + 4 * ((req.options.length + 3) / 4) + req.payload.length := by
  unfold ProbeSendable
  rw [v4]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- Every admitted step of a probe to an IPv4 destination: the probe goes
out whole through a next hop (`Transition.probe4`), or it is refused
because it may not go (`Transition.probeRefused`). A probe is an upper
message, so never congested. -/
theorem admitted_probe4 {cfg : Config} {m m' : Machine} {req : Send} {mtu : Nat}
    (v4 : req.ipv6 = false) (h : Admitted cfg m (.probe req mtu) m') :
    (ProbeSendable cfg m req mtu ∧ ∃ P hop rs, Emits4 m req P ∧
        NextHop cfg m false req.source req.destination req.tos hop rs ∧
        m' = { m.sent4 cfg req P hop rs with pathMtu := m.putPath (probeEntry cfg m req mtu) } ∧
        m'.Fits cfg) ∨
      (¬ ProbeSendable cfg m req mtu ∧ m' = m.emit (.refused req) ∧ m'.Fits cfg) := by
  cases h with
  | accept t room =>
    cases t with
    | probe4 _ _ P hop rs _ ok emits _ route =>
      exact .inl ⟨ok, P, hop, rs, emits, route, rfl, room⟩
    | probe6 _ _ _ _ _ family => exact absurd family (by rw [v4]; simp)
    | probeRefused _ _ bad => exact .inr ⟨bad, rfl, room⟩
  | congested lower => exact lower.elim

/-- The key of a row on a path: its family, addresses and the path's TOS. -/
theorem on_key {e : PathMtu} {v : Bool} {src dst : List UInt8} {tos : Nat}
    (h : e.on v src dst tos = true) :
    (e.ipv6, e.source, e.destination, e.tos) = (v, src, dst, routeTos v tos) := by
  simp only [PathMtu.on, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := h
  simp [a, b, c, d]

theorem on_routeTos (p : PathMtu) (v : Bool) (src dst : List UInt8) (tos : Nat) :
    p.on v src dst (routeTos v tos) = p.on v src dst tos := by
  cases v <;> rfl

/-- Filtering out the items a test holds of, when it holds of item `i` only,
removes item `i`. -/
theorem filter_not_eq_eraseIdx {α : Type} (p : α → Bool) :
    ∀ (L : List α) (i : Nat) (hi : i < L.length), p L[i] = true →
      (∀ j (hj : j < L.length), p L[j] = true → j = i) →
      L.filter (fun x => !p x) = L.eraseIdx i
  | [], i, hi, _, _ => by simp at hi
  | a :: t, 0, _, hp, uniq => by
    simp only [List.getElem_cons_zero] at hp
    simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      List.eraseIdx_cons_zero]
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    cases h : p t[j]
    · simp
    · have := uniq (j + 1) (by simp; omega) (by simpa using h)
      omega
  | a :: t, i + 1, hi, hp, uniq => by
    have pa : p a = false := by
      cases h : p a
      · rfl
      · have := uniq 0 (by simp) (by simpa using h)
        omega
    simp only [List.filter_cons, pa, Bool.not_false, ↓reduceIte, List.eraseIdx_cons_succ]
    congr 1
    exact filter_not_eq_eraseIdx p t i (by simpa using hi) (by simpa using hp)
      (fun j hj pj => by
        have := uniq (j + 1) (by simp; omega) (by simpa using pj)
        omega)

/-- With one row per path, a row on a path is its only one: putting an
entry with that row's key replaces that row. -/
theorem putPath_at {m : Machine} {i : Nat} {e : PathMtu} (he : m.pathMtu[i]? = some e)
    {v : Bool} {src dst : List UInt8} {tos : Nat} (on : e.on v src dst tos = true)
    (d : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (e' : PathMtu)
    (same : (e'.ipv6, e'.source, e'.destination, e'.tos) = (e.ipv6, e.source, e.destination, e.tos)) :
    m.putPath e' = m.pathMtu.eraseIdx i ++ [e'] := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp he
  have k := on_key on
  rw [k] at same
  simp only [Prod.mk.injEq] at same
  obtain ⟨s1, s2, s3, s4⟩ := same
  unfold Machine.putPath
  rw [s1, s2, s3, s4]
  congr 1
  have pred : (fun p : PathMtu => !p.on v src dst (routeTos v tos)) =
      (fun p => !p.on v src dst tos) := by
    funext p; rw [on_routeTos]
  rw [pred]
  refine filter_not_eq_eraseIdx (fun p => p.on v src dst tos) m.pathMtu i hi on ?_
  intro j hj pj
  have e : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos)))[j]'(by simpa) =
      (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos)))[i]'(by simpa) := by
    simp only [List.getElem_map]
    rw [on_key pj, k]
  exact (List.Nodup.getElem_inj d).mp e

/-- A table with one row replaced by one with the same addresses costs what
it did. -/
theorem storage_paths (X : Machine) (Y : List PathMtu)
    (h : storageList (fun p => p.source.length + p.destination.length) Y =
      storageList (fun p => p.source.length + p.destination.length) X.pathMtu) :
    { X with pathMtu := Y }.storage = X.storage := by
  simp only [Machine.storage, h]

theorem fits_paths (cfg : Config) (X : Machine) (Y : List PathMtu)
    (h : storageList (fun p => p.source.length + p.destination.length) Y =
      storageList (fun p => p.source.length + p.destination.length) X.pathMtu)
    (hl : Y.length = X.pathMtu.length) :
    { X with pathMtu := Y }.Fits cfg ↔ X.Fits cfg := by
  have st := storage_paths X Y h
  simp only [Machine.Fits, st, hl]

/-- Recording a probe on a path's row keeps the table's storage and row
count. -/
theorem putPath_same_size {m : Machine} {i : Nat} {e : PathMtu} (he : m.pathMtu[i]? = some e)
    {v : Bool} {src dst : List UInt8} {tos : Nat} (on : e.on v src dst tos = true)
    (d : (m.pathMtu.map (fun e => (e.ipv6, e.source, e.destination, e.tos))).Nodup)
    (lp pm : Option Nat) :
    storageList (fun p => p.source.length + p.destination.length)
        (m.putPath { e with lastProbe := lp, probeMtu := pm }) =
      storageList (fun p => p.source.length + p.destination.length) m.pathMtu ∧
    (m.putPath { e with lastProbe := lp, probeMtu := pm }).length = m.pathMtu.length := by
  have put := putPath_at he on d { e with lastProbe := lp, probeMtu := pm } rfl
  have hi : i < m.pathMtu.length := (List.getElem?_eq_some_iff.mp he).1
  have mi : m.pathMtu[i] = e := (List.getElem?_eq_some_iff.mp he).2
  rw [put]
  refine ⟨?_, ?_⟩
  · rw [IpRust.storageList_eraseIdx _ m.pathMtu i hi, storageList_append_one, mi]
  · rw [List.length_append, List.length_eraseIdx_of_lt hi]
    simp only [List.length_singleton]
    omega

/-- A probe that may not go has only its refusal. -/
theorem admitted_probe_refused {cfg : Config} {m m' : Machine} {req : Send} {mtu : Nat}
    (bad : ¬ ProbeSendable cfg m req mtu) (h : Admitted cfg m (.probe req mtu) m') :
    m' = m.emit (.refused req) ∧ m'.Fits cfg := by
  cases h with
  | accept t room =>
    cases t with
    | probe4 _ _ _ _ _ _ ok => exact absurd ok bad
    | probe6 _ _ _ _ _ _ ok => exact absurd ok bad
    | probeRefused => exact ⟨rfl, room⟩
  | congested lower => exact lower.elim

end IpSpec

namespace IpRust

section Probe4
variable {B : Type} (bytes : B → List U8)

/-- Whether a row is the path's (`PathMtu.on` of its view). -/
def onPath (src dst : fictionet_core.net.header.Address) (tos : U8) (e : engine.PathMtu) : Bool :=
  (path e).on (isV6 dst) (addr src) (addr dst) tos.val

/-- The scan for the path's row from row `i`, with `found` the row found so
far (`H` while none). -/
theorem path_index_loop_spec {Q S F H : Usize} (s : engine.Ip B Q S F H)
    {xs : List engine.PathMtu} (h : RowsHolds s.paths xs)
    (fam : ∀ e ∈ xs, isV6 e.source = isV6 e.destination)
    (src dst : fictionet_core.net.header.Address) (tos : U8) :
    ∀ n (i found : Usize), xs.length - i.val = n → i.val ≤ xs.length →
      ∃ r, pmtu.Ip.path_index_loop s src dst tos i found = ok r ∧
        r.val = if found = H then
          ((((xs.drop i.val).findIdx? (onPath src dst tos)).map (· + i.val)).getD H.val)
          else found.val
  | n, i, found, hn, hi => by
    rw [pmtu.Ip.path_index_loop]
    have hl := h.1
    have hN := h.2.1
    by_cases lt : i < s.paths.len
    · have lt' : i.val < xs.length := by have := (UScalar.lt_equiv _ _).mp lt; omega
      have get := rows_get_spec h i
      rw [List.getElem?_eq_getElem lt'] at get
      have drop : xs.drop i.val = xs[i.val] :: xs.drop (i.val + 1) :=
        List.drop_eq_getElem_cons lt'
      obtain ⟨i2, hi2, hv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      simp at hv
      have on := path_on_spec xs[i.val] (fam _ (List.getElem_mem lt')) src dst tos
      have iH : ¬ i = H := fun e => by subst e; omega
      by_cases fh : found = H
      · by_cases q : onPath src dst tos xs[i.val] = true
        · obtain ⟨r, hr, hrv⟩ := path_index_loop_spec s h fam src dst tos (n - 1) i2 i
            (by omega) (by omega)
          refine ⟨r, ?_, ?_⟩
          · simp only [onPath] at q
            simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, fh, get, on, q, hi2, hr]
          · rw [hrv, ite_no iH, ite_yes fh, drop, List.findIdx?_cons, ite_yes q]
            simp
        · have qf : onPath src dst tos xs[i.val] = false := by simpa using q
          obtain ⟨r, hr, hrv⟩ := path_index_loop_spec s h fam src dst tos (n - 1) i2 found
            (by omega) (by omega)
          refine ⟨r, ?_, ?_⟩
          · simp only [onPath] at qf
            rw [fh] at hr
            simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, fh, get, on, qf, hi2, hr,
              Bool.false_eq_true]
          · rw [hrv, ite_yes fh, ite_yes fh, drop, List.findIdx?_cons, ite_no q, hv]
            cases (xs.drop (i.val + 1)).findIdx? (onPath src dst tos) with
            | none => simp
            | some k => simp; omega
      · obtain ⟨r, hr, hrv⟩ := path_index_loop_spec s h fam src dst tos (n - 1) i2 found
          (by omega) (by omega)
        refine ⟨r, ?_, ?_⟩
        · simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte, fh, hi2, hr]
        · rw [hrv, ite_no fh, ite_no fh]
    · have ge : xs.length ≤ i.val := by
        have : ¬ s.paths.len.val > i.val := fun e => lt ((UScalar.lt_equiv _ _).mpr e)
        omega
      refine ⟨found, ?_, ?_⟩
      · simp only [types.Rows.impl.len, bind_ok, lt, ↓reduceIte]
      · rw [List.drop_eq_nil_of_le ge]
        by_cases fh : found = H
        · rw [ite_yes fh, fh]; simp
        · rw [ite_no fh]
  termination_by n => n
  decreasing_by all_goals omega

/-- `path_index` under `Rel`: the row it gives holds the path's entry, or is
past the table when the path has none. -/
theorem path_index_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (src dst : fictionet_core.net.header.Address) (tos : U8) :
    ∃ at_, pmtu.Ip.path_index inst s src dst tos = ok at_ ∧
      ∃ xs, RowsHolds s.paths xs ∧ m.pathMtu = xs.map path ∧
        xs[at_.val]? = xs.find? (onPath src dst tos) ∧
        m.pathMtu[at_.val]? = m.pathMtu.find? (·.on (isV6 dst) (addr src) (addr dst) tos.val) := by
  obtain ⟨xs, h, hm⟩ := rel.paths
  obtain ⟨r, hr, hrv⟩ := path_index_loop_spec s h (paths_family rel hm) src dst tos _
    0#usize H rfl (by simp)
  rw [ite_yes rfl] at hrv
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, Nat.add_zero,
    Option.map_id'] at hrv
  have rows : xs[r.val]? = xs.find? (onPath src dst tos) := by
    rw [List.find?_eq_bind_findIdx?_getElem?]
    cases hk : xs.findIdx? (onPath src dst tos) with
    | none =>
      rw [hk] at hrv
      simp only [Option.getD_none] at hrv
      rw [hrv, List.getElem?_eq_none (by have := h.2.1; omega)]
      rfl
    | some k =>
      rw [hk] at hrv
      simp only [Option.getD_some] at hrv
      rw [hrv]
      rfl
  refine ⟨r, hr, xs, h, hm, rows, ?_⟩
  rw [hm, List.getElem?_map, rows, List.find?_map]
  rfl

/-- `probe_path` on a row inside the table: the row, with the probe's time and
size recorded, moves to the end. -/
theorem probe_path_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) {xs : List engine.PathMtu} (h : RowsHolds s.paths xs)
    (at_ : Usize) (hat : at_.val < xs.length) (mtu : U32) :
    ∃ r', send.Ip.probe_path inst s at_ mtu = ok { s with paths := r' } ∧
      RowsHolds r' (xs.eraseIdx at_.val ++
        [{ xs[at_.val] with last_probe := some s.now, probe_mtu := some mtu }]) := by
  obtain ⟨r1, hr1, h1⟩ := rows_remove_spec h at_ hat
  have room : (xs.eraseIdx at_.val).length < H.val := by
    rw [List.length_eraseIdx_of_lt hat]; have := h.2.1; omega
  obtain ⟨r2, hr2, h2⟩ := rows_push_spec h1 room
    { xs[at_.val] with last_probe := some s.now, probe_mtu := some mtu }
  refine ⟨r2, ?_, h2⟩
  unfold send.Ip.probe_path
  rw [rows_get_spec h at_, List.getElem?_eq_getElem hat]
  dsimp only at hr2
  simp [hr1, hr2]

/-- `probe_path` on the row of an entry on a path, from a related state: the
spec's `putPath` of the entry with the probe recorded, every other part of
the state kept. -/
theorem probe_path_rel {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (at_ : Usize) {e : IpSpec.PathMtu} (he : m.pathMtu[at_.val]? = some e)
    {v : Bool} {src dst : List UInt8} {tos : Nat} (on : e.on v src dst tos = true) (mtu : U32) :
    ∃ r', send.Ip.probe_path inst s at_ mtu = ok { s with paths := r' } ∧
      Rel bytes { s with paths := r' }
        { m with pathMtu := m.putPath { e with lastProbe := some m.now, probeMtu := some mtu.val } } := by
  have he0 := he
  obtain ⟨xs, hx, hm⟩ := rel.paths
  rw [hm, List.getElem?_map, Option.map_eq_some_iff] at he0
  obtain ⟨x, hxi, hxe⟩ := he0
  have hat : at_.val < xs.length := (List.getElem?_eq_some_iff.mp hxi).1
  have hxx : xs[at_.val] = x := (List.getElem?_eq_some_iff.mp hxi).2
  obtain ⟨r', run, holds⟩ := probe_path_spec inst s hx at_ hat mtu
  rw [hxx] at holds
  refine ⟨r', run, ?_⟩
  obtain ⟨e', he'⟩ : ∃ e' : IpSpec.PathMtu,
      e' = { e with lastProbe := some m.now, probeMtu := some mtu.val } := ⟨_, rfl⟩
  rw [← he']
  have newv : path { x with last_probe := some s.now, probe_mtu := some mtu } = e' := by
    rw [he', ← hxe]; simp [path, rel.now]
  have put : m.putPath e' = m.pathMtu.eraseIdx at_.val ++ [e'] :=
    IpSpec.putPath_at he on rel.onePath e' (by rw [he'])
  have hi : at_.val < m.pathMtu.length := by rw [hm, List.length_map]; exact hat
  have mi : m.pathMtu[at_.val] = e := (List.getElem?_eq_some_iff.mp he).2
  have view : m.putPath e' =
      (xs.eraseIdx at_.val ++ [{ x with last_probe := some s.now, probe_mtu := some mtu }]).map
        path := by
    rw [put, List.map_append, map_eraseIdx, ← hm, List.map_cons, List.map_nil, newv]
  have st : IpSpec.storageList (fun p => p.source.length + p.destination.length) (m.putPath e') =
      IpSpec.storageList (fun p => p.source.length + p.destination.length) m.pathMtu := by
    rw [put, storageList_eraseIdx _ m.pathMtu at_.val hi, IpSpec.storageList_append_one, mi, he']
  have len : (m.putPath e').length = m.pathMtu.length := by
    rw [put, List.length_append, List.length_eraseIdx_of_lt hi]
    simp only [List.length_singleton]
    omega
  have k := IpSpec.on_key on
  simp only [Prod.mk.injEq] at k
  have norm : IpSpec.routeTos e'.ipv6 e'.tos = e'.tos := by
    rw [he']; show IpSpec.routeTos e.ipv6 e.tos = e.tos
    rw [k.1, k.2.2.2]; cases v <;> rfl
  exact
    { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
      errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
      sizes := rel.sizes, received := rel.received, transmitted := rel.transmitted
      icmp := rel.icmp, delivered := rel.delivered, slots := rel.slots, recent := rel.recent
      sent := rel.sent, paths := ⟨_, holds, view⟩, routes := rel.routes
      failed := rel.failed, controls := rel.controls, errors := rel.errors
      storage := by rw [IpSpec.storage_paths m _ st]; exact rel.storage
      fits := (IpSpec.fits_paths _ m _ st len).mpr rel.fits
      distinct := rel.distinct, oneRoute := rel.oneRoute
      onePath := IpSpec.putPath_onePath m e' norm rel.onePath
      pathFamily := IpSpec.putPath_pathFamily m e' rel.pathFamily
        (by rw [he']; exact rel.pathFamily e (List.mem_of_getElem? he))
      routeFamily := rel.routeFamily, oneFailed := rel.oneFailed
      freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid
      ids := rel.ids, issued := rel.issued }

theorem clearOn_false (v : Bool) (src dst : List UInt8) (tos : Nat) :
    clearOn false v src dst tos = id := by
  funext p; simp [clearOn]

/-- `probe_sendable` for a request to an IPv4 destination, at the row
`path_index` gives, decides `ProbeSendable` of the related state. -/
theorem probe_sendable4_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (hin : SendIn bytes r) (dst : U32) (hd : r.destination = .V4 dst)
    (mtu : U32) (at_ : Usize)
    (hat : m.pathMtu[at_.val]? =
      m.pathMtu.find? (·.on (isV6 r.destination) (addr r.source) (addr r.destination) r.tos.val)) :
    ∃ b, send.Ip.probe_sendable inst s r mtu at_ = ok b ∧
      (b = true ↔ IpSpec.ProbeSendable (conf s.config Q S F H) m (send bytes r) mtu.val) := by
  have v4 : (send bytes r).ipv6 = false := by simp [send, hd, isV6]
  rw [IpSpec.probeSendable4_iff v4]
  have m4 : (conf s.config Q S F H).mtu4 = s.config.mtu4.val := rfl
  have vs : (send bytes r).source = addr r.source := rfl
  have vd : (send bytes r).destination = addr r.destination := rfl
  have vt : (send bytes r).tos = r.tos.val := rfl
  have vo : (send bytes r).options = held bytes r.options := rfl
  have vp : (send bytes r).payload = held bytes r.payload := rfl
  have vdf : (send bytes r).dontFragment = r.dont_fragment := rfl
  rw [vs, vd, vt, m4]
  have iv : isV6 r.destination = false := by rw [hd]; rfl
  rw [iv] at hat
  -- The path's estimate, as the engine reads it.
  obtain ⟨ys, hy, hym⟩ := rel.paths
  have hrow : (ys[at_.val]?).map path = m.pathMtu[at_.val]? := by
    rw [hym, List.getElem?_map]
  obtain ⟨est, hest, hestv⟩ : ∃ est : U32,
      (match ys[at_.val]? with
        | none => (ok s.config.mtu4 : Result U32)
        | some e => ok e.mtu) = ok est ∧
      est.val = (m.pathEntry false (addr r.source) (addr r.destination) r.tos.val
        s.config.mtu4.val).mtu := by
    unfold IpSpec.Machine.pathEntry
    rw [← hat, ← hrow]
    cases ys[at_.val]? with
    | none => exact ⟨_, rfl, rfl⟩
    | some e => exact ⟨_, rfl, rfl⟩
  obtain ⟨a, ha, aiff⟩ := probe_allowed_spec inst bytes s m rel r.source r.destination r.tos false
  rw [clearOn_false, List.map_id, iv] at aiff
  unfold send.Ip.probe_sendable
  rw [is_v6_spec, iv, bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  by_cases c1 : mtu > s.config.mtu4
  · have c1' := (UScalar.lt_equiv _ _).mp c1
    refine ⟨false, by rw [ite_yes c1], ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, cap, -⟩
    omega
  have c1' : mtu.val ≤ s.config.mtu4.val := by
    by_contra hc; exact c1 ((UScalar.lt_equiv _ _).mpr (by omega))
  rw [ite_no c1, rows_get_spec hy at_, bind_ok]
  show ∃ b, (Aeneas.Std.bind (match ys[at_.val]? with
      | none => (ok s.config.mtu4 : Result U32)
      | some e => ok e.mtu) _) = ok b ∧ _
  rw [hest, bind_ok]
  by_cases c2 : est ≥ mtu
  · have c2' := (UScalar.le_equiv _ _).mp c2
    refine ⟨false, by rw [ite_yes c2], ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, _, raised, -⟩
    omega
  have c2' : (m.pathEntry false (addr r.source) (addr r.destination) r.tos.val
      s.config.mtu4.val).mtu < mtu.val := by
    by_contra hc; exact c2 ((UScalar.le_equiv _ _).mpr (by omega))
  rw [ite_no c2, ha, bind_ok]
  by_cases c3 : a = true
  swap
  · refine ⟨false, by rw [ite_no c3], ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨allowed, -⟩
    exact absurd (aiff.mpr allowed) c3
  have allowed := aiff.mp c3
  rw [ite_yes c3]
  obtain ⟨size, hsize, hsizev⟩ : ∃ size : U64, lift (UScalar.cast .U64 mtu) = ok size ∧
      size.val = mtu.val := ⟨_, rfl, by
        simp only [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)⟩
  rw [hsize, bind_ok]
  cases hs : r.source with
  | V6 src =>
    refine ⟨false, by rw [hd], ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, _, _, ok, -⟩
    have := ok.2.1
    rw [vs, length_addr, hs] at this
    simp [isV6] at this
  | V4 src =>
    rw [hd]
    dsimp only
    obtain ⟨sl, hsl, hslv⟩ := held_bytes bytes laws r.options hin.1
    have asked : (Slice.len sl).val = (held bytes r.options).length := by
      rw [Slice.len_val, ← hslv, octets_length]
    rw [hsl, bind_ok]
    by_cases c4 : ((¬ r.dont_fragment) || (Slice.len sl > 40#usize)) = true
    · refine ⟨false, by rw [ite_yes c4], ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, _, _, ok, df, -⟩
      obtain ⟨o40, -, -⟩ := sendable4_facts ok
      rw [vo] at o40
      rw [vdf] at df
      have gt : ¬ Slice.len sl > 40#usize := fun c => by
        have := (UScalar.lt_equiv _ _).mp c
        rw [asked] at this
        simp at this
        omega
      simp [df, gt] at c4
    have df : r.dont_fragment = true := by
      by_contra hdf
      exact c4 (by simp [hdf])
    have a40 : (Slice.len sl).val ≤ 40 := by
      by_contra hc
      have gt : Slice.len sl > 40#usize := (UScalar.lt_equiv _ _).mpr (by
        have : (40#usize : Usize).val = 40 := by simp
        omega)
      exact c4 (by simp [gt])
    rw [ite_no c4]
    obtain ⟨i, hi, hiv⟩ : ∃ i : U64, lift (UScalar.cast .U64 (Slice.len sl)) = ok i ∧
        i.val = (held bytes r.options).length :=
      ⟨_, rfl, by
        rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by rw [UScalarTy.U64_numBits_eq]; omega), asked]⟩
    obtain ⟨q, hq, hqv⟩ := ok_of_spec (UScalar.div_ceil.spec i 4#u64 (by simp))
    have qv : q.val = ((held bytes r.options).length + 3) / 4 := by
      rw [hqv, Nat.ceilDiv_eq_add_pred_div, hiv]; rfl
    obtain ⟨q4, hq4, hq4v⟩ := ok_of_spec (U64.mul_spec (x := 4#u64) (y := q) (by scalar_tac))
    obtain ⟨header, hh, hhv⟩ := ok_of_spec (U64.add_spec (x := 20#u64) (y := q4) (by scalar_tac))
    have headerv : header.val = 20 + 4 * (((held bytes r.options).length + 3) / 4) := by
      simp at hhv hq4v; rw [hhv, hq4v, qv]
    rw [hi, bind_ok, core.num.U64.div_ceil, hq, bind_ok, hq4, bind_ok, hh, bind_ok]
    by_cases c5 : size < header
    · have c5' := (UScalar.lt_equiv _ _).mp c5
      refine ⟨false, by rw [ite_yes c5], ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, _, _, _, _, eq⟩
      rw [vo, vp] at eq
      omega
    have c5' : header.val ≤ mtu.val := by
      by_contra hc; exact c5 ((UScalar.lt_equiv _ _).mpr (by omega))
    obtain ⟨pl, hpl, hplv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst r.payload hin.2
    obtain ⟨d4, hd4, hd4v⟩ := ok_of_spec (U64.sub_spec (x := size) (y := header) (by omega))
    have d4v : d4.val = mtu.val - header.val := by rw [← hsizev]; scalar_tac
    rw [ite_no c5, hpl, bind_ok, hd4, bind_ok]
    by_cases c6 : (pl != d4) = true
    · have c6' : pl.val ≠ d4.val := fun e => by
        simp [UScalar.eq_of_val_eq e] at c6
      refine ⟨false, by rw [ite_yes c6], ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, _, _, _, _, eq⟩
      rw [vo, vp] at eq
      omega
    have c6' : pl.val = d4.val := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at c6; rw [c6]
    rw [ite_no c6]
    obtain ⟨b, hb, biff⟩ := sendable4_set bytes inst laws s m rel r hin src dst hs hd size
    refine ⟨b, hb, ?_⟩
    rw [hsizev] at biff
    rw [biff]
    rw [hs, hd] at allowed c2'
    constructor
    · intro ok
      refine ⟨allowed, c1', c2', ok, by rw [vdf]; exact df, ?_⟩
      rw [vo, vp]; omega
    · rintro ⟨-, -, -, ok, -⟩
      exact ok


/-- A probe that may not go, of any family: it goes back up refused
(`Transition.probeRefused`) when the refusal fits; otherwise nothing changes
and no step is admitted. -/
theorem probe_refused_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (hin : SendIn bytes r)
    (small : 1 + (output bytes (.Refused r)).storage < 2 ^ 64) (mtu : Nat)
    (bad : ¬ IpSpec.ProbeSendable (conf s.config Q S F H) m (send bytes r) mtu) :
    ∃ t s', engine.Ip.emit inst s (.Refused r) = ok (t, s') ∧
      UpperStep bytes s m (.probe (send bytes r) mtu) t s' := by
  obtain ⟨c, hch, hcv⟩ := output_charge bytes laws (.Refused r) hin (by omega)
  obtain ⟨t, s', run, cfg, handles, out⟩ := emit_spec bytes inst s m rel (.Refused r) c hch hcv
    (by omega) hin trivial
  refine ⟨t, s', run, cfg, handles, ?_⟩
  by_cases taken : t = true
  · rw [ite_yes taken] at out ⊢
    obtain ⟨fits, rel'⟩ := out
    exact ⟨_, IpSpec.Admitted.accept (IpSpec.Transition.probeRefused m _ _ bad) fits, rel'⟩
  · rw [ite_no taken] at out ⊢
    obtain ⟨same, nofit⟩ := out
    refine ⟨same, fun ⟨m', adm⟩ => ?_⟩
    obtain ⟨rfl, fits⟩ := IpSpec.admitted_probe_refused bad adm
    exact nofit fits

set_option maxHeartbeats 2000000 in
/-- `probe` on any request to an IPv4 destination, clipped to its buffers as
`step` does: the spec's `UpperStep` for `Message.probe`, under `Rel` only.

* Its refusal would count 2^64 octets or more (`uncountable`): no probe of it
  is `ProbeSendable` and no refusal fits, so the spec admits nothing and the
  engine is unchanged.
* It is `ProbeSendable`: it goes out whole with Don't Fragment set
  (`transmit4_spec`), and the path's row records the probe and goes last
  (`probe_path_rel`), as `Transition.probe4` when the successor fits;
  otherwise no successor of any choice fits and the engine is unchanged.
* It is not: it goes back up refused (`probe_refused_spec`). -/
theorem probe4_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (dst : U32) (hd : r.destination = .V4 dst) (mtu : U32) :
    ∃ r' b s', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.probe inst s r' mtu = ok (b, s') ∧
      UpperStep bytes s m (.probe (send bytes r) mtu.val) b s' := by
  -- Clip the request to its buffers.
  obtain ⟨o, ho, _⟩ := held_clipped_spec bytes inst laws r.options
  obtain ⟨p, hp, _⟩ := held_clipped_spec bytes inst laws r.payload
  obtain ⟨r', hc, hin, hsame, -⟩ := send_clipped_spec bytes inst laws r
  have hr' : r' = { r with options := o, payload := p } := by
    unfold engine.Send.clipped at hc
    simp only [ho, hp, bind_ok, ok.injEq] at hc
    exact hc.symm
  have hd' : r'.destination = .V4 dst := by rw [hr']; exact hd
  refine ⟨r', ?_⟩
  rw [← hsame]
  clear hr' ho hp
  have v4 : (send bytes r').ipv6 = false := by simp [send, hd', isV6]
  have budget : s.config.state_budget.val < 2 ^ 64 := by
    have := s.config.state_budget.hBounds; simpa using this
  have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have refusedStorage := refused_storage_eq bytes r'
  have heldO : (send bytes r').options = held bytes r'.options := rfl
  have heldP : (send bytes r').payload = held bytes r'.payload := rfl
  have hu := uncountable_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r' hin
  by_cases big : 2 ^ 64 ≤ 1 + (output bytes (.Refused r')).storage
  · -- Uncountable: busy, and the spec admits nothing.
    refine ⟨false, s, hc, ?_, rfl, HandlesStep.refl s, ?_⟩
    · unfold send.Ip.probe
      rw [hu]
      simp only [decide_eq_true big, bind_ok, ↓reduceIte]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun ⟨m', adm⟩ => ?_⟩
    rcases IpSpec.admitted_probe4 v4 adm with ⟨ok, -⟩ | ⟨-, rfl, fits⟩
    · obtain ⟨-, -, -, ok4, -⟩ := (IpSpec.probeSendable4_iff v4).mp ok
      obtain ⟨o40, -, size⟩ := sendable4_facts ok4
      rw [heldO] at o40; rw [heldP] at size
      have l1 := length_addr r'.source
      have l2 := length_addr r'.destination
      rw [refusedStorage] at big
      split at l1 <;> split at l2 <;> omega
    · have := fits.1
      rw [storage_emit, rel.storage, bv] at this
      simp only [output] at big
      omega
  have small : 1 + (output bytes (.Refused r')).storage < 2 ^ 64 := by omega
  obtain ⟨at_, hpi, -, -, -, -, hat⟩ :=
    path_index_spec bytes inst s m rel r'.source r'.destination r'.tos
  obtain ⟨b1, hb1, biff⟩ := probe_sendable4_spec bytes inst laws s m rel r' hin dst hd' mtu at_ hat
  have pre : send.Ip.probe inst s r' mtu = (do
      let b1 ← send.Ip.probe_sendable inst s r' mtu at_
      if b1 then
        let head ← send.Ip.head_of inst s r' 0#u16 0#u32
        let b2 ← fictionet_core.endpoints.Address.is_v6 r'.destination
        let b3 ← send6.jumbo_inserted inst.coreconvertAsRefSelfSliceU8Inst r'
        let head1 ← if b2 && b3 then ok { head with ext6 := send.Ext6.Jumbo } else ok head
        let (b4, self1) ← send.Ip.transmit inst s head1 r'.payload none 0#u64
        if b4 then
          let self2 ← send.Ip.probe_path inst self1 at_ mtu
          ok (true, self2)
        else ok (false, self1)
      else engine.Ip.emit inst s (engine.Output.Refused r')) := by
    unfold send.Ip.probe
    rw [hu]
    simp only [decide_eq_false big, bind_ok, Bool.false_eq_true, ↓reduceIte, hpi]
  rw [pre, hb1, bind_ok]
  by_cases ps : IpSpec.ProbeSendable (conf s.config Q S F H) m (send bytes r') mtu.val
  swap
  · -- It may not go: refused.
    have b1f : b1 = false := by
      cases hb : b1
      · rfl
      · exact absurd (biff.mp hb) ps
    obtain ⟨t, s', run, up⟩ := probe_refused_spec bytes inst laws s m rel r' hin small mtu.val ps
    exact ⟨t, s', hc, by simp only [b1f, Bool.false_eq_true, ↓reduceIte, run], up⟩
  -- It may go: out whole, and the path's row records the probe.
  have b1t : b1 = true := biff.mpr ps
  obtain ⟨-, -, -, ok4, dfs, -⟩ := (IpSpec.probeSendable4_iff v4).mp ps
  obtain ⟨o40, sender, total⟩ := sendable4_facts ok4
  have df' : r'.dont_fragment = true := dfs
  obtain ⟨src, hs'⟩ : ∃ src, r'.source = .V4 src := by
    cases hs : r'.source with
    | V4 x => exact ⟨x, rfl⟩
    | V6 x =>
      have := ok4.2.1
      rw [show (send bytes r').source = addr r'.source from rfl, length_addr, hs] at this
      simp [isV6] at this
  -- The path's entry.
  obtain ⟨e, he⟩ := IpSpec.probe_has_entry ps
  have hat' : m.pathMtu[at_.val]? = some e := hat.trans he
  have on := List.find?_some he
  have entry : IpSpec.probeEntry (conf s.config Q S F H) m (send bytes r') mtu.val =
      { e with lastProbe := some m.now, probeMtu := some mtu.val } := by
    simp only [IpSpec.probeEntry, IpSpec.Machine.pathEntry, he, Option.getD_some]
  -- The datagram.
  obtain ⟨h, hh, hsrc, hdst, hproto, htos, hhop, hdf, -, -, hlen, hopts⟩ :=
    head_of4_spec bytes inst laws s r' hin dst hd' 0#u16 0#u32
  have ropt : (send bytes r').options = octets (h.options.val.take h.options_len.val) := by
    rw [hopts, heldO.symm, List.take_of_length_le o40]
  have rttl : (send bytes r').hopLimit.getD m.ttl = h.hop_limit.val := by
    rw [hhop, rel.ttl]; simp only [send]; cases r'.hop_limit <;> rfl
  obtain ⟨pl, hpl, -⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst r'.payload hin.2
  obtain ⟨b3, hb3⟩ : ∃ b3, send6.jumbo_inserted inst.coreconvertAsRefSelfSliceU8Inst r' = ok b3 := by
    unfold send6.jumbo_inserted
    rw [hpl, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨t, s', P, run, cfg, handles, emits, -, out⟩ :=
    transmit4_spec bytes inst laws s m rel h r'.payload hin.2 src dst (by rw [hsrc, hs'])
      (by rw [hdst, hd']) hlen (send bytes r')
      (by simp [send, hs', addr]) (by simp [send, hd', addr]) (by rw [htos]; rfl)
      (by rw [hproto]; rfl) (by rw [hdf]; rfl) rttl ropt sender rfl total
      (fun e => by rw [hdf, df'] at e; cases e)
  have fresh : IpSpec.FreshId m (send bytes r') P := .inl (by rw [emits.2.2.2.2.2.1, dfs])
  have head1 : (if (isV6 r'.destination && b3) = true then
      (ok { h with ext6 := send.Ext6.Jumbo } : Result send.Head) else ok h) = ok h := by
    rw [hd']; rfl
  by_cases taken : t = true
  · obtain ⟨hop, routes, nh, -, rel', -⟩ := by rw [ite_yes taken] at out; exact out
    obtain ⟨r'', run2, rel2⟩ := probe_path_rel bytes inst s' _ rel' at_ (e := e) hat' on mtu
    refine ⟨true, { s' with paths := r'' }, hc, ?_, cfg, handles, ?_⟩
    · simp [b1t, ↓reduceIte, hh, is_v6_spec, hd', isV6, hb3, bind_ok, head1, run, taken, run2]
    · simp only [↓reduceIte]
      have f2 := rel2.fits
      have c2 : ({ s' with paths := r'' } : engine.Ip B Q S F H).config = s.config := cfg
      rw [c2] at f2
      refine ⟨_, IpSpec.Admitted.accept
        (IpSpec.Transition.probe4 m _ _ P hop routes v4 ps emits fresh nh) ?_, ?_⟩
      · rw [entry]; exact f2
      · rw [entry]; exact rel2
  · obtain ⟨same, nofit⟩ := by rw [ite_no taken] at out; exact out
    have tf : t = false := by simpa using taken
    refine ⟨false, s', hc, ?_, cfg, handles, ?_⟩
    · simp [b1t, ↓reduceIte, hh, is_v6_spec, hd', isV6, hb3, bind_ok, head1, run, tf,
        Bool.false_eq_true]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨same, fun ⟨m', adm⟩ => ?_⟩
      rcases IpSpec.admitted_probe4 v4 adm with ⟨-, P', hop, rs, e', nh', rfl, fits⟩ |
        ⟨nps, -⟩
      · rw [entry] at fits
        obtain ⟨st, len⟩ := IpSpec.putPath_same_size hat' on rel.onePath (some m.now)
          (some mtu.val)
        exact nofit P' hop rs e' nh' ((IpSpec.fits_paths (conf s.config Q S F H)
          (m.sent4 (conf s.config Q S F H) (send bytes r') P' hop rs) _ st len).mp fits)
      · exact nps ps

end Probe4

end IpRust

#print axioms IpSpec.probe_has_entry
#print axioms IpSpec.probeSendable4_iff
#print axioms IpSpec.admitted_probe4
#print axioms IpSpec.putPath_at
#print axioms IpRust.path_index_spec
#print axioms IpRust.probe_path_rel
#print axioms IpRust.probe_sendable4_spec
#print axioms IpSpec.putPath_same_size
#print axioms IpSpec.admitted_probe_refused
#print axioms IpRust.probe_refused_spec
#print axioms IpRust.probe4_refines

/-! ## A probe to an IPv6 destination, and the probe of either family

The IPv6 arm stands on two statements other units prove, taken here as
named premises and discharged by `exact` once they post:

* `Sendable6Decides`: `sendable6` at a given EMTU_S decides `Sendable6` of
  the related state with the path's estimate set to it (I8's
  `sendable6_at` at `Machine.setPathMtu`, the probe's size).
* `SuppliedJumbo6Holds`: a `Sendable6` request with a supplied Jumbo
  header has the Jumbo length `transmit6_spec` asks for (`suppliedJumbo6`;
  RFC 2675 3, I9's Jumbo window).

`probe6_refines_of` and `probe_refines_of` are therefore not counted until
both premises are discharged. -/

namespace IpSpec

/-- `ProbeSendable` for a request to an IPv6 destination. -/
theorem probeSendable6_iff {cfg : Config} {s : Machine} {req : Send} {mtu : Nat}
    (v6 : req.ipv6 = true) :
    ProbeSendable cfg s req mtu ↔
      ProbeAllowed cfg s true req.source req.destination req.tos ∧ mtu ≤ cfg.mtu6 ∧
        (s.pathEntry true req.source req.destination req.tos cfg.mtu6).mtu < mtu ∧
        Sendable6 cfg (s.setPathMtu true req.source req.destination req.tos mtu) req ∧
        mtu = 40 + sendPayloadLength6 req := by
  unfold ProbeSendable
  rw [v6]
  simp only [↓reduceIte]

/-- Every admitted step of a probe to an IPv6 destination: `Transition.probe6`
or `Transition.probeRefused`. -/
theorem admitted_probe6 {cfg : Config} {m m' : Machine} {req : Send} {mtu : Nat}
    (v6 : req.ipv6 = true) (h : Admitted cfg m (.probe req mtu) m') :
    (ProbeSendable cfg m req mtu ∧ ∃ P hop rs, Emits6 m req P ∧
        NextHop cfg m true req.source req.destination req.tos hop rs ∧
        m' = { IpRust.sentWhole6 cfg m P hop rs with pathMtu := m.putPath (probeEntry cfg m req mtu) } ∧
        m'.Fits cfg) ∨
      (¬ ProbeSendable cfg m req mtu ∧ m' = m.emit (.refused req) ∧ m'.Fits cfg) := by
  cases h with
  | accept t room =>
    cases t with
    | probe4 _ _ _ _ _ family => exact absurd family (by rw [v6]; simp)
    | probe6 _ _ P hop rs _ ok emits route =>
      exact .inl ⟨ok, P, hop, rs, emits, route, rfl, room⟩
    | probeRefused _ _ bad => exact .inr ⟨bad, rfl, room⟩
  | congested lower => exact lower.elim

end IpSpec

namespace IpRust

section Probe6
variable {B : Type} (bytes : B → List U8)

/-- I8's `sendable6_at`, at the related state with the path's estimate set
to the EMTU_S passed (the probe's size). -/
def Sendable6Decides {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) : Prop :=
  ∀ (r : engine.Send B), SendIn bytes r → ∀ (src dst : U128), r.source = .V6 src →
    r.destination = .V6 dst → (send bytes r).payload.length + 8 < 2 ^ 64 → ∀ (emtu : U64),
    ∃ b, send.Ip.sendable6 inst s r src dst emtu = ok b ∧
      (b = true ∧ (send bytes r).options = [] ↔
        IpSpec.Sendable6 (conf s.config Q S F H)
          (m.setPathMtu true (a16 src) (a16 dst) r.tos.val emtu.val) (send bytes r))

/-- A `Sendable6` request with a supplied Jumbo header carries the Jumbo
length `transmit6_spec` asks for (RFC 2675 3). -/
def SuppliedJumbo6Holds (cfg : IpSpec.Config) : Prop :=
  ∀ (m : IpSpec.Machine) (req : IpSpec.Send), IpSpec.Sendable6 cfg m req →
    65535 < req.payload.length → req.protocol = 0 →
    suppliedJumbo6 req.payload = some req.payload.length

/-- `probe_sendable` for a request to an IPv6 destination, at the row
`path_index` gives, decides `ProbeSendable` of the related state, given
`Sendable6Decides`. -/
theorem probe_sendable6_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (dec6 : Sendable6Decides bytes inst s m)
    (r : engine.Send B) (hin : SendIn bytes r) (dst : U128) (hd : r.destination = .V6 dst)
    (small : (held bytes r.payload).length + 8 < 2 ^ 64)
    (mtu : U32) (at_ : Usize)
    (hat : m.pathMtu[at_.val]? =
      m.pathMtu.find? (·.on (isV6 r.destination) (addr r.source) (addr r.destination) r.tos.val)) :
    ∃ b, send.Ip.probe_sendable inst s r mtu at_ = ok b ∧
      (b = true ↔ IpSpec.ProbeSendable (conf s.config Q S F H) m (send bytes r) mtu.val) := by
  have v6 : (send bytes r).ipv6 = true := by simp [send, hd, isV6]
  rw [IpSpec.probeSendable6_iff v6]
  have m6 : (conf s.config Q S F H).mtu6 = s.config.mtu6.val := rfl
  have vs : (send bytes r).source = addr r.source := rfl
  have vd : (send bytes r).destination = addr r.destination := rfl
  have vt : (send bytes r).tos = r.tos.val := rfl
  have vo : (send bytes r).options = held bytes r.options := rfl
  rw [vs, vd, vt, m6]
  have iv : isV6 r.destination = true := by rw [hd]; rfl
  rw [iv] at hat
  obtain ⟨ys, hy, hym⟩ := rel.paths
  have hrow : (ys[at_.val]?).map path = m.pathMtu[at_.val]? := by
    rw [hym, List.getElem?_map]
  obtain ⟨est, hest, hestv⟩ : ∃ est : U32,
      (match ys[at_.val]? with
        | none => (ok s.config.mtu6 : Result U32)
        | some e => ok e.mtu) = ok est ∧
      est.val = (m.pathEntry true (addr r.source) (addr r.destination) r.tos.val
        s.config.mtu6.val).mtu := by
    unfold IpSpec.Machine.pathEntry
    rw [← hat, ← hrow]
    cases ys[at_.val]? with
    | none => exact ⟨_, rfl, rfl⟩
    | some e => exact ⟨_, rfl, rfl⟩
  obtain ⟨a, ha, aiff⟩ := probe_allowed_spec inst bytes s m rel r.source r.destination r.tos false
  rw [clearOn_false, List.map_id, iv] at aiff
  unfold send.Ip.probe_sendable
  rw [is_v6_spec, iv, bind_ok]
  simp only [↓reduceIte, bind_ok]
  by_cases c1 : mtu > s.config.mtu6
  · have c1' := (UScalar.lt_equiv _ _).mp c1
    refine ⟨false, by rw [ite_yes c1], ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, cap, -⟩
    omega
  have c1' : mtu.val ≤ s.config.mtu6.val := by
    by_contra hc; exact c1 ((UScalar.lt_equiv _ _).mpr (by omega))
  rw [ite_no c1, rows_get_spec hy at_, bind_ok]
  show ∃ b, (Aeneas.Std.bind (match ys[at_.val]? with
      | none => (ok s.config.mtu6 : Result U32)
      | some e => ok e.mtu) _) = ok b ∧ _
  rw [hest, bind_ok]
  by_cases c2 : est ≥ mtu
  · have c2' := (UScalar.le_equiv _ _).mp c2
    refine ⟨false, by rw [ite_yes c2], ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, _, raised, -⟩
    omega
  have c2' : (m.pathEntry true (addr r.source) (addr r.destination) r.tos.val
      s.config.mtu6.val).mtu < mtu.val := by
    by_contra hc; exact c2 ((UScalar.le_equiv _ _).mpr (by omega))
  rw [ite_no c2, ha, bind_ok]
  by_cases c3 : a = true
  swap
  · refine ⟨false, by rw [ite_no c3], ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨allowed, -⟩
    exact absurd (aiff.mpr allowed) c3
  have allowed := aiff.mp c3
  rw [ite_yes c3]
  obtain ⟨size, hsize, hsizev⟩ : ∃ size : U64, lift (UScalar.cast .U64 mtu) = ok size ∧
      size.val = mtu.val := ⟨_, rfl, by
        simp only [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)⟩
  rw [hsize, bind_ok]
  cases hs : r.source with
  | V4 src =>
    refine ⟨false, by rw [hd], ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨_, _, _, ok, -⟩
    have := ok.2.1
    rw [vs, length_addr, hs] at this
    simp [isV6] at this
  | V6 src =>
    rw [hd]
    dsimp only
    rw [held_is_empty_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r.options hin.1, bind_ok]
    by_cases c4 : decide (held bytes r.options = []) = true
    swap
    · refine ⟨false, by rw [ite_no c4], ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, _, _, ok, -⟩
      exact c4 (by rw [decide_eq_true_iff, ← vo]; exact ok.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have empty : held bytes r.options = [] := by simpa using c4
    rw [ite_yes c4]
    by_cases c5 : size < 40#u64
    · have c5' := (UScalar.lt_equiv _ _).mp c5
      refine ⟨false, by rw [ite_yes c5], ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, _, _, _, eq⟩
      simp at c5'
      omega
    have c5' : 40 ≤ mtu.val := by
      by_contra hc
      exact c5 ((UScalar.lt_equiv _ _).mpr (by simp; omega))
    obtain ⟨n, hn, hnv⟩ := send_payload_length6_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r
      hin.2
      small
    obtain ⟨d4, hd4, hd4v⟩ := ok_of_spec (U64.sub_spec (x := size) (y := 40#u64)
      (by simp; omega))
    have d4v : d4.val = mtu.val - 40 := by rw [← hsizev]; scalar_tac
    rw [ite_no c5, hn, bind_ok, hd4, bind_ok]
    by_cases c6 : (n != d4) = true
    · have c6' : n.val ≠ d4.val := fun e => by
        simp [UScalar.eq_of_val_eq e] at c6
      refine ⟨false, by rw [ite_yes c6], ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, _, _, _, eq⟩
      omega
    have c6' : n.val = d4.val := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at c6; rw [c6]
    rw [ite_no c6]
    obtain ⟨b, hb, biff⟩ := dec6 r hin src dst hs hd small size
    refine ⟨b, hb, ?_⟩
    rw [hsizev] at biff
    rw [hs, hd] at allowed c2'
    constructor
    · intro bt
      refine ⟨allowed, c1', c2', biff.mp ⟨bt, by rw [vo]; exact empty⟩, ?_⟩
      omega
    · rintro ⟨-, -, -, ok, -⟩
      exact (biff.mpr ok).1

set_option maxHeartbeats 2000000 in
/-- `probe` on any request to an IPv6 destination, clipped to its buffers as
`step` does: the spec's `UpperStep` for `Message.probe`, under `Rel`, given
`Sendable6Decides` and `SuppliedJumbo6Holds` (see the section note). -/
theorem probe6_refines_of {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (dec6 : Sendable6Decides bytes inst s m)
    (supplied : SuppliedJumbo6Holds (conf s.config Q S F H))
    (r : engine.Send B) (dst : U128) (hd : r.destination = .V6 dst) (mtu : U32) :
    ∃ r' b s', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.probe inst s r' mtu = ok (b, s') ∧
      UpperStep bytes s m (.probe (send bytes r) mtu.val) b s' := by
  obtain ⟨o, ho, _⟩ := held_clipped_spec bytes inst laws r.options
  obtain ⟨p, hp, _⟩ := held_clipped_spec bytes inst laws r.payload
  obtain ⟨r', hc, hin, hsame, -⟩ := send_clipped_spec bytes inst laws r
  have hr' : r' = { r with options := o, payload := p } := by
    unfold engine.Send.clipped at hc
    simp only [ho, hp, bind_ok, ok.injEq] at hc
    exact hc.symm
  have hd' : r'.destination = .V6 dst := by rw [hr']; exact hd
  refine ⟨r', ?_⟩
  rw [← hsame]
  clear hr' ho hp
  have v6 : (send bytes r').ipv6 = true := by simp [send, hd', isV6]
  have budget : s.config.state_budget.val < 2 ^ 64 := by
    have := s.config.state_budget.hBounds; simpa using this
  have bv : (conf s.config Q S F H).stateBudget = s.config.state_budget.val := rfl
  have refusedStorage := refused_storage_eq bytes r'
  have heldP : (send bytes r').payload = held bytes r'.payload := rfl
  have hu := uncountable_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r' hin
  by_cases big : 2 ^ 64 ≤ 1 + (output bytes (.Refused r')).storage
  · -- Uncountable: busy, and the spec admits nothing.
    refine ⟨false, s, hc, ?_, rfl, HandlesStep.refl s, ?_⟩
    · unfold send.Ip.probe
      rw [hu]
      simp only [decide_eq_true big, bind_ok, ↓reduceIte]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, fun ⟨m', adm⟩ => ?_⟩
    rcases IpSpec.admitted_probe6 v6 adm with ⟨ok, -⟩ | ⟨-, rfl, fits⟩
    · obtain ⟨-, -, -, ok6, -⟩ := (IpSpec.probeSendable6_iff v6).mp ok
      have o0 := ok6.2.2.2.2.2.2.2.2.2.2.2.2.1
      have sz := ok6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have l1 := length_addr r'.source
      have l2 := length_addr r'.destination
      rw [refusedStorage] at big
      simp only [IpSpec.sendPayloadLength6, heldP] at sz
      rw [show (send bytes r').options = held bytes r'.options from rfl] at o0
      rw [o0] at big
      split at l1 <;> split at l2 <;> split at sz <;> simp at big <;> omega
    · have := fits.1
      rw [storage_emit, rel.storage, bv] at this
      simp only [output] at big
      omega
  have small : 1 + (output bytes (.Refused r')).storage < 2 ^ 64 := by omega
  have smallP : (held bytes r'.payload).length + 8 < 2 ^ 64 := by
    rw [refusedStorage] at small
    have l1 := length_addr r'.source
    have l2 := length_addr r'.destination
    split at l1 <;> split at l2 <;> omega
  obtain ⟨at_, hpi, -, -, -, -, hat⟩ :=
    path_index_spec bytes inst s m rel r'.source r'.destination r'.tos
  obtain ⟨b1, hb1, biff⟩ := probe_sendable6_spec bytes inst s m rel dec6 r' hin dst hd'
    smallP mtu at_ hat
  have pre : send.Ip.probe inst s r' mtu = (do
      let b1 ← send.Ip.probe_sendable inst s r' mtu at_
      if b1 then
        let head ← send.Ip.head_of inst s r' 0#u16 0#u32
        let b2 ← fictionet_core.endpoints.Address.is_v6 r'.destination
        let b3 ← send6.jumbo_inserted inst.coreconvertAsRefSelfSliceU8Inst r'
        let head1 ← if b2 && b3 then ok { head with ext6 := send.Ext6.Jumbo } else ok head
        let (b4, self1) ← send.Ip.transmit inst s head1 r'.payload none 0#u64
        if b4 then
          let self2 ← send.Ip.probe_path inst self1 at_ mtu
          ok (true, self2)
        else ok (false, self1)
      else engine.Ip.emit inst s (engine.Output.Refused r')) := by
    unfold send.Ip.probe
    rw [hu]
    simp only [decide_eq_false big, bind_ok, Bool.false_eq_true, ↓reduceIte, hpi]
  rw [pre, hb1, bind_ok]
  by_cases ps : IpSpec.ProbeSendable (conf s.config Q S F H) m (send bytes r') mtu.val
  swap
  · have b1f : b1 = false := by
      cases hb : b1
      · rfl
      · exact absurd (biff.mp hb) ps
    obtain ⟨t, s', run, up⟩ := probe_refused_spec bytes inst laws s m rel r' hin small mtu.val ps
    exact ⟨t, s', hc, by simp only [b1f, Bool.false_eq_true, ↓reduceIte, run], up⟩
  have b1t : b1 = true := biff.mpr ps
  obtain ⟨-, -, -, ok6, -⟩ := (IpSpec.probeSendable6_iff v6).mp ps
  have sz := ok6.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨src, hs'⟩ : ∃ src, r'.source = .V6 src := by
    cases hs : r'.source with
    | V6 x => exact ⟨x, rfl⟩
    | V4 x =>
      have := ok6.2.1
      rw [show (send bytes r').source = addr r'.source from rfl, length_addr, hs] at this
      simp [isV6] at this
  -- The path's entry.
  obtain ⟨e, he⟩ := IpSpec.probe_has_entry ps
  have hat' : m.pathMtu[at_.val]? = some e := hat.trans he
  have on := List.find?_some he
  have entry : IpSpec.probeEntry (conf s.config Q S F H) m (send bytes r') mtu.val =
      { e with lastProbe := some m.now, probeMtu := some mtu.val } := by
    simp only [IpSpec.probeEntry, IpSpec.Machine.pathEntry, he, Option.getD_some]
  -- The packet.
  obtain ⟨h, hh, hsrc, hdst, hproto, htos, hhop, hext⟩ :=
    head_of6_spec bytes inst laws s r' hin dst hd'
  obtain ⟨b3, hb3, b3iff⟩ : ∃ b3, send6.jumbo_inserted inst.coreconvertAsRefSelfSliceU8Inst r' = ok b3 ∧
      (b3 = true ↔ 65535 < (send bytes r').payload.length ∧ (send bytes r').protocol ≠ 0) :=
    ⟨_, jumbo_inserted_spec bytes inst.coreconvertAsRefSelfSliceU8Inst r' hin.2, by simp⟩
  let h1 : send.Head := if b3 then { h with ext6 := send.Ext6.Jumbo } else h
  have head1 : (if (isV6 r'.destination && b3) = true then
      (ok { h with ext6 := send.Ext6.Jumbo } : Result send.Head) else ok h) = ok h1 := by
    rw [hd']; cases b3 <;> rfl
  have h1s : h1.source = .V6 src := by simp only [h1]; split <;> simp [hsrc, hs']
  have h1d : h1.destination = .V6 dst := by simp only [h1]; split <;> simp [hdst, hd']
  have h1t : h1.tos = r'.tos := by simp only [h1]; split <;> simp [htos]
  have h1p : h1.protocol = r'.protocol := by simp only [h1]; split <;> simp [hproto]
  have h1h : h1.hop_limit = r'.hop_limit.getD s.hop_limit := by
    simp only [h1]; split <;> simp [hhop]
  have h1e : h1.ext6 = if 65535 < (send bytes r').payload.length ∧ (send bytes r').protocol ≠ 0
      then .Jumbo else .None := by
    simp only [h1]
    by_cases c : 65535 < (send bytes r').payload.length ∧ (send bytes r').protocol ≠ 0
    · rw [ite_yes (b3iff.mpr c), ite_yes c]
    · have : b3 ≠ true := fun t => c (b3iff.mp t)
      rw [ite_no this, ite_no c, hext]
  have rhop : (send bytes r').hopLimit.getD m.hopLimit = h1.hop_limit.val := by
    rw [h1h, rel.hopLimit]; simp only [send]; cases r'.hop_limit <;> rfl
  obtain ⟨t, s', P, run, cfg, handles, emits, out⟩ :=
    transmit6_spec bytes inst laws s m rel h1 r'.payload hin.2 src dst h1s h1d (send bytes r')
      (by simp [send, hs', addr]) (by simp [send, hd', addr]) (by rw [h1t]; rfl)
      (by rw [h1p]; rfl) rhop h1e rfl sz
      (fun big proto => supplied _ _ ok6 big proto)
  by_cases taken : t = true
  · obtain ⟨hop, routes, nh, -, rel', -⟩ := by rw [ite_yes taken] at out; exact out
    obtain ⟨r'', run2, rel2⟩ := probe_path_rel bytes inst s' _ rel' at_ (e := e) hat' on mtu
    refine ⟨true, { s' with paths := r'' }, hc, ?_, cfg, handles, ?_⟩
    · rw [ite_yes b1t, hh, bind_ok, is_v6_spec, bind_ok, hb3, bind_ok, head1, bind_ok, run, bind_ok]
      simp [taken, run2]
    · simp only [↓reduceIte]
      have f2 := rel2.fits
      have c2 : ({ s' with paths := r'' } : engine.Ip B Q S F H).config = s.config := cfg
      rw [c2] at f2
      refine ⟨_, IpSpec.Admitted.accept
        (IpSpec.Transition.probe6 m _ _ P hop routes v6 ps emits nh) ?_, ?_⟩
      · rw [entry]; exact f2
      · rw [entry]; exact rel2
  · obtain ⟨same, nofit⟩ := by rw [ite_no taken] at out; exact out
    have tf : t = false := by simpa using taken
    refine ⟨false, s', hc, ?_, cfg, handles, ?_⟩
    · rw [ite_yes b1t, hh, bind_ok, is_v6_spec, bind_ok, hb3, bind_ok, head1, bind_ok, run, bind_ok]
      simp [tf]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨same, fun ⟨m', adm⟩ => ?_⟩
      rcases IpSpec.admitted_probe6 v6 adm with ⟨-, P', hop, rs, e', nh', rfl, fits⟩ |
        ⟨nps, -⟩
      · rw [entry] at fits
        obtain ⟨st, len⟩ := IpSpec.putPath_same_size hat' on rel.onePath (some m.now)
          (some mtu.val)
        exact nofit P' hop rs e' nh' ((IpSpec.fits_paths (conf s.config Q S F H)
          (sentWhole6 (conf s.config Q S F H) m P' hop rs) _ st len).mp fits)
      · exact nps ps

/-- `probe` on any request, of either family: the spec's `UpperStep` for
`Message.probe`, under `Rel`, given `Sendable6Decides` and
`SuppliedJumbo6Holds`. A request whose source and destination differ in
family falls in the arm of its destination, where `ProbeSendable` fails on
the source's length and the probe is refused. -/
theorem probe_refines_of {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (dec6 : Sendable6Decides bytes inst s m)
    (supplied : SuppliedJumbo6Holds (conf s.config Q S F H))
    (r : engine.Send B) (mtu : U32) :
    ∃ r' b s', engine.Send.clipped inst.coreconvertAsRefSelfSliceU8Inst r = ok r' ∧
      send.Ip.probe inst s r' mtu = ok (b, s') ∧
      UpperStep bytes s m (.probe (send bytes r) mtu.val) b s' := by
  cases hd : r.destination with
  | V4 dst => exact probe4_refines bytes inst laws s m rel r dst hd mtu
  | V6 dst => exact probe6_refines_of bytes inst laws s m rel dec6 supplied r dst hd mtu

end Probe6

end IpRust

#print axioms IpSpec.probeSendable6_iff
#print axioms IpSpec.admitted_probe6
#print axioms IpRust.probe_sendable6_spec
#print axioms IpRust.probe6_refines_of
#print axioms IpRust.probe_refines_of

/-! ## `probe`, both families, in the form the closing theorem takes

The two premises of `probe_refines_of` are discharged here: `Sendable6Decides`
by I8's `sendable6_at` (its Jumbo premise by `supplied_jumbo_ok_spec`, its
EMTU_S premise by `setPathMtu_emtuS6`), and `SuppliedJumbo6Holds` by
`sendable6_suppliedJumbo6`. `probe_refines` is `Steps.probe`. -/

namespace IpRust

/-- With the path's estimate set to `mtu`, IPv6 EMTU_S for the path is `mtu`
(an IPv6 path's TOS is 0, `routeTos`). -/
theorem setPathMtu_emtuS6 (cfg : IpSpec.Config) (m : IpSpec.Machine) (src dst : List UInt8)
    (tos mtu : Nat) :
    IpSpec.emtuS6 cfg (m.setPathMtu true src dst tos mtu) src dst = mtu := by
  have on0 : ∀ e : IpSpec.PathMtu, e.on true src dst tos = e.on true src dst 0 := fun _ => rfl
  have hfind : ((m.setPathMtu true src dst tos mtu).pathMtu.find?
      (·.on true src dst 0)) = some ⟨true, src, dst, IpSpec.routeTos true tos, mtu,
        none, none, none, none⟩ := by
    simp only [IpSpec.Machine.setPathMtu]
    rw [List.find?_append]
    have : (m.pathMtu.filter (fun e => !e.on true src dst tos)).find?
        (·.on true src dst 0) = none := by
      rw [List.find?_eq_none]
      intro x hx
      simp only [List.mem_filter, Bool.not_eq_true'] at hx
      rw [← on0]
      simp [hx.2]
    rw [this]
    simp [IpSpec.PathMtu.on, IpSpec.routeTos]
  simp [IpSpec.emtuS6, IpSpec.Machine.knownMtu, hfind]

section ProbeClose
variable {B : Type} (bytes : B → List U8)

theorem sendable6_decides {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) :
    Sendable6Decides bytes inst s m := by
  intro r hin src dst hs hd small emtu
  exact sendable6_at bytes inst laws s m
    (m.setPathMtu true (a16 src) (a16 dst) r.tos.val emtu.val) rel rfl r hin src dst hs hd emtu
    (setPathMtu_emtuS6 _ _ _ _ _ _) small
    ⟨_, supplied_jumbo_ok_spec bytes inst laws r hin.2, Iff.rfl⟩

theorem suppliedJumbo6_holds (cfg : IpSpec.Config) : SuppliedJumbo6Holds cfg :=
  fun _ _ ok large hbh => sendable6_suppliedJumbo6 ok large hbh

/-- `step` on a Path MTU probe (`Message.probe`), of either family: the
step theorem the closing theorem takes (`Steps.probe`). From every related
state whose machine is `Kept`, `step` clips the request to its buffers and
runs `probe`, and the result is both sides of `.probe` (RFC 1191 3, RFC 8201
4): the probe goes out whole and its path's row records it, or it is refused,
or, when no successor fits, nothing changes and no step is admitted. -/
theorem probe_refines {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (r : engine.Send B) (mtu : U32) :
    Refines bytes inst (Q := Q) (S := S) (F := F) (H := H) (.Probe r mtu)
      (.probe (IpRust.send bytes r) mtu.val) := by
  intro s m rel _
  obtain ⟨r', b, s', hc, run, up⟩ := probe_refines_of bytes inst laws s m rel
    (sendable6_decides bytes inst laws s m rel) (suppliedJumbo6_holds _) r mtu
  exact ⟨b, s', by simp only [engine.Ip.step, hc, bind_ok]; exact run, up.within (Limits s)⟩

end ProbeClose

end IpRust

#print axioms IpRust.setPathMtu_emtuS6
#print axioms IpRust.sendable6_decides
#print axioms IpRust.suppliedJumbo6_holds
#print axioms IpRust.probe_refines
