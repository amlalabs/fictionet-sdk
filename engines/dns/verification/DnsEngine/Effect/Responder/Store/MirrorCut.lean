import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::mirror_cut`, the one place proofs read it

`mirror_cut` reads zone row `z` and walks the record rows held before it
started (`before`), carrying the records count and the arenas
(`MirrorCut.Acc`): each NS row of another zone, of `z`'s CLASS, owned by
`z`'s origin (`zones::same_name`) is copied into zone `z` at the end of the
records arena while the arena has room. The server it answers is the one it
read with the new count and arenas; every other part is kept.
`mirror_cut_effect` states the walk as a `Fold` whose index steps are
`MirrorCut.Step`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The records count and the arenas so far. -/
structure MirrorCut.Acc (M Z R B O S X : Type) where
  len : Usize
  arenas : responder.Arenas M Z R B O S X

/-- The server the walk reads at `acc`: `s` with the count and arenas so far. -/
def MirrorCut.server (s : responder.Server M Z R B O S X) (acc : MirrorCut.Acc M Z R B O S X) :
    responder.Server M Z R B O S X :=
  { s with records_len := acc.len, arenas := acc.arenas }

/-- What record row `i` does to the count and the arenas. -/
inductive MirrorCut.Step (s : responder.Server M Z R B O S X) (z : Usize) (origin : Usize)
    («class» : U16) (i : Usize) : MirrorCut.Acc M Z R B O S X → MirrorCut.Acc M Z R B O S X → Prop
  | other {row : responder.RecordRow} {acc : MirrorCut.Acc M Z R B O S X}
      (read : responder.store.Server.record MI (MirrorCut.server s acc) i = ok row)
      (cond : (((row.zone != z) && (row.kind = responder.store.NS)) && (row.class = «class»)) ≠
        true) :
      MirrorCut.Step s z origin «class» i acc acc
  | elsewhere {row : responder.RecordRow} {o : Slice U8} {acc : MirrorCut.Acc M Z R B O S X}
      (read : responder.store.Server.record MI (MirrorCut.server s acc) i = ok row)
      (cond : (((row.zone != z) && (row.kind = responder.store.NS)) && (row.class = «class»)) =
        true)
      (octets : responder.store.Server.octets MI (MirrorCut.server s acc) = ok o)
      (same : zones.same_name o row.owner o origin = ok false) :
      MirrorCut.Step s z origin «class» i acc acc
  | full {row : responder.RecordRow} {o : Slice U8} {rows : Slice responder.RecordRow}
      {acc : MirrorCut.Acc M Z R B O S X}
      (read : responder.store.Server.record MI (MirrorCut.server s acc) i = ok row)
      (cond : (((row.zone != z) && (row.kind = responder.store.NS)) && (row.class = «class»)) =
        true)
      (octets : responder.store.Server.octets MI (MirrorCut.server s acc) = ok o)
      (same : zones.same_name o row.owner o origin = ok true)
      (view : MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref acc.arenas.records = ok rows)
      (noRoom : ¬ acc.len < Slice.len rows) :
      MirrorCut.Step s z origin «class» i acc acc
  | copy {row : responder.RecordRow} {o : Slice U8} {rows rows' : Slice responder.RecordRow}
      {back : Slice responder.RecordRow → R} {written : Slice responder.RecordRow} {len' : Usize}
      {acc : MirrorCut.Acc M Z R B O S X}
      (read : responder.store.Server.record MI (MirrorCut.server s acc) i = ok row)
      (cond : (((row.zone != z) && (row.kind = responder.store.NS)) && (row.class = «class»)) =
        true)
      (octets : responder.store.Server.octets MI (MirrorCut.server s acc) = ok o)
      (same : zones.same_name o row.owner o origin = ok true)
      (view : MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref acc.arenas.records = ok rows)
      (room : acc.len < Slice.len rows)
      (open_ : MI.coreconvertAsMutSelf_RecordsSliceRecordRowInst.as_mut acc.arenas.records =
        ok (rows', back))
      (write : Slice.update rows' acc.len { row with zone := z } = ok written)
      (count : acc.len + 1#usize = ok len') :
      MirrorCut.Step s z origin «class» i acc ⟨len', { acc.arenas with records := back written }⟩

/-- The walk of `mirror_cut`'s loop over the first `before` rows from row `i`. -/
def MirrorCut (s : responder.Server M Z R B O S X) (z : Usize) (before : Usize) (origin : Usize)
    («class» : U16) :
    Usize → MirrorCut.Acc M Z R B O S X → Usize × responder.Arenas M Z R B O S X → Prop :=
  Fold before.val (MirrorCut.Step MI s z origin «class») (fun acc => (acc.len, acc.arenas))

private theorem mirror_cut_step (s : responder.Server M Z R B O S X) (z : Usize) (before : Usize)
    (origin : Usize) («class» : U16) (i : Usize) (acc : MirrorCut.Acc M Z R B O S X)
    (v : Usize × responder.Arenas M Z R B O S X) (hi : i.val < before.val) :
    responder.store.Server.mirror_cut_loop MI s.zones_len acc.len s.blocked_len s.octets_len
        s.config s.truncate acc.arenas s.scratch z before origin «class» i = ok v ↔
      ∃ acc', ∃ i1 : Usize, FoldPast (MirrorCut.Step MI s z origin «class») i acc acc' i1 (
        responder.store.Server.mirror_cut_loop MI s.zones_len acc'.len s.blocked_len s.octets_len
          s.config s.truncate acc'.arenas s.scratch z before origin «class» i1 = ok v) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i before hi
  have hlt : i < before := by scalar_tac
  rw [responder.store.Server.mirror_cut_loop]
  simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨row, hrow, h⟩ := bind_ok_iff.mp h
    obtain ⟨p, hp, h⟩ := bind_ok_iff.mp h
    obtain ⟨n1, a1⟩ := p
    obtain ⟨j, hj, h⟩ := bind_ok_iff.mp h
    rw [hi1] at hj
    have hj' := DnsEffect.Lib.ok_inj hj
    subst hj'
    refine ⟨⟨n1, a1⟩, i1, { step := ?_, succ := hi1v, rest := h }⟩
    by_cases hc : (((row.zone != z) && (row.kind = responder.store.NS)) &&
        (row.class = «class»)) = true
    · rw [ite_yes hc] at hp
      obtain ⟨o, ho, hp⟩ := bind_ok_iff.mp hp
      obtain ⟨b, hb, hp⟩ := bind_ok_iff.mp hp
      cases b
      · rw [ite_no Bool.false_ne_true] at hp
        have e := DnsEffect.Lib.ok_inj hp
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e1 e2
        exact MirrorCut.Step.elsewhere hrow hc ho hb
      · rw [ite_yes rfl] at hp
        obtain ⟨rows, hrs, hp⟩ := bind_ok_iff.mp hp
        obtain ⟨q, hq, hp⟩ := bind_ok_iff.mp hp
        obtain ⟨n6, t⟩ := q
        have e := DnsEffect.Lib.ok_inj hp
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2⟩ := e
        subst e1 e2
        by_cases hroom : acc.len < Slice.len rows
        · rw [ite_yes hroom] at hq
          obtain ⟨m, hm, hq⟩ := bind_ok_iff.mp hq
          obtain ⟨rows', back⟩ := m
          obtain ⟨written, hw, hq⟩ := bind_ok_iff.mp hq
          obtain ⟨len', hl, hq⟩ := bind_ok_iff.mp hq
          have e := DnsEffect.Lib.ok_inj hq
          simp only [Prod.mk.injEq] at e
          obtain ⟨e1, e2⟩ := e
          subst e1 e2
          exact MirrorCut.Step.copy hrow hc ho hb hrs hroom hm hw hl
        · rw [ite_no hroom] at hq
          have e := DnsEffect.Lib.ok_inj hq
          simp only [Prod.mk.injEq] at e
          obtain ⟨e1, e2⟩ := e
          subst e1 e2
          exact MirrorCut.Step.full hrow hc ho hb hrs hroom
    · rw [ite_no hc] at hp
      have e := DnsEffect.Lib.ok_inj hp
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2⟩ := e
      subst e1 e2
      exact MirrorCut.Step.other hrow hc
  · rintro ⟨acc', j, hpast⟩
    have step := hpast.step; have hj := hpast.succ; have hf := hpast.rest
    have he : j = i1 := usize_eq (hj.trans hi1v.symm)
    subst he
    cases step with
    | other hrow hc =>
      simp only [MirrorCut.server] at hrow
      simp only [hrow, bind_ok, ite_no hc, hi1]
      exact hf
    | elsewhere hrow hc ho hb =>
      simp only [MirrorCut.server] at hrow ho
      simp only [hrow, bind_ok, ite_yes hc, ho, hb, Bool.false_eq_true, ↓reduceIte, hi1]
      exact hf
    | full hrow hc ho hb hrs hroom =>
      simp only [MirrorCut.server] at hrow ho
      simp only [hrow, bind_ok, ite_yes hc, ho, hb, ↓reduceIte, hrs, ite_no hroom, uncurry_apply_pair,
        hi1]
      exact hf
    | copy hrow hc ho hb hrs hroom hm hw hl =>
      simp only [MirrorCut.server] at hrow ho
      simp only [hrow, bind_ok, ite_yes hc, ho, hb, ↓reduceIte, hrs, ite_yes hroom, hm,
        uncurry_apply_pair, hw, hl, hi1]
      exact hf

private theorem mirror_cut_stop (s : responder.Server M Z R B O S X) (z : Usize) (before : Usize)
    (origin : Usize) («class» : U16) (i : Usize) (acc : MirrorCut.Acc M Z R B O S X)
    (hi : before.val ≤ i.val) :
    responder.store.Server.mirror_cut_loop MI s.zones_len acc.len s.blocked_len s.octets_len
        s.config s.truncate acc.arenas s.scratch z before origin «class» i = ok (acc.len, acc.arenas) := by
  rw [responder.store.Server.mirror_cut_loop]
  have : ¬ i < before := by simp only [UScalar.lt_equiv]; omega
  simp [this]

/-- The walk of `mirror_cut`'s loop from row 0, over the rows held when it started. -/
theorem mirror_cut_loop_effect (s : responder.Server M Z R B O S X) (z : Usize) (origin : Usize)
    («class» : U16) (v : Usize × responder.Arenas M Z R B O S X) :
    responder.store.Server.mirror_cut_loop MI s.zones_len s.records_len s.blocked_len s.octets_len
        s.config s.truncate s.arenas s.scratch z s.records_len origin «class» 0#usize = ok v ↔
      MirrorCut MI s z s.records_len origin «class» 0#usize ⟨s.records_len, s.arenas⟩ v :=
  fold_effect _ _ _
    (fun acc i => responder.store.Server.mirror_cut_loop MI s.zones_len acc.len s.blocked_len
      s.octets_len s.config s.truncate acc.arenas s.scratch z s.records_len origin «class» i)
    (fun i acc v hi => mirror_cut_step MI s z s.records_len origin «class» i acc v hi)
    (fun i acc hi => mirror_cut_stop MI s z s.records_len origin «class» i acc hi)
    ⟨s.records_len, s.arenas⟩ 0#usize v

/-- What `Server::mirror_cut` of zone `z` reads and leaves: zone row `zr`, the
walk to `r`, and the server with the walk's count and arenas. -/
structure MirrorCut.Out (s : responder.Server M Z R B O S X) (z : Usize) (s' : responder.Server M Z R B O S X)
    (zr : responder.ZoneRow) (r : Usize × responder.Arenas M Z R B O S X) : Prop where
  zone : responder.store.Server.zone MI s z = ok zr
  walk : MirrorCut MI s z s.records_len zr.origin zr.class 0#usize ⟨s.records_len, s.arenas⟩ r
  server : s' = { s with records_len := r.1, arenas := r.2 }

/-- The effect of `Server::mirror_cut`: zone row `z`, the walk, and the server
with the walk's count and arenas, every other part kept. -/
theorem mirror_cut_effect (s : responder.Server M Z R B O S X) (z : Usize)
    (s' : responder.Server M Z R B O S X) :
    responder.store.Server.mirror_cut MI s z = ok s' ↔ ∃ zr r, MirrorCut.Out MI s z s' zr r := by
  unfold responder.store.Server.mirror_cut
  constructor
  · intro h
    obtain ⟨zr, hzr, h⟩ := bind_ok_iff.mp h
    obtain ⟨r, hr, h⟩ := bind_ok_iff.mp h
    obtain ⟨n, a⟩ := r
    exact ⟨zr, (n, a), { zone := hzr, walk := (mirror_cut_loop_effect MI s z zr.origin zr.class (n, a)).mp hr,
                         server := (DnsEffect.Lib.ok_inj h).symm }⟩
  · rintro ⟨zr, ⟨n, a⟩, ho⟩
    rw [ho.server, ho.zone, bind_ok, (mirror_cut_loop_effect MI s z zr.origin zr.class (n, a)).mpr ho.walk,
      bind_ok]
    rfl

end DnsEffect.Responder.Store
