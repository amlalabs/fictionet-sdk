import IpRustCharge
import IpRustLinks
import IpDelivered

/-! # Step theorems for the messages that read no packet

Six of the spec's 19 messages have a two-sided step theorem so far:
`setTtl` and `setHopLimit` (`IpRustSettings.lean`), `takeReceived`,
`takeTransmitted` and `releaseDelivery` (here), and `sourceFor`
(`IpRustQueries.lean`).
Every other message (`packet4`, `packet6`, `linkFailure`, `tick`, `send`,
`emitIcmp`, `probe`, `portUnreachable4/6`, `maxSizes`, `probeSucceeded`,
`redirect`, `advise`) has none yet; each is to be stated with
one of the two shapes of `IpRustView.lean`, which are two-sided by
construction. Both take only `Rel` (and, where a buffer is read,
`BufferLaws`):

* An upper message (a request, a drain, a setting) returns normally. When
  the engine takes it, the spec admits the same message from the related
  state (`IpSpec.Admitted`) to a state related to the engine's; when the
  engine does not, the engine is exactly as it was and the spec admits no
  step at all (`UpperStep`).
* A lower message (a packet, a link failure) is always taken, through an
  accepted transition or a congestion drop (`LowerStep`).

Both also say the step keeps every delivery handle issued before it
(`HandlesStep`: `HandlesKept`, and for every handle a row it named before
the step it names still after, unless the step emptied that row). Runs of
such steps compose (`CallRun`, a run of engine calls each related to an
admitted spec step). The drains hand out the item they took; their theorems also
say it is the spec queue's head and, for a delivery, that its handle is fresh
(`HandleFresh`). `releaseDelivery` names its delivery by a handle and the
spec message by the delivery itself, so its theorem has its own shape: it
says which delivery goes (the one in the row the handle names) and that the
handle names nothing after. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section Step

variable {B : Type} (bytes : B → List U8)

/-! ## Storage of the queues -/

theorem storage_received (m : IpSpec.Machine) (o : IpSpec.Output) (rest : List IpSpec.Output)
    (h : m.received = o :: rest) :
    m.storage = { m with received := rest }.storage + (1 + o.storage) := by
  simp only [IpSpec.Machine.storage, IpSpec.storageList, Admission.charge, h, List.map_cons,
    List.sum_cons]
  omega

theorem storage_transmitted (m : IpSpec.Machine) (f : IpSpec.Frame) (rest : List IpSpec.Frame)
    (h : m.transmitted = f :: rest) :
    m.storage = { m with transmitted := rest }.storage +
      (1 + (f.nextHop.length + f.bytes.length)) := by
  simp only [IpSpec.Machine.storage, IpSpec.storageList, Admission.charge, h, List.map_cons,
    List.sum_cons]
  omega

/-- Lowering the storage by a charge it holds. -/
theorem release_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (c : U64) (le : c.val ≤ s.storage.val) :
    ∃ v, engine.Ip.release_storage inst s c = ok { s with storage := v } ∧
      v.val = s.storage.val - c.val := by
  unfold engine.Ip.release_storage
  have ge : s.storage ≥ c := (UScalar.le_equiv _ _).mpr le
  simp only [ge, ↓reduceIte]
  obtain ⟨v, hv, hvv⟩ := ok_of_spec (UScalar.sub_spec (x := s.storage) (y := c) (by omega))
  simp only [hv, bind_ok]
  exact ⟨v, rfl, hvv.1⟩

/-! ## The drains -/

/-- `takeReceived`, two-sided (`UpperStep`): the engine hands up the head of
the upper queue, which is the spec's head, and the spec takes it to a related
state; from an empty queue the engine hands up nothing, changes nothing, and
the spec has no step. A delivery is handed up with a fresh handle: its serial
is below the next one, and the row it names, if any, holds that delivery. -/
theorem take_received_refines {Draft : Type} {Q S F H : Usize} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) :
    ∃ r s', engine.Ip.take_received inst s = ok (r, s') ∧
      UpperStep bytes s m .takeReceived r.isSome s' ∧
      ∀ o, r = some o → m.received.head? = some (output bytes o) ∧ HandleFresh s o := by
  obtain ⟨xs, held, hm, hin, hfresh⟩ := rel.received
  cases xs with
  | nil =>
    have hz : s.received.len = 0#usize := by have := held.1; scalar_tac
    refine ⟨none, s, ?_, ⟨rfl, HandlesStep.refl s, ?_⟩, by simp⟩
    · unfold engine.Ip.take_received fictionet_core.queue.Queue.pop
      simp [hz]
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, true_and]
      rintro ⟨m', h⟩
      cases h with
      | accept t _ =>
        cases t with
        | receive o rest head => simp [hm] at head
      | congested lower => exact lower
  | cons x rest =>
    obtain ⟨q', hpop, held'⟩ := QueueProofs.pop_spec s.received (x :: rest) held
    have split := storage_received m (output bytes x) (rest.map (output bytes)) (by simp [hm])
    have total := rel.storage
    have bound := s.storage.hBounds
    obtain ⟨c, hc, hcv⟩ := output_charge bytes laws x (hin x (by simp))
      (by simp at bound; omega)
    obtain ⟨charge, hch, hchv⟩ := add_ok 1#u64 c (by simp at bound ⊢; omega)
    have le : charge.val ≤ s.storage.val := by
      simp only [hchv, hcv]; simp; omega
    obtain ⟨v, hv, hvv⟩ := release_spec inst { s with received := q' } charge le
    have run : engine.Ip.take_received inst s =
        ok (some x, { s with received := q', storage := v }) := by
      unfold engine.Ip.take_received
      simp [hpop, hc, hch, hv]
    let m' : IpSpec.Machine := { m with received := rest.map (output bytes) }
    have storage' : m'.storage = v.val := by
      simp only [m']
      simp only [hvv, hchv, hcv]; simp; omega
    have fits' : m'.Fits (conf s.config Q S F H) := by
      have f := rel.fits
      unfold IpSpec.Machine.Fits at f ⊢
      simp only [m', hm, List.length_map, List.length_cons] at f ⊢
      omega
    refine ⟨some x, _, run, ⟨rfl, HandlesStep.of_same rfl rfl rfl rfl, ?_⟩, ?_⟩
    · simp only [Option.isSome_some, ↓reduceIte]
      refine ⟨m', .accept (.receive m (output bytes x) (rest.map (output bytes)) (by simp [hm]))
        fits', ?_⟩
      exact
        { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
          errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
          sizes := rel.sizes
          received := ⟨rest, held', rfl, fun o ho => hin o (by simp [ho]),
            fun o ho => hfresh o (by simp [ho])⟩
          transmitted := rel.transmitted, icmp := rel.icmp, delivered := rel.delivered
          slots := rel.slots, recent := rel.recent, sent := rel.sent, paths := rel.paths
          routes := rel.routes, failed := rel.failed, controls := rel.controls
          errors := rel.errors, storage := storage', fits := fits', distinct := rel.distinct
          oneRoute := rel.oneRoute, onePath := rel.onePath, pathFamily := rel.pathFamily, pathTimes := rel.pathTimes, routeFamily := rel.routeFamily, oneFailed := rel.oneFailed,
          clock := rel.clock, recentDeadline := rel.recentDeadline, sentDeadline := rel.sentDeadline, freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid
          ids := rel.ids, issued := rel.issued }
    · rintro o ⟨⟩
      exact ⟨by simp [hm], hfresh x (by simp)⟩

/-- `takeTransmitted`, two-sided (`UpperStep`): the engine hands the link the
head of the link queue, which is the spec's head, and the spec takes it to a
related state; from an empty queue the engine hands out nothing, changes
nothing, and the spec has no step. -/
theorem take_transmitted_refines {Draft : Type} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft}
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) :
    ∃ r s', engine.Ip.take_transmitted inst s = ok (r, s') ∧
      UpperStep bytes s m .takeTransmitted r.isSome s' ∧
      ∀ f, r = some f → m.transmitted.head? = some (frame bytes f) := by
  obtain ⟨xs, held, hm, hin⟩ := rel.transmitted
  cases xs with
  | nil =>
    have hz : s.transmitted.len = 0#usize := by have := held.1; scalar_tac
    refine ⟨none, s, ?_, ⟨rfl, HandlesStep.refl s, ?_⟩, by simp⟩
    · unfold engine.Ip.take_transmitted fictionet_core.queue.Queue.pop
      simp [hz]
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, true_and]
      rintro ⟨m', h⟩
      cases h with
      | accept t _ =>
        cases t with
        | transmitted d rest head => simp [hm] at head
      | congested lower => exact lower
  | cons x rest =>
    obtain ⟨q', hpop, held'⟩ := QueueProofs.pop_spec s.transmitted (x :: rest) held
    have split := storage_transmitted m (frame bytes x) (rest.map (frame bytes)) (by simp [hm])
    have total := rel.storage
    have bound := s.storage.hBounds
    obtain ⟨c, hc, hcv⟩ := frame_charge bytes inst.coreconvertAsRefSelfSliceU8Inst x
      (hin x (by simp)) (by simp at bound; omega)
    obtain ⟨charge, hch, hchv⟩ := add_ok 1#u64 c (by simp at bound ⊢; omega)
    have le : charge.val ≤ s.storage.val := by
      simp only [hchv, hcv]; simp; omega
    obtain ⟨v, hv, hvv⟩ := release_spec inst { s with transmitted := q' } charge le
    have run : engine.Ip.take_transmitted inst s =
        ok (some x, { s with transmitted := q', storage := v }) := by
      unfold engine.Ip.take_transmitted
      simp [hpop, hc, hch, hv]
    let m' : IpSpec.Machine := { m with transmitted := rest.map (frame bytes) }
    have storage' : m'.storage = v.val := by
      simp only [m']
      simp only [hvv, hchv, hcv]; simp; omega
    have fits' : m'.Fits (conf s.config Q S F H) := by
      have f := rel.fits
      unfold IpSpec.Machine.Fits at f ⊢
      simp only [m', hm, List.length_map, List.length_cons] at f ⊢
      omega
    refine ⟨some x, _, run, ⟨rfl, HandlesStep.of_same rfl rfl rfl rfl, ?_⟩, ?_⟩
    · simp only [Option.isSome_some, ↓reduceIte]
      refine ⟨m', .accept (.transmitted m (frame bytes x) (rest.map (frame bytes)) (by simp [hm]))
        fits', ?_⟩
      exact
        { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
          errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
          sizes := rel.sizes, received := rel.received
          transmitted := ⟨rest, held', rfl, fun o ho => hin o (by simp [ho])⟩
          icmp := rel.icmp, delivered := rel.delivered
          slots := rel.slots, recent := rel.recent, sent := rel.sent, paths := rel.paths
          routes := rel.routes, failed := rel.failed, controls := rel.controls
          errors := rel.errors, storage := storage', fits := fits', distinct := rel.distinct
          oneRoute := rel.oneRoute, onePath := rel.onePath, pathFamily := rel.pathFamily, pathTimes := rel.pathTimes, routeFamily := rel.routeFamily, oneFailed := rel.oneFailed,
          clock := rel.clock, recentDeadline := rel.recentDeadline, sentDeadline := rel.sentDeadline, freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders, valid := rel.valid
          ids := rel.ids, issued := rel.issued }
    · rintro f ⟨⟩
      simp [hm]

/-! ## Releasing a delivery -/

theorem storageList_eraseIdx {α : Type} (f : α → Nat) (l : List α) (k : Nat)
    (hk : k < l.length) :
    IpSpec.storageList f l = IpSpec.storageList f (l.eraseIdx k) + (1 + f l[k]) := by
  simp only [IpSpec.storageList, Admission.charge]
  rw [List.eraseIdx_eq_take_drop_succ]
  conv_lhs => rw [← List.take_append_drop k l, List.drop_eq_getElem_cons hk]
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  omega

theorem map_eraseIdx {α β : Type} (f : α → β) (l : List α) (k : Nat) :
    (l.eraseIdx k).map f = (l.map f).eraseIdx k := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, List.getElem?_eraseIdx]
  split <;> simp

/-- `delivered_at`: the handle's row when the handle names it, else `END`,
and then the handle names no row. -/
theorem delivered_at_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (handle : engine.Handle) :
    ∃ row, engine.Ip.delivered_at inst s handle = ok row ∧
      if row.val < Q.val then Names s handle row.val
      else ∀ x, ¬ Names s handle x := by
  obtain ⟨okL, -⟩ := rel.delivered
  have rows1 : [s.delivered_chain].flatMap (rowsOf s.delivered) =
      rowsOf s.delivered s.delivered_chain := by simp
  have endQ : ¬ types.END.val < Q.val := by rw [end_val]; have := rel.sizes.1; omega
  unfold engine.Ip.delivered_at
  by_cases big : handle.row ≥ Q
  · simp only [big, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp only [endQ, ↓reduceIte]
    rintro x ⟨mem, e, -⟩
    have := okL.below x (by rw [rows1]; exact mem)
    have := okL.fresh
    have := (UScalar.le_equiv _ _).mp big
    omega
  have rq : handle.row.val < Q.val := by
    have : ¬ Q.val ≤ handle.row.val := fun h => big ((UScalar.le_equiv _ _).mpr h)
    omega
  simp only [big, ↓reduceIte]
  obtain ⟨o, ho, hov⟩ := IpRust.index_ok s.delivered.items handle.row rq
  have notN : ¬ handle.row ≥ Q := big
  unfold types.Links.get
  simp only [notN, ↓reduceIte, ho, bind_ok]
  cases o with
  | none =>
    simp only [bind_ok, core.option.Option.is_some]
    refine ⟨_, rfl, ?_⟩
    simp only [endQ, ↓reduceIte]
    rintro x ⟨mem, e, -⟩
    have xQ : x < Q.val := by
      have := okL.below x (by rw [rows1]; exact mem)
      have := okL.fresh
      omega
    have held := (okL.held x xQ).mpr (by rw [rows1]; exact mem)
    obtain ⟨v, hv⟩ := held
    rw [e, hov] at hv
    cases hv
  | some d =>
    simp only [bind_ok, core.option.Option.is_some]
    obtain ⟨i, hi, hiv⟩ := IpRust.index_ok s.serials handle.row rq
    simp only [hi, bind_ok]
    have serialv : serialOf s handle.row.val = i.val := by
      unfold serialOf; simp [List.getD_eq_getElem?_getD, hiv]
    have mem : handle.row.val ∈ rowsOf s.delivered s.delivered_chain := by
      rw [← rows1]
      exact (okL.held handle.row.val rq).mp ⟨d, hov⟩
    by_cases same : i = handle.serial
    · simp only [same, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      refine ⟨handle.row, rfl, ?_⟩
      simp only [rq, ↓reduceIte]
      exact ⟨mem, rfl, by rw [serialv, same]⟩
    · have ne : (i != handle.serial) = true := by simpa using same
      simp only [ne, ↓reduceIte]
      refine ⟨_, rfl, ?_⟩
      simp only [endQ, ↓reduceIte]
      rintro x ⟨-, e, ue⟩
      apply same
      apply UScalar.eq_of_val_eq
      rw [← serialv, ← e, ue]

theorem storage_forget (m : IpSpec.Machine) (k : Nat) (hk : k < m.delivered.length) :
    m.storage = (m.forgetDelivery k).storage + (1 + (m.delivered[k]).storage) := by
  have e := storageList_eraseIdx IpSpec.Delivery.storage m.delivered k hk
  simp only [IpSpec.Machine.storage, IpSpec.Machine.forgetDelivery] at e ⊢
  omega

/-- After the delivery in row `r` is removed, a handle names only a row it
named before, other than `r`, holding the same item. -/
theorem names_after_remove {Q S F H : Usize} {s s' : engine.Ip B Q S F H} {r : Nat}
    (okL : LinksOk s.delivered [s.delivered_chain])
    (okL' : LinksOk s'.delivered [s'.delivered_chain])
    (removed : Removed s.delivered s'.delivered r (prevOf s.delivered r) (nextOf s.delivered r))
    (serials : s'.serials = s.serials) (h : engine.Handle) (row : Nat) (n : Names s' h row) :
    row ≠ r ∧ Names s h row ∧ s'.delivered.items.val[row]? = s.delivered.items.val[row]? := by
  obtain ⟨mem', e, ser⟩ := n
  have rows1 : ∀ (t : engine.Ip B Q S F H), [t.delivered_chain].flatMap (rowsOf t.delivered) =
      rowsOf t.delivered t.delivered_chain := fun t => by simp
  have rowQ : row < Q.val := by
    have := okL'.below row (by rw [rows1]; exact mem')
    have := okL'.fresh
    omega
  obtain ⟨x, hx⟩ := (okL'.held row rowQ).mpr (by rw [rows1]; exact mem')
  have it := removed.items row
  by_cases same : row = r
  · rw [ite_yes same, hx] at it; cases it
  rw [ite_no same] at it
  have mem : row ∈ rowsOf s.delivered s.delivered_chain := by
    rw [← rows1]
    exact (okL.held row rowQ).mp ⟨x, by rw [← it, hx]⟩
  refine ⟨same, ⟨mem, e, ?_⟩, it⟩
  unfold serialOf at ser ⊢
  rw [← serials]
  exact ser

/-- After the delivery in row `r` is removed, every row of the chain was a
row of the chain before, holding the same item. -/
theorem rows_after_remove {Q S F H : Usize} {s s' : engine.Ip B Q S F H} {r : Nat}
    (okL : LinksOk s.delivered [s.delivered_chain])
    (okL' : LinksOk s'.delivered [s'.delivered_chain])
    (removed : Removed s.delivered s'.delivered r (prevOf s.delivered r) (nextOf s.delivered r))
    (row : Nat) (mem' : row ∈ rowsOf s'.delivered s'.delivered_chain) :
    row ∈ rowsOf s.delivered s.delivered_chain := by
  have rows1 : ∀ (t : engine.Ip B Q S F H), [t.delivered_chain].flatMap (rowsOf t.delivered) =
      rowsOf t.delivered t.delivered_chain := fun t => by simp
  have rowQ : row < Q.val := by
    have := okL'.below row (by rw [rows1]; exact mem')
    have := okL'.fresh
    omega
  obtain ⟨x, hx⟩ := (okL'.held row rowQ).mpr (by rw [rows1]; exact mem')
  have it := removed.items row
  by_cases same : row = r
  · rw [ite_yes same, hx] at it; cases it
  rw [ite_no same] at it
  rw [← rows1]
  exact (okL.held row rowQ).mp ⟨x, by rw [← it, hx]⟩

/-- After the delivery in row `r` is removed, a handle that named a row
before names it still, unless that row is `r`, which is now empty. -/
theorem names_kept_remove {Q S F H : Usize} {s s' : engine.Ip B Q S F H} {r : Nat}
    (okL : LinksOk s.delivered [s.delivered_chain])
    (okL' : LinksOk s'.delivered [s'.delivered_chain])
    (removed : Removed s.delivered s'.delivered r (prevOf s.delivered r) (nextOf s.delivered r))
    (serials : s'.serials = s.serials) (h : engine.Handle) (row : Nat) (n : Names s h row) :
    Names s' h row ∨ row = r ∧ s'.delivered.items.val[row]? = some none := by
  obtain ⟨mem, e, ser⟩ := n
  have rows1 : ∀ (t : engine.Ip B Q S F H), [t.delivered_chain].flatMap (rowsOf t.delivered) =
      rowsOf t.delivered t.delivered_chain := fun t => by simp
  have it := removed.items row
  by_cases same : row = r
  · rw [ite_yes same] at it; exact .inr ⟨same, it⟩
  rw [ite_no same] at it
  have rowQ : row < Q.val := by
    have := okL.below row (by rw [rows1]; exact mem)
    have := okL.fresh
    omega
  obtain ⟨x, hx⟩ := (okL.held row rowQ).mpr (by rw [rows1]; exact mem)
  have mem' : row ∈ rowsOf s'.delivered s'.delivered_chain := by
    rw [← rows1]
    exact (okL'.held row rowQ).mp ⟨x, by rw [it, hx]⟩
  refine .inl ⟨mem', e, ?_⟩
  unfold serialOf at ser ⊢
  rw [serials]
  exact ser

/-- `releaseDelivery`, for every handle. When the handle names an
outstanding delivery (the handle's row, at position `k` of the delivery
chain, holding the delivery `e` with the handle's serial), the engine forgets
it and the spec forgets the delivery at position `k`, which is `e`'s view, to
a related state, and afterwards the handle names nothing. Otherwise the
engine is as it was and the handle names no row. `release_issued` ties both
sides to the delivery the handle was issued with. Either way every handle is
kept. -/
theorem release_refines {Draft : Type} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft}
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m) (handle : engine.Handle) :
    ∃ r s', engine.Ip.release inst s handle = ok (r, s') ∧ s'.config = s.config ∧
      HandlesStep s s' ∧
      if r = true then
        ∃ k row e, (rowsOf s.delivered s.delivered_chain)[k]? = some row ∧
          Names s handle row ∧ s.delivered.items.val[row]? = some (some e) ∧
          m.delivered[k]? = some (delivery bytes e) ∧
          IpSpec.Admitted (conf s.config Q S F H) m (.releaseDelivery (delivery bytes e))
            (m.forgetDelivery k) ∧
          Rel bytes s' (m.forgetDelivery k) ∧ ∀ row', ¬ Names s' handle row'
      else s' = s ∧ ∀ row, ¬ Names s handle row := by
  obtain ⟨row, hrow, out⟩ := delivered_at_spec bytes inst s m rel handle
  by_cases big : row ≥ Q
  · have nq : ¬ row.val < Q.val := fun h => by have := (UScalar.le_equiv _ _).mp big; omega
    rw [ite_no nq] at out
    have run : engine.Ip.release inst s handle = ok (false, s) := by
      unfold engine.Ip.release; rw [hrow, bind_ok]; simp only [big, ↓reduceIte]
    exact ⟨false, s, run, rfl, HandlesStep.refl s,
      by simp only [Bool.false_eq_true, ↓reduceIte, true_and]; exact out⟩
  have rq : row.val < Q.val := by
    have : ¬ Q.val ≤ row.val := fun h => big ((UScalar.le_equiv _ _).mpr h)
    omega
  rw [ite_yes rq] at out
  have names := out
  obtain ⟨mem, rowe, -⟩ := out
  obtain ⟨okL, xs, holds, hm, hin⟩ := rel.delivered
  obtain ⟨xr, heldr, hmr, hinr, hfresh⟩ := rel.received
  obtain ⟨k, hk, hkv⟩ := List.getElem_of_mem mem
  have hk' : k < xs.length := by
    rw [rowsOf, chainRows_length, holds.length] at hk; exact hk
  have hrow' : (rowsOf s.delivered s.delivered_chain)[k]? = some row.val := by
    rw [List.getElem?_eq_getElem hk, hkv]
  obtain ⟨row', hr', item⟩ := holds.items k hk'
  rw [hrow'] at hr'
  cases hr'
  have din := hin xs[k] (List.getElem_mem hk')
  -- The charge.
  have mk : m.delivered[k]? = some (delivery bytes xs[k]) := by simp [hm, hk']
  have mk' : k < m.delivered.length := by simp [hm, hk']
  have split := storage_forget m k mk'
  have mdk : m.delivered[k] = delivery bytes xs[k] := by simp [hm]
  rw [mdk] at split
  have total := rel.storage
  have bound := s.storage.hBounds
  obtain ⟨c, hc, hcv⟩ := delivery_charge bytes inst.coreconvertAsRefSelfSliceU8Inst xs[k] din
    (by simp at bound; omega)
  obtain ⟨charge, hch, hchv⟩ := add_ok 1#u64 c (by simp at bound ⊢; omega)
  -- The table after the removal.
  have clen : 0 < s.delivered_chain.len.val := by rw [holds.length]; omega
  have llen : 0 < s.delivered.len.val := by have := okL.count; simp at this; omega
  obtain ⟨l', c', hrem, removed, hhead, htail, hclen⟩ :=
    remove_spec s.delivered s.delivered_chain row xs[k] rq item clen llen
  obtain ⟨okL', holds', rows'⟩ := remove_chain s.delivered l' s.delivered_chain c' xs k okL holds hk'
    row.val hrow' removed hhead htail hclen
  have le : charge.val ≤ s.storage.val := by rw [hchv, hcv]; simp; omega
  obtain ⟨v, hv, hvv⟩ := release_spec inst
    { s with delivered := l', delivered_chain := c' } charge le
  have notN : ¬ row ≥ Q := big
  obtain ⟨o, ho, hov⟩ := IpRust.index_ok s.delivered.items row rq
  rw [item] at hov
  cases hov
  have run : engine.Ip.release inst s handle =
      ok (true, { s with delivered := l', delivered_chain := c', storage := v }) := by
    unfold engine.Ip.release engine.Ip.forget engine.Ip.delivered_charge engine.delivered_storage
      types.Links.get
    simp [hrow, ho, hc, hch, hrem, hv, show ¬ (Q.val ≤ row.val) by omega]
  let s' : engine.Ip B Q S F H := { s with delivered := l', delivered_chain := c', storage := v }
  have after := names_after_remove (s := s) (s' := s') okL okL' removed rfl
  have kept : HandlesKept s s' := by
    refine ⟨le_refl _, fun h r0 _ n => ⟨(after h r0 n).2.1, (after h r0 n).2.2⟩,
      fun h r0 _ n => ?_⟩
    rcases names_kept_remove (s := s) (s' := s') okL okL' removed rfl h r0 n with n' | ⟨same, -⟩
    · exact .inl n'
    · refine .inr fun r1 n1 => (after h r1 n1).1 ?_
      rw [n1.2.1, ← n.2.1, same]
  have step : HandlesStep s s' := by
    refine ⟨kept, fun h r0 n => ?_, .inr ⟨k, hk, rows'⟩, fun y _ hy => ?_⟩
    · rcases names_kept_remove (s := s) (s' := s') okL okL' removed rfl h r0 n with n' | ⟨-, e⟩
      · exact .inl n'
      · exact .inr e
    · have nd : (rowsOf s.delivered s.delivered_chain).Nodup := by simpa using okL.disjoint
      change y ∈ rowsOf l' c' at hy
      rw [rows', List.mem_eraseIdx_iff_getElem?] at hy
      obtain ⟨i, ne, hi⟩ := hy
      have yr : y ≠ row.val := fun e => ne (nodup_get nd (e ▸ hi) hrow')
      change l'.items.val[y]? = _
      rw [removed.items y, ite_no yr]
  refine ⟨true, s', run, rfl, step, ?_⟩
  simp only [↓reduceIte]
  let m' := m.forgetDelivery k
  have storage' : m'.storage = v.val := by
    simp only [m', hvv, hchv, hcv]; simp; omega
  have fits' : m'.Fits (conf s.config Q S F H) := by
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := rel.fits
    have st : m'.storage ≤ m.storage := by simp only [m']; omega
    have len : m'.delivered.length ≤ m.delivered.length := by
      simp only [m', IpSpec.Machine.forgetDelivery, List.length_eraseIdx_of_lt mk']; omega
    exact ⟨le_trans st f1, f2, f3, f4, le_trans len f5, f6, f7, f8, f9, f10⟩
  have fresh' : ∀ o ∈ xr, HandleFresh s' o := by
    intro o ho
    have f := hfresh o ho
    cases o with
    | Deliver d h =>
      obtain ⟨lt, holdsd⟩ := f
      refine ⟨lt, fun row n => ?_⟩
      obtain ⟨-, n0, e⟩ := after h row n
      rw [e]
      exact holdsd row n0
    | _ => trivial
  refine ⟨k, row.val, xs[k], hrow', names, item, mk,
    .accept (.releaseDelivery m (delivery bytes xs[k]) k mk) fits', ?_, ?_⟩
  · exact
      { now := rel.now, ttl := rel.ttl, hopLimit := rel.hopLimit
        errorCredit := rel.errorCredit, errorSendCredit := rel.errorSendCredit
        sizes := rel.sizes, received := ⟨xr, heldr, hmr, hinr, fresh'⟩
        transmitted := rel.transmitted, icmp := rel.icmp
        delivered := ⟨okL', xs.eraseIdx k, holds', by
            simp [IpSpec.Machine.forgetDelivery, hm, map_eraseIdx], fun d hd =>
            hin d (List.mem_of_mem_eraseIdx hd)⟩
        slots := rel.slots, recent := rel.recent, sent := rel.sent, paths := rel.paths
        routes := rel.routes, failed := rel.failed, controls := rel.controls
        errors := rel.errors, storage := storage', fits := fits', distinct := rel.distinct
        oneRoute := rel.oneRoute, onePath := rel.onePath, pathFamily := rel.pathFamily, pathTimes := rel.pathTimes, routeFamily := rel.routeFamily, oneFailed := rel.oneFailed,
        clock := rel.clock, recentDeadline := rel.recentDeadline, sentDeadline := rel.sentDeadline, freshSlots := rel.freshSlots, zeroHeaders := rel.zeroHeaders
        valid := rel.valid
        ids := rel.ids
        issued := fun r0 mem => rel.issued r0 (rows_after_remove (s := s) (s' := s') okL okL'
          removed r0 mem) }
  · intro row' n
    obtain ⟨ne, -, -⟩ := after handle row' n
    exact ne (n.2.1.trans rowe.symm)

/-- Two chains whose rows are the same but for position `k`, which the second
lacks, and whose shared rows hold the same items, hold the same items but
for position `k`. -/
theorem holds_eraseIdx {T : Type} {N : Usize} {l l' : types.Links T N} {c c' : types.Chain}
    {xs xs' : List T} {k : Nat} (h : ChainHolds l c xs) (h' : ChainHolds l' c' xs')
    (hk : k < (rowsOf l c).length) (rows : rowsOf l' c' = (rowsOf l c).eraseIdx k)
    (items : ∀ y ∈ rowsOf l c, y ∈ rowsOf l' c' → l'.items.val[y]? = l.items.val[y]?) :
    xs' = xs.eraseIdx k := by
  have hl : (rowsOf l c).length = xs.length := by rw [rowsOf, chainRows_length, h.length]
  have hl' : (rowsOf l' c').length = xs'.length := by rw [rowsOf, chainRows_length, h'.length]
  have len : xs'.length = xs.length - 1 := by
    rw [← hl', rows, List.length_eraseIdx_of_lt hk, hl]
  apply List.ext_getElem?
  intro i
  by_cases hi : i < xs'.length
  · obtain ⟨y, hy, iy⟩ := h'.items i hi
    have yR' : y ∈ rowsOf l' c' := List.mem_of_getElem? hy
    rw [rows, List.getElem?_eraseIdx] at hy
    rw [List.getElem?_eraseIdx, List.getElem?_eq_getElem hi]
    have pick : ∀ p, p < xs.length → (rowsOf l c)[p]? = some y → some xs'[i] = xs[p]? := by
      intro p hp hpy
      obtain ⟨z, hz, iz⟩ := h.items p hp
      rw [hpy] at hz
      cases hz
      rw [items y (List.mem_of_getElem? hpy) yR', iz] at iy
      rw [List.getElem?_eq_getElem hp]
      simpa using iy.symm
    split at hy
    · rename_i lt
      rw [ite_yes lt]
      exact pick i (by omega) hy
    · rename_i lt
      rw [ite_no lt]
      exact pick (i + 1) (by omega) hy
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none]
    rw [List.length_eraseIdx_of_lt (by rw [← hl]; exact hk)]
    omega

/-! ## Calls of a run

`engine.Ip.step` runs the entry point of its message (`src/engine.rs`
`step`), so a step theorem stated on the entry point is a step theorem of
the call. Each constructor below turns the taken side of a step theorem into
a `CallStep`, so a `CallRun` is built from the step theorems of the calls it
makes. -/

theorem step_release {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (handle : engine.Handle) :
    engine.Ip.step inst s (.ReleaseDelivery handle) = engine.Ip.release inst s handle := rfl

theorem step_set_ttl {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (v : U32) :
    engine.Ip.step inst s (.SetTtl v) = engine.Ip.set_ttl inst s v := rfl

theorem step_set_hop_limit {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (v : U32) :
    engine.Ip.step inst s (.SetHopLimit v) = engine.Ip.set_hop_limit inst s v := rfl

theorem step_source_for4 {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (remote : U32) (tos : U8) :
    engine.Ip.step inst s (.SourceFor4 remote tos) = engine.Ip.source_for4 inst s remote tos := rfl

theorem step_source_for6 {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (remote : U128) (tos : U8) :
    engine.Ip.step inst s (.SourceFor6 remote tos) = engine.Ip.source_for6 inst s remote tos := rfl

/-- A message the engine took through `step`. -/
theorem Call.next_step {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s s' : engine.Ip B Q S F H} {message : engine.Message B} {r : Bool}
    (runs : engine.Ip.step inst s message = ok (r, s')) : (Call.step message).next inst s = ok s' := by
  simp [Call.next, runs]

/-- The taken side of an upper step theorem is a call of a run. -/
theorem CallStep.of_upper {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s s' : engine.Ip B Q S F H} {m : IpSpec.Machine} {call : Call B} {message : IpSpec.Message}
    (rel : Rel bytes s m) (runs : call.next inst s = ok s')
    (up : UpperStep bytes s m message true s') :
    ∃ m', CallStep bytes inst call message s m s' m' := by
  obtain ⟨cfg, hs, out⟩ := up
  simp only [↓reduceIte] at out
  obtain ⟨m', adm, rel'⟩ := out
  exact ⟨m', runs, cfg, rel, rel', adm, hs⟩

/-- `take_received` handing up `o` is a call of a run: the spec's
`takeReceived`, whose head is `o`'s view, and `o`'s handle (for a delivery)
is fresh. -/
theorem CallStep.of_take_received {Draft : Type} {Q S F H : Usize} {draft : Draft → List U8}
    {inst : buffer.Buffer B Draft} (laws : BufferLaws bytes inst draft)
    {s s' : engine.Ip B Q S F H} {m : IpSpec.Machine} (rel : Rel bytes s m)
    {o : engine.Output B} (runs : engine.Ip.take_received inst s = ok (some o, s')) :
    ∃ m', CallStep bytes inst .takeReceived .takeReceived s m s' m' ∧
      m.received.head? = some (output bytes o) ∧ HandleFresh s o := by
  obtain ⟨r, s2, go, up, head⟩ := take_received_refines bytes laws s m rel
  rw [runs] at go
  simp only [ok.injEq, Prod.mk.injEq] at go
  obtain ⟨hr, hs⟩ := go
  subst hr hs
  obtain ⟨m', st⟩ := CallStep.of_upper bytes (inst := inst) (call := .takeReceived) rel (by simp [Call.next, runs]) up
  exact ⟨m', st, head o rfl⟩

/-- `take_transmitted` handing up `f` is a call of a run: the spec's
`takeTransmitted`, whose head is `f`'s view. -/
theorem CallStep.of_take_transmitted {Draft : Type} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} {s s' : engine.Ip B Q S F H} {m : IpSpec.Machine}
    (rel : Rel bytes s m) {f : engine.Frame B}
    (runs : engine.Ip.take_transmitted inst s = ok (some f, s')) :
    ∃ m', CallStep bytes inst .takeTransmitted .takeTransmitted s m s' m' ∧
      m.transmitted.head? = some (frame bytes f) := by
  obtain ⟨r, s2, go, up, head⟩ := take_transmitted_refines bytes (inst := inst) s m rel
  rw [runs] at go
  simp only [ok.injEq, Prod.mk.injEq] at go
  obtain ⟨hr, hs⟩ := go
  subst hr hs
  obtain ⟨m', st⟩ := CallStep.of_upper bytes (inst := inst) (call := .takeTransmitted) rel (by simp [Call.next, runs]) up
  exact ⟨m', st, head f rfl⟩

/-- A release the engine took is a call of a run: the spec's release of the
delivery in the row the handle names, at its position `k` in the spec's
list, forgetting exactly that entry; the handle names nothing after. -/
theorem CallStep.of_release {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {s s' : engine.Ip B Q S F H} {m : IpSpec.Machine} (rel : Rel bytes s m)
    {handle : engine.Handle} (runs : engine.Ip.release inst s handle = ok (true, s')) :
    ∃ k e, Names s handle handle.row.val ∧ s.delivered.items.val[handle.row.val]? = some (some e) ∧
      m.delivered[k]? = some (delivery bytes e) ∧
      CallStep bytes inst (.step (.ReleaseDelivery handle)) (.releaseDelivery (delivery bytes e))
        s m s' (m.forgetDelivery k) ∧ ∀ row', ¬ Names s' handle row' := by
  obtain ⟨r, s2, go, cfg, hs, out⟩ := release_refines bytes (inst := inst) s m rel handle
  rw [runs] at go
  simp only [ok.injEq, Prod.mk.injEq] at go
  obtain ⟨hr, he⟩ := go
  subst hr he
  simp only [↓reduceIte] at out
  obtain ⟨k, row, e, -, n, item, mk, adm, rel', gone⟩ := out
  have rowe : row = handle.row.val := n.2.1
  subst rowe
  exact ⟨k, e, n, item, mk,
    ⟨Call.next_step (by rw [step_release]; exact runs), cfg, rel, rel', adm, hs⟩, gone⟩

/-- The call that empties a delivery's row forgets that delivery in the
spec: the spec message is the release of an outstanding delivery equal to
it, or the Port Unreachable for the packet it came in, and the spec forgets
exactly that one entry (`IpSpec.ForgetsDelivery`). -/
theorem CallStep.forgets {Draft : Type} {Q S F H : Usize} {inst : buffer.Buffer B Draft}
    {call : Call B} {message : IpSpec.Message} {a b : engine.Ip B Q S F H}
    {ma mb : IpSpec.Machine} (st : CallStep bytes inst call message a ma b mb) {row : Nat}
    {d : engine.Delivery B} (mem : row ∈ rowsOf a.delivered a.delivered_chain)
    (item : a.delivered.items.val[row]? = some (some d))
    (empty : b.delivered.items.val[row]? = some none) :
    ∃ j, IpSpec.ForgetsDelivery (conf a.config Q S F H) ma message mb j (delivery bytes d) := by
  obtain ⟨okA, xa, holdsA, hmA, -⟩ := st.before.delivered
  obtain ⟨okB, xb, holdsB, hmB, -⟩ := st.after.delivered
  have rows1 : ∀ (t : engine.Ip B Q S F H), [t.delivered_chain].flatMap (rowsOf t.delivered) =
      rowsOf t.delivered t.delivered_chain := fun t => by simp
  have rowQ : row < Q.val := by
    have := okA.below row (by rw [rows1]; exact mem)
    have := okA.fresh
    omega
  have notB : row ∉ rowsOf b.delivered b.delivered_chain := by
    intro hb
    obtain ⟨x, hx⟩ := (okB.held row rowQ).mpr (by rw [rows1]; exact hb)
    rw [empty] at hx
    cases hx
  obtain ⟨chain, keep⟩ := st.handles.2.2
  rcases chain with ⟨new, e⟩ | ⟨k, hk, e⟩
  · exact absurd (by rw [e]; exact List.mem_append_left _ mem) notB
  obtain ⟨p, hp, hpv⟩ := List.getElem_of_mem mem
  have pk : p = k := by
    by_contra ne
    apply notB
    rw [e, List.mem_eraseIdx_iff_getElem?]
    exact ⟨p, ne, by rw [List.getElem?_eq_getElem hp, hpv]⟩
  subst pk
  have hl : (rowsOf a.delivered a.delivered_chain).length = xa.length := by
    rw [rowsOf, chainRows_length, holdsA.length]
  have xs := holds_eraseIdx holdsA holdsB hk e keep
  have erased : mb.delivered = ma.delivered.eraseIdx p := by
    rw [hmB, hmA, xs, map_eraseIdx]
  have hk' : p < ma.delivered.length := by rw [hmA, List.length_map, ← hl]; exact hk
  obtain ⟨j, x, hx, f⟩ := IpSpec.admitted_erases st.admitted hk' erased
  obtain ⟨y, hy, iy⟩ := holdsA.items p (by rw [← hl]; exact hk)
  rw [List.getElem?_eq_getElem hk, hpv] at hy
  cases hy
  rw [item] at iy
  cases iy
  have : ma.delivered[p]? = some (delivery bytes xa[p]) := by
    rw [hmA, List.getElem?_map, List.getElem?_eq_getElem (by rw [← hl]; exact hk)]
    rfl
  rw [this] at hx
  cases hx
  exact ⟨j, f⟩

/-- `releaseDelivery` with a handle issued with delivery `d` (`HandleIssued`
at `s0`, the state after the step that queued it), after any run of calls
the engine took (`CallRun`, each call related to an admitted spec step).
Taken, the engine released exactly `d`, from the handle's row, and the spec
forgets `d`'s view. Refused, the engine is as it was, the handle names no
row, and one call of the run emptied the handle's row while the handle named
it and it held `d`; that call's spec step forgot an outstanding delivery
equal to `d`'s view, by its release or by its Port Unreachable
(`IpSpec.ForgetsDelivery`): `d` had already left. -/
theorem release_issued {Draft : Type} {Q S F H : Usize}
    {inst : buffer.Buffer B Draft} (s0 : engine.Ip B Q S F H) (m0 : IpSpec.Machine)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (d : engine.Delivery B) (handle : engine.Handle)
    (issued : HandleIssued s0 (.Deliver d handle)) (run : CallRun bytes inst s0 m0 s m) :
    ∃ r s', engine.Ip.release inst s handle = ok (r, s') ∧ s'.config = s.config ∧
      HandlesStep s s' ∧
      if r = true then
        ∃ k, (rowsOf s.delivered s.delivered_chain)[k]? = some handle.row.val ∧
          s.delivered.items.val[handle.row.val]? = some (some d) ∧
          m.delivered[k]? = some (delivery bytes d) ∧
          IpSpec.Admitted (conf s.config Q S F H) m (.releaseDelivery (delivery bytes d))
            (m.forgetDelivery k) ∧
          Rel bytes s' (m.forgetDelivery k) ∧ ∀ row', ¬ Names s' handle row'
      else s' = s ∧ (∀ row, ¬ Names s handle row) ∧
        ∃ a ma b mb call message, CallRun bytes inst s0 m0 a ma ∧
          CallStep bytes inst call message a ma b mb ∧ CallRun bytes inst b mb s m ∧
          Names a handle handle.row.val ∧
          a.delivered.items.val[handle.row.val]? = some (some d) ∧
          b.delivered.items.val[handle.row.val]? = some none ∧
          ∃ j, IpSpec.ForgetsDelivery (conf a.config Q S F H) ma message mb j (delivery bytes d) := by
  obtain ⟨r, s', go, cfg, step, out⟩ := release_refines bytes (inst := inst) s m run.rel handle
  refine ⟨r, s', go, cfg, step, ?_⟩
  by_cases taken : r = true
  · rw [ite_yes taken] at out ⊢
    obtain ⟨k, row, e, hk, n, item, mk, adm, rel', gone⟩ := out
    have rowe : row = handle.row.val := n.2.1
    subst rowe
    rcases HandlesKept.issued issued run.kept with ⟨-, itemd⟩ | none
    · rw [item] at itemd
      cases itemd
      exact ⟨k, hk, item, mk, adm, rel', gone⟩
    · exact absurd n (none _)
  · rw [ite_no taken] at out ⊢
    obtain ⟨⟨lt, holds⟩, n0⟩ := issued
    obtain ⟨a, ma, b, mb, call, message, ra, sab, rb, na, ia, ib⟩ :=
      run.emptied bytes lt n0 (holds _ n0) out.2
    exact ⟨out.1, out.2, a, ma, b, mb, call, message, ra, sab, rb, na, ia, ib,
      sab.forgets bytes na.1 ia ib⟩

end Step

end IpRust
