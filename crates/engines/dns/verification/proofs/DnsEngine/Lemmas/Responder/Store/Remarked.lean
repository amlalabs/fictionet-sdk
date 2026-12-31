import DnsEngine.Effect.Responder.Store.MarkCuts
import DnsEngine.Lemmas.Responder.Store.AddRecord1

/-! # A store whose rows get other marks

The mark `cut` of a record row is not read by the view of the store, so a store
with other marks (`Remarked`) holds the same data and keeps the invariant.
`marks_spec` is what a walk that marks (`Marks`) leaves. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun

namespace DnsResponderStore

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- A row without its mark. -/
def unmark (row : responder.RecordRow) : responder.RecordRow := { row with cut := false }

/-- `t` is `s` but for the marks of its record rows. -/
structure Remarked (s t : responder.Server M Z R B O S X) : Prop where
  rows : (recordRows MI t).map unmark = (recordRows MI s).map unmark
  kept : ∃ rs, t = { s with arenas := { s.arenas with records := rs } }
  cap : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst t.arenas.records).length =
    (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length

variable {MI} {s t : responder.Server M Z R B O S X}

theorem Remarked.refl : Remarked MI s s := ⟨rfl, ⟨_, rfl⟩, rfl⟩

theorem Remarked.trans {u : responder.Server M Z R B O S X} (first : Remarked MI s t) (then_ : Remarked MI t u) : Remarked MI s u := by
  obtain ⟨_, rfl⟩ := first.kept
  obtain ⟨rs, rfl⟩ := then_.kept
  exact ⟨then_.rows.trans first.rows, ⟨rs, rfl⟩, then_.cap.trans first.cap⟩

/-- A row of `t` is a row of `s` but for its mark. -/
theorem Remarked.row (same : Remarked MI s t) {row : responder.RecordRow} (mem : row ∈ recordRows MI t) :
    ∃ old ∈ recordRows MI s, ∃ cut, row = { old with cut } := by
  obtain ⟨old, mem', eq⟩ := List.mem_map.mp (same.rows ▸ List.mem_map_of_mem (f := unmark) mem)
  exact ⟨old, mem', row.cut, congrArg (fun r : responder.RecordRow => { r with cut := row.cut }) eq.symm⟩

theorem Remarked.rrs (same : Remarked MI s t) (z : Nat) : zoneRRs MI t z = zoneRRs MI s z := by
  have read : ∀ u : responder.Server M Z R B O S X, zoneRRs MI u z =
      (((recordRows MI u).map unmark).filter fun r => decide (r.zone.val = z)).filterMap (rrOf (octetsOf MI u)) := fun u => by
    rw [List.filter_map, List.filterMap_map]
    rfl
  obtain ⟨_, eq⟩ := same.kept
  rw [read, read, same.rows, show octetsOf MI t = octetsOf MI s by rw [eq]; rfl]

/-- The marks are not part of what is read. -/
theorem Remarked.view (same : Remarked MI s t) : SameView MI s t := by
  have rrs := same.rrs
  have held : ∀ u : responder.Server M Z R B O S X,
      (recordRows MI u).filterMap (rrOf (octetsOf MI u)) = ((recordRows MI u).map unmark).filterMap (rrOf (octetsOf MI u)) := fun u => by
    rw [List.filterMap_map]
    rfl
  have rows := same.rows
  obtain ⟨_, rfl⟩ := same.kept
  refine ⟨rfl, rrs, fun z zr _ => by simp only [zoneOf, rrs]; rfl, ?_⟩
  simp only [dataOf, held, rows, zoneOf, rrs]
  rfl

theorem Remarked.room (same : Remarked MI s t) : SameRoom MI s t := by
  have cap := same.cap
  obtain ⟨_, rfl⟩ := same.kept
  exact ⟨rfl, cap, rfl, rfl, rfl, rfl⟩

/-- Other marks keep the invariant. -/
theorem Remarked.good {config : responder.Config} {w : Option Nat} (same : Remarked MI s t) (good : StoreGoodW MI w config s) :
    StoreGoodW MI w config t := by
  have data := same.view.data
  have zones := same.view.zones
  have rows := @same.row
  have marks := same.rows
  have cap := same.cap
  obtain ⟨_, rfl⟩ := same.kept
  have ⟨sec, st, ready⟩ := good.sizes.arenas
  exact {
    sizes := { good.sizes with records := cap ▸ good.sizes.records, arenas := ⟨sec, st, ready.frame MI rfl rfl rfl⟩ }
    rows := fun row mem => by
      obtain ⟨old, held, _, rfl⟩ := rows mem
      obtain ⟨x, ok⟩ := good.rows old held
      exact ⟨x, { ok with }⟩
    zoneRowsOk := fun z hz => by
      have ok := good.zoneRowsOk z hz
      obtain ⟨soa, at_⟩ := ok.soa
      have same := congrArg (·[((zoneRows MI s)[z]'hz).soa.val]?) marks
      simp only [List.getElem?_map, at_.row_eq, Option.map_some, Option.map_eq_some_iff] at same
      obtain ⟨row, read, eq⟩ := same
      exact { ok with soa := ⟨row, {
        row_eq := read
        zone_eq := (congrArg (fun r : responder.RecordRow => r.zone.val) eq).trans at_.zone_eq
        kind_soa := (congrArg (fun r : responder.RecordRow => r.kind.val) eq).trans at_.kind_soa
        owner_eq := (congrArg responder.RecordRow.owner eq).trans at_.owner_eq
        owner_len_eq := (congrArg responder.RecordRow.owner_len eq).trans at_.owner_len_eq }⟩ }
    zones := data ▸ good.zones
    ttls := data ▸ good.ttls
    origins := fun i j hi hj ne cls => by
      rw [zones i _ (List.getElem_mem hi), zones j _ (List.getElem_mem hj)]
      exact good.origins i j hi hj ne cls
    blocked := data ▸ good.blocked
    apart := fun a ha b hb => by
      obtain ⟨a, old, _, rfl⟩ := rows ha
      obtain ⟨b, old', _, rfl⟩ := rows hb
      exact ((good.apart a old b old').moved _ _).symm.moved _ _ |>.symm
    apex := fun p hp ne => by
      rw [zones p _ (List.getElem_mem hp)]
      exact good.apex p hp ne }

/-- What a call that adds a record leaves holds after other marks too. -/
theorem AddOut.remarked {s0 : responder.Server M Z R B O S X} {zone : Usize} {n : Dns.Name} {kind : U16} {ttl : U32} {data : Dns.Bytes}
    (out : AddOut MI s0 s zone n kind ttl data (.Ok ())) (same : Remarked MI s t) : AddOut MI s0 t zone n kind ttl data (.Ok ()) := by
  have view := same.view
  have room := out.grows.room.trans MI same.room
  have held : (dataOf MI t).held = (dataOf MI s).held := by rw [view.data]
  obtain ⟨_, rfl⟩ := same.kept
  exact {
    added := fun h => by rw [view.rrs]; exact out.added h
    took := fun h => by rw [held]; exact out.took h
    kept := nofun
    grows := { out.grows with room }
    octets_len := out.octets_len }

/-- A walk that marks: if every mark it can give a row makes `P` true of the row, `P` is true of all rows after it. -/
theorem marks_spec (hlaw : DnsResponderArena.MemoryLawful MI)
    {verdict : responder.Server M Z R B O S X → responder.RecordRow → Option Bool → Prop} {P : responder.RecordRow → Prop}
    (cap : s.records_len.val ≤ (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (right : ∀ u, Remarked MI s u → ∀ row ∈ recordRows MI s, ∀ mark, verdict u row mark → P { row with cut := mark.getD row.cut })
    (walk : DnsEffect.Responder.Store.Marks MI verdict s.records_len 0#usize s t) : Remarked MI s t ∧ ∀ row ∈ recordRows MI t, P row := by
  have go : ∀ {i : Usize} {u v : responder.Server M Z R B O S X}, DnsEffect.Responder.Store.Marks MI verdict s.records_len i u v →
      Remarked MI s u → (∀ j (hj : j < (recordRows MI u).length), j < i.val → P (recordRows MI u)[j]) →
      (∀ j, i.val ≤ j → (recordRows MI u)[j]? = (recordRows MI s)[j]?) → Remarked MI s v ∧ ∀ row ∈ recordRows MI v, P row := by
    intro i u v walk
    induction walk with
    | @done i u ge =>
      intro same before _
      refine ⟨same, fun row mem => ?_⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem mem
      have count := congrArg List.length same.rows
      simp only [recordRows, id, List.length_map, List.length_take] at count hj
      exact before j _ (by omega)
    | @next i i1 u u' v lt move succ _ ih =>
      intro same before after
      have len : u.records_len = s.records_len := by obtain ⟨_, rfl⟩ := same.kept; rfl
      obtain ⟨hi, read'⟩ := record_ok_row MI hlaw u (by rw [len, same.cap]; exact cap) i (by rw [len]; exact lt)
      have old := (after i.val le_rfl).symm.trans (List.getElem?_eq_getElem hi)
      have mem := List.mem_of_getElem? old
      cases move with
      | pass read passed =>
        obtain rfl := DnsEffect.Lib.ok_inj (read'.symm.trans read)
        refine ih same (fun j hj below => ?_) fun j ge => after j (by omega)
        by_cases here : j = i.val
        · subst here; exact right u same _ mem none passed
        · exact before j hj (by omega)
      | @mark _ _ cut read marked write =>
        obtain rfl := DnsEffect.Lib.ok_inj (read'.symm.trans read)
        obtain ⟨rs, rfl, set⟩ := set_row_spec MI hlaw write
        have rows : recordRows MI { u with arenas := { u.arenas with records := rs } } =
            (recordRows MI u).set i.val { (recordRows MI u)[i.val] with cut } := by
          simp only [recordRows, set, List.take_set]
        refine ih (same.trans { rows := ?_, kept := ⟨_, rfl⟩, cap := by rw [set, List.length_set] }) (fun j hj below => ?_) fun j ge => ?_
        · rw [rows, List.map_set, show unmark { (recordRows MI u)[i.val] with cut } = ((recordRows MI u).map unmark)[i.val]'(by simpa using hi) by
            rw [List.getElem_map]; rfl, List.set_getElem_self]
        · simp only [rows, List.length_set] at hj ⊢
          by_cases here : j = i.val
          · subst here; rw [List.getElem_set_self]; exact right u same _ mem (some cut) marked
          · rw [List.getElem_set_ne (Ne.symm here)]; exact before j hj (by omega)
        · rw [rows, List.getElem?_set_ne (by omega)]; exact after j (by omega)
  exact go walk .refl (fun j _ lt => absurd lt (by simp)) fun _ _ => rfl

end DnsResponderStore
