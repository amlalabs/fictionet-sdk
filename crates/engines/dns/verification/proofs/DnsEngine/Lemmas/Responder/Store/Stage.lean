import DnsEngine.Lemmas.Responder.Store.AddRecord1
import DnsEngine.Effect.Responder.Store.Stage
import DnsEngine.Effect.Responder.Store.WriteData

/-! # The store when RDATA is written to the stage

`add_record` and `add_zone` first write RDATA to the stage. That changes
nothing the store reads (`wrote_kept`), so what the rest of the call does from
there it does from the state the call began in (`Kept.trans`, `Grows.trans`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsEffect.Responder.Store

namespace DnsResponderStore

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- The invariant holds of a state that reads the same: the same rows in use,
the same arena lengths, counts and configuration, the octets kept below the
mark, and stage and sections of the same lengths. -/
theorem good_of_view {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s)
    (hcfg : s'.config = s.config)
    (hzr : DnsResponderRun.zoneRows MI s' = DnsResponderRun.zoneRows MI s)
    (hrr : recordRows MI s' = recordRows MI s) (hbr : blockedRows MI s' = blockedRows MI s)
    (hzl : s'.zones_len = s.zones_len) (hrl : s'.records_len = s.records_len)
    (hbl : s'.blocked_len = s.blocked_len) (hol : s'.octets_len = s.octets_len)
    (hzn : (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s'.arenas.zones).length =
      (listOf MI.coreconvertAsRefSelf_ZonesSliceZoneRowInst s.arenas.zones).length)
    (hrn : (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s'.arenas.records).length =
      (listOf MI.coreconvertAsRefSelf_RecordsSliceRecordRowInst s.arenas.records).length)
    (hbn : (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s'.arenas.blocked).length =
      (listOf MI.coreconvertAsRefSelf_BlockedSliceBlockedRowInst s.arenas.blocked).length)
    (hf : Frame (octetsOf MI s) (octetsOf MI s') s.octets_len.val)
    (hon : (octetsOf MI s').length = (octetsOf MI s).length)
    (hst : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
      ∃ st', MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s'.arenas.stage = ok st' ∧
        st'.length = st.length)
    (hsec : s'.arenas.sections = s.arenas.sections) :
    StoreGoodW MI w config s' := by
  obtain ⟨-, -, hzo, hd⟩ := dataOf_frame MI hg hzr hrr hf
  have _hs6 := hg
  have _hsz := _hs6.sizes; have h1 := _hsz.sameConfig; have h2 := _hsz.payload
  have h3 := _hsz.zones; have h4 := _hsz.records; have h5 := _hsz.blocked; have h6 := _hsz.octets
  obtain ⟨sec, st, _har⟩ := _hsz.arenas
  have hsec0 := _har.sections_ref; have hst0 := _har.stage_ref; have h7 := _har.sections_ge
  have h8 := _har.sections_le; have h9 := _har.stage_room; have hhead := _har.stage_max
  have hrows := _hs6.rows; have hzrows := _hs6.zoneRowsOk; have hzones := _hs6.zones
  have httl := _hs6.ttls; have horig := _hs6.origins; have hblk := _hs6.blocked; have hapex := _hs6.apex
  obtain ⟨st', hst', hstl⟩ := hst st hst0
  refine {
    sizes := {
    sameConfig := (by rw [hcfg]; exact h1),
    payload := h2,
    zones := (by rw [hzl, hzn]; exact h3),
    records := (by rw [hrl, hrn]; exact h4),
    blocked := (by rw [hbl, hbn]; exact h5),
    octets := (by rw [hol, hon]; exact h6),
    arenas := ⟨sec, st', {
        sections_ref := (by rw [hsec]; exact hsec0),
        stage_ref := hst',
        sections_ge := h7,
        sections_le := h8,
        stage_room := (by rw [hon, hstl]; exact h9),
        stage_max := (by rw [hstl]; exact hhead) }⟩ },
    rows := ?_,
    zoneRowsOk := ?_,
    zones := ?_,
    ttls := ?_,
    origins := ?_,
    blocked := ?_,
    apart := by rw [hrr]; exact hg.apart,
    apex := ?_ }
  · intro r hr
    rw [hrr] at hr
    obtain ⟨x, hx⟩ := hrows r hr
    rw [hzr, hol]
    exact ⟨x, rowOk_frame hx hf (le_refl _)⟩
  · intro z hz
    simp only [hzr] at hz ⊢
    obtain ⟨⟨o, ho⟩, hc, hsoa⟩ := hzrows z hz
    rw [hrr, hol]
    exact ⟨⟨o, nameAt_frame ho hf (le_refl _)⟩, hc, hsoa⟩
  · rw [hd]; exact hzones
  · rw [hd]; exact httl
  · intro i j hi hj hij hc
    simp only [hzr] at hi hj hc ⊢
    rw [hzo i _ (List.getElem_mem hi), hzo j _ (List.getElem_mem hj)]
    exact horig i j hi hj hij hc
  · intro b hb
    rw [hbr] at hb
    obtain ⟨m, hm, hno⟩ := hblk b hb
    exact ⟨m, by rw [hol]; exact nameAt_frame hm hf (le_refl _), by rw [hd]; exact hno⟩
  · intro p hp hw
    simp only [hzr] at hp ⊢
    rw [hzo p _ (List.getElem_mem hp)]
    exact hapex p hp hw

/-- A refused call that left everything read as it was keeps the invariant. -/
theorem good_of_kept {config : responder.Config} {s t : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) (hk : Kept MI s t) : StoreGoodW MI w config t := by
  refine good_of_view MI hg hk.config ?_ ?_ ?_ hk.zones_len hk.records_len hk.blocked_len
    hk.octets_len ?_ ?_ ?_ hk.octets hk.octets_length hk.stage hk.sections
  · simp only [DnsResponderRun.zoneRows, hk.zones, hk.zones_len]
  · simp only [recordRows, hk.records, hk.records_len]
  · simp only [blockedRows, hk.blocked, hk.blocked_len]
  · rw [hk.zones]
  · rw [hk.records]
  · rw [hk.blocked]

theorem Grows.trans {s s1 s2 : responder.Server M Z R B O S X} (h1 : Grows MI s s1)
    (h2 : Grows MI s1 s2) : Grows MI s s2 where
  zones := h2.zones.trans h1.zones
  zones_len := h2.zones_len.trans h1.zones_len
  octets := frame_trans h1.octets h2.octets h1.mark
  mark := h1.mark.trans h2.mark
  sections := h2.sections.trans h1.sections
  room := h1.room.trans MI h2.room

theorem Kept.trans {s s1 s2 : responder.Server M Z R B O S X} (h1 : Kept MI s s1)
    (h2 : Kept MI s1 s2) : Kept MI s s2 where
  records := h2.records.trans h1.records
  zones := h2.zones.trans h1.zones
  blocked := h2.blocked.trans h1.blocked
  sections := h2.sections.trans h1.sections
  records_len := h2.records_len.trans h1.records_len
  zones_len := h2.zones_len.trans h1.zones_len
  blocked_len := h2.blocked_len.trans h1.blocked_len
  octets_len := h2.octets_len.trans h1.octets_len
  config := h2.config.trans h1.config
  octets := frame_trans h1.octets h2.octets (by rw [h1.octets_len])
  octets_length := h2.octets_length.trans h1.octets_length
  stage := fun st view =>
    have ⟨st1, view1, len1⟩ := h1.stage st view
    have ⟨st2, view2, len2⟩ := h2.stage st1 view1
    ⟨st2, view2, len2.trans len1⟩

/-- Writing RDATA to the stage changes nothing the store reads. -/
theorem wrote_kept (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config}
    {s s1 : responder.Server M Z R B O S X} {w : Option Nat} (hg : StoreGoodW MI w config s)
    {write : Slice U8 → Result (core.result.Result Usize responder.Refusal × Slice U8)}
    {octets : List U8} {wrong : Prop} (fills : Fills write octets wrong)
    {res : core.result.Result Usize responder.Refusal} (wrote : Wrote MI write s res s1) :
    Kept MI s s1 := by
  cases wrote with
  | @mk st st1 back open_ run =>
    obtain ⟨view, view'⟩ := mut_ok hlaw.stage open_
    have len := (fills run).length_eq
    exact { Kept.refl MI hg.sizes.octets with
      stage := fun st0 view0 => by
        rw [view, ok.injEq] at view0
        subst view0
        exact ⟨st1, view' st1 len, len⟩ }

/-- `write` did not write to the stage of `s`: the octets are longer than the table for octets, or `wrong`. -/
theorem wrote_refused (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s s1 : responder.Server M Z R B O S X}
    {w : Option Nat} (hg : StoreGoodW MI w config s) {write : Slice U8 → Result (core.result.Result Usize responder.Refusal × Slice U8)}
    {octets : List U8} {wrong : Prop} (fills : Fills write octets wrong) {why : responder.Refusal} (wrote : Wrote MI write s (.Err why) s1) :
    why = .NoRoom ∧ (octetsOf MI s).length < octets.length ∨ why = .Data ∧ wrong := by
  cases wrote with
  | mk open_ run =>
    obtain ⟨_, _, ready⟩ := hg.sizes.arenas
    obtain rfl := DnsEffect.Lib.ok_inj (ready.stage_ref.symm.trans (mut_ok hlaw.stage open_).1)
    exact ((fills run).refused why rfl).imp_left fun ⟨is, short⟩ => ⟨is, by have := ready.stage_room; omega⟩

/-- The octets written are at the front of the stage. -/
theorem wrote_front (hlaw : DnsResponderArena.MemoryLawful MI) {s s1 : responder.Server M Z R B O S X}
    {write : Slice U8 → Result (core.result.Result Usize responder.Refusal × Slice U8)}
    {octets : List U8} {wrong : Prop} (fills : Fills write octets wrong) {len : Usize}
    (wrote : Wrote MI write s (.Ok len) s1) : ∃ x : Slice U8, x.val = octets ∧ Front MI s1 len x := by
  cases wrote with
  | @mk st st1 back open_ run =>
    obtain ⟨-, view'⟩ := mut_ok hlaw.stage open_
    have held := fills run
    obtain ⟨-, room, front⟩ := held.front len rfl
    have small : (st1.val.take len.val).length ≤ Usize.max := by
      have := st1.property
      simp only [List.length_take]; omega
    exact ⟨Slice.from _ small, (Slice.from_val _ _).trans front, .mk (view' st1 held.length_eq) (by rw [held.length_eq]; exact room)
      (Slice.from_val _ _)⟩

end DnsResponderStore
