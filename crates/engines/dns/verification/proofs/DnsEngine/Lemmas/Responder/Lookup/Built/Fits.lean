import DnsEngine.Lemmas.Responder.Lookup.Built.Stage

/-! # A record for which there is room is added

`add` answers `Full` only if the stage or the sections have no room for the record. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupFrame DnsResponderFinish

namespace DnsResponderLookupBuilt
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- The octets that the stage must have for the owner and the data of record row `row`, and the rows for one more record. -/
structure RoomFor (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (row : responder.RecordRow) : Prop where
  stage : ∀ st, MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st →
    rp.staged.val + row.owner_len.val + row.data_len.val ≤ st.length
  sections : ∀ rows, MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows →
    DnsEffect.Responder.Resolve.needed rp ≤ rows.length

/-- `stage_octets` finds room for octets that fit. -/
theorem stage_octets_fits (hlaw : DnsResponderArena.MemoryLawful MI) {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {from_ len : Usize} {st oc : Slice U8}
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    (octets : MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref s.arenas.octets = ok oc)
    (held : from_.val + len.val ≤ oc.length) (room : rp.staged.val + len.val ≤ st.length)
    (run : responder.write.Server.stage_octets MI s rp from_ len = ok (none, s', rp')) : False := by
  cases (DnsEffect.Responder.Write.stage_octets_effect MI s rp from_ len none s' rp').mp run with
  | refused read view' copy =>
    rw [octets, ok.injEq] at read; subst read
    obtain ⟨_, _, v⟩ := hlaw.stage s.arenas.stage
    rw [v.as_ref, ok.injEq] at view; subst view
    rw [v.as_mut, ok.injEq, Prod.mk.injEq] at view'
    obtain ⟨rfl, rfl⟩ := view'
    cases (DnsEffect.Responder.Names.copy_effect _ from_ len _ rp.staged false _).mp copy with
    | refused misfit => exact misfit ⟨held, room⟩

/-- `push` finds a row for one more record. -/
theorem push_fits (hlaw : DnsResponderArena.MemoryLawful MI) {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply}
    {part : responder.resolve.Part} {rec : fictionet_proto_dns.dns_message.Record} {rows : Slice fictionet_proto_dns.dns_message.Record}
    (view : MI.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref s.arenas.sections = ok rows)
    (room : DnsEffect.Responder.Resolve.needed rp ≤ rows.length)
    (run : responder.resolve.Server.push MI s rp part rec = ok (.Err (), s', rp')) : False := by
  cases (DnsEffect.Responder.Resolve.push_effect s rp part rec _ s' rp').mp run with
  | full view' _ over => rw [view, ok.injEq] at view'; subst view'; omega
  | refused view' _ at_ put =>
    cases (DnsEffect.Responder.Write.put_effect MI s _ rec false _).mp put with
    | outside opened out =>
      obtain ⟨_, _, v⟩ := hlaw.sections s.arenas.sections
      rw [v.as_ref, ok.injEq] at view; subst view
      rw [v.as_mut, ok.injEq, Prod.mk.injEq] at opened
      obtain ⟨rfl, rfl⟩ := opened
      have : DnsEffect.Responder.Resolve.slot rp part < DnsEffect.Responder.Resolve.needed rp := by
        cases part <;> simp only [DnsEffect.Responder.Resolve.slot, DnsEffect.Responder.Resolve.needed] <;> omega
      omega

/-- `add` of a row with its own owner puts the record in the reply, and stages the owner and the data. -/
theorem add_fits (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {L : Secs} {part : responder.resolve.Part} {i : Usize} {row : responder.RecordRow}
    {y : Dns.RR} {r : core.result.Result Usize responder.resolve.Full} (good : StoreGood MI config s) (built : Built MI s rp L)
    (read : responder.store.Server.record MI s i = ok row)
    (row_ok : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y) (room : RoomFor MI s rp row)
    (run : responder.resolve.Server.add MI s rp part i .Own = ok (r, s', rp')) :
    (∃ d, r = .Ok d) ∧ rp'.staged.val = rp.staged.val + row.owner_len.val + row.data_len.val := by
  obtain ⟨st, rows, at_⟩ := built
  obtain ⟨oc, octets, same⟩ := octets_ok MI hlaw s
  rw [DnsEffect.Responder.Store.octets_eq] at octets
  have length : oc.length = (octetsOf MI s).length := by rw [same, wireOf_length]
  have fits := good.sizes.octets
  have owner := row_ok.owner.2.2.1
  have data := row_ok.data
  have stage := room.stage st at_.stage_ref
  have at_most := at_.staged_le
  cases (DnsEffect.Responder.Resolve.add_effect MI s rp part i .Own r s' rp').mp run with
  | noOwner read' named =>
    rw [read, ok.injEq] at read'; subst read'
    cases named with
    | ownFull staged => exact (stage_octets_fits hlaw at_.stage_ref octets (by omega) (by omega) staged).elim
  | noData read' named staged =>
    rw [read, ok.injEq] at read'; subst read'
    cases named with
    | own ownerStaged =>
      cases stage_octets_staged MI hlaw s rp _ _ st at_.stage_ref at_most oc octets ownerStaged with
      | copied view length' _ _ grown =>
        exact (stage_octets_fits hlaw (by exact view) (by exact octets) (by omega) (by dsimp only; omega) staged).elim
  | @pushed _ _ _ _ _ _ _ _ _ _ _ _ pushed read' named staged _ _ push =>
    rw [read, ok.injEq] at read'; subst read'
    cases named with
    | own ownerStaged =>
      cases stage_octets_staged MI hlaw s rp _ _ st at_.stage_ref at_most oc octets ownerStaged with
      | copied view length' _ _ grown =>
        cases stage_octets_staged MI hlaw _ _ _ _ _ (by exact view) (by dsimp only; omega) oc (by exact octets) staged with
        | copied view2 _ _ _ grown2 =>
          cases pushed with
          | Err => exact (push_fits hlaw (by exact at_.sections_ref) (by exact room.sections rows at_.sections_ref) push).elim
          | Ok =>
            refine ⟨⟨_, rfl⟩, ?_⟩
            cases (DnsEffect.Responder.Resolve.push_effect _ _ part _ _ _ _).mp push with
            | pushed _ _ _ _ more => cases more <;> simp only at grown2 ⊢ <;> omega

end DnsResponderLookupBuilt
