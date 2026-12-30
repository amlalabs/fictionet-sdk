import DnsEngine.Lemmas.Responder.Lookup.Built.Stage

/-! # Adding a record returns

`add` copies the owner and the data of a row that the store holds to the stage and writes one row of the sections. Where there is no room it
answers `Full`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderFinish
open DnsEffect.Responder.Resolve (needed slot)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- `stage_octets` returns, whether the octets fit or not. -/
theorem stage_octets_returns (hlaw : DnsResponderArena.MemoryLawful MI) (s : responder.Server M Z R B O S X) (rp : responder.write.Reply)
    (from_ len : Usize) {oc : Slice U8} (octets : MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref s.arenas.octets = ok oc) :
    ∃ at_ s' rp', responder.write.Server.stage_octets MI s rp from_ len = ok (at_, s', rp') := by
  obtain ⟨st, back, view⟩ := hlaw.stage s.arenas.stage
  obtain ⟨copied, out, copy, fits, -⟩ := DnsResponderEcho.copy_spec oc st from_ len rp.staged st.property oc.property
  cases copied with
  | false => exact ⟨_, _, _, (DnsEffect.Responder.Write.stage_octets_effect MI ..).mpr (.refused octets view.as_mut copy)⟩
  | true =>
    obtain ⟨grown, isGrown⟩ := DnsNameWire.usize_at (rp.staged.val + len.val) (le_trans (fits.mp rfl).2 st.property)
    exact ⟨_, _, _, (DnsEffect.Responder.Write.stage_octets_effect MI ..).mpr (.copied octets view.as_mut copy isGrown)⟩

/-- `push` returns if the rows it needs can be counted. -/
theorem push_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X} {rp : responder.write.Reply}
    (part : responder.resolve.Part) (record : fictionet_proto_dns.dns_message.Record) (counted : needed rp ≤ Usize.max) :
    ∃ r s' rp', responder.resolve.Server.push MI s rp part record = ok (r, s', rp') := by
  obtain ⟨rows, back, view⟩ := hlaw.sections s.arenas.sections
  by_cases room : needed rp ≤ rows.length
  · have before := DnsEffect.Responder.Resolve.slot_le rp part
    obtain ⟨n, at_⟩ := DnsNameWire.usize_at (slot rp part) (by omega)
    have put := (DnsEffect.Responder.Write.put_effect MI s n record true _).mpr (.stored view.as_mut (by omega))
    have grown : ∃ rp', DnsEffect.Responder.Resolve.Grown rp part rp' := by
      simp only [needed] at counted
      cases part
      · exact ⟨_, .answer (DnsNameWire.usize_at (rp.answers.val + 1) (by omega)).choose_spec⟩
      · exact ⟨_, .authority (DnsNameWire.usize_at (rp.authorities.val + 1) (by omega)).choose_spec⟩
      · exact ⟨_, .glue (DnsNameWire.usize_at (rp.glue.val + 1) (by omega)).choose_spec⟩
      · exact ⟨_, .extra (DnsNameWire.usize_at (rp.extra.val + 1) (by omega)).choose_spec⟩
    obtain ⟨_, grown⟩ := grown
    exact ⟨_, _, _, (DnsEffect.Responder.Resolve.push_effect ..).mpr (.pushed view.as_ref room at_ put grown)⟩
  · exact ⟨_, _, _, (DnsEffect.Responder.Resolve.push_effect ..).mpr (.full view.as_ref counted (by omega))⟩

/-- The rows of a reply can be counted, with one more. -/
theorem rows_counted {config : responder.Config} {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {L : Secs}
    (good : StoreGood MI config s) (built : Built MI s rp L) : needed rp ≤ Usize.max := by
  obtain ⟨_, _, at_⟩ := built
  obtain ⟨_, _, ready⟩ := good.sizes.arenas
  have most := ready.stage_max
  have few := ready.sections_le
  have fit := at_.sections_fit
  have sections := ready.sections_ref
  rw [at_.sections_ref, ok.injEq] at sections; subst sections
  simp only [needed, DnsEffect.Responder.Resolve.optRow, optN] at fit ⊢
  omega

/-- `add` returns once it has the owner. -/
private theorem add_named_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s s1 : responder.Server M Z R B O S X}
    {rp rp1 : responder.write.Reply} (part : responder.resolve.Part) {i at_ end_ : Usize} {owner : responder.resolve.Owner}
    {row : responder.RecordRow} {st oc : Slice U8} (read : responder.store.Server.record MI s i = ok row)
    (named : DnsEffect.Responder.Resolve.Add.Named MI s rp row owner (some (at_, end_)) s1 rp1)
    (octets : MI.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref s1.arenas.octets = ok oc)
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s1.arenas.stage = ok st) (staged : rp1.staged.val ≤ st.length)
    (counted : needed rp1 ≤ Usize.max) : ∃ r s' rp', responder.resolve.Server.add MI s rp part i owner = ok (r, s', rp') := by
  obtain ⟨dataAt, _, _, data⟩ := stage_octets_returns hlaw s1 rp1 row.data row.data_len octets
  cases dataAt with
  | none => exact ⟨_, _, _, (DnsEffect.Responder.Resolve.add_effect ..).mpr (.noData read named data)⟩
  | some dataAt =>
  cases stage_octets_staged MI hlaw _ _ _ _ _ view staged oc octets data with
  | @copied stage _ staged' _ _ _ _ grown _ =>
  obtain ⟨_, _, _, push⟩ := push_returns hlaw (s := { s1 with arenas := { s1.arenas with stage } }) (rp := { rp1 with staged := staged' })
    part ⟨⟨⟨_, _⟩⟩, _, _, _, ⟨_, _⟩⟩ counted
  exact ⟨_, _, _, (DnsEffect.Responder.Resolve.add_effect ..).mpr
    (.pushed read named data grown ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ push)⟩

/-- `add` returns for a row in use, with the row's own owner or an owner whose end can be counted. -/
theorem add_returns (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} (good : StoreGood MI config s) (built : Built MI s rp L) (part : responder.resolve.Part)
    {i : Usize} (owner : responder.resolve.Owner) (ends : ∀ at_ length, owner = .Staged at_ length → at_.val + length.val ≤ Usize.max)
    (inUse : i.val < s.records_len.val) : ∃ r s' rp', responder.resolve.Server.add MI s rp part i owner = ok (r, s', rp') := by
  obtain ⟨_, _, read, _⟩ := row_view MI hlaw (good.toW MI none) i inUse
  obtain ⟨oc, octets, _⟩ := octets_ok MI hlaw s
  rw [DnsEffect.Responder.Store.octets_eq] at octets
  have counted := rows_counted good built
  obtain ⟨st, rows, at_⟩ := built
  cases owner with
  | Staged nameAt length =>
    obtain ⟨_, isEnd⟩ := DnsNameWire.usize_at (nameAt.val + length.val) (ends _ _ rfl)
    exact add_named_returns hlaw part read (.staged isEnd) octets at_.stage_ref at_.staged_le counted
  | Own =>
  obtain ⟨nameAt, _, _, staged⟩ := stage_octets_returns hlaw s rp ((recordRows MI s)[i.val]).owner ((recordRows MI s)[i.val]).owner_len octets
  cases nameAt with
  | none => exact ⟨_, _, _, (DnsEffect.Responder.Resolve.add_effect ..).mpr (.noOwner read (.ownFull staged))⟩
  | some nameAt =>
  cases stage_octets_staged MI hlaw s rp _ _ st at_.stage_ref at_.staged_le oc octets staged with
  | copied view length _ fits grown _ =>
    exact add_named_returns hlaw part read (.own staged grown) octets view (by dsimp only; omega) counted

end DnsResponderLookupReturns
