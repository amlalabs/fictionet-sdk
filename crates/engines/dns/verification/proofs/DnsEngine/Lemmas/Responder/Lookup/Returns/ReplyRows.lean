import DnsEngine.Effect.Lib.Climb
import DnsEngine.Lemmas.Responder.Lookup.Returns.SameData
import DnsEngine.Lemmas.Responder.Lookup.Sets.Base

/-! # The walks over the reply's records return

Each record of a built reply stands for a record with a valid owner and data that has the format of its TYPE. The walks compare a
row of the store, or a name in the stage, with each record of a section once. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsResponderRun DnsResponderStore DnsResponderLookupBuilt DnsResponderFinish
open DnsEffect.Lib (climb)
open DnsEngineNames (same_name_returns)

namespace DnsResponderLookupReturns
variable {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X}

/-- A record's row of a section: all rows but the one that the OPT record takes. -/
def InSection (rp : responder.write.Reply) (n : Nat) : Prop :=
  n < rp.answers.val + rp.authorities.val ∨
    rp.answers.val + rp.authorities.val + optN rp ≤ n ∧
      n < rp.answers.val + rp.authorities.val + optN rp + rp.glue.val + rp.extra.val

/-- Each such row can be read and stands for a record in the staged octets. -/
theorem reply_row {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {L : Secs} {st : Slice U8} (built : Built MI s rp L)
    (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st) {n : Usize} (inSection : InSection rp n.val) :
    ∃ record x, responder.write.Server.row MI s n = ok record ∧ RowFlat (st.val.take rp.staged.val) record x := by
  obtain ⟨_, rows, at_⟩ := built
  have same := at_.stage_ref
  rw [view, ok.injEq] at same
  subst same
  have fit := at_.sections_fit
  have inRows : n.val < rows.length := by unfold InSection at inSection; omega
  suffices ∃ x, RowFlat (st.val.take rp.staged.val) (rows.val[n.val]'inRows) x from
    ⟨_, this.imp fun _ => .intro (row_spec MI s rows at_.sections_ref n inRows)⟩
  have found := @DnsResponderLookupSets.forall₂_slice _ _ (RowFlat (st.val.take rp.staged.val)) rows.val
  rcases inSection with before | ⟨low, high⟩
  · by_cases answer : n.val < rp.answers.val
    · exact ⟨_, (found at_.answers_flat n.val (Nat.zero_le _) answer inRows).choose_spec⟩
    · exact ⟨_, (found at_.authorities_flat n.val (by omega) before inRows).choose_spec⟩
  · by_cases glue : n.val < rp.answers.val + rp.authorities.val + optN rp + rp.glue.val
    · exact ⟨_, (found at_.glue_flat n.val low glue inRows).choose_spec⟩
    · exact ⟨_, (found at_.extra_flat n.val (by omega) high inRows).choose_spec⟩

/-- `same_as_row` returns for a record in the staged octets and a row of the store. -/
theorem same_as_row_returns (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X}
    (good : StoreGood MI config s) {st : Slice U8} (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
    {k : Nat} {record : fictionet_proto_dns.dns_message.Record} {x y : Dns.RR} (flat : RowFlat (st.val.take k) record x)
    {row : responder.RecordRow} (held : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y) :
    ∃ same, responder.resolve.Server.same_as_row MI s record row = ok same := by
  by_cases kind : record.kind = row.kind
  swap
  · exact ⟨_, (DnsEffect.Responder.Resolve.same_as_row_effect ..).mpr (.differs (.inl kind))⟩
  by_cases cls : record.class = row.class
  swap
  · exact ⟨_, (DnsEffect.Responder.Resolve.same_as_row_effect ..).mpr (.differs (.inr cls))⟩
  obtain ⟨oc, octets, same⟩ := octets_ok MI hlaw s
  obtain ⟨owned, owner⟩ := same_name_returns st oc record.name.wire.start row.owner
  cases owned with
  | false => exact ⟨_, (DnsEffect.Responder.Resolve.same_as_row_effect ..).mpr (.otherOwner kind cls view octets owner)⟩
  | true =>
  have limit := good.sizes.octets
  obtain ⟨⟨-, -, fits', -⟩, -⟩ := rowOk_rrFits held limit
  obtain ⟨type', cls', -⟩ := rrOf_fields held.rr
  rw [type', cls', fin16_val, fin16_val] at fits'
  have fits := flat.rdata_fits
  rw [flat.type_eq, flat.class_eq, kind, cls] at fits
  have ends := flat.data_end
  have length := rowOk_dataLength held limit
  have inData := held.data
  have octetsLength : (octetsOf MI s).length = oc.length := by rw [same, wireOf_length]
  obtain ⟨equal, run⟩ := same_data_returns row.kind row.class.val fits fits' (x := st) (y := oc) (a := record.data.start)
    (alen := DnsEffect.Codec.spanLen record.data) (b := row.data) (blen := row.data_len)
    ⟨at_prefix (List.take_prefix _ _) flat.data_at, by rw [DnsEffect.Codec.spanLen_val]; omega,
      by rw [DnsEffect.Codec.spanLen_val]; scalar_tac⟩
    ⟨by rw [← same]; exact at_of_slice held.flat, by omega, by scalar_tac⟩
  exact ⟨_, (DnsEffect.Responder.Resolve.same_as_row_effect ..).mpr
    (.data kind cls view octets owner (DnsEffect.Codec.span_len_eq _) run)⟩

/-- `rrset_in_reply` returns. -/
theorem rrset_in_reply_returns (hlaw : DnsResponderArena.MemoryLawful MI) {s : responder.Server M Z R B O S X}
    {rp : responder.write.Reply} {L : Secs} (built : Built MI s rp L) (row : responder.RecordRow) :
    ∃ found, responder.resolve.Server.rrset_in_reply MI s rp row = ok found := by
  obtain ⟨st, view⟩ := ref_ok hlaw.stage s.arenas.stage
  obtain ⟨oc, octets, -⟩ := octets_ok MI hlaw s
  have ⟨found, walk⟩ := climb (n := rp.answers.val)
    (motive := fun n => ∃ found, DnsEffect.Responder.Resolve.RrsetInReply.Walk MI s rp row st n found) (by scalar_tac)
    (fun _ past => ⟨_, .done past⟩) (fun n next lt succ ⟨found, rest⟩ => by
      obtain ⟨record, _, read, -⟩ := reply_row built view (n := n) (.inl (by omega))
      by_cases type : record.kind = row.kind ∧ record.class = row.class
      · obtain ⟨owned, owner⟩ := same_name_returns st oc record.name.wire.start row.owner
        cases owned with
        | false => exact ⟨_, .otherOwner lt read type.1 type.2 octets owner succ rest⟩
        | true => exact ⟨_, .found lt read type.1 type.2 octets owner⟩
      · exact ⟨_, .otherType lt read type succ rest⟩) 0#usize
  exact ⟨found, (DnsEffect.Responder.Resolve.rrset_in_reply_effect ..).mpr (.mk view walk)⟩

/-- `record_in_reply` returns for a row of the store. -/
theorem record_in_reply_returns (hlaw : DnsResponderArena.MemoryLawful MI) {config : responder.Config} {s : responder.Server M Z R B O S X}
    (good : StoreGood MI config s) {rp : responder.write.Reply} {L : Secs} (built : Built MI s rp L) {row : responder.RecordRow}
    {y : Dns.RR} (held : RowOk (octetsOf MI s) s.octets_len.val (zoneRows MI s) row y) :
    ∃ found, responder.resolve.Server.record_in_reply MI s rp row = ok found := by
  obtain ⟨st, rows, at_⟩ := id built
  have fit := at_.sections_fit
  obtain ⟨start, isStart⟩ := DnsNameWire.usize_at (rp.answers.val + rp.authorities.val + optN rp) (by scalar_tac)
  obtain ⟨stop, isStop⟩ := DnsNameWire.usize_at (start.val + rp.glue.val + rp.extra.val) (by scalar_tac)
  have walk := climb (n := stop.val)
    (motive := fun n => start.val ≤ n.val → ∃ found, DnsEffect.Responder.Resolve.RecordInReply.Walk MI s row stop n found) (by scalar_tac)
    (fun _ past _ => ⟨_, .done past⟩) (fun n next lt succ rest low => by
      obtain ⟨record, x, read, flat⟩ := reply_row built at_.stage_ref (n := n) (.inr (by omega))
      obtain ⟨same, isSame⟩ := same_as_row_returns hlaw good at_.stage_ref flat held
      cases same with
      | false => exact (rest (by omega)).imp fun _ => .next lt read isSame succ
      | true => exact ⟨_, .found lt read isSame⟩) start le_rfl
  exact walk.imp fun _ walk => (DnsEffect.Responder.Resolve.record_in_reply_effect ..).mpr (.mk isStart isStop walk)

/-- `followed` returns. -/
theorem followed_returns {s : responder.Server M Z R B O S X} {rp : responder.write.Reply} {L : Secs} (built : Built MI s rp L)
    (a : Usize) : ∃ found, responder.resolve.Server.followed MI s rp a = ok found := by
  obtain ⟨st, rows, at_⟩ := id built
  have walk := climb (n := rp.answers.val)
    (motive := fun n => ∃ found, DnsEffect.Responder.Resolve.Followed.Walk MI s rp a st n found) (by scalar_tac)
    (fun _ past => ⟨_, .done past⟩) (fun n next lt succ ⟨found, rest⟩ => by
      obtain ⟨record, _, read, -⟩ := reply_row built at_.stage_ref (n := n) (.inl (by omega))
      by_cases cname : record.kind = responder.store.CNAME
      · obtain ⟨owned, owner⟩ := same_name_returns st st record.name.wire.start a
        cases owned with
        | false => exact ⟨_, .elsewhere lt read cname owner succ rest⟩
        | true => exact ⟨_, .found lt read cname owner⟩
      · exact ⟨_, .other lt read cname succ rest⟩) 0#usize
  exact walk.imp fun _ walk => (DnsEffect.Responder.Resolve.followed_effect ..).mpr (.mk at_.stage_ref walk)

end DnsResponderLookupReturns
