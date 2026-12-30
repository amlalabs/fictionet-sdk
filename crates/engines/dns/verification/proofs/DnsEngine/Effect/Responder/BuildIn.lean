import DnsEngine.Effect.DnsMessage.ScratchNew
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Responder.Layout
import Library

/-! # `Builder::build_in`, the one place proofs read it

It refuses tables of other lengths than `layout` gives, and otherwise makes a
server with nothing stored, the builder's settings and those tables. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder

section
variable {A M Z R B O S X : Type}

/-- The server `build_in` makes: nothing stored, the configuration and the
arenas. -/
structure Made (config : responder.Config) (arenas : responder.Arenas M Z R B O S X)
    (s : responder.Server M Z R B O S X) : Prop where
  zones_len : s.zones_len = 0#usize
  records_len : s.records_len = 0#usize
  blocked_len : s.blocked_len = 0#usize
  octets_len : s.octets_len = 0#usize
  config : s.config = config
  arenas : s.arenas = arenas

/-- What holds of the builder and the arenas when `build_in` made `s`. -/
inductive Built (mem : responder.Memory M Z R B O S X) (b : responder.builder.Builder A)
    (arenas : responder.Arenas M Z R B O S X) (s : responder.Server M Z R B O S X) : Prop
  | mk {need : responder.Layout} {octets stage : Slice U8}
      {sections : Slice fictionet_proto_dns.dns_message.Record}
      (payload : 512 ≤ b.config.udp_payload.val) (laid : LaidOut b.limits need)
      (viewOctets : mem.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref arenas.octets = ok octets)
      (viewStage : mem.coreconvertAsRefSelf_StageSliceU8Inst.as_ref arenas.stage = ok stage)
      (viewSections : mem.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref arenas.sections =
        ok sections)
      (octetsLength : octets.length = need.octets.val)
      (stageLength : stage.length = need.stage.val)
      (sectionsLength : sections.length = need.sections.val)
      (zones : ∃ rows, mem.coreconvertAsRefSelf_ZonesSliceZoneRowInst.as_ref arenas.zones = ok rows ∧ rows.length = b.limits.zones.val)
      (records : ∃ rows, mem.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref arenas.records = ok rows ∧
        rows.length = b.limits.records.val)
      (blocked : ∃ rows, mem.coreconvertAsRefSelf_BlockedSliceBlockedRowInst.as_ref arenas.blocked = ok rows ∧
        rows.length = b.limits.blocked.val)
      (fields : Made b.config arenas s) : Built mem b arenas s

/-- A server comes out of the loop only when every table it had left to compare
has the length needed. -/
private theorem loop_made (b : responder.builder.Builder A)
    (arenas : responder.Arenas M Z R B O S X)
    (tables : Array (responder.builder.Table × Usize × Usize) 6#usize)
    (s : responder.Server M Z R B O S X) (n : Nat) :
    ∀ at_ : Usize, 6 - at_.val = n →
      responder.builder.Builder.build_in_loop M b arenas.zones arenas.records arenas.blocked
        arenas.octets arenas.stage arenas.sections tables at_ = ok (.Ok s) →
      (∀ j (h : j < tables.val.length), at_.val ≤ j → tables.val[j].2.1 = tables.val[j].2.2) ∧
        Made b.config arenas s := by
  induction n with
  | zero =>
    intro at_ left run
    unfold responder.builder.Builder.build_in_loop at run
    simp [lift, Array.to_slice, show ¬ at_.val < 6 by omega] at run
    obtain ⟨_, _, run⟩ := Library.bind_eq_ok.mp run
    simp only [ok.injEq, core.result.Result.Ok.injEq] at run
    subst run
    exact ⟨fun j h past => by simp at h; omega, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  | succ n ih =>
    intro at_ left run
    unfold responder.builder.Builder.build_in_loop at run
    simp [lift, Array.to_slice, show at_.val < 6 by omega] at run
    obtain ⟨⟨table, length, needed⟩, read, run⟩ := Library.bind_eq_ok.mp run
    have here := Array.index_usize_spec tables at_ (by scalar_tac)
    rw [read, Std.WP.spec_ok] at here
    by_cases same : length.val = needed.val <;> simp [same] at run
    obtain ⟨next, moved, run⟩ := Library.bind_eq_ok.mp run
    have step := UScalar.add_spec (x := at_) (y := 1#usize) (by scalar_tac)
    rw [moved, Std.WP.spec_ok] at step
    obtain ⟨rest, fields⟩ := ih next (by scalar_tac) run
    refine ⟨fun j h past => ?_, fields⟩
    by_cases first : j = at_.val
    · subst first; grind
    · exact rest j h (by scalar_tac)

/-- What `build_in` made. -/
theorem built (mem : responder.Memory M Z R B O S X) (b : responder.builder.Builder A)
    (arenas : responder.Arenas M Z R B O S X) (s : responder.Server M Z R B O S X)
    (run : responder.builder.Builder.build_in mem b arenas = ok (.Ok s)) :
    Built mem b arenas s := by
  unfold responder.builder.Builder.build_in at run
  obtain ⟨r, laid, run⟩ := Library.bind_eq_ok.mp run
  have fits := builder_layout_spec b
  rw [laid, Std.WP.spec_ok] at fits
  cases r with
  | Err => simp at run
  | Ok need =>
    obtain ⟨payload, laid⟩ := fits need rfl
    obtain ⟨_, viewZones, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨_, viewRecords, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨_, viewBlocked, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨octets, viewOctets, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨stage, viewStage, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨sections, viewSections, run⟩ := Library.bind_eq_ok.mp run
    obtain ⟨same, fields⟩ := loop_made b arenas _ s 6 0#usize rfl run
    exact .mk payload laid viewOctets viewStage viewSections
      (congrArg UScalar.val (same 3 (by simp) (by simp)))
      (congrArg UScalar.val (same 4 (by simp) (by simp)))
      (congrArg UScalar.val (same 5 (by simp) (by simp)))
      ⟨_, viewZones, laid.zones ▸ congrArg UScalar.val (same 0 (by simp) (by simp))⟩
      ⟨_, viewRecords, laid.records ▸ congrArg UScalar.val (same 1 (by simp) (by simp))⟩
      ⟨_, viewBlocked, laid.blocked ▸ congrArg UScalar.val (same 2 (by simp) (by simp))⟩ fields

private theorem loop_takes (b : responder.builder.Builder A) (arenas : responder.Arenas M Z R B O S X)
    (tables : Array (responder.builder.Table × Usize × Usize) 6#usize) (same : ∀ t ∈ tables.val, t.2.1 = t.2.2) (n : Nat) :
    ∀ at_ : Usize, 6 - at_.val = n → ∃ s, responder.builder.Builder.build_in_loop M b arenas.zones arenas.records arenas.blocked arenas.octets
      arenas.stage arenas.sections tables at_ = ok (.Ok s) := by
  induction n with
  | zero =>
    intro at_ left
    unfold responder.builder.Builder.build_in_loop
    simp [lift, Array.to_slice, show ¬ at_.val < 6 by omega, DnsEffect.DnsMessage.scratch_new_eq]
  | succ n ih =>
    intro at_ left
    obtain ⟨⟨table, length, needed⟩, read, eq⟩ := Library.ok_of_spec (Array.index_usize_spec tables at_ (by scalar_tac))
    obtain rfl : length = needed := same _ (eq ▸ List.getElem_mem _)
    obtain ⟨next, moved, next_eq⟩ := Library.usize_add_ok at_ 1#usize (by scalar_tac)
    obtain ⟨s, rest⟩ := ih next (by scalar_tac)
    refine ⟨s, ?_⟩
    unfold responder.builder.Builder.build_in_loop
    simp [lift, Array.to_slice, show at_.val < 6 by omega, read, moved, rest]

/-- `build_in` makes a server for limits that fit and tables of the lengths that `layout` gives. -/
theorem build_in_takes (mem : responder.Memory M Z R B O S X) (b : responder.builder.Builder A) (arenas : responder.Arenas M Z R B O S X)
    {need : responder.Layout} (laid : responder.builder.Builder.layout b = ok (.Ok need)) {zones : Slice responder.ZoneRow}
    {records : Slice responder.RecordRow} {blocked : Slice responder.BlockedRow} {octets stage : Slice U8}
    {sections : Slice fictionet_proto_dns.dns_message.Record}
    (viewZones : mem.coreconvertAsRefSelf_ZonesSliceZoneRowInst.as_ref arenas.zones = ok zones)
    (viewRecords : mem.coreconvertAsRefSelf_RecordsSliceRecordRowInst.as_ref arenas.records = ok records)
    (viewBlocked : mem.coreconvertAsRefSelf_BlockedSliceBlockedRowInst.as_ref arenas.blocked = ok blocked)
    (viewOctets : mem.coreconvertAsRefSelf_OctetsSliceU8Inst.as_ref arenas.octets = ok octets)
    (viewStage : mem.coreconvertAsRefSelf_StageSliceU8Inst.as_ref arenas.stage = ok stage)
    (viewSections : mem.coreconvertAsRefSelf_SectionsSliceRecordInst.as_ref arenas.sections = ok sections)
    (lengths : (zones.len, records.len, blocked.len, octets.len, stage.len, sections.len) =
      (need.zones, need.records, need.blocked, need.octets, need.stage, need.sections)) :
    ∃ s, responder.builder.Builder.build_in mem b arenas = ok (.Ok s) := by
  simp only [Prod.mk.injEq] at lengths
  unfold responder.builder.Builder.build_in
  simp only [laid, viewZones, viewRecords, viewBlocked, viewOctets, viewStage, viewSections, bind_ok]
  exact loop_takes b arenas _ (by simp [Array.make, lengths]) 6 0#usize rfl

end

end DnsEffect.Responder
