import DnsEngine.Effect.Responder.Resolve.Lookup
import DnsEngine.Lemmas.Responder.Lookup.Frame.Follow

/-! # The run of `follow` that ends the lookup

`lookup` runs `follow` until an RRset has room. The runs without room only write the stage, behind the name asked for, and the sections. So the
result of `lookup` is that of one run of `follow` (`lookup_follow`). For QTYPE ANY over UDP it ends without room only after a run for every TYPE held
(`lookup_tries`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Responder.Resolve

set_option autoImplicit false

namespace DnsResponderLookupFrame

theorem lookup_follow {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI) {k L : Nat}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {ask : responder.Ask} {res} (staged : k ≤ rp.staged.val)
    (stage : StageLen MI s L) (short : RowsShort MI s) (named : rp.qname_len.val ≤ L ∧ rp.qname_len.val ≤ 65535)
    (run : responder.resolve.Server.lookup MI s rp ask = ok (res, s', rp')) :
    ∃ s0 any, Keeps MI k s s0 ∧ isOne any = isOne rp.any ∧ responder.resolve.Server.follow MI s0 { rp with any } ask = ok (res, s', rp') := by
  have ends {s any tried res s' rp'} (walk : Lookup.Walk MI rp ask s any tried res s' rp') :
      StageLen MI s L → RowsShort MI s → isOne any = isOne rp.any → ∃ s0 any, Keeps MI k s s0 ∧ isOne any = isOne rp.any ∧
        responder.resolve.Server.follow MI s0 { rp with any } ask = ok (res, s', rp') := by
    induction walk with
    | found follow | full follow => exact fun _ _ same => ⟨_, _, .refl MI k _, same, follow⟩
    | again follow _ one _ _ rest =>
      intro stage short _
      have kept := (follow_moves MI hlaw k L _ _ ask (by exact staged) stage short (by exact named) follow).1.keeps
      obtain ⟨s0, any, kept', same, found⟩ := rest (kept.stageLen stage hlaw) (kept.rowsShort short) one.symm
      exact ⟨s0, any, kept.trans kept', same, found⟩
  exact ends ((lookup_effect ..).mp run) stage short rfl

/-- A lookup without room had none at its first try. -/
theorem lookup_first {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} {s s' : responder.Server M Z R B O S X}
    {rp rp' : responder.write.Reply} {ask : responder.Ask} (run : responder.resolve.Server.lookup MI s rp ask = ok (.Err (), s', rp')) :
    ∃ s1 rp1, responder.resolve.Server.follow MI s rp ask = ok (.Err (), s1, rp1) := by
  cases (lookup_effect ..).mp run with
  | full follow | again follow => exact ⟨_, _, follow⟩

/-- When no RRset has room, `follow` ran for each TYPE that a record held has, and that RRset had none. -/
theorem lookup_tries {M Z R B O S X : Type} {MI : responder.Memory M Z R B O S X} (hlaw : DnsResponderArena.MemoryLawful MI) {k L : Nat}
    {s s' : responder.Server M Z R B O S X} {rp rp' : responder.write.Reply} {ask : responder.Ask} (staged : k ≤ rp.staged.val)
    (stage : StageLen MI s L) (short : RowsShort MI s) (named : rp.qname_len.val ≤ L ∧ rp.qname_len.val ≤ 65535)
    (isAny : rp.qtype = responder.resolve.ANY) (one : isOne rp.any = true)
    (run : responder.resolve.Server.lookup MI s rp ask = ok (.Err (), s', rp')) {i : Usize} {row : responder.RecordRow}
    (lt : i.val < s.records_len.val) (read : responder.store.Server.record MI s i = ok row) (type : 0 < row.kind.val) :
    ∃ s0 s1 rp1, Keeps MI k s s0 ∧ responder.resolve.Server.follow MI s0 { rp with any := .One (some row.kind) } ask = ok (.Err (), s1, rp1) := by
  have tries {s any tried res s' rp'} (walk : Lookup.Walk MI rp ask s any tried res s' rp') :
      StageLen MI s L → RowsShort MI s → i.val < s.records_len.val → responder.store.Server.record MI s i = ok row → res = .Err () →
        tried.val < row.kind.val ∨ any = .One (some row.kind) →
        ∃ s0 s1 rp1, Keeps MI k s s0 ∧ responder.resolve.Server.follow MI s0 { rp with any := .One (some row.kind) } ask = ok (.Err (), s1, rp1) := by
    induction walk with
    | found => nofun
    | full follow last =>
      rintro stage short lt read - (above | rfl)
      · obtain ⟨_, _, ⟨rfl, _⟩⟩ := (follow_moves MI hlaw k L _ _ ask (by exact staged) stage short (by exact named) follow).1.keeps
        obtain ⟨_, mem, -⟩ := DnsEffect.Responder.Store.next_type_least (last isAny one) lt read above
        cases mem
      · exact ⟨_, _, _, .refl MI k _, follow⟩
    | @again _ _ _ _ _ kind _ _ _ follow _ _ next _ rest =>
      rintro stage short lt read isErr (above | rfl)
      · have kept := (follow_moves MI hlaw k L _ _ ask (by exact staged) stage short (by exact named) follow).1.keeps
        have kept' := kept
        obtain ⟨_, _, ⟨rfl, _⟩⟩ := kept'
        obtain ⟨_, ⟨⟩, le⟩ := DnsEffect.Responder.Store.next_type_least next lt read above
        obtain ⟨s0, s1, rp1, again, full⟩ := rest (kept.stageLen stage hlaw) (kept.rowsShort short) lt read isErr
          ((Nat.lt_or_eq_of_le le).imp id fun same => by rw [UScalar.eq_of_val_eq same])
        exact ⟨s0, s1, rp1, kept.trans again, full⟩
      · exact ⟨_, _, _, .refl MI k _, follow⟩
  exact tries ((lookup_effect ..).mp run) stage short lt read rfl (.inl type)

end DnsResponderLookupFrame
