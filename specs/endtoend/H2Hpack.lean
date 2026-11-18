import Http2EngineSpec.Satisfiable

/-! # Checked HPACK decoding

The model engine (`Http2Spec.Interface.Satisfiable.model`) decodes a field
block with `decodeBlock`, which takes the short parser's candidate only when
it is a strict decoding (RFC 7541 §3.2, §4.2, §6). That test is a classical
choice, so a kernel evaluation cannot reach it. `decodeCheck` below is a
computable test that returns the same candidate together with a wire witness
for every representation, and `decodeCheck_sound` proves it is a strict
`Hpack.Decodes`. With it, `decodeBlock` is evaluated on any block the check
accepts (`decodeBlock_of_check`). -/

namespace EndToEnd.Http2
open Hpack (Ctx Limits Rep LitKind NameSrc)
open Http2Spec.Interface.Satisfiable

/-- RFC 7541 §5.1: an integer encoding within the decoder's limits. -/
def intOk (L : Limits) (u : Hpack.IntUse) (n hi v : Nat) (bs : Hpack.Bytes) : Bool :=
  decide (Hpack.IntWire n hi v bs) && decide (v ≤ L.maxValue u) && decide (bs.length ≤ L.maxOctets u)

theorem intOk_sound {L : Limits} {u n hi v bs} (ok : intOk L u n hi v bs = true) :
    Hpack.IntIn L.policy u n hi v bs := by
  simp only [intOk, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2⟩

/-- RFC 7541 §5.2: a raw (H = 0) string literal for `s`. The length prefix
of an accepted encoding is at most five octets. -/
def strOk (L : Limits) (s bs : Hpack.Bytes) : Bool :=
  (List.range 6).any fun k => intOk L .stringLength 7 0 s.length (bs.take k) && bs.drop k == s

theorem strOk_sound {L : Limits} {s bs} (ok : strOk L s bs = true) : Hpack.StrWire L.policy s bs := by
  obtain ⟨k, -, good⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true, beq_iff_eq] at good
  refine ⟨false, s.length, bs.take k, bs.drop k, (List.take_append_drop k bs).symm, ?_, ?_, ?_⟩
  · simpa using intOk_sound good.1
  · rw [good.2]
  · simpa using good.2

/-- RFC 7541 §6: the octets `a` are an encoding of `r` under the limits. -/
def repOk (L : Limits) : Rep → Hpack.Bytes → Bool
  | .indexed i, a => i != 0 && intOk L .fieldIndex 7 1 i a
  | .literal k (.index i) v, a => i != 0 && (List.range 6).any fun j =>
      intOk L .nameIndex k.prefixBits k.pattern i (a.take j) && strOk L v (a.drop j)
  | .literal k (.literal nm) v, a => (List.range 6).any fun j =>
      decide (Hpack.IntWire k.prefixBits k.pattern 0 (a.take j)) &&
      ((List.range ((a.drop j).length + 1)).any fun m =>
        strOk L nm ((a.drop j).take m) && strOk L v ((a.drop j).drop m))
  | .sizeUpdate m, a => intOk L .maxSize 5 1 m a

theorem repOk_sound {L : Limits} {r a} (ok : repOk L r a = true) : Hpack.RepWire L.policy r a := by
  cases r with
  | indexed i =>
    simp only [repOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at ok
    exact ⟨ok.1, intOk_sound ok.2⟩
  | sizeUpdate m => exact intOk_sound ok
  | literal k src v =>
    cases src with
    | index i =>
      simp only [repOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at ok
      obtain ⟨j, -, good⟩ := List.any_eq_true.mp ok.2
      simp only [Bool.and_eq_true] at good
      exact ⟨ok.1, a.take j, a.drop j, (List.take_append_drop j a).symm, intOk_sound good.1,
        strOk_sound good.2⟩
    | literal nm =>
      obtain ⟨j, -, good⟩ := List.any_eq_true.mp ok
      simp only [Bool.and_eq_true, decide_eq_true_eq] at good
      obtain ⟨m, -, strs⟩ := List.any_eq_true.mp good.2
      simp only [Bool.and_eq_true] at strs
      refine ⟨a.take j, (a.drop j).take m, (a.drop j).drop m, ?_, good.1, strOk_sound strs.1,
        strOk_sound strs.2⟩
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- The short parser's representations, each with the octets it read checked
against the wire relation. -/
def checkedReps (L : Limits) : Nat → Hpack.Bytes → Option (List Rep)
  | _, [] => some []
  | 0, _ :: _ => none
  | n + 1, b :: bs =>
    match readRep (b :: bs) with
    | none => none
    | some (r, rest) =>
      let used := (b :: bs).length - rest.length
      if repOk L r ((b :: bs).take used) && (b :: bs).drop used == rest then
        (checkedReps L n rest).map (r :: ·)
      else none

theorem checkedReps_sound {L : Limits} : ∀ {n bs rs}, checkedReps L n bs = some rs →
    Hpack.BlockWire L.policy rs bs ∧ readReps n bs = some rs
  | _, [], rs, h => by
    rename_i n
    cases n <;> simp [checkedReps] at h <;> subst h <;> exact ⟨rfl, by simp [readReps]⟩
  | 0, _ :: _, _, h => by simp [checkedReps] at h
  | n + 1, b :: bs, rs, h => by
    simp only [checkedReps] at h
    split at h
    · cases h
    · rename_i r rest read
      split at h
      · rename_i ok
        simp only [Bool.and_eq_true, beq_iff_eq] at ok
        cases tail : checkedReps L n rest with
        | none => simp [tail] at h
        | some rs' =>
          simp only [tail, Option.map_some, Option.some.injEq] at h
          subst h
          obtain ⟨wire, parsed⟩ := checkedReps_sound tail
          refine ⟨⟨_, rest, ?_, repOk_sound ok.1, wire⟩, ?_⟩
          · exact (List.take_append_drop _ (b :: bs)).symm.trans (by rw [ok.2])
          · simp [readReps, read, parsed]
      · cases h

def pendingOk (c : Ctx) (rs : List Rep) : Bool :=
  match c.pendingMin, rs with
  | none, _ => true
  | some m, .sizeUpdate v :: _ => decide (v ≤ m)
  | some _, _ => false

theorem pendingOk_sound {c : Ctx} {rs} (ok : pendingOk c rs = true) : Hpack.PendingMet c rs := by
  unfold pendingOk at ok
  unfold Hpack.PendingMet
  split at ok
  · rename_i none_; rw [none_]; trivial
  · rename_i m v rest pending
    rw [pending]
    exact ⟨v, rest, rfl, of_decide_eq_true ok⟩
  · cases ok

def updatesFirst : List Rep → Bool
  | [] => true
  | r :: rs => if r.isSizeUpdate then updatesFirst rs else rs.all (fun x => !x.isSizeUpdate)

theorem updatesFirst_sound : ∀ {rs : List Rep}, updatesFirst rs = true → Hpack.UpdatesFirst rs
  | [], _ => ⟨[], [], rfl, by simp, by simp⟩
  | r :: rs, ok => by
    unfold updatesFirst at ok
    split at ok
    · rename_i update
      obtain ⟨us, fs, eq, ups, fields⟩ := updatesFirst_sound ok
      refine ⟨r :: us, fs, by simp [eq], ?_, fields⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact update
      · exact ups x tail
    · rename_i field
      refine ⟨[], r :: rs, rfl, by simp, ?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl | tail
      · simpa using field
      · simpa using List.all_eq_true.mp ok x tail

/-- A strict decoding found by the short parser, or `none`. -/
def decodeCheck (L : Limits) (c : Ctx) (bs : Hpack.Bytes) : Option (List Hpack.Decoded × Ctx) :=
  match checkedReps L bs.length bs with
  | none => none
  | some rs =>
    if pendingOk c rs && updatesFirst rs then
      (Hpack.run c rs).map fun (hs, c₁) => (hs, c₁.endBlock)
    else none

theorem decodeCheck_sound {L : Limits} {c : Ctx} {bs q} (ok : decodeCheck L c bs = some q) :
    Hpack.Decodes L true c bs q.1 q.2 ∧ candidate c bs = some q := by
  unfold decodeCheck at ok
  split at ok
  · cases ok
  · rename_i rs checked
    obtain ⟨wire, parsed⟩ := checkedReps_sound checked
    split at ok
    · rename_i good
      simp only [Bool.and_eq_true] at good
      cases ran : Hpack.run c rs with
      | none => simp [ran] at ok
      | some r =>
        obtain ⟨hs, c₁⟩ := r
        simp only [ran, Option.map_some, Option.some.injEq] at ok
        subst ok
        exact ⟨⟨rs, wire, pendingOk_sound good.1, fun _ => updatesFirst_sound good.2, c₁, ran, rfl⟩,
          by simp [candidate, parsed, ran]⟩
    · cases ok

theorem decodeBlock_of_check {L : Limits} {c : Ctx} {bs q} (ok : decodeCheck L c bs = some q) :
    decodeBlock L c bs = (some (q.1.map (·.field)), q.2) :=
  Runs.decodeBlock_of_candidate L c bs q (decodeCheck_sound ok).2 (decodeCheck_sound ok).1

end EndToEnd.Http2
