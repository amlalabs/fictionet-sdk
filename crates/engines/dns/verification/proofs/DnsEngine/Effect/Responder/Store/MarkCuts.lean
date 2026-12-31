import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::mark_cut` and `Server::mark_cuts`, the one place proofs read them

Both walk the record rows, carrying the server, and write some of them back
with a new mark `cut` (`set_row`): `Marks` is that walk, and a verdict says
which mark a row gets, or that it is passed.

`mark_cuts` gives each NS row of zone `z` the answer of `is_cut`
(`MarkCuts.Verdict`). `mark_cut` does nothing if the name at `owner` is no cut
of zone `z`; if it is one, the NS rows at the name are marked, and those below
it are not (`MarkCut.Verdict`). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- What a walk that marks does at record row `i`. -/
inductive Marks.Step (verdict : responder.Server M Z R B O S X → responder.RecordRow → Option Bool → Prop) (i : Usize) :
    responder.Server M Z R B O S X → responder.Server M Z R B O S X → Prop
  | pass {s : responder.Server M Z R B O S X} {row : responder.RecordRow}
      (read : responder.store.Server.record MI s i = ok row) (passed : verdict s row none) : Marks.Step verdict i s s
  | mark {s s' : responder.Server M Z R B O S X} {row : responder.RecordRow} {cut : Bool}
      (read : responder.store.Server.record MI s i = ok row) (marked : verdict s row (some cut))
      (write : responder.store.Server.set_row MI s i { row with cut } = ok s') : Marks.Step verdict i s s'

/-- The walk over the first `n` rows from a row. -/
def Marks (verdict : responder.Server M Z R B O S X → responder.RecordRow → Option Bool → Prop) (n : Usize) :
    Usize → responder.Server M Z R B O S X → responder.Server M Z R B O S X → Prop :=
  Fold n.val (Marks.Step MI verdict) id

/-- The mark `mark_cut` gives `row`. -/
inductive MarkCut.Verdict (z owner : Usize) (s : responder.Server M Z R B O S X) (row : responder.RecordRow) :
    Option Bool → Prop
  | other (notNs : ¬ (row.zone = z ∧ row.kind = responder.store.NS)) : MarkCut.Verdict z owner s row none
  | elsewhere {o : Slice U8} (isNs : row.zone = z ∧ row.kind = responder.store.NS)
      (octets : responder.store.Server.octets MI s = ok o) (below : zones.below o row.owner o owner = ok false) :
      MarkCut.Verdict z owner s row none
  | below {o : Slice U8} {cut : Bool} (isNs : row.zone = z ∧ row.kind = responder.store.NS)
      (octets : responder.store.Server.octets MI s = ok o) (below : zones.below o row.owner o owner = ok true)
      (same : zones.same_name o row.owner o owner = ok cut) : MarkCut.Verdict z owner s row (some cut)

/-- The mark `mark_cuts` gives `row`. -/
inductive MarkCuts.Verdict (z : Usize) (s : responder.Server M Z R B O S X) (row : responder.RecordRow) :
    Option Bool → Prop
  | other (notNs : ¬ (row.zone = z ∧ row.kind = responder.store.NS)) : MarkCuts.Verdict z s row none
  | ns {o : Slice U8} {cut : Bool} (isNs : row.zone = z ∧ row.kind = responder.store.NS)
      (octets : responder.store.Server.octets MI s = ok o)
      (isCut : responder.store.Server.is_cut MI s z o row.owner = ok cut) : MarkCuts.Verdict z s row (some cut)

/-- What `mark_cut` does. -/
inductive MarkCut (z owner : Usize) (s : responder.Server M Z R B O S X) : responder.Server M Z R B O S X → Prop
  | noCut {o : Slice U8} (octets : responder.store.Server.octets MI s = ok o)
      (isCut : responder.store.Server.is_cut MI s z o owner = ok false) : MarkCut z owner s s
  | cut {o : Slice U8} {s' : responder.Server M Z R B O S X} (octets : responder.store.Server.octets MI s = ok o)
      (isCut : responder.store.Server.is_cut MI s z o owner = ok true)
      (walk : Marks MI (MarkCut.Verdict MI z owner) s.records_len 0#usize s s') : MarkCut z owner s s'

private theorem mark_cut_step (z owner n i : Usize) (s v : responder.Server M Z R B O S X) (hi : i.val < n.val) :
    responder.store.Server.mark_cut_loop MI s z owner n i = ok v ↔
      ∃ s', ∃ i1 : Usize, FoldPast (Marks.Step MI (MarkCut.Verdict MI z owner)) i s s' i1
        (responder.store.Server.mark_cut_loop MI s' z owner n i1 = ok v) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i n hi
  have hlt : i < n := by scalar_tac
  rw [responder.store.Server.mark_cut_loop]
  simp only [hlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hi1, bind_ok]
  constructor
  · intro h
    obtain ⟨row, read, h⟩ := bind_ok_iff.mp h
    obtain ⟨s1, turn, h⟩ := bind_ok_iff.mp h
    refine ⟨s1, i1, { step := ?_, succ := hi1v, rest := h }⟩
    split at turn
    · rename_i isNs
      obtain ⟨o, octets, turn⟩ := bind_ok_iff.mp turn
      obtain ⟨b, below, turn⟩ := bind_ok_iff.mp turn
      cases b with
      | false => exact DnsEffect.Lib.ok_inj turn ▸ .pass read (.elsewhere isNs octets below)
      | true =>
        obtain ⟨cut, same, write⟩ := bind_ok_iff.mp turn
        exact .mark read (.below isNs octets below same) write
    · rename_i notNs
      exact DnsEffect.Lib.ok_inj turn ▸ .pass read (.other notNs)
  · rintro ⟨s', j, past⟩
    obtain rfl : j = i1 := usize_eq (past.succ.trans hi1v.symm)
    cases past.step with
    | pass read passed =>
      cases passed with
      | other notNs => simp only [read, bind_ok, notNs, ↓reduceIte, past.rest]
      | elsewhere isNs octets below =>
        simp only [read, bind_ok, isNs, and_self, octets, below, Bool.false_eq_true, ↓reduceIte, past.rest]
    | mark read marked write =>
      cases marked with
      | below isNs octets below same => simp only [read, bind_ok, ite_yes isNs, octets, below, same, ↓reduceIte, write, past.rest]

/-- The effect of `Server::mark_cut`. -/
theorem mark_cut_effect (s : responder.Server M Z R B O S X) (z owner : Usize) (s' : responder.Server M Z R B O S X) :
    responder.store.Server.mark_cut MI s z owner = ok s' ↔ MarkCut MI z owner s s' := by
  have walk := fold_effect _ _ id (fun t i => responder.store.Server.mark_cut_loop MI t z owner s.records_len i)
    (fun i t v hi => mark_cut_step MI z owner s.records_len i t v hi)
    (fun i t hi => by
      rw [responder.store.Server.mark_cut_loop]
      simp [show ¬ i < s.records_len by simp only [UScalar.lt_equiv]; omega]) s 0#usize s'
  rw [responder.store.Server.mark_cut]
  constructor
  · intro h
    obtain ⟨o, octets, h⟩ := bind_ok_iff.mp h
    obtain ⟨b, isCut, h⟩ := bind_ok_iff.mp h
    cases b with
    | false => exact DnsEffect.Lib.ok_inj h ▸ .noCut octets isCut
    | true => exact .cut octets isCut (walk.mp h)
  · rintro (⟨octets, isCut⟩ | ⟨octets, isCut, marks⟩)
    · simp only [octets, isCut, bind_ok, Bool.false_eq_true, ↓reduceIte]
    · simp only [octets, isCut, bind_ok, ↓reduceIte, walk.mpr marks]

private theorem mark_cuts_step (z n i : Usize) (s v : responder.Server M Z R B O S X) (hi : i.val < n.val) :
    responder.store.Server.mark_cuts_loop MI s z n i = ok v ↔
      ∃ s', ∃ i1 : Usize, FoldPast (Marks.Step MI (MarkCuts.Verdict MI z)) i s s' i1
        (responder.store.Server.mark_cuts_loop MI s' z n i1 = ok v) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i n hi
  have hlt : i < n := by scalar_tac
  rw [responder.store.Server.mark_cuts_loop]
  simp only [hlt, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, hi1, bind_ok]
  constructor
  · intro h
    obtain ⟨row, read, h⟩ := bind_ok_iff.mp h
    obtain ⟨s1, turn, h⟩ := bind_ok_iff.mp h
    refine ⟨s1, i1, { step := ?_, succ := hi1v, rest := h }⟩
    split at turn
    · rename_i isNs
      obtain ⟨o, octets, turn⟩ := bind_ok_iff.mp turn
      obtain ⟨cut, isCut, write⟩ := bind_ok_iff.mp turn
      exact .mark read (.ns isNs octets isCut) write
    · rename_i notNs
      exact DnsEffect.Lib.ok_inj turn ▸ .pass read (.other notNs)
  · rintro ⟨s', j, past⟩
    obtain rfl : j = i1 := usize_eq (past.succ.trans hi1v.symm)
    cases past.step with
    | pass read passed => cases passed with | other notNs => simp only [read, bind_ok, notNs, ↓reduceIte, past.rest]
    | mark read marked write =>
      cases marked with
      | ns isNs octets isCut => simp only [read, bind_ok, ite_yes isNs, octets, isCut, write, past.rest]

/-- The effect of `Server::mark_cuts`: its walk from row 0. -/
theorem mark_cuts_effect (s : responder.Server M Z R B O S X) (z : Usize) (s' : responder.Server M Z R B O S X) :
    responder.store.Server.mark_cuts MI s z = ok s' ↔ Marks MI (MarkCuts.Verdict MI z) s.records_len 0#usize s s' :=
  fold_effect _ _ _ (fun t i => responder.store.Server.mark_cuts_loop MI t z s.records_len i)
    (fun i t v hi => mark_cuts_step MI z s.records_len i t v hi)
    (fun i t hi => by
      rw [responder.store.Server.mark_cuts_loop]
      simp [show ¬ i < s.records_len by simp only [UScalar.lt_equiv]; omega]) s 0#usize s'

end DnsEffect.Responder.Store
