import DnsEngine.Effect.Responder.Resolve.Basic
import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::looked_up`, the one place proofs read it

`looked_up` walks the rows of the sections from `from` up to `stop` and answers
true at the first one of `r`'s TYPE and CLASS with a target the pass takes
(`wanted`) that is the name at `t` in the stage; false past the last row. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

open DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Whether row `i` is of `r`'s TYPE and CLASS and has the name at `t` for a target the pass takes. -/
inductive LookedUp.At (s : responder.Server M Z R B O S X) (pick : responder.resolve.Pick) (r : fictionet_proto_dns.dns_message.Record)
    (t i : Usize) : Bool → Prop
  | other {row : fictionet_proto_dns.dns_message.Record} (read : responder.write.Server.row MI s i = ok row)
      (other : ¬ (row.kind = r.kind ∧ row.class = r.class)) : LookedUp.At s pick r t i false
  | notTaken {row : fictionet_proto_dns.dns_message.Record} (read : responder.write.Server.row MI s i = ok row)
      (same : row.kind = r.kind ∧ row.class = r.class) (wanted : responder.resolve.Server.wanted MI s row pick = ok none) :
      LookedUp.At s pick r t i false
  | target {row : fictionet_proto_dns.dns_message.Record} {st : Slice U8} {u : Usize} {six b : Bool}
      (read : responder.write.Server.row MI s i = ok row) (same : row.kind = r.kind ∧ row.class = r.class)
      (wanted : responder.resolve.Server.wanted MI s row pick = ok (some (u, six)))
      (view : MI.coreconvertAsRefSelf_StageSliceU8Inst.as_ref s.arenas.stage = ok st)
      (names : zones.same_name st u st t = ok b) : LookedUp.At s pick r t i b

/-- The walk of `looked_up` from row `i`. -/
def LookedUp (s : responder.Server M Z R B O S X) (stop : Usize) (pick : responder.resolve.Pick)
    (r : fictionet_proto_dns.dns_message.Record) (t : Usize) : Usize → Bool → Prop :=
  Scan stop.val (fun i => LookedUp.At MI s pick r t i false) (fun i v => v = true ∧ LookedUp.At MI s pick r t i true) false

private theorem looked_up_step (s : responder.Server M Z R B O S X) (stop : Usize) (pick : responder.resolve.Pick)
    (r : fictionet_proto_dns.dns_message.Record) (t i : Usize) (v : Bool) (hi : i.val < stop.val) :
    responder.resolve.Server.looked_up_loop MI s stop pick r t i = ok v ↔
      (v = true ∧ LookedUp.At MI s pick r t i true) ∨
        (∃ i1 : Usize, ScanPast (fun i => LookedUp.At MI s pick r t i false) i i1
          (responder.resolve.Server.looked_up_loop MI s stop pick r t i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i stop hi
  have next (at_ : LookedUp.At MI s pick r t i false) (rest : responder.resolve.Server.looked_up_loop MI s stop pick r t i1 = ok v) :
      ∃ i1 : Usize, ScanPast (fun i => LookedUp.At MI s pick r t i false) i i1
        (responder.resolve.Server.looked_up_loop MI s stop pick r t i1 = ok v) :=
    ⟨i1, { pass := at_, succ := hi1v, rest := rest }⟩
  have hlt : i < stop := by scalar_tac
  rw [responder.resolve.Server.looked_up_loop]
  simp only [hlt, ↓reduceIte, hi1, bind_ok]
  constructor
  · intro h
    obtain ⟨row, read, h⟩ := bind_ok_iff.mp h
    split at h
    · rename_i kind
      split at h
      · rename_i cls
        obtain ⟨found, wanted, h⟩ := bind_ok_iff.mp h
        rcases found with _ | ⟨u, six⟩
        · exact .inr (next (.notTaken read ⟨kind, cls⟩ wanted) h)
        · obtain ⟨st, view, h⟩ := bind_ok_iff.mp h
          obtain ⟨b, names, h⟩ := bind_ok_iff.mp h
          cases b with
          | false => exact .inr (next (.target read ⟨kind, cls⟩ wanted view names) h)
          | true => exact .inl ⟨(DnsEffect.Lib.ok_inj h).symm, .target read ⟨kind, cls⟩ wanted view names⟩
      · rename_i cls
        exact .inr (next (.other read fun same => cls same.2) h)
    · rename_i kind
      exact .inr (next (.other read fun same => kind same.1) h)
  · rintro (⟨rfl, at_⟩ | ⟨j, past⟩)
    · cases at_ with
      | target read same wanted view names => simp only [read, bind_ok, same, ↓reduceIte, wanted, uncurry_apply_pair, view, names]
    · obtain rfl : j = i1 := usize_eq (past.succ.trans hi1v.symm)
      cases past.pass with
      | other read other =>
        simp only [read, bind_ok, past.rest]
        split <;> first | rfl | (split <;> first | rfl | exact absurd ⟨‹_›, ‹_›⟩ other)
      | notTaken read same wanted => simp only [read, bind_ok, same, ↓reduceIte, wanted, past.rest]
      | target read same wanted view names =>
        simp only [read, bind_ok, same, ↓reduceIte, wanted, uncurry_apply_pair, view, names, Bool.false_eq_true, past.rest]

/-- The effect of `Server::looked_up`: its walk from row `start`. -/
theorem looked_up_effect (s : responder.Server M Z R B O S X) (start stop : Usize) (pick : responder.resolve.Pick)
    (r : fictionet_proto_dns.dns_message.Record) (t : Usize) (v : Bool) :
    responder.resolve.Server.looked_up MI s start stop pick r t = ok v ↔ LookedUp MI s stop pick r t start v :=
  scan_effect _ _ _ _ (fun i => responder.resolve.Server.looked_up_loop MI s stop pick r t i)
    (fun i v hi => looked_up_step MI s stop pick r t i v hi)
    (fun i hi => by
      rw [responder.resolve.Server.looked_up_loop]
      simp [show ¬ i < stop by simp only [UScalar.lt_equiv]; omega]) start v

end DnsEffect.Responder.Resolve
