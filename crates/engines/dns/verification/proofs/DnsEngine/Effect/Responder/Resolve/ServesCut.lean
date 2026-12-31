import DnsEngine.Effect.Responder.Store.Scan

/-! # `Server::serves_cut`, the one place proofs read it

`serves_cut` walks the record rows in order and answers true at the first NS
row of zone `z` whose target is the name at `a` in `x` and whose own owner is a cut
(`is_cut`); false past the last row. `serves_cut_effect` states the walk as a
`Scan` whose index steps are `ServesCut.Hit` (the row answers) and
`ServesCut.Pass` (the walk goes on). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

open DnsEffect.Responder.Store

variable {M Z R B O S X : Type} (MI : responder.Memory M Z R B O S X)

/-- Record row `i` is `ns`, and whether it is an NS row of zone `z`, at a
cut, whose target is the name at `a` in `x`. -/
inductive ServesCut.At (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) (i : Usize) : Bool → Prop
  | other {ns : responder.RecordRow} (read : responder.store.Server.record MI s i = ok ns)
      (notNs : ¬ (ns.zone = z ∧ ns.kind = responder.store.NS)) : ServesCut.At s z x a i false
  | elsewhere {ns : responder.RecordRow} {o : Slice U8} (read : responder.store.Server.record MI s i = ok ns)
      (isNs : ns.zone = z ∧ ns.kind = responder.store.NS) (octets : responder.store.Server.octets MI s = ok o)
      (target : zones.same_name o ns.data x a = ok false) : ServesCut.At s z x a i false
  | target {ns : responder.RecordRow} {o : Slice U8} {b : Bool} (read : responder.store.Server.record MI s i = ok ns)
      (isNs : ns.zone = z ∧ ns.kind = responder.store.NS) (octets : responder.store.Server.octets MI s = ok o)
      (target : zones.same_name o ns.data x a = ok true)
      (cut : responder.store.Server.is_cut MI s z o ns.owner = ok b) : ServesCut.At s z x a i b

/-- The walk of `serves_cut` from row `i`. -/
def ServesCut (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) : Usize → Bool → Prop :=
  Scan s.records_len.val (fun i => ServesCut.At MI s z x a i false) (fun i v => v = true ∧ ServesCut.At MI s z x a i true) false

private theorem serves_cut_step (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) (i : Usize) (v : Bool)
    (hi : i.val < s.records_len.val) :
    responder.resolve.Server.serves_cut_loop MI s z x a i = ok v ↔
      (v = true ∧ ServesCut.At MI s z x a i true) ∨
        (∃ i1 : Usize, ScanPast (fun i => ServesCut.At MI s z x a i false) i i1
          (responder.resolve.Server.serves_cut_loop MI s z x a i1 = ok v)) := by
  obtain ⟨i1, hi1, hi1v⟩ := usize_succ_lt i s.records_len hi
  have next (at_ : ServesCut.At MI s z x a i false) (rest : responder.resolve.Server.serves_cut_loop MI s z x a i1 = ok v) :
      ∃ i1 : Usize, ScanPast (fun i => ServesCut.At MI s z x a i false) i i1
        (responder.resolve.Server.serves_cut_loop MI s z x a i1 = ok v) :=
    ⟨i1, { pass := at_, succ := hi1v, rest := rest }⟩
  have hlt : i < s.records_len := by scalar_tac
  rw [responder.resolve.Server.serves_cut_loop]
  simp only [hlt, ↓reduceIte, hi1, bind_ok, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    obtain ⟨ns, read, h⟩ := bind_ok_iff.mp h
    split at h
    · rename_i isNs
      obtain ⟨o, octets, h⟩ := bind_ok_iff.mp h
      obtain ⟨b, target, h⟩ := bind_ok_iff.mp h
      cases b with
      | false => exact .inr (next (.elsewhere read isNs octets target) h)
      | true =>
        obtain ⟨b, cut, h⟩ := bind_ok_iff.mp h
        cases b with
        | false => exact .inr (next (.target read isNs octets target cut) h)
        | true => exact .inl ⟨(DnsEffect.Lib.ok_inj h).symm, .target read isNs octets target cut⟩
    · rename_i notNs
      exact .inr (next (.other read notNs) h)
  · rintro (⟨rfl, at_⟩ | ⟨j, past⟩)
    · cases at_ with
      | target read isNs octets target cut =>
        simp only [read, bind_ok, isNs, and_self, octets, target, cut, ↓reduceIte]
    · obtain rfl : j = i1 := usize_eq (past.succ.trans hi1v.symm)
      cases past.pass with
      | other read notNs => simp only [read, bind_ok, notNs, ↓reduceIte, past.rest]
      | elsewhere read isNs octets target =>
        simp only [read, bind_ok, isNs, and_self, octets, target, Bool.false_eq_true, ↓reduceIte, past.rest]
      | target read isNs octets target cut =>
        simp only [read, bind_ok, isNs, and_self, octets, target, cut, Bool.false_eq_true, ↓reduceIte, past.rest]

/-- The effect of `Server::serves_cut`: its walk from row 0. -/
theorem serves_cut_effect (s : responder.Server M Z R B O S X) (z : Usize) (x : Slice U8) (a : Usize) (v : Bool) :
    responder.resolve.Server.serves_cut MI s z x a = ok v ↔ ServesCut MI s z x a 0#usize v :=
  scan_effect _ _ _ _ (fun i => responder.resolve.Server.serves_cut_loop MI s z x a i)
    (fun i v hi => serves_cut_step MI s z x a i v hi)
    (fun i hi => by
      rw [responder.resolve.Server.serves_cut_loop]
      simp [show ¬ i < s.records_len by simp only [UScalar.lt_equiv]; omega]) 0#usize v

end DnsEffect.Responder.Resolve
