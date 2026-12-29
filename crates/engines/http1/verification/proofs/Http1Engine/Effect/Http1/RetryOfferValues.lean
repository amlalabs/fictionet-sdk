import Http1Engine.Effect.Http1.RetryOfferCopy
import Http1Engine.Effect.Http1.RetryOffers
import Http1Engine.Effect.Http1.ReceivedRequest

open Aeneas Aeneas.Std Result fictionet_proto_http1 fictionet_engine_http1
open Http1EngineLengthBody (bind_eq_ok ok_eq_ok)
open Http1EngineRuns

set_option autoImplicit false

namespace Http1EnginePorts.Offer

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : http1.send.Knowledge K) (cC : Clock C)

local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s next : Http1 B H K C HEAD LINES PENDING USER WIRE}

/-- Reserve one byte for the comma before the next matching field. -/
private def used (v : alloc.vec.Vec U8) (found : Bool) : Nat :=
  v.val.length + if found then 1 else 0

private theorem comma {v w : alloc.vec.Vec U8} {found : Bool}
    (run : (if found then v.push 44#u8 else ok v) = ok w) :
    w.val.length = used v found := by
  cases found
  · cases ok_eq_ok.mp run; simp [used]
  exact push run

private theorem values {key v w found result i} {pos : Nat → Nat}
    (rows : ∀ k, k < s.decoder.fields.val → ∃ row, s.decoder.rows.val[k]? = some row ∧
      pos k + width row + 1 ≤ pos (k+1))
    (run : rules.Http1.request_field_values_loop0 aR aM cB hH kK cC s key v found i = ok (w, result))
    (inside : i.val ≤ s.decoder.fields.val) (bound : used v found ≤ pos i.val) :
    used w result ≤ pos s.decoder.fields.val := by
  generalize distance : s.decoder.fields.val - i.val = n
  induction n generalizing v found i with
  | zero =>
    have eq : s.decoder.fields.val = i.val := by omega
    rw [rules.Http1.request_field_values_loop0.eq_1] at run
    simp [http1.decoder.Decoder.impl.fields, eq] at run
    obtain ⟨rfl, rfl⟩ := run
    exact eq.symm ▸ bound
  | succ n ih =>
    have before : i.val < s.decoder.fields.val := by omega
    obtain ⟨k, add, inc⟩ := Loop.loopIndex_next i s.decoder.fields before
    obtain ⟨row, read, span⟩ := rows i.val before
    rw [rules.Http1.request_field_values_loop0.eq_1] at run
    simp only [http1.decoder.Decoder.impl.fields, bind_ok, (UScalar.lt_equiv _ _).mpr before,
      ↓reduceIte, add] at run
    obtain ⟨o, get, run⟩ := bind_eq_ok.mp run
    cases o with
    | none => exact ih run (by omega) (by rw [inc]; omega) (by omega)
    | some field =>
      iterate 3 obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
      split at run
      · obtain ⟨u, sep, run⟩ := bind_eq_ok.mp run
        obtain ⟨bytes, take, run⟩ := bind_eq_ok.mp run
        obtain ⟨out, copied, run⟩ := bind_eq_ok.mp run
        have := valueSize read get take
        have := comma sep
        have size := copy copied
        simp at size
        apply ih run (by omega) _ (by omega)
        simp [inc, used]
        omega
      exact ih run (by omega) (by rw [inc]; omega) (by omega)

theorem joined {key offer} (packed : Packed s.decoder.rows.val s.decoder.fields.val HEAD.val)
    (run : rules.Http1.request_field_values aR aM cB hH kK cC s key = ok (some offer)) :
    offer.val.length < HEAD.val := by
  obtain ⟨pos, stop, rows⟩ := packed
  unfold rules.Http1.request_field_values at run
  obtain ⟨p, read, run⟩ := bind_eq_ok.mp run
  obtain ⟨v, found⟩ := p
  cases found
  · cases ok_eq_ok.mp run
  cases Option.some.inj (ok_eq_ok.mp run)
  have size := values aR aM cB hH kK cC rows read (by simp) (by simp [used, alloc.vec.Vec.new])
  exact (show offer.val.length + 1 ≤ _ from size).trans stop

theorem received {req} (packed : Packed s.decoder.rows.val s.decoder.fields.val HEAD.val)
    (run : rules.Http1.received_request aR aM cB hH kK cC s = ok req) : OfferFits HEAD req := by
  simp only [rules.Http1.received_request, lift, bind_ok] at run
  iterate 5 obtain ⟨_, _, run⟩ := bind_eq_ok.mp run
  obtain ⟨upgrade, read, run⟩ := bind_eq_ok.mp run
  cases ok_eq_ok.mp run
  intro offer saved
  change upgrade = some offer at saved
  subst upgrade
  exact joined aR aM cB hH kK cC packed read

end Http1EnginePorts.Offer
