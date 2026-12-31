import Http1Engine.PublicReturns
import Http1Engine.Effect.Returns.Field
import Http1Engine.Effect.Returns.Octets
import Http1Engine.Effect.Http1.RetryOfferValues
import Http1Engine.Effect.Http1.RetryTrailerWriter
import Http1Engine.Effect.Http1.RetryCountedFields

open Aeneas Aeneas.Std Result fictionet_engine_http1

set_option autoImplicit false

namespace Http1EngineReturns

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

variable (s : Http1 B H K C HEAD LINES PENDING USER WIRE)

open Http1EngineRuns
open Http1EngineLengthBody (ok_eq_ok bind_eq_ok uadd_ok usub_ok usize_saturating_sub_val)
local notation "Engine" => Http1 B H K C HEAD LINES PENDING USER WIRE

variable {s} {next : Http1 B H K C HEAD LINES PENDING USER WIRE}
open Http1EnginePorts Http1EngineRules

open Http1EnginePorts.Offer

private theorem values_loop {pos : Nat → Nat}
    (rows : ∀ k, k < s.decoder.fields.val → ∃ row, s.decoder.rows.list.val[k]? = some row ∧
      pos k + width row + 1 ≤ pos (k+1))
    (limit : pos s.decoder.fields.val ≤ Usize.max)
    {octets} (bytes : Http1.octets aR aM cB hH kK cC s = ok octets)
    (key : Slice U8) (v : alloc.vec.Vec U8) (found : Bool) (i : Usize)
    (bound : used v found ≤ pos i.val) :
    Returns (rules.Http1.request_field_values_loop0 aR aM cB hH kK cC s key v found i) := by
  have stop : ∀ k, k ≤ s.decoder.fields.val → pos k ≤ Usize.max := by
    intro k le
    induction le using Nat.decreasingInduction with
    | self => exact limit
    | of_succ k lt ih =>
      obtain ⟨_, _, span⟩ := rows k lt
      omega
  generalize distance : s.decoder.fields.val - i.val = n
  induction n generalizing v found i with
  | zero =>
    have past : ¬ i.val < s.decoder.fields.val := by omega
    rw [rules.Http1.request_field_values_loop0.eq_1]
    simp [Returns, fictionet_proto_http1.http1.decoder.Decoder.impl.fields, past]
  | succ n ih =>
    have before : i.val < s.decoder.fields.val := by omega
    obtain ⟨k, add, inc⟩ := Loop.loopIndex_next i s.decoder.fields before
    obtain ⟨row, read, span⟩ := rows i.val before
    have more := stop (i.val+1) before
    obtain ⟨o, get⟩ := read_field s.decoder i
    rw [rules.Http1.request_field_values_loop0.eq_1]
    simp only [fictionet_proto_http1.http1.decoder.Decoder.impl.fields, bind_ok,
      (UScalar.lt_equiv _ _).mpr before, ↓reduceIte, add, get]
    cases o with
    | none => exact ih v found k (by rw [inc]; omega) (by omega)
    | some field =>
      obtain ⟨nm, label⟩ := part_returns octets field.name.start field.name.end
      obtain ⟨matchKey, compare⟩ := CountedFields.same nm key
      simp only [bytes, bind_ok, label, compare]
      split
      case isFalse => exact ih v found k (by rw [inc]; omega) (by omega)
      have sep : Returns (if found then v.push 44#u8 else ok v) := by
        split
        · have fit : v.val.length < Usize.max := by unfold used at bound; omega
          obtain ⟨_, push, _⟩ := Library.ok_of_spec (alloc.vec.Vec.push_spec v 44#u8 fit)
          exact ⟨_, push⟩
        exact ⟨_, rfl⟩
      obtain ⟨withComma, inserted⟩ := sep
      have length := comma inserted
      obtain ⟨value, take⟩ := part_returns octets field.value.start field.value.end
      have size := valueSize (s := s) read get take
      obtain ⟨out, copied, _⟩ := copy_value value withComma (by omega) true
      simp only [↓reduceIte] at copied
      have after := copy copied
      simp at after
      simp only [inserted, take, copied, bind_ok]
      exact ih out true k (by simp only [used, inc, ↓reduceIte]; omega) (by omega)

theorem field_values_returns (packed : Packed s.decoder.rows.list.val s.decoder.fields.val HEAD.val)
    (read : ∀ b, Returns (aR.as_ref b)) (key : Slice U8) :
    Returns (rules.Http1.request_field_values aR aM cB hH kK cC s key) := by
  obtain ⟨pos, bound, rows⟩ := packed
  obtain ⟨_, bytes⟩ := octets_returns aR aM cB hH kK cC s read
  obtain ⟨⟨v, found⟩, run⟩ := values_loop aR aM cB hH kK cC rows (by scalar_tac) bytes key
    (alloc.vec.Vec.new U8) false 0#usize (by simp [used, alloc.vec.Vec.new])
  unfold rules.Http1.request_field_values
  rw [run, bind_ok]
  cases found <;> exact ⟨_, rfl⟩

theorem received_request_returns
    (packed : Packed s.decoder.rows.list.val s.decoder.fields.val HEAD.val)
    (read : ∀ b, Returns (aR.as_ref b)) :
    Returns (rules.Http1.received_request aR aM cB hH kK cC s) := by
  obtain ⟨bytes, octets⟩ := octets_returns aR aM cB hH kK cC s read
  obtain ⟨method, part⟩ := part_returns bytes s.decoder.request.method.start s.decoder.request.method.end
  obtain ⟨_, copied, _⟩ := append_offer_empty method (by simp)
  obtain ⟨_, te⟩ := field_values_returns aR aM cB hH kK cC packed read requestTeName
  obtain ⟨_, upgrade⟩ := field_values_returns aR aM cB hH kK cC packed read requestUpgradeName
  unfold requestTeName at te
  unfold requestUpgradeName at upgrade
  unfold rules.Http1.received_request
  simp only [decoder_request_head_eq, octets, part, copied, bind_ok, lift, te, upgrade]
  exact ⟨_, rfl⟩

end Http1EngineReturns
