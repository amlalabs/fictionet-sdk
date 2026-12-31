module
public import CoreProofs.Lemmas.Loop.For
public import Http1Engine.Effect.Proto.DecoderHead
import all FictionetEngineHttp1.Groups.rules_Http1_received_request
import all FictionetEngineHttp1.Groups.rules_append_offer_loop
import all FictionetEngineHttp1.Groups.rules_Http1_request_field_values_loop0_loop0
import all FictionetProtoHttp1.Groups.http1_decoder_Decoder_request_head
@[expose] public section

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

/-- The two byte-copy loops differ only in where the output starts.
Each push has room even if the last byte fills the vector. -/
theorem copy_value (method : Slice U8) (initial : alloc.vec.Vec U8)
    (fits : initial.val.length + method.val.length ≤ Usize.max) (field : Bool) :
    ∃ result, (if field then rules.Http1.request_field_values_loop0_loop0
      else rules.append_offer_loop) initial method 0#usize = ok result ∧
      result.val = initial.val ++ method.val := by
  let copyLoop := if field then rules.Http1.request_field_values_loop0_loop0 else rules.append_offer_loop
  have copy (n : Nat) (out : alloc.vec.Vec U8) (i : Usize)
      (distance : method.val.length - i.val = n)
      (budget : out.val.length + n ≤ Usize.max) :
      ∃ result, copyLoop out method i = ok result ∧
        result.val = out.val ++ method.val.drop i.val := by
    induction n generalizing out i with
    | zero =>
      have done : ¬ i.val < method.val.length := by omega
      exact ⟨out, by
        unfold copyLoop
        split
        · rw [rules.Http1.request_field_values_loop0_loop0.eq_1]; simp [Slice.len, done]
        · rw [rules.append_offer_loop.eq_1]; simp [Slice.len, done],
        by simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt done)]⟩
    | succ n ih =>
      have inside : i.val < method.val.length := by omega
      let byte := method.val[i.val]
      obtain ⟨next, nextEq, nextVal⟩ :=
        Loop.loopIndex_next i (Slice.len method) (by simpa [Slice.len] using inside)
      obtain ⟨out', push, vals⟩ := Library.ok_of_spec (alloc.vec.Vec.push_spec out byte (by omega))
      have outLen : out'.val.length = out.val.length + 1 := by rw [vals]; simp
      obtain ⟨result, loop, all⟩ := ih out' next (by omega) (by omega)
      refine ⟨result, ?_, by
        rw [all, vals, nextVal, List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ]⟩
      cases field <;> simp only [copyLoop, Bool.false_eq_true, ↓reduceIte] at loop ⊢
      all_goals
        first | rw [rules.append_offer_loop.eq_1] | rw [rules.Http1.request_field_values_loop0_loop0.eq_1]
        simp [Slice.len, inside, core.slice.Slice.get, core.slice.index.Usize.get,
          Slice.getElem?_Usize_eq, nextEq]
        rw [push, bind_ok, loop]
  exact copy method.val.length initial 0#usize (by simp) fits

theorem append_offer_empty (method : Slice U8) (limit : method.val.length ≤ Usize.max) :
    ∃ result, rules.append_offer (alloc.vec.Vec.new U8) method = ok result ∧
      result.val = method.val := by
  have fits : (alloc.vec.Vec.new U8).val.length + method.val.length ≤ Usize.max := by
    change 0 + method.val.length ≤ Usize.max
    exact (Nat.zero_add _).le.trans limit
  unfold rules.append_offer
  simpa [alloc.vec.Vec.is_empty, alloc.vec.Vec.new] using
    copy_value method (alloc.vec.Vec.new U8) fits false

def requestTeName : Slice U8 := Array.to_slice (Array.make 2#usize [116#u8, 101#u8])

def requestUpgradeName : Slice U8 :=
  Array.to_slice (Array.make 7#usize [117#u8, 112#u8, 103#u8, 114#u8, 97#u8, 100#u8, 101#u8])

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- The row keeps the version that the decoder read. -/
theorem received_request_version {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {request}
    (run : rules.Http1.received_request aR aM cB hH kK cC s = ok request) :
    request.version = s.decoder.request.version := by
  simp only [rules.Http1.received_request,
    fictionet_proto_http1.http1.decoder.Decoder.request_head, Http1EngineLengthBody.bind_eq_ok] at run
  grind only [ok.injEq]

/-- The row keeps the method that the decoder read. -/
theorem received_request_method {s : Http1 B H K C HEAD LINES PENDING USER WIRE} {request bytes method}
    (run : rules.Http1.received_request aR aM cB hH kK cC s = ok request)
    (octets : Http1.octets aR aM cB hH kK cC s = ok bytes)
    (part : fields.part bytes s.decoder.request.method.start s.decoder.request.method.end = ok method) :
    alloc.vec.Vec.deref request.method = method := by
  obtain ⟨kept, copied, same⟩ := append_offer_empty method (by simp)
  simp only [rules.Http1.received_request, decoder_request_head_eq, octets, part, copied, bind_ok,
    Http1EngineLengthBody.bind_eq_ok] at run
  have same : alloc.vec.Vec.deref kept = method := Slice.ext _ _ (by simpa [alloc.vec.Vec.deref] using same)
  grind only [ok.injEq]

/-- The native read of the request metadata succeeds when its method is
readable and its two optional field queries return no offer. -/
theorem received_request_no_offers
    (s : Http1 B H K C HEAD LINES PENDING USER WIRE) (bytes method : Slice U8)
    (octets : Http1.octets aR aM cB hH kK cC s = ok bytes)
    (part : fields.part bytes s.decoder.request.method.start s.decoder.request.method.end = ok method)
    (methodFits : method.val.length < Usize.max)
    (te : rules.Http1.request_field_values aR aM cB hH kK cC s requestTeName = ok none)
    (upgrade : rules.Http1.request_field_values aR aM cB hH kK cC s requestUpgradeName = ok none) :
    ∃ request, rules.Http1.received_request aR aM cB hH kK cC s = ok request := by
  obtain ⟨_, copied, _⟩ := append_offer_empty method methodFits.le
  unfold requestTeName at te
  unfold requestUpgradeName at upgrade
  unfold rules.Http1.received_request
  simp only [decoder_request_head_eq, octets, part, copied, bind_ok, lift]
  rw [te, bind_ok, upgrade, bind_ok]
  exact ⟨_, rfl⟩

end Http1EngineRuns
