import FictionetEngineDns
import DnsEngine.Effect.Responder.Resolve.Basic
import DnsEngine.Effect.Responder.Resolve.Add

/-! # `Server::negative`, the one place proofs read it

NXDOMAIN or NODATA from zone `z` (RFC 2308 3): the reply takes `rcode`, the
zone's SOA goes to the authority section, and its TTL there is the lesser of
the SOA's TTL and its MINIMUM (the last four octets of its RDATA, `be32`),
MINIMUM read as 0 when its top bit is set. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEffect.Responder.Resolve

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- MINIMUM as `negative` reads it: 0 when its top bit is set. -/
def clampOf (m : Std.U32) : Std.U32 := if m < 2147483648#u32 then m else 0#u32

/-- The TTL of a negative answer's SOA: the lesser of the SOA's TTL and its
clamped MINIMUM. -/
def soaTtl (ttl m : Std.U32) : Std.U32 := if ttl < clampOf m then ttl else clampOf m

theorem soaTtl_val (ttl m : Std.U32) :
    (soaTtl ttl m).val = min ttl.val (if m.val < 2147483648 then m.val else 0) := by
  unfold soaTtl clampOf
  by_cases h : m < 2147483648#u32
  · have h' : m.val < 2147483648 := by scalar_tac
    simp only [h, h', ↓reduceIte]
    split <;> scalar_tac
  · have h' : ¬ m.val < 2147483648 := by scalar_tac
    simp only [h, h', ↓reduceIte]
    split <;> scalar_tac

variable {M Z R B O S X : Type}

namespace Negative

/-- The zone's SOA: zone `z`'s row `zr`, the SOA row `row` and its MINIMUM
`minimum`, read from the last four octets of the RDATA. -/
inductive Soa (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X) (z : Usize) :
    responder.ZoneRow → responder.RecordRow → Std.U32 → Prop
  | mk {zr : responder.ZoneRow} {row : responder.RecordRow} {o : Slice U8} {i1 : Usize}
      {minimum : Std.U32}
      (zone : responder.store.Server.zone MI s z = ok zr)
      (read : responder.store.Server.record MI s zr.soa = ok row)
      (octets : responder.store.Server.octets MI s = ok o)
      (fits : row.data.val + row.data_len.val ≤ Usize.max)
      (last : i1.val + 4 = row.data.val + row.data_len.val)
      (readMinimum : responder.resolve.be32 o i1 = ok minimum) :
      Soa MI s z zr row minimum

/-- What a run of `negative` answered. -/
inductive Run (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z : Usize) (rcode : Std.U16) :
    core.result.Result Unit responder.resolve.Full → responder.Server M Z R B O S X →
      responder.write.Reply → Prop
  | full {zr : responder.ZoneRow} {row : responder.RecordRow} {minimum : Std.U32}
      {s1 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      (soa : Soa MI s z zr row minimum)
      (add : responder.resolve.Server.add MI s { reply with rcode := rcode } .Authority zr.soa .Own =
        ok (.Err (), s1, reply1)) :
      Run MI s reply z rcode (.Err ()) s1 reply1
  | added {zr : responder.ZoneRow} {row : responder.RecordRow} {minimum : Std.U32} {d n : Usize}
      {s1 s2 : responder.Server M Z R B O S X} {reply1 : responder.write.Reply}
      {r1 : fictionet_proto_dns.dns_message.Record} {b : Bool}
      (soa : Soa MI s z zr row minimum)
      (add : responder.resolve.Server.add MI s { reply with rcode := rcode } .Authority zr.soa .Own =
        ok (.Ok d, s1, reply1))
      (fits : reply1.answers.val + reply1.authorities.val ≤ Usize.max)
      (last : n.val + 1 = reply1.answers.val + reply1.authorities.val)
      (readRow : responder.write.Server.row MI s1 n = ok r1)
      (put : responder.write.Server.put MI s1 n { r1 with ttl := soaTtl row.ttl minimum } =
        ok (b, s2)) :
      Run MI s reply z rcode (.Ok ()) s2 reply1

private theorem clamp_ok (m : Std.U32) :
    (if m < 2147483648#u32 then ok m else ok 0#u32 : Result Std.U32) = ok (clampOf m) := by
  unfold clampOf; split <;> rfl

private theorem ttl_ok (ttl m : Std.U32) :
    (if ttl < clampOf m then ok ttl else ok (clampOf m) : Result Std.U32) = ok (soaTtl ttl m) := by
  unfold soaTtl; split <;> rfl

variable {MI : responder.Memory M Z R B O S X}

theorem of_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z : Usize}
    {rcode : Std.U16} {r : core.result.Result Unit responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (run : Run MI s reply z rcode r s' reply') :
    responder.resolve.Server.negative MI s reply z rcode = ok (r, s', reply') := by
  unfold responder.resolve.Server.negative
  cases run with
  | full soa add =>
    cases soa with
    | mk zone read octets fits last readMinimum =>
      obtain ⟨i, hi, hiv⟩ := add_fits _ _ fits
      simp only [zone, read, octets, bind_ok, hi]
      rw [sub_eq_of_val (by simpa using hiv.trans last.symm)]
      simp only [bind_ok, readMinimum, clamp_ok, ttl_ok, add, uncurry_apply_pair, branch_err,
        residual_err]
  | @added zr row minimum d n s1 s2 reply1 r1 b soa add fits last readRow put =>
    cases soa with
    | mk zone read octets fits0 last0 readMinimum =>
      obtain ⟨i, hi, hiv⟩ := add_fits _ _ fits0
      obtain ⟨i2, hi2, hi2v⟩ := add_fits _ _ fits
      simp only [zone, read, octets, bind_ok, hi]
      rw [sub_eq_of_val (by simpa using hiv.trans last0.symm)]
      simp only [bind_ok, readMinimum, clamp_ok, ttl_ok, add, uncurry_apply_pair, branch_ok, hi2]
      rw [sub_eq_of_val (by simpa using hi2v.trans last.symm)]
      simp only [bind_ok, readRow, put, uncurry_apply_pair]

theorem to_run {s : responder.Server M Z R B O S X} {reply : responder.write.Reply} {z : Usize}
    {rcode : Std.U16} {r : core.result.Result Unit responder.resolve.Full}
    {s' : responder.Server M Z R B O S X} {reply' : responder.write.Reply}
    (h : responder.resolve.Server.negative MI s reply z rcode = ok (r, s', reply')) :
    Run MI s reply z rcode r s' reply' := by
  unfold responder.resolve.Server.negative at h
  obtain ⟨zr, zone, h⟩ := bind_inv h
  obtain ⟨row, read, h⟩ := bind_inv h
  obtain ⟨o, octets, h⟩ := bind_inv h
  obtain ⟨i, hi, h⟩ := bind_inv h
  obtain ⟨i1, hi1, h⟩ := bind_inv h
  obtain ⟨minimum, readMinimum, h⟩ := bind_inv h
  simp only [clamp_ok, ttl_ok, bind_ok] at h
  have soa : Soa MI s z zr row minimum :=
    .mk zone read octets (by have := add_val hi; scalar_tac)
      (by have := add_val hi; have := sub_val hi1; simp at this; omega) readMinimum
  obtain ⟨ra, s1, reply1, hbind⟩ := bind_inv3 h
  have add := hbind.run; have h := hbind.rest
  simp only [uncurry_apply_pair] at h
  cases ra with
  | Err u =>
    cases u
    simp only [branch_err, bind_ok, residual_err] at h
    obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
    exact .full soa add
  | Ok d =>
    simp only [branch_ok, bind_ok] at h
    obtain ⟨i2, hi2, h⟩ := bind_inv h
    obtain ⟨n, hn, h⟩ := bind_inv h
    obtain ⟨r1, readRow, h⟩ := bind_inv h
    obtain ⟨⟨b, s2⟩, put, h⟩ := bind_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨rfl, rfl, rfl⟩ := triple_inj h
    exact .added soa add (by have := add_val hi2; scalar_tac)
      (by have := add_val hi2; have := sub_val hn; simp at this; omega) readRow put

end Negative

/-- The effect lemma of `negative`. -/
theorem negative_effect (MI : responder.Memory M Z R B O S X) (s : responder.Server M Z R B O S X)
    (reply : responder.write.Reply) (z : Usize) (rcode : Std.U16)
    (r : core.result.Result Unit responder.resolve.Full) (s' : responder.Server M Z R B O S X)
    (reply' : responder.write.Reply) :
    responder.resolve.Server.negative MI s reply z rcode = ok (r, s', reply') ↔
      Negative.Run MI s reply z rcode r s' reply' :=
  ⟨Negative.to_run, Negative.of_run⟩

end DnsEffect.Responder.Resolve
