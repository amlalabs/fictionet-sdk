import FictionetEngineDns.Groups.responder_rate_RateLimit_prefix_of_loop
import CoreProofs.Lemmas.Loop.For
import Library

/-! # `RateLimit::prefix_of`, the one place proofs read it

`prefix_of` masks a client's address to `ipv6_prefix_bits` (when `client.wide`)
or `ipv4_prefix_bits` (otherwise), folding over the 16 address bytes from an
all-zero array. `prefix_of_effect` states its run via `LoopFold`
(`loopFold_iff`). This file is the only one that unfolds
`responder.rate.RateLimit.prefix_of` or names
`responder.rate.RateLimit.prefix_of_loop`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns Loop

set_option autoImplicit false

namespace DnsEffect.Responder.Rate

/-- One byte of `prefix_of_loop`: full copy, masked partial byte, or zeroed
byte left untouched. -/
inductive PrefixStep (a : Array Std.U8 16#usize) (bits : Std.Usize) :
    Std.Usize → Array Std.U8 16#usize → Array Std.U8 16#usize → Prop
  /-- Byte `i` lies wholly within `bits`: copied verbatim from `a[i]`. -/
  | full {i first next : Std.Usize} {out out' : Array Std.U8 16#usize} {b : Std.U8}
      (mul : i * 8#usize = ok first)
      (add : first + 8#usize = ok next)
      (within : next ≤ bits)
      (read : Array.index_usize a i = ok b)
      (write : Array.update out i b = ok out') :
      PrefixStep a bits i out out'
  /-- Byte `i` straddles `bits`: top `bits - first` bits kept via mask. -/
  | partial_ {i first next kept : Std.Usize} {out out' : Array Std.U8 16#usize}
      {shifted : Std.U16} {b : Std.U8}
      (mul : i * 8#usize = ok first)
      (add : first + 8#usize = ok next)
      (not_full : ¬ next ≤ bits)
      (starts : first < bits)
      (sub : bits - first = ok kept)
      (shift : 65280#u16 >>> kept = ok shifted)
      (read : Array.index_usize a i = ok b)
      (write : Array.update out i (b &&& UScalar.cast .U8 shifted) = ok out') :
      PrefixStep a bits i out out'
  /-- Byte `i` lies at or past `bits`: left zeroed. -/
  | zero {i first next : Std.Usize} {out : Array Std.U8 16#usize}
      (mul : i * 8#usize = ok first)
      (add : first + 8#usize = ok next)
      (not_full : ¬ next ≤ bits)
      (past : ¬ first < bits) :
      PrefixStep a bits i out out

/-- The prefix bit-length selected by `prefix_of` for `client`. -/
def prefixBits (config : responder.rate.RateConfig) (client : Endpoint) : Std.Usize :=
  if client.wide then UScalar.cast .Usize config.ipv6_prefix_bits
  else UScalar.cast .Usize config.ipv4_prefix_bits

private theorem prefix_of_loop_iff (a : Array Std.U8 16#usize) (bits : Std.Usize)
    (start : Std.Usize) (out r : Array Std.U8 16#usize) :
    responder.rate.RateLimit.prefix_of_loop a bits out start = ok r ↔
      LoopFold 16#usize (PrefixStep a bits) start out r := by
  apply loopFold_iff (fun acc i => responder.rate.RateLimit.prefix_of_loop a bits acc i)
  · intro acc i r hge
    have hn : ¬ i < 16#usize := by scalar_tac
    conv_lhs => unfold responder.rate.RateLimit.prefix_of_loop
    simp only [hn, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro acc i i1 r hlt inc
    have hl : i < 16#usize := by scalar_tac
    conv_lhs => unfold responder.rate.RateLimit.prefix_of_loop
    simp only [hl, ↓reduceIte]
    constructor
    · intro h
      obtain ⟨first, hmul, h⟩ := Library.bind_ok_inv h
      obtain ⟨next, hadd, h⟩ := Library.bind_ok_inv h
      obtain ⟨acc', hout1, h⟩ := Library.bind_ok_inv h
      simp only [inc, bind_ok] at h
      by_cases hfull : next ≤ bits
      · simp only [hfull, ↓reduceIte] at hout1
        obtain ⟨b, hb, hupd⟩ := Library.bind_ok_inv hout1
        exact ⟨acc', .full hmul hadd hfull hb hupd, h⟩
      · simp only [hfull, ↓reduceIte] at hout1
        by_cases hpart : first < bits
        · simp only [hpart, ↓reduceIte] at hout1
          obtain ⟨kept, hsub, hout1⟩ := Library.bind_ok_inv hout1
          obtain ⟨shifted, hsh, hout1⟩ := Library.bind_ok_inv hout1
          simp only [lift, bind_ok] at hout1
          obtain ⟨b, hb, hout1⟩ := Library.bind_ok_inv hout1
          exact ⟨acc', .partial_ hmul hadd hfull hpart hsub hsh hb hout1, h⟩
        · simp only [hpart, ↓reduceIte] at hout1
          rw [← Library.ok_inj hout1] at h
          exact ⟨acc, .zero hmul hadd hfull hpart, h⟩
    · rintro ⟨acc', st, h⟩
      cases st with
      | full mul add within read write =>
        simp only [mul, add, bind_ok, within, ↓reduceIte, read, write, inc, h]
      | partial_ mul add not_full starts sub shift read write =>
        simp only [mul, add, bind_ok, not_full, ↓reduceIte, starts, sub, shift, lift, read, write,
          inc, h]
      | zero mul add not_full past =>
        simp only [mul, add, bind_ok, not_full, ↓reduceIte, past, inc, h]

/-- The effect lemma of `RateLimit::prefix_of`. -/
theorem prefix_of_effect {T : Type _}
    (asRef : core.convert.AsRef T (Slice responder.rate.Account))
    (asMut : core.convert.AsMut T (Slice responder.rate.Account))
    (self : responder.rate.RateLimit T) (client : Endpoint)
    (out : Array Std.U8 16#usize) :
    responder.rate.RateLimit.prefix_of asRef asMut self client = ok out ↔
      LoopFold 16#usize (PrefixStep client.addr (prefixBits self.config client))
        0#usize (Array.repeat 16#usize 0#u8) out := by
  unfold responder.rate.RateLimit.prefix_of prefixBits
  cases client.wide <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] <;>
    exact prefix_of_loop_iff client.addr _ 0#usize (Array.repeat 16#usize 0#u8) out

end DnsEffect.Responder.Rate
