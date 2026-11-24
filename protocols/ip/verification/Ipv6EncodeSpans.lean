import Ipv6EncodeSend
import Ipv6EncodeBytes

/-! # Spans in the encoder's input do not change what the proofs see

`ipv6::encode` takes its headers as `ip.Extension` values, each with a span of
the caller's buffer `backing`. The spec-level reasoning works with lists of
headers paired with their data. This file shows the two agree:

* `erase`, `eraseAll`: the headers with their spans set to the empty span, and
  the theorems that say every quantity the proofs use ignores spans;
* `headers_of_chain`: every list of shaped headers with data can be given to
  the encoder as headers with spans and one backing buffer, whose `pairs` is
  the list up to spans. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_ip FictionetSpec.Ip

set_option autoImplicit false

namespace Ipv6EncodeSpans

open Ipv6EncodeDefs Ipv6EncodeSend

/-- The octets of translated bytes, as the spec reads them. -/
local notation "wire" l => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

/-- A header with its span set to the empty span at zero. -/
def erase : ip.Extension → ip.Extension
  | .HopByHop nh _ => .HopByHop nh ⟨0#usize, 0#usize⟩
  | .DestinationOptions nh _ => .DestinationOptions nh ⟨0#usize, 0#usize⟩
  | .Routing nh rt sl _ => .Routing nh rt sl ⟨0#usize, 0#usize⟩
  | .Fragment nh o m i => .Fragment nh o m i
  | .Authentication nh s q _ => .Authentication nh s q ⟨0#usize, 0#usize⟩

/-- Spans erased from a list of headers with data. -/
def eraseAll (hs : List (ip.Extension × Bytes)) : List (ip.Extension × Bytes) :=
  hs.map fun x => (erase x.1, x.2)

/-- The header `h` with its span set to `s`; a Fragment header keeps none. -/
def withSpan : ip.Extension → fictionet_codec.parse.Span → ip.Extension
  | .HopByHop nh _, s => .HopByHop nh s
  | .DestinationOptions nh _, s => .DestinationOptions nh s
  | .Routing nh rt sl _, s => .Routing nh rt sl s
  | .Fragment nh o m i, _ => .Fragment nh o m i
  | .Authentication nh a q _, s => .Authentication nh a q s

/-- A `usize` holding `n` (exactly `n` when `n` fits a `u32`). -/
def usz (n : Nat) : Usize :=
  UScalar.ofNatCore (n % 2 ^ UScalarTy.Usize.numBits) (Nat.mod_lt _ (by positivity))

theorem usz_val (n : Nat) (h : n ≤ 4294967295) : (usz n).val = n := by
  unfold usz
  rw [UScalar.ofNatCore_val_eq]
  apply Nat.mod_eq_of_lt
  have hb : 32 ≤ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.Usize_numBits_eq, e] <;>
      omega
  have h32 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by norm_num) hb
  have e32 : (2 : Nat) ^ 32 = 4294967296 := by norm_num
  omega

/-- The octets of translated bytes back as `U8`s. -/
def toU8 (u : UInt8) : U8 := ⟨u.toBitVec⟩

theorem wire_toU8 (B : Bytes) : (wire (B.map toU8)) = B := by
  have hid : (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) ∘ toU8 = id := rfl
  rw [List.map_map, hid, List.map_id]

theorem erase_withSpan (h : ip.Extension) (s : fictionet_codec.parse.Span) :
    erase (withSpan h s) = erase h := by
  cases h <;> rfl

theorem eraseAll_cons (h : ip.Extension) (d : Bytes) (rest : List (ip.Extension × Bytes)) :
    eraseAll ((h, d) :: rest) = (erase h, d) :: eraseAll rest := rfl

theorem eraseAll_isEmpty (rest : List (ip.Extension × Bytes)) :
    (eraseAll rest).isEmpty = rest.isEmpty := by
  cases rest <;> rfl

theorem kindOf_erase (h : ip.Extension) : kindOf (erase h) = kindOf h := by
  cases h <;> rfl

theorem namesOf_erase (h : ip.Extension) : namesOf (erase h) = namesOf h := by
  cases h <;> rfl

theorem headerOctets_erase (h : ip.Extension) (d : Bytes) :
    headerOctets (erase h) d = headerOctets h d := by
  cases h <;> rfl

theorem shaped_erase_one (h : ip.Extension) (d : Bytes) : Shaped (erase h) d ↔ Shaped h d := by
  cases h <;> exact Iff.rfl

theorem entryOf_erase (cfg : Ipv6Config) (base pos : Nat) (h : ip.Extension) (d : Bytes) :
    entryOf cfg base pos (erase h) d = entryOf cfg base pos h d := by
  cases h <;> rfl

theorem hdrSeen_erase (cfg : Ipv6Config) (field payload pos : Nat) (first last : Bool)
    (h : ip.Extension) (d body : Bytes) (s : ipv6.Seen) :
    hdrSeen cfg field payload pos first last (erase h) d body s =
      hdrSeen cfg field payload pos first last h d body s := by
  cases h <;> rfl

theorem chainOctets_erase (hs : List (ip.Extension × Bytes)) :
    chainOctets (eraseAll hs) = chainOctets hs := by
  induction hs with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    simp only [eraseAll_cons, chainOctets, headerOctets_erase, ih]

theorem linked_erase (nh : Nat) (hs : List (ip.Extension × Bytes)) :
    Linked nh (eraseAll hs) ↔ Linked nh hs := by
  induction hs generalizing nh with
  | nil => simp [eraseAll, Linked]
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    simp only [eraseAll_cons, Linked, kindOf_erase, namesOf_erase, ih]

theorem after_erase (nh : Nat) (hs : List (ip.Extension × Bytes)) :
    after nh (eraseAll hs) = after nh hs := by
  induction hs generalizing nh with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    simp only [eraseAll_cons, after, namesOf_erase, ih]

theorem shaped_erase (hs : List (ip.Extension × Bytes)) :
    (∀ x ∈ eraseAll hs, Shaped x.1 x.2) ↔ (∀ x ∈ hs, Shaped x.1 x.2) := by
  induction hs with
  | nil => simp [eraseAll]
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    simp only [eraseAll_cons, List.mem_cons, forall_eq_or_imp, ih, shaped_erase_one]

theorem entries_erase (cfg : Ipv6Config) (base pos : Nat) (hs : List (ip.Extension × Bytes)) :
    entries cfg base pos (eraseAll hs) = entries cfg base pos hs := by
  induction hs generalizing pos with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    simp only [eraseAll_cons, entries, entryOf_erase, headerOctets_erase, ih]

theorem hdrsSeen_erase (cfg : Ipv6Config) (field payload : Nat) (body : Bytes) (pos : Nat)
    (first : Bool) (s : ipv6.Seen) (hs : List (ip.Extension × Bytes)) :
    hdrsSeen cfg field payload body pos first s (eraseAll hs) = hdrsSeen cfg field payload body pos first s hs := by
  induction hs generalizing pos first s with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    simp only [eraseAll_cons, hdrsSeen, hdrSeen_erase, eraseAll_isEmpty, headerOctets_erase, ih]

theorem sendable_erase (cfg : Ipv6Config) (field payload nh : Nat) (hs : List (ip.Extension × Bytes))
    (body : Bytes) :
    Sendable cfg field payload nh (eraseAll hs) body ↔ Sendable cfg field payload nh hs body := by
  simp only [Sendable, hdrsSeen_erase, after_erase]

/-! ## Building headers with spans over one backing buffer -/

/-- The data of a chain, one header after another. -/
def concatData : List (ip.Extension × Bytes) → Bytes
  | [] => []
  | (_, d) :: rest => d ++ concatData rest

/-- The headers of the chain `hs`, the first at offset `o` of the backing buffer:
each header's span is the octets its data takes there. -/
def mkHeaders : Nat → List (ip.Extension × Bytes) → List ip.Extension
  | _, [] => []
  | o, (h, d) :: rest =>
    withSpan h ⟨usz o, usz (o + d.length)⟩ :: mkHeaders (o + d.length) rest

theorem spanOf_mid (P d S : Bytes) (h : P.length + d.length ≤ 4294967295) :
    spanOf ⟨usz P.length, usz (P.length + d.length)⟩ (P ++ d ++ S) = d := by
  show ((P ++ d ++ S).take (usz (P.length + d.length)).val).drop (usz P.length).val = d
  rw [usz_val (P.length + d.length) h, usz_val P.length (by omega)]
  have e1 : (P ++ d ++ S).take (P.length + d.length) = P ++ d := List.take_left' (by simp)
  have e2 : (P ++ d).drop P.length = d := List.drop_left' (by simp)
  rw [e1, e2]

/-- A header with data `d` at offset `P.length` of `P ++ d ++ S`: the header's span
picks `d`, the header fits, and erasing its span leaves the header. -/
theorem head_spec (h : ip.Extension) (d P S : Bytes) (hsh : Shaped h d)
    (hfit : P.length + d.length ≤ 4294967295) :
    erase (withSpan h ⟨usz P.length, usz (P.length + d.length)⟩) = erase h ∧
    spanOf (spanOfHeader (withSpan h ⟨usz P.length, usz (P.length + d.length)⟩)) (P ++ d ++ S) = d ∧
    HeaderFits (withSpan h ⟨usz P.length, usz (P.length + d.length)⟩) (P ++ d ++ S) := by
  have hv1 : (usz P.length).val = P.length := usz_val P.length (by omega)
  have hv2 : (usz (P.length + d.length)).val = P.length + d.length := usz_val _ hfit
  cases h with
  | HopByHop nh sp =>
    refine ⟨erase_withSpan _ _, spanOf_mid P d S hfit, ?_⟩
    unfold HeaderFits
    simp only [withSpan, spanOfHeader, hv1, hv2, spanOf_mid P d S hfit, List.length_append]
    exact ⟨by omega, by omega, hsh⟩
  | DestinationOptions nh sp =>
    refine ⟨erase_withSpan _ _, spanOf_mid P d S hfit, ?_⟩
    unfold HeaderFits
    simp only [withSpan, spanOfHeader, hv1, hv2, spanOf_mid P d S hfit, List.length_append]
    exact ⟨by omega, by omega, hsh⟩
  | Routing nh rt sl sp =>
    refine ⟨erase_withSpan _ _, spanOf_mid P d S hfit, ?_⟩
    unfold HeaderFits
    simp only [withSpan, spanOfHeader, hv1, hv2, spanOf_mid P d S hfit, List.length_append]
    exact ⟨by omega, by omega, hsh⟩
  | Fragment nh o m i =>
    have hd : d = [] := hsh.2
    subst hd
    refine ⟨erase_withSpan _ _, rfl, ?_⟩
    unfold HeaderFits
    exact ⟨Nat.le_refl _, Nat.zero_le _, ⟨hsh.1, rfl⟩⟩
  | Authentication nh a q sp =>
    exact (show False from hsh).elim

theorem mk_spec (hs : List (ip.Extension × Bytes)) :
    (∀ x ∈ hs, Shaped x.1 x.2) → ∀ (o : Nat) (P S : Bytes), P.length = o →
      o + (concatData hs).length ≤ 4294967295 →
      eraseAll (pairs (mkHeaders o hs) (P ++ concatData hs ++ S)) = eraseAll hs ∧
      ∀ h ∈ mkHeaders o hs, HeaderFits h (P ++ concatData hs ++ S) := by
  induction hs with
  | nil =>
    intro _ o P S _ _
    simp [mkHeaders, pairs, eraseAll, concatData]
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    intro hshape o P S hP hbound
    subst hP
    have hsh : Shaped h d := hshape (h, d) (by simp)
    have hshape' : ∀ x ∈ rest, Shaped x.1 x.2 := fun x hx => hshape x (by simp [hx])
    have hlen : (concatData ((h, d) :: rest)).length = d.length + (concatData rest).length := by
      simp [concatData]
    have hB : P ++ concatData ((h, d) :: rest) ++ S = P ++ d ++ (concatData rest ++ S) := by
      simp [concatData, List.append_assoc]
    have hA : (P ++ d) ++ concatData rest ++ S = P ++ d ++ (concatData rest ++ S) := by
      simp [List.append_assoc]
    obtain ⟨he, hd, hf⟩ := head_spec h d P (concatData rest ++ S) hsh (by omega)
    obtain ⟨ihE, ihF⟩ := ih hshape' (P.length + d.length) (P ++ d) S (by simp) (by omega)
    rw [hA] at ihE ihF
    rw [hB]
    refine ⟨?_, ?_⟩
    · have hpair : pairs (withSpan h ⟨usz P.length, usz (P.length + d.length)⟩ ::
          mkHeaders (P.length + d.length) rest) (P ++ d ++ (concatData rest ++ S)) =
          (withSpan h ⟨usz P.length, usz (P.length + d.length)⟩,
            spanOf (spanOfHeader (withSpan h ⟨usz P.length, usz (P.length + d.length)⟩))
              (P ++ d ++ (concatData rest ++ S))) ::
          pairs (mkHeaders (P.length + d.length) rest) (P ++ d ++ (concatData rest ++ S)) := rfl
      show eraseAll (pairs (withSpan h ⟨usz P.length, usz (P.length + d.length)⟩ ::
          mkHeaders (P.length + d.length) rest) (P ++ d ++ (concatData rest ++ S))) =
        eraseAll ((h, d) :: rest)
      rw [hpair, eraseAll_cons, eraseAll_cons, he, hd, ihE]
    · intro x hx
      simp only [mkHeaders, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hf
      · exact ihF x hx

/-- The data of a chain of shaped headers is no longer than the chain. -/
theorem concatData_length (hs : List (ip.Extension × Bytes)) :
    (∀ x ∈ hs, Shaped x.1 x.2) → (concatData hs).length ≤ (chainOctets hs).length := by
  induction hs with
  | nil => intro _; simp [concatData, chainOctets]
  | cons x rest ih =>
    obtain ⟨h, d⟩ := x
    intro hshape
    have hsh : Shaped h d := hshape (h, d) (by simp)
    have hr := ih (fun x hx => hshape x (by simp [hx]))
    have hl := Ipv6EncodeBytes.headerOctets_length h d hsh
    simp only [concatData, chainOctets, List.length_append]
    omega

/-- Every list of shaped headers with data can be given to the encoder: headers with
spans over one backing buffer, whose `pairs` is the list up to spans. -/
theorem headers_of_chain (hs : List (ip.Extension × Bytes)) (hshape : ∀ x ∈ hs, Shaped x.1 x.2)
    (hsmall : (chainOctets hs).length ≤ 4294967295) :
    ∃ (headers : List ip.Extension) (backing : List U8),
      eraseAll (pairs headers (wire backing)) = eraseAll hs ∧
      (∀ h ∈ headers, HeaderFits h (wire backing)) ∧
      backing.length ≤ (chainOctets hs).length := by
  have hl := concatData_length hs hshape
  refine ⟨mkHeaders 0 hs, (concatData hs).map toU8, ?_⟩
  rw [wire_toU8]
  obtain ⟨h1, h2⟩ := mk_spec hs hshape 0 [] [] rfl (by omega)
  simp only [List.nil_append, List.append_nil] at h1 h2
  exact ⟨h1, h2, by simp only [List.length_map]; omega⟩

#print axioms Ipv6EncodeSpans.chainOctets_erase
#print axioms Ipv6EncodeSpans.linked_erase
#print axioms Ipv6EncodeSpans.after_erase
#print axioms Ipv6EncodeSpans.shaped_erase
#print axioms Ipv6EncodeSpans.entries_erase
#print axioms Ipv6EncodeSpans.hdrsSeen_erase
#print axioms Ipv6EncodeSpans.sendable_erase
#print axioms Ipv6EncodeSpans.headers_of_chain

end Ipv6EncodeSpans
