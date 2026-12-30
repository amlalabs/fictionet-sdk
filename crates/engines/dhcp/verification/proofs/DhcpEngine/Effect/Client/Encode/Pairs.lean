import DhcpEngine.Effect.Client.Encode.Accept

/-! # The options of a client send, as (code, value) pairs

`pairsOf` lists the options `Send::start_encode` writes, in its order:
53, 61, 50, 54, 51, 55, 57, 60 and 56, each when the send carries it.
`encBytes_eq`: the options' octets are the pairs' instances.
`pairs_opts`: a code's value among the pairs is the value
`DhcpEngineSend.sendToMessage` gives it. `pairs_kind_ok`: under the checks
the builder makes (`Accepted`), every value is one its option may hold
(RFC 2132). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpRead DhcpDecode DhcpEncode DhcpWriter

namespace DhcpClientEncode

/-- The pair of option `c` holding `v`, none when there is no value. -/
def optPair (c : UInt8) : Option Dhcp.Bytes → List (UInt8 × Dhcp.Bytes)
  | none => []
  | some v => [(c, v)]

theorem optBytes_eq (c : UInt8) (o : Option Dhcp.Bytes) :
    optBytes c o = (optPair c o).flatMap (fun p => chunksBytes p.1 p.2) := by
  cases o <;> simp [optBytes, optPair]

theorem mem_optPair {c : UInt8} {o : Option Dhcp.Bytes} {p : UInt8 × Dhcp.Bytes}
    (h : p ∈ optPair c o) : ∃ v, o = some v ∧ p = (c, v) := by
  cases o with
  | none => simp [optPair] at h
  | some v => exact ⟨v, rfl, by simpa [optPair] using h⟩

/-- The value of option 57: the maximum message size, when the send carries
the extras. -/
def maxSizeValue (s : Send) (cfg : ClientConfig) : Option Dhcp.Bytes :=
  if s.extras then some (DhcpEngineSend.be16Bytes cfg.maximum_size) else none

/-- The value of option 60: the vendor class, when the send carries the
extras. -/
def vendorValue (s : Send) (cfg : ClientConfig) (vals : List U8) : Option Dhcp.Bytes :=
  if s.extras then cfg.vendor_class.map (fun sp =>
    DhcpEngineSend.specBytes (DhcpEngineSend.spanOctets vals sp)) else none

/-- The value of option 61. -/
def idValue (cfg : ClientConfig) (vals : List U8) : Option Dhcp.Bytes :=
  (DhcpEngineSend.clientIdOf cfg vals).map DhcpEngineSend.specBytes

/-- The value of option 51. -/
def leaseValue (s : Send) : Option Dhcp.Bytes :=
  s.lease_time.map (fun d => DhcpEngineSend.be32Bytes (DhcpEngineSend.durationToWord d))

/-- The options of a send, in the order `Send::start_encode` writes them. -/
def pairsOf (s : Send) (cfg : ClientConfig) (vals : List U8) : List (UInt8 × Dhcp.Bytes) :=
  optPair 53 (some [(DhcpEngineSend.sendTypeToMessageType s.kind).code]) ++
  (optPair 61 (idValue cfg vals) ++
  (optPair 50 (s.requested_ip.map fun a => DhcpEngineSend.specBytes a.octets.val) ++
  (optPair 54 (s.server_id.map fun a => DhcpEngineSend.specBytes a.octets.val) ++
  (optPair 51 (leaseValue s) ++
  (optPair 55 (prlValue s cfg vals) ++
  (optPair 57 (maxSizeValue s cfg) ++
  (optPair 60 (vendorValue s cfg vals) ++
  optPair 56 (DhcpEngineSend.diagnosticBytes s.diagnostic))))))))

/-- The options' octets are the pairs' instances. -/
theorem encBytes_eq (s : Send) (cfg : ClientConfig) (vals : List U8) :
    encBytes s cfg vals = (pairsOf s cfg vals).flatMap (fun p => chunksBytes p.1 p.2) := by
  simp only [encBytes, extrasBytes, pairsOf, optBytes_eq, List.flatMap_append, List.append_assoc,
    maxSizeValue, vendorValue, idValue, leaseValue]

/-- The codes a client send may carry, in the order it writes them. -/
def clientCodes : List UInt8 := [53, 61, 50, 54, 51, 55, 57, 60, 56]

theorem optPair_codes (c : UInt8) (o : Option Dhcp.Bytes) :
    ((optPair c o).map (·.1)).Sublist [c] := by
  cases o <;> simp [optPair]

theorem pairsOf_codes (s : Send) (cfg : ClientConfig) (vals : List U8) :
    ((pairsOf s cfg vals).map (·.1)).Sublist clientCodes := by
  simp only [pairsOf, List.map_append]
  exact (optPair_codes _ _).append ((optPair_codes _ _).append ((optPair_codes _ _).append
    ((optPair_codes _ _).append ((optPair_codes _ _).append ((optPair_codes _ _).append
    ((optPair_codes _ _).append ((optPair_codes _ _).append (optPair_codes _ _))))))))

theorem pairsOf_nodup (s : Send) (cfg : ClientConfig) (vals : List U8) :
    ((pairsOf s cfg vals).map (·.1)).Nodup :=
  List.Nodup.sublist (pairsOf_codes s cfg vals) (by decide)

theorem pairsOf_code_mem {s : Send} {cfg : ClientConfig} {vals : List U8}
    {p : UInt8 × Dhcp.Bytes} (hp : p ∈ pairsOf s cfg vals) : p.1 ∈ clientCodes :=
  (pairsOf_codes s cfg vals).subset (List.mem_map_of_mem hp)

theorem pairsOf_length (s : Send) (cfg : ClientConfig) (vals : List U8) :
    (pairsOf s cfg vals).length ≤ 9 := by
  have h := (pairsOf_codes s cfg vals).length_le
  simpa [clientCodes] using h

theorem clientCodes_ne {c : UInt8} (h : c ∈ clientCodes) :
    c ≠ 0 ∧ c ≠ 255 ∧ c ≠ 52 ∧ c ≠ 28 := by
  simp only [clientCodes, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ## A code's value among the pairs -/

theorem find_optPair (d c : UInt8) (o : Option Dhcp.Bytes) :
    ((optPair d o).find? (fun p => p.1 == c)).map (·.2) = if c = d then o else none := by
  cases o with
  | none => simp [optPair]
  | some v =>
    by_cases h : c = d
    · subst h; simp [optPair]
    · have h' : (d == c) = false := by simpa [beq_iff_eq] using Ne.symm h
      simp [optPair, h, h']

theorem find_optPair_append (d c : UInt8) (o : Option Dhcp.Bytes)
    (r : List (UInt8 × Dhcp.Bytes)) :
    ((optPair d o ++ r).find? (fun p => p.1 == c)).map (·.2) =
      (if c = d then o else none).or ((r.find? (fun p => p.1 == c)).map (·.2)) := by
  cases o with
  | none => simp [optPair]
  | some v =>
    by_cases h : c = d
    · subst h; simp [optPair]
    · have h' : (d == c) = false := by simpa [beq_iff_eq] using Ne.symm h
      simp [optPair, h, h']

/-- `c` is the code whose number is `n`. -/
theorem code_of_toNat {c : UInt8} {n : Nat} (hn : n < 256) (h : c.toNat = n) :
    c = UInt8.ofNat n :=
  UInt8.toNat_inj.mp (by rw [h]; simp only [UInt8.toNat_ofNat', Nat.reducePow]; omega)

/-- A code's value among the pairs is the value the spec message of the send
gives it. -/
theorem pairs_opts (s : Send) (cfg : ClientConfig) (vals : List U8) (c : UInt8) :
    ((pairsOf s cfg vals).find? (fun p => p.1 == c)).map (·.2) =
      (DhcpEngineSend.sendToMessage cfg vals s).opts c := by
  simp only [pairsOf, find_optPair_append, find_optPair]
  by_cases h53 : c.toNat = 53
  · rw [code_of_toNat (by decide) h53]
    simp [DhcpEngineSend.sendToMessage]
  by_cases h61 : c.toNat = 61
  · rw [code_of_toNat (by decide) h61]
    simp [DhcpEngineSend.sendToMessage, idValue]
  by_cases h50 : c.toNat = 50
  · rw [code_of_toNat (by decide) h50]
    simp [DhcpEngineSend.sendToMessage]
  by_cases h54 : c.toNat = 54
  · rw [code_of_toNat (by decide) h54]
    simp [DhcpEngineSend.sendToMessage]
  by_cases h51 : c.toNat = 51
  · rw [code_of_toNat (by decide) h51]
    simp [DhcpEngineSend.sendToMessage, leaseValue]
  by_cases h55 : c.toNat = 55
  · rw [code_of_toNat (by decide) h55]
    simp only [DhcpEngineSend.sendToMessage, prlValue]
    cases s.prl <;> simp
  by_cases h57 : c.toNat = 57
  · rw [code_of_toNat (by decide) h57]
    simp [DhcpEngineSend.sendToMessage, maxSizeValue]
  by_cases h60 : c.toNat = 60
  · rw [code_of_toNat (by decide) h60]
    simp [DhcpEngineSend.sendToMessage, vendorValue]
  by_cases h56 : c.toNat = 56
  · rw [code_of_toNat (by decide) h56]
    simp [DhcpEngineSend.sendToMessage]
  have hne : ∀ n : Nat, n < 256 → c.toNat ≠ n → c ≠ UInt8.ofNat n := by
    intro n hn hcn hc
    apply hcn
    rw [hc]; simp only [UInt8.toNat_ofNat', Nat.reducePow]; omega
  have e53 := hne 53 (by decide) h53
  have e61 := hne 61 (by decide) h61
  have e50 := hne 50 (by decide) h50
  have e54 := hne 54 (by decide) h54
  have e51 := hne 51 (by decide) h51
  have e55 := hne 55 (by decide) h55
  have e57 := hne 57 (by decide) h57
  have e60 := hne 60 (by decide) h60
  have e56 := hne 56 (by decide) h56
  simp only [UInt8.reduceOfNat] at e53 e61 e50 e54 e51 e55 e57 e60 e56
  simp only [e53, e61, e50, e54, e51, e55, e57, e60, e56, ↓reduceIte, Option.none_or]
  simp only [DhcpEngineSend.sendToMessage]

/-! ## Every value is one its option may hold -/

/-- The value `v` of option `c` is one its kind accepts (RFC 2132). -/
def ValueOk (c : UInt8) (v : Dhcp.Bytes) : Prop :=
  ∃ k, Dhcp.kindOf c = some k ∧ (k.decode v).isSome = true

theorem specOctet_ne {x : U8} {n : Nat} (hn : n < 256) (h : x.val ≠ n) :
    DhcpEngineSend.specOctet x ≠ UInt8.ofNat n := by
  intro he
  apply h
  have h1 := congrArg UInt8.toNat he
  rw [DhcpEngineSend.specOctet_toNat] at h1
  simp only [UInt8.toNat_ofNat', Nat.reducePow] at h1
  omega

/-- A request list of option codes, none of them pad or end, of at least
one code (RFC 2132 section 9.8). -/
theorem codes_ok (l : List U8) (hne : l ≠ []) (hc : ∀ c ∈ l, c ≠ 0#u8 ∧ c ≠ 255#u8) :
    ValueOk 55 (DhcpEngineSend.specBytes l) := by
  refine ⟨.codes, rfl, ?_⟩
  have hlen : 1 ≤ (DhcpEngineSend.specBytes l).length := by
    cases l with
    | nil => exact absurd rfl hne
    | cons _ _ => simp [DhcpEngineSend.specBytes]
  have hall : (DhcpEngineSend.specBytes l).all (fun x => x != 0 && x != 255) = true := by
    rw [List.all_eq_true]
    intro x hx
    simp only [DhcpEngineSend.specBytes, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨h0, h255⟩ := hc y hy
    have a := specOctet_ne (n := 0) (by decide) (fun hv => h0 (UScalar.eq_of_val_eq (by
      rw [hv]; rfl)))
    have b := specOctet_ne (n := 255) (by decide) (fun hv => h255 (UScalar.eq_of_val_eq (by
      rw [hv]; rfl)))
    simp only [UInt8.reduceOfNat] at a b
    simp [a, b]
  simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen, hall]

theorem be16Bytes_word (x : U16) :
    (Dhcp.be16 (Dhcp.byteAt (DhcpEngineSend.be16Bytes x) 0)
      (Dhcp.byteAt (DhcpEngineSend.be16Bytes x) 1)).toNat = x.val := by
  have hx : x.val < 65536 := by scalar_tac
  have hv : ∀ a : UInt8, (⟨a.toBitVec⟩ : U8).val = a.toNat := fun _ => rfl
  simp only [DhcpEngineSend.be16Bytes, Dhcp.byteAt, Dhcp.be16, List.getD_cons_zero,
    List.getD_cons_succ, List.map_cons, List.map_nil, Wire.beNat, List.foldl_cons, List.foldl_nil,
    hv, UInt8.toNat_ofNat', UInt16.toNat_ofNat', Nat.reducePow]
  omega

/-- The client identifier holds at least two octets (RFC 2132 section
9.14). -/
theorem id_value_length {cfg : ClientConfig} {vals : List U8} (hacc : Accepted cfg vals)
    {v : Dhcp.Bytes} (hv : idValue cfg vals = some v) : 2 ≤ v.length := by
  unfold idValue DhcpEngineSend.clientIdOf at hv
  cases hc : cfg.client_id with
  | Absent => simp [hc] at hv
  | Hardware =>
    simp only [hc, Option.map_some, Option.some.injEq] at hv
    subst hv
    have h1 := hacc.id_hardware hc
    have h16 := hacc.hlen
    have hch : cfg.chaddr.val.length = 16 := cfg.chaddr.property
    have h2 : (DhcpEngineSend.hwOf cfg).length = cfg.hlen.val := by
      simp only [DhcpEngineSend.hwOf, List.length_take, hch]; omega
    simp only [DhcpEngineSend.specBytes, List.length_map, List.length_cons, h2]
    omega
  | Octets sp =>
    simp only [hc, Option.map_some, Option.some.injEq] at hv
    subst hv
    obtain ⟨h2, hin⟩ := hacc.id_octets sp hc
    simp only [DhcpEngineSend.specBytes, List.length_map, spanOctets_length vals sp hin]
    exact h2

/-- Every value of a send's options is one its option may hold (RFC 2132),
under the checks the builder makes. -/
theorem pairs_kind_ok (s : Send) (cfg : ClientConfig) (vals : List U8) (hacc : Accepted cfg vals) :
    ∀ p ∈ pairsOf s cfg vals, ValueOk p.1 p.2 := by
  intro p hp
  simp only [pairsOf, List.mem_append] at hp
  rcases hp with h | h | h | h | h | h | h | h | h <;> obtain ⟨v, hv, rfl⟩ := mem_optPair h
  · obtain rfl := Option.some.inj hv
    refine ⟨.messageType, rfl, ?_⟩
    cases s.kind <;> decide
  · refine ⟨.clientId, rfl, ?_⟩
    have hlen : 2 ≤ v.length := id_value_length hacc hv
    simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hlen]
  · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hv
    exact ⟨.addr, rfl, by simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, DhcpEngineSend.specBytes]⟩
  · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hv
    exact ⟨.addr, rfl, by simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, DhcpEngineSend.specBytes]⟩
  · obtain ⟨a, -, rfl⟩ := Option.map_eq_some_iff.mp hv
    exact ⟨.duration, rfl,
      by simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, DhcpEngineSend.be32Bytes]⟩
  · unfold prlValue at hv
    cases hpr : s.prl with
    | Omitted => simp [hpr] at hv
    | Configured =>
      simp only [hpr] at hv
      obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp hv
      obtain ⟨-, hc, hf⟩ := hacc.prl sp hsp
      exact codes_ok _ (fun h => hf (by rw [h]; rfl)) hc
    | Filtered =>
      simp only [hpr] at hv
      obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp hv
      obtain ⟨-, hc, hf⟩ := hacc.prl sp hsp
      exact codes_ok _ hf (fun c hcm => hc c (List.mem_of_mem_filter hcm))
  · unfold maxSizeValue at hv
    cases hx : s.extras
    · simp [hx] at hv
    · simp only [hx, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      refine ⟨.u16Min 576, rfl, ?_⟩
      have hl : (DhcpEngineSend.be16Bytes cfg.maximum_size).length = 2 := rfl
      have hw := be16Bytes_word cfg.maximum_size
      have hm := hacc.maximum_size
      simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hl, hw, hm]
  · unfold vendorValue at hv
    cases hx : s.extras
    · simp [hx] at hv
    · simp only [hx, ↓reduceIte] at hv
      obtain ⟨sp, hsp, rfl⟩ := Option.map_eq_some_iff.mp hv
      obtain ⟨hin, hne⟩ := hacc.vendor sp hsp
      refine ⟨.opaque 1, rfl, ?_⟩
      have hl : 1 ≤ (DhcpEngineSend.specBytes (DhcpEngineSend.spanOctets vals sp)).length := by
        simp only [DhcpEngineSend.specBytes, List.length_map, spanOctets_length vals sp hin]
        omega
      simp [Dhcp.Kind.decode, Dhcp.Kind.lengthOk, hl]
  · cases hd : s.diagnostic <;> simp only [hd, DhcpEngineSend.diagnosticBytes] at hv
    · simp at hv
    · obtain rfl := Option.some.inj hv
      exact ⟨.text true, rfl, by decide⟩
    · obtain rfl := Option.some.inj hv
      exact ⟨.text true, rfl, by decide⟩

end DhcpClientEncode
