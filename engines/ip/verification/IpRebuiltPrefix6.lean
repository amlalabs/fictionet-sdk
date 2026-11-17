import IpReassembly6
import IpReassemblyPrefix6

namespace IpSpec.Interface

open FictionetSpec.Ip

theorem zero6of_header_length (cfg : Config) (p : Bytes) (limit fp field : Nat) (lm : Bool)
    (inside : fp ≤ p.length) : (zero6of cfg p limit fp field lm).header.length = fp := by
  simp only [zero6of, List.length_set, List.length_take]
  omega

/-- Rebuilding changes only ECN, Payload Length and the Next Header field
that named the removed Fragment header. -/
theorem rebuild_prefix_bytes6 (cfg : Config) (p out : Bytes) (limit fp field code : Nat) (lm : Bool)
    (long : 40 ≤ fp) (inside : fp ≤ p.length) :
    PrefixBytes6 p (rebuildEcn6 (zero6of cfg p limit fp field lm) out code) fp field := by
  have length := zero6of_header_length cfg p limit fp field lm inside
  intro i before n1 n4 n5 nf
  rw [Reassembly6.rebuild_split _ out code (by omega),
    Reassembly6.byteAt_append _ _ i (by simp only [List.length_set, length]; omega),
    Reassembly6.byteAt_set_ne _ 1 i _ (Ne.symm n1),
    Reassembly6.byteAt_set_ne _ 5 i _ (Ne.symm n5),
    Reassembly6.byteAt_set_ne _ 4 i _ (Ne.symm n4)]
  simp only [zero6of, Reassembly6.byteAt_set_ne _ field i _ (Ne.symm nf),
    Reassembly6.byteAt_take p i fp before]

theorem rebuild_next_field6 (cfg : Config) (p out : Bytes) (limit fp field code : Nat) (lm : Bool)
    (long : 40 ≤ fp) (inside : fp ≤ p.length) (low : 6 ≤ field) (before : field < fp) :
    byteAt (rebuildEcn6 (zero6of cfg p limit fp field lm) out code) field = fragNext p fp := by
  have length := zero6of_header_length cfg p limit fp field lm inside
  rw [Reassembly6.rebuild_split _ out code (by omega),
    Reassembly6.byteAt_append _ _ field (by simp only [List.length_set, length]; omega),
    Reassembly6.byteAt_set_ne _ 1 field _ (by omega),
    Reassembly6.byteAt_set_ne _ 5 field _ (by omega),
    Reassembly6.byteAt_set_ne _ 4 field _ (by omega)]
  change byteAt ((p.take fp).set field (UInt8.ofNat (fragNext p fp))) field = fragNext p fp
  rw [Reassembly6.byteAt_set_self (p.take fp) field _ (by simp only [List.length_take]; omega)]
  simp only [UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Reassembly6.byteAt_lt p fp)

theorem rebuild_version6 (cfg : Config) (p out : Bytes) (limit fp field code : Nat) (lm : Bool)
    (long : 40 ≤ fp) (inside : fp ≤ p.length) (low : 6 ≤ field) :
    v6Version (rebuildEcn6 (zero6of cfg p limit fp field lm) out code) = v6Version p := by
  exact congrArg (fun n => n / 16)
    ((rebuild_prefix_bytes6 cfg p out limit fp field code lm long inside) 0
      (by omega) (by omega) (by omega) (by omega) (by omega)).symm

theorem rebuild_base_payload6 (cfg : Config) (p out : Bytes) (limit fp field code : Nat) (lm : Bool)
    (long : 40 ≤ fp) (inside : fp ≤ p.length)
    (small : fp - 40 + out.length ≤ 65535) :
    v6PayloadLength (rebuildEcn6 (zero6of cfg p limit fp field lm) out code) =
      fp - 40 + out.length := by
  have length := zero6of_header_length cfg p limit fp field lm inside
  rw [Reassembly6.rebuild_split _ out code (by omega)]
  simp only [v6PayloadLength, be16_eq]
  rw [Reassembly6.byteAt_append _ _ 4 (by simp only [List.length_set, length]; omega),
    Reassembly6.byteAt_append _ _ 5 (by simp only [List.length_set, length]; omega),
    Reassembly6.byteAt_set_ne _ 1 4 _ (by omega),
    Reassembly6.byteAt_set_ne _ 1 5 _ (by omega),
    Reassembly6.byteAt_set_ne _ 5 4 _ (by omega),
    Reassembly6.byteAt_set_self _ 4 _ (by rw [length]; omega),
    Reassembly6.byteAt_set_self _ 5 _ (by simp only [List.length_set, length]; omega)]
  simp only [length, UInt8.toNat_ofNat']
  omega

theorem rebuild_payload6 (cfg : Config) (p out : Bytes) (limit fp field code : Nat) (lm : Bool)
    (long : 40 ≤ fp) (inside : fp ≤ p.length) (small : fp - 40 + out.length ≤ 65535) :
    payloadLength6 (rebuildEcn6 (zero6of cfg p limit fp field lm) out code) =
      fp - 40 + out.length := by
  let q := rebuildEcn6 (zero6of cfg p limit fp field lm) out code
  have length : q.length = fp + out.length := by
    rw [Reassembly6.rebuildEcn6_length, zero6of_header_length cfg p limit fp field lm inside]
  have base : v6PayloadLength q = fp - 40 + out.length :=
    rebuild_base_payload6 cfg p out limit fp field code lm long inside small
  change payloadLength6 q = fp - 40 + out.length
  unfold payloadLength6 v6PacketPayloadLength
  by_cases empty : v6PayloadLength q = 0
  · have qlength : q.length = 40 := by omega
    have missing : v6JumboField q = none := by
      unfold v6JumboField
      rw [ite_eq_right (by rw [qlength]; omega)]
    rw [ite_eq_left empty, missing]
    simp only [Option.map_none, Option.getD_none]
    omega
  · rw [ite_eq_right empty, base]

theorem rebuild_wellFormed6 (cfg : Config) (p out : Bytes) (limit fp field code : Nat) (lm : Bool)
    (long : 40 ≤ fp) (inside : fp ≤ p.length) (low : 6 ≤ field)
    (version : v6Version p = 6) (small : fp - 40 + out.length ≤ 65535) :
    WellFormed6 (rebuildEcn6 (zero6of cfg p limit fp field lm) out code) := by
  have length := Reassembly6.rebuildEcn6_length (zero6of cfg p limit fp field lm) out code
  rw [zero6of_header_length cfg p limit fp field lm inside] at length
  refine ⟨by omega, (rebuild_version6 cfg p out limit fp field code lm long inside low).trans version, ?_⟩
  rw [rebuild_payload6 cfg p out limit fp field code lm long inside small]
  omega

#print axioms rebuild_prefix_bytes6
#print axioms rebuild_next_field6
#print axioms rebuild_version6
#print axioms rebuild_base_payload6
#print axioms rebuild_payload6
#print axioms rebuild_wellFormed6

end IpSpec.Interface
