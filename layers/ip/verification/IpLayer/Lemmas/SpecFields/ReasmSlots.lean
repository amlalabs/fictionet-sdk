import IpLayer.Lemmas.Reassemble.AllMarkedLoop

/-! # Named views of the reassembly table's facts

`reasm_expired_spec` with the slot index in range (`ExpiredAt`), and a fragment of a gathering
slot's entry (`FragmentOk`, from `SlotGathering.fragments_ok`). Each view is a structure with
one named field per conjunct, in the same order and with the same text, and the theorems
between them; proofs read the facts by name. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerReassemble

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- `ExpiredPost` with the slot index in range, as `reasm_expired_spec` gives it, by name. -/
structure ExpiredAt (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (now : U64) (ss : Slice reasm.Slot) (bs : Slice U8) (b : Bool)
    (life : FictionetSpec.Ip.Host.Key → Nat := FictionetSpec.Ip.Host.timeout cfg) : Prop where
  idx_lt : idx.val < ss.val.length
  post : ExpiredPost (life := life) mem cfg r qr idx now ss bs b (ss.val[idx.val]'idx_lt)

/-- `reasm_expired_spec`, read by name. -/
theorem reasm_expired_at
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig) {life : FictionetSpec.Ip.Host.Key → Nat}
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (idx : Usize) (now : U64)
    (hinv : ReasmInv (life := life) mem cfg r qr) (hidx : idx.val < r.count.val) :
    ∃ (ss : Slice reasm.Slot) (bs : Slice U8) (b : Bool), ExpiredAt (life := life) mem cfg r qr idx now ss bs b := by
  obtain ⟨ss, bs, h, b, post⟩ := reasm_expired_spec mem cfg r qr idx now hinv hidx
  exact ⟨ss, bs, b, { idx_lt := h, post := post }⟩

/-- A fragment `f` of a gathering slot's entry (`SlotGathering.fragments_ok`), by name. -/
structure FragmentOk (dataMax : Nat) (q : FictionetSpec.Ip.Host.Reassembly) (f : Fragment) : Prop where
  aligned : Aligned f
  start_aligned : f.start % 8 = 0
  finish_le : f.finish ≤ dataMax
  ecn_lt : f.ecn < 4
  last_eq : f.more = false → q.last = some f.finish

/-- `SlotGathering.fragments_ok`, read by name. -/
theorem SlotGathering.fragment_ok {destined : List UInt8 → Bool} {dataMax : Nat} {bs : Slice U8} {i : Nat}
    {sl : reasm.Slot} {q : FictionetSpec.Ip.Host.Reassembly}
    (h : SlotGathering destined dataMax bs i sl q) {f : Fragment} (hf : f ∈ q.fragments) :
    FragmentOk dataMax q f := by
  obtain ⟨x_aligned, x_start_aligned, x_finish_le, x_ecn_lt, x_last_eq⟩ := h.fragments_ok f hf
  exact { aligned := x_aligned, start_aligned := x_start_aligned, finish_le := x_finish_le,
          ecn_lt := x_ecn_lt, last_eq := x_last_eq }

theorem FragmentOk.spec {dataMax : Nat} {q : FictionetSpec.Ip.Host.Reassembly} {f : Fragment}
    (h : FragmentOk dataMax q f) :
    Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ dataMax ∧ f.ecn < 4 ∧
      (f.more = false → q.last = some f.finish) :=
  ⟨h.aligned, h.start_aligned, h.finish_le, h.ecn_lt, h.last_eq⟩

end IpLayerReassemble
