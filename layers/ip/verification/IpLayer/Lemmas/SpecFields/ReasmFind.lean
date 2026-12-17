import IpLayer.Lemmas.Reassemble.ReasmOpenWf

/-! # Named view of `FindPost.found`

The active slot `reasm.Reassembly.find` finds for a key, with its table entry, by name, in the
order and with the text of `FindPost.found`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerReassemble

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The active slot `idx` that `find` returns for `key`, and the entry `q` it matches
(`FindPost.found`), by name. -/
structure FoundAt (cfg : HostConfig) (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) (key : reasm.Key)
    (ss : Slice reasm.Slot) (bs : Slice U8) (idx : Usize) (q : FictionetSpec.Ip.Host.Reassembly)
    (life : FictionetSpec.Ip.Host.Key → Nat := FictionetSpec.Ip.Host.timeout cfg) : Prop where
  idx_lt : idx.val < ss.val.length
  active : (ss.val[idx.val]'idx_lt).phase.isActive = true
  key_eq : (ss.val[idx.val]'idx_lt).key = key
  mem : (keyOf key, q) ∈ qr
  slot_matches : SlotMatches (life := life) cfg r.data_max.val bs idx.val (ss.val[idx.val]'idx_lt) (keyOf key) q

/-- `FindPost.found`, read by name. -/
theorem FindPost.found_at {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig} {life : FictionetSpec.Ip.Host.Key → Nat}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)} {key : reasm.Key}
    {ss : Slice reasm.Slot} {bs : Slice U8} {idx : Usize}
    (h : FindPost (life := life) mem cfg r qr key ss bs idx) (hlt : idx.val < r.count.val) :
    ∃ q, FoundAt (life := life) cfg r qr key ss bs idx q := by
  obtain ⟨x_idx_lt, q, x_active, x_key_eq, x_mem, x_slot_matches⟩ := h.found hlt
  exact ⟨q, { idx_lt := x_idx_lt, active := x_active, key_eq := x_key_eq, mem := x_mem,
              slot_matches := x_slot_matches }⟩

end IpLayerReassemble
