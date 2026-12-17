import StackProofs.Top.Glue.PollNativeRoutedRedirectInv
import IpLayer.Lemmas.V4.SlotFor4

/-! The times a host goes by when a fragment comes for an IPv4 reassembly: an open one keeps its
own, and one that opens takes the timeout set now. The table of reassemblies read by such times. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

/-- `next` are the times `times` at which the open reassemblies `qr` keep theirs, and a reassembly
of `k` that opens at the clock `t` takes the timeout set now. -/
structure IpTimes.Opens (times next : IpTimes) (qr : List (Key × Reassembly)) (k : Key) (t : Nat) : Prop where
  stored : next.stored = times.stored
  greatest : next.greatest = times.greatest
  kept : ∀ k0 r, (k0, r) ∈ qr → next.life k0 r.first = times.life k0 r.first
  fresh : (∀ r, (k, r) ∉ qr) → next.life k t = times.stored.val
  six : ∀ a b i first, next.life (.v6 a b i) first = times.life (.v6 a b i) first

/-- There are such times, whatever is open. -/
theorem IpTimes.opens_exists (times : IpTimes) (qr : List (Key × Reassembly)) (k : Key) (ipv4 : ∃ a b p i, k = .v4 a b p i) (t : Nat) :
    ∃ next, times.Opens next qr k t := by
  classical
  by_cases isOpen : ∃ r, (k, r) ∈ qr
  · exact ⟨times, rfl, rfl, fun _ _ _ => rfl, fun none_ => absurd isOpen (by simpa using none_), fun _ _ _ _ => rfl⟩
  · refine ⟨⟨times.stored, times.greatest, fun k0 first => if k0 = k then times.stored.val else times.life k0 first⟩,
      rfl, rfl, fun k0 r inside => ?_, fun _ => by simp, fun a b i first => ?_⟩
    · have other : k0 ≠ k := fun same => isOpen ⟨r, same ▸ inside⟩
      simp [other]
    · obtain ⟨_, _, _, _, rfl⟩ := ipv4
      simp

/-- The one open reassembly of a key has one time. -/
theorem _root_.IpLayerReassemble.ReasmInv.own_time {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig} {life : Key → Nat}
    {table : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {qr : List (Key × Reassembly)}
    (inv : ReasmInv (life := life) mem cfg table qr) (times : IpTimes) (k : Key) :
    ∃ limit : Nat, ∀ r, (k, r) ∈ qr → limit = times.life k r.first := by
  by_cases isOpen : ∃ r, (k, r) ∈ qr
  · obtain ⟨r, inside⟩ := isOpen
    exact ⟨times.life k r.first, fun other there => by rw [pairwise_unique_val inv.pairwise there inside]⟩
  · exact ⟨0, fun r inside => absurd ⟨r, inside⟩ isOpen⟩

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
  {s : StackDriven.IpState R MB} {q : Whole.State} {times next : IpTimes} {k : Key} {t : Nat}

theorem IpNativeRoutedInv.opens (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (opens : times.Opens next q.reasm k t) : IpNativeRoutedInv (times := next) c e4 e6 r4 r6 g4 g6 s q :=
  { inv with
    stored := by rw [opens.stored]; exact inv.stored
    within := ⟨by rw [opens.stored]; exact inv.within.least, by rw [opens.stored, opens.greatest]; exact inv.within.greatest,
      fun a b i first => (opens.six a b i first).trans (inv.within.life6 a b i first)⟩
    slots := by
      obtain ⟨cfg, life, own, table⟩ := inv.slots
      exact ⟨cfg, life, fun k0 r inside => (own k0 r inside).trans (opens.kept k0 r inside).symm, table⟩
    ident4Clock := by
      have clock := inv.ident4Clock
      unfold IpTimes.longestHold at clock ⊢
      rw [opens.greatest]; exact clock
    ident4Deadline := by
      have deadline := inv.ident4Deadline
      unfold IpTimes.longestHold at deadline ⊢
      rw [opens.greatest]; exact deadline }

/-- The open reassemblies, read for a host that accepts what `wide` does, where `k` goes by `limit`. -/
theorem IpNativeRoutedInv.table_at (inv : IpNativeRoutedInv (times := times) c e4 e6 r4 r6 g4 g6 s q)
    (wide : HostConfig) (k : Key) (limit : Nat) (here : ∀ r, (k, r) ∈ q.reasm → limit = times.life k r.first) :
    ∃ (cfg : HostConfig) (life : Key → Nat), life k = limit ∧
      (∀ k0 r, (k0, r) ∈ q.reasm → life k0 = times.life k0 r.first) ∧
      (∀ a, destined4 wide a = true → destined4 cfg a = true) ∧
      ReasmInv (life := life) (ipMem R MB) cfg s.reasm q.reasm := by
  classical
  obtain ⟨cfg, life, own, table⟩ := inv.slots
  have now_ (k0 : Key) (r : Reassembly) (inside : (k0, r) ∈ q.reasm) :
      Function.update life k limit k0 = times.life k0 r.first := by
    by_cases same : k0 = k
    · subst same; rw [Function.update_self]; exact here r inside
    · rw [Function.update_of_ne same]; exact own k0 r inside
  refine ⟨mergeReasmCfg cfg wide, Function.update life k limit, Function.update_self .., now_,
    destined4_mergeReasmCfg_right cfg wide, ?_⟩
  exact reasmInv_of_life (reasmInv_weaken_cfg (fun _ => rfl) (destined4_mergeReasmCfg_left cfg wide) table)
    (fun k0 r inside => (now_ k0 r inside).trans (own k0 r inside).symm) rfl

section Slot

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {cfg : HostConfig} {life : Key → Nat} {table : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {qr : List (Key × Reassembly)} {key : reasm.Key} {now timeout_ms : U64}

/-- The slot for an IPv4 fragment: an open reassembly is joined whatever timeout is set now, and a
new one opens with the timeout set now. -/
theorem v4_slot_for_own (inv : ReasmInv (life := life) mem cfg table qr) (canonical : KeyCanonical key)
    (holding : table.holding = table.count) (room : 0 < table.data_max.val)
    (opens : (∀ r, (keyOf key, r) ∉ qr) → life (keyOf key) = timeout_ms.val) :
    ∃ idx table', SlotFor4Post (life := life) mem cfg table qr key now timeout_ms idx table' := by
  obtain ⟨ss, bs, idx, found⟩ := reasm_find_spec mem cfg table qr key inv canonical
  by_cases inside : idx.val < table.count.val
  · obtain ⟨below, r, slot⟩ := found.found inside
    obtain ⟨at_, table', post⟩ := v4_slot_for_spec mem cfg table qr key now (ss.val[idx.val]'below).timeout_ms inv
      canonical holding room slot.slot_matches.timeoutEq.symm
    have same : v4.slot_for mem table key now timeout_ms =
        v4.slot_for mem table key now (ss.val[idx.val]'below).timeout_ms := by
      unfold v4.slot_for
      rw [found.ok_eq, bind_ok, bind_ok]
      simp only [show idx < table.count from inside, ↓reduceIte]
    exact ⟨at_, table', { run := same.trans post.run, idx_le := post.idx_le, count := post.count
                          data_max := post.data_max, holding := post.holding, no_slot := post.no_slot
                          slot := post.slot }⟩
  · have full : idx = table.count := UScalar.eq_of_val_eq (by have := found.le_count; omega)
    exact v4_slot_for_spec mem cfg table qr key now timeout_ms inv canonical holding room (opens (found.missing full))

end Slot

#print axioms IpNativeRoutedInv.opens
#print axioms v4_slot_for_own
#print axioms IpNativeRoutedInv.table_at

end StackGlue.Poll
