import IpLayer.Lemmas.V6.Arrive.V6GatherCarriedResult
import IpLayer.Lemmas.V6.Arrive.V6GatherMoves
import IpLayer.Lemmas.V6.Arrive.V6NestedGather
import IpLayer.Lemmas.V6.Reasm.V6ReassembledStatic

/-! # A reassembly that ends in a fragment of another, at a host with fewer reassemblies -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- What becomes of a finished reassembly that ends in a fragment of another: what `v6.gather` does with that fragment,
at a host with fewer than `n` reassemblies. -/
theorem V6ReassembledNested.settles
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {live : Prop}
    {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {now : U64} {i : Usize} {k : Key} {entry : Reassembly}
    {r r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cast : fictionet_interface_packets.LinkCast}
    {made : Slice U8} {h : fictionet_proto_ip.ipv6.Packet} {at_f : Usize} {n : Nat}
    (nested : V6ReassembledNested mem c e4 e6 g4 g6 s q now i k entry r r1 cast made h at_f)
    (smaller : GathersBelow mem c e4 e6 g4 g6 live n) (stored : (k, entry) ∈ q.reasm) (inv : IpInv mem c e4 e6 g4 g6 s q)
    (fewer : (q.reasm.filter (fun e => decide (e.1 ≠ k))).length < n)
    (table : ReasmV6Carried (hostOf c e4 e6 g4 g6) live (q.reasm.filter (fun e => decide (e.1 ≠ k))))
    (unfinished : ∀ e ∈ q.reasm.filter (fun e => decide (e.1 ≠ k)), ¬ ∃ n z, Finished e.2 n z)
    (clock : s.host.now = now) (now_lt : now.val < U64.max) {before : Whole.State} (sent : q.sent4 = before.sent4) :
    ∃ a s', v6.completed mem s now i = ok (a, s') ∧ s'.host.now = now ∧
      Settles6 mem c e4 e6 g4 g6 now.val (ReasmV6Carried (hostOf c e4 e6 g4 g6) live)
        (V6HeldCarried mem c e4 e6 g4 g6 live) before { q with held := some k } a s' := by
  have props := decode_fragment_props c e4 e6 g4 g6 made h at_f nested.decoded nested.tail
  obtain ⟨a, s', ran, s1, q0, pre, arrival⟩ := smaller { s with reasm := r1 }
    { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) } fewer nested.inv table unfinished now now.val
    (by dsimp only; rw [clock, Nat.max_self]) now_lt cast made h at_f nested.decoded nested.tail nested.long
    nested.version nested.addressed nested.source nested.destination
  have at_now : s'.host.now = now := by
    have moves := (IpLayerMoves.v6_gather_moves nested.inv.memLaws ran).1.host
    have low := moves.clock
    have high := moves.late
    dsimp only at low high
    rw [clock] at low high
    exact UScalar.eq_of_val_eq (by omega)
  have still : WithHeld k entry { q with held := some k }
      { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)) } := ⟨rfl, stored, rfl, inv.heldNone⟩
  refine ⟨a, s', nested.completed c nested.inv.memLaws clock ran, at_now, ?_⟩
  rcases arrival.body with ⟨rfl, rfl, step⟩ | ⟨-, -, -, -, step⟩ | taken
  · rcases (step_recv6_facts step).recv with ⟨silent, no_echo, why⟩ | ⟨-, -, large⟩
    · exact nested.completes.settles_dropped still arrival.pre_ok.runs arrival.pre_ok.expiries silent no_echo why
        (arrival.sent4_eq.trans sent) arrival.inv arrival.table
    · have small := props.payload_le
      unfold limit6 payloadLength6 at large
      omega
  · obtain ⟨_, facts⟩ := step_drop_full6_facts step
    have full := facts.full
    rw [IpLayerExpire.expiries_slots arrival.pre_ok.runs arrival.pre_ok.expiries] at full
    have slots := inv.slotsFrozen
    have room := IpLayerExpire.reasm_length_le inv.reasm
    have less : (q.reasm.filter (fun e => decide (e.1 ≠ k))).length < q.reasm.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨_, stored, by simp⟩
    have most := List.Subperm.length_le (List.subperm_of_subset
      (arrival.inv.reasm.pairwise.imp fun apart same => apart (congrArg Prod.fst same)) arrival.pre_ok.reasm_sub)
    dsimp only at full most
    omega
  · obtain ⟨q1, step, settled⟩ := taken.next
    exact nested.completes.settles still arrival.pre_ok.runs arrival.pre_ok.expiries step (arrival.sent4_eq.trans sent)
      settled

end IpLayerV6
