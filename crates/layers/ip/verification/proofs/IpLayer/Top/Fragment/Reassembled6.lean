import IpLayer.Lemmas.ExpireKey
import IpLayer.Lemmas.V6.Arrive.Keeps6
import IpLayer.Lemmas.V6.Reasm.Made6
import IpLayer.Lemmas.V6.Reasm.MadeFragment6
import IpLayer.Top.Fragment.Arrive6Shows
import IpLayer.Top.Fragment.Held6
import IpLayer.Top.Fragment.Unheld6

/-! # `v6.reassembled` over a host with any static routes

The last fragment has come, and slot `i` has the whole datagram `k`. IP holds the packet made from it, or the
reassembly ends, or the packet is a fragment itself and goes on as one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6 IpLayerReassemble IpLayerAcceptance.Runs IpLayerId4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64}

/-- `s` and `st` are as they were before the last fragment, and `p` is a packet to the same destination that the host
takes. The rules hold the finished reassembly `entry` of `k`. -/
theorem RoutedAt.reassembled6 (at_ : RoutedAt mem c₀ h s st) (again : callNow now = now) (clock : s.host.now = now)
    (aged : st.q.aged = now.val) {tables : HostConfig} {r' : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {i : Usize} {k : Key} {entry : Reassembly} {slots : Slice reasm.Slot} {octets : Slice U8}
    (next : Next6 mem tables s.reasm st.q.reasm r' (st.q.keep k entry))
    (stored : (k, entry) ∈ st.q.keep k entry)
    (rest_eq : (st.q.keep k entry).filter (fun e => decide (e.1 ≠ k)) = st.q.reasm.filter fun e => decide (e.1 ≠ k))
    (finished : Finished6 mem tables r' i k entry slots octets) {p : List UInt8} (long : 40 ≤ p.length)
    (keyed : ∀ source destination ident, k = .v6 source destination ident → destination6 p = destination)
    (addressed : Addressed6 (hostConfigTaking h.host (st.takenFor6 c₀ now p)) p) :
    (∃ a s' es st', v6.reassembled mem { s with reasm := r' } now i = ok ((a, none), s') ∧
      Last6 mem c₀ h now (st.takenFor6 c₀ now p)
        { st with q := { st.q with reasm := st.q.keep k entry, held := some k } } (hostIds s.host) a s' es st' ∧
      st' = { st with q := st'.q } ∧ st'.q.paths.routes = st.q.paths.routes ∧ st'.q.six = st.q.six ∧
      redirOf s'.host = redirOf s.host ∧ s'.host.now = now) ∨
    ∃ r_made r_free cast made header at_f,
      V6MadeFragment mem (hostConfigTaking h.host (st.takenFor6 c₀ now p)) { s with reasm := r' } now i k entry r_made
        r_free cast made header at_f ∧ destination6 (wire made.val) = destination6 p ∧
      RoutedAt mem c₀ h { s with reasm := r_free }
        { st with q := { st.q with reasm := st.q.reasm.filter fun e => decide (e.1 ≠ k) } } := by
  set address := st.takenFor6 c₀ now p
  set others := st.q.reasm.filter fun e => decide (e.1 ≠ k)
  set sty : IpEvolvedState := { st with q := { st.q with reasm := others } }
  have held : HeldAt k entry { st with q := { st.q with reasm := st.q.keep k entry, held := some k } } sty := {
    held := ⟨rfl, stored, rest_eq, at_.inv.heldNone⟩
    same := rfl
    fits := by
      have := IpLayerExpire.reasm_length_le next.inv
      rw [next.count] at this
      exact this.trans at_.inv.slotsFrozen.ge }
  have freed : ∀ {free r1}, r1.count = r'.count → r1.data_max = r'.data_max → r1.holding = r'.holding →
      FreeOtherPost mem tables r1 others i free → RoutedAt mem c₀ h { s with reasm := free } sty :=
    fun count data_max holding frees => at_.freed frees.inv List.filter_sublist
      (frees.count_eq.trans (count.trans next.count)) (frees.data_max_eq.trans (data_max.trans next.data_max))
      (frees.holding_eq.trans (by rw [holding, next.none_held, next.count, at_.inv.holdNone]))
  obtain ⟨six, slot, made, r1, ⟨long_, n, z, whole, over⟩ | ⟨into, packet⟩⟩ := next.toTable6.made stored finished
  · obtain ⟨free, frees⟩ := long_.frees
    have at1 := freed long_.count long_.data_max long_.holding (rest_eq ▸ frees)
    obtain ⟨es, st', last⟩ := held.dropped (p := p) (destination := ⟨addr6 (destination6 p)⟩) at1
      (.start at1) clock aged (natBytes_destination6 long).symm six (.inl ⟨n, z, whole, over⟩)
    exact .inl ⟨_, _, es, st', long_.long frees.ok_eq, last⟩
  -- The packet has the destination of the fragments, and the host takes it in as it took them.
  have there : destination6 (wire made.val) = destination6 p := by
    obtain ⟨source, destination, ident, key⟩ := six
    rw [packet.destination _ _ _ key, keyed _ _ _ key]
  have taken : ∀ entries, ({ st with q := { st.q with reasm := entries } } : IpEvolvedState).takenFor6 c₀ now
      (wire made.val) = address := fun _ => takenFor6_same rfl rfl rfl rfl there now
  have addressed : Addressed6 (hostConfigTaking h.host address) (wire made.val) := by
    unfold Addressed6 at addressed ⊢
    rw [there]
    exact ⟨addressed.1, addressed.2.1, packet.source.1, packet.source.2, addressed.2.2.2.2⟩
  obtain ⟨free, frees⟩ := into.frees
  have at1 := freed into.count into.data_max into.holding (rest_eq ▸ frees)
  obtain ⟨above, reads, -⟩ := v6_held_taking (c := h.config) (taken := address)
    (configOk_withTaken6 at_.inv.cfgOk takenFor6_unicast) rfl slot.cast made addressed
  cases above with
  | some above =>
    obtain ⟨kept, holds, unit, version⟩ := into.holds
    refine .inl ⟨.Held, _, [], _, into.held reads holds.ok_eq, .inr (.inr ⟨rfl, rfl, rfl, ?_, .refl _⟩),
      rfl, rfl, rfl, rfl, clock⟩
    have holds6 := at_.holds6 aged next.inv.pairwise stored rest_eq (rest_eq ▸ holds.held_inv)
      (holds.count_eq.trans (into.count.trans next.count))
      (holds.data_max_eq.trans (into.data_max.trans next.data_max)) version unit packet.completes packet.limit
      packet.short (by rw [taken]; exact addressed) reads
    rw [taken] at holds6
    exact holds6
  | none =>
  rw [← taken others] at addressed ⊢
  rcases held.unheld at1 again clock aged into packet frees.ok_eq reads addressed with
    ⟨_, run, es, st', last⟩ | ⟨_, _, fragment⟩
  · exact .inl ⟨_, _, es, st', run, last⟩
  · exact .inr ⟨_, _, _, _, _, _, fragment, there, at1⟩

end IpLayerTop
