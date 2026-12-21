import IpLayer.Lemmas.Reassemble.AnyMarkedLoop
import IpLayer.Lemmas.Runs
import IpLayer.Lemmas.Send.Ipv4BuiltOfWrite
import IpLayer.Lemmas.V6.EndSlot
import IpLayer.Lemmas.V6.Reasm.ReasmNotAccOfDecodeErr
import IpLayer.Lemmas.Wire

/-! The IPv6 gathering proof relates an arrived fragment to its entry and placement. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- Relates the gathered fragment to the corresponding reassembly table entry. -/
theorem v6_gather_entry_update
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e4 : List Cidr4)
      (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (s_o : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q_o : State) (live : Prop)
      (now : U64) (t : ℕ) (cast : fictionet_interface_packets.LinkCast) (p : Slice U8) (h : fictionet_proto_ip.ipv6.Packet)
      (at_f : Usize) (heff_val : ↑(if now > s_o.host.now then now else s_o.host.now) = t) (key : reasm.Key)
      (hkey_eq : keyOf key = Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f))
      (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : State) (pre : List Ev)
      (hexp :
        IpLayerV6.ExpireKey6CarriedPost mem c e4 e6 g4 g6 s_o q_o live key
          (if now > s_o.host.now then now else s_o.host.now) s q pre)
      (hinv : IpInv mem c e4 e6 g4 g6 s q) (qr0 : List (Key × Reassembly))
      (hqr0_cases :
        (qr0 = q.reasm ∧ ∃ q_1, (keyOf key, q_1) ∈ q.reasm ∧ q_1.abandoned = false) ∨
          (∀ (q_1 : Reassembly), (keyOf key, q_1) ∉ q.reasm) ∧
            qr0 =
              q.reasm ++
                [(keyOf key,
                    { first := ↑(if now > s_o.host.now then now else s_o.host.now),
                      deadline := ↑(if now > s_o.host.now then now else s_o.host.now) +
                        timeout (hostOf c e4 e6 g4 g6) (keyOf key),
                      fragments := [], last := none, zero := none, abandoned := false })])
      (q_base : Reassembly) (hmem0 : (keyOf key, q_base) ∈ qr0)
      (hq_nab : q_base.abandoned = false) :
      let k := Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f);
      let g := piece6 (wire ↑p) (limit6 (wire ↑p)) ↑at_f;
      let z0 :=
        zeroIf6 (hostOf c e4 e6 g4 g6) (wire ↑p) (limit6 (wire ↑p)) (↑at_f) (↑h.field)
          (cast != fictionet_interface_packets.LinkCast.Unicast) g;
      let hasOv := ∃ h0 ∈ q_base.fragments, Overlap g h0;
      let r_new : Reassembly :=
        { q_base with
          fragments := q_base.fragments ++ [g],
          last := if g.more = true then q_base.last else some g.finish,
          zero :=
            match q_base.zero with
            | some z' => some z'
            | none => z0 };
      let r_next :=
        if hasOv then
          { q_base with abandoned := true }
        else r_new;
      (∀ (r0 : Reassembly), (k, r0) ∉ q.reasm) ∧
          r_next =
            { first := t, deadline := t + timeout (hostOf c e4 e6 g4 g6) k, fragments := [g],
              last := if g.more = true then none else some g.finish, zero := z0, abandoned := false } ∨
        ∃ r0,
          (k, r0) ∈ q.reasm ∧
            t < r0.deadline ∧
              let bad :=
                r0.abandoned = true ∨
                  ∃ h0 ∈ r0.fragments, Overlap g h0 ∧ (ipChoices.dropDuplicates6 = true ∨ ¬SameFragment g h0);
              bad ∧
                  r_next =
                    { r0 with abandoned := true } ∨
                ¬bad ∧
                  r_next =
                    { r0 with
                      fragments := r0.fragments ++ [g],
                      last := if g.more = true then r0.last else some g.finish,
                      zero :=
                        match r0.zero with
                        | some z' => some z'
                        | none => z0 } := by
  intro k g z0 hasOv r_new r_next
  let eff := if now > s_o.host.now then now else s_o.host.now
  rcases hqr0_cases with ⟨rfl, q_ex, hmem_ex, _⟩ | ⟨hnot_in, hqr0_eq⟩
  · have hm0' : (k, q_base) ∈ q.reasm := by rwa [hkey_eq] at hmem0
    have hme' : (k, q_ex) ∈ q.reasm := by rwa [hkey_eq] at hmem_ex
    have hq_eq : q_base = q_ex := pairwise_unique_val hinv.reasm.pairwise hm0' hme'
    subst hq_eq
    right; refine ⟨q_base, hm0', ?_, ?_⟩
    · have hfr := hexp.key_unexpired q_base (by rw [hkey_eq]; exact hm0')
      rw [heff_val] at hfr; exact hfr
    by_cases hov : hasOv
    · left; refine ⟨Or.inr ?_, by simp only [r_next, hov, ↓reduceIte]⟩
      obtain ⟨h0, hh0, hov0⟩ := hov; exact ⟨h0, hh0, hov0, Or.inl rfl⟩
    · right; refine ⟨?_, by simp only [r_next, hov, ↓reduceIte, r_new, g, z0]⟩
      rintro (hab | ⟨h0, hh0, hov0, _⟩)
      · rw [hq_nab] at hab; cases hab
      · exact hov ⟨h0, hh0, hov0⟩
  · have hq_eq : q_base =
        { first := eff.val, deadline := eff.val + timeout (hostOf c e4 e6 g4 g6) (keyOf key),
          fragments := [], last := none, zero := none, abandoned := false } := by
      rw [hqr0_eq, List.mem_append, List.mem_singleton] at hmem0
      rcases hmem0 with hm | hpair
      · exact absurd hm (hnot_in q_base)
      · exact (Prod.mk.inj hpair).2
    subst hq_eq
    have hno_ov : ¬ hasOv := by rintro ⟨_, hm, _⟩; cases hm
    left; exact ⟨fun r_x hm => hnot_in r_x (by rwa [hkey_eq]),
      by simp only [r_next, hno_ov, ↓reduceIte, r_new, g, z0, List.nil_append]
         rw [show eff.val = t from heff_val, hkey_eq]⟩

/-- The stored first fragment has the destination recorded in the IPv6 reassembly key. -/
theorem v6_gather_zero_destination
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (cast : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv6.Packet) (at_f : Usize)
    (h40_atf : 40 ≤ at_f.val) (hfld_pos : h.field.val = 6 ∨ 40 ≤ h.field.val ∧ h.field.val < at_f.val)
    (fragmentFits : at_f.val + 8 ≤ p.length) (q_base : Reassembly) (g : Fragment)
    (hqbase_key :
      ∀ (z : Host.Zero),
        q_base.zero = some z →
          ∀ (source destination : List UInt8) (ident : ℕ),
            Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f) =
                Key.v6 source destination ident →
              destination6 z.header = destination) :
    let k := Key.v6 (source6 (wire ↑p)) (destination6 (wire ↑p)) (fragId (wire ↑p) ↑at_f);
    let z0 :=
      zeroIf6 (hostOf c e4 e6 g4 g6) (wire ↑p) (limit6 (wire ↑p)) (↑at_f) (↑h.field)
        (cast != fictionet_interface_packets.LinkCast.Unicast) g;
    let r_new : Reassembly :=
      { q_base with
        fragments := q_base.fragments ++ [g],
        last := if g.more = true then q_base.last else some g.finish,
        zero :=
          match q_base.zero with
          | some z' => some z'
          | none => z0 };
    ∀ (z : Host.Zero),
      r_new.zero = some z →
        ∀ (source destination : List UInt8) (ident : ℕ),
          k = Key.v6 source destination ident → destination6 z.header = destination := by
  intro k z0 r_new z stored source destination ident keyed
  have packetKey : Key.v6 (source6 (wire p.val)) (destination6 (wire p.val))
      (fragId (wire p.val) at_f.val) = Key.v6 source destination ident := keyed
  have destinationEq := (Key.v6.inj packetKey).2.1
  have storedUpdate : (match q_base.zero with
      | some prior => some prior
      | none => zeroIf6 (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val))
          at_f.val h.field.val (cast != .Unicast) g) = some z := stored
  exact zeroIf6_destination_frame (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val))
    at_f.val h.field.val (cast != .Unicast) g q_base.zero destination h40_atf
    (by rw [wire_length]; exact Nat.le_trans (Nat.le_add_right _ _) fragmentFits) hfld_pos destinationEq
    (fun prior old => hqbase_key prior old source destination ident keyed) z storedUpdate

/-- The placement result reports overlap exactly when a stored fragment overlaps the arrival. -/
theorem v6_gather_place_overlap
    (dataMax start length : Nat) (dataMaxAligned : dataMax % 8 = 0)
    (fits : start + length ≤ dataMax) (nonempty : 0 < length)
    (q_base : Reassembly) (g : Fragment)
    (hg_start : g.start = start) (hg_finish : g.finish = start + length)
    (hg_aligned : g.start % 8 = 0)
    (hqbase_pos : ∀ f ∈ q_base.fragments, f.start < f.finish)
    (hfrags0 : ∀ f ∈ q_base.fragments, Aligned f ∧ f.start % 8 = 0 ∧
      f.finish ≤ dataMax ∧ f.ecn < 4 ∧ (f.more = false → q_base.last = some f.finish))
    (marked : Nat → Prop)
    (hblks0 : ∀ b < dataMax / 8, marked b ↔
      ∃ f ∈ q_base.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish)
    (placed : reasm.Placed)
    (hov_iff : placed = .Overlap ↔
      reasm.Overlaps.Refused = reasm.Overlaps.Refused ∧ ∃ b, start / 8 ≤ b ∧
        b < ceilDiv8 (start + length) ∧ marked b) :
    placed = .Overlap ↔ ∃ f ∈ q_base.fragments, Overlap g f := by
  rw [hov_iff]
  constructor
  · rintro ⟨_, b, hb_lo, hb_hi, hb_one⟩
    have hb_dm : b < dataMax / 8 := by
      have hce : ceilDiv8 (start + length) ≤ dataMax / 8 := by
        unfold ceilDiv8; omega
      omega
    obtain ⟨h0, hh0, hh_pos, hh_lo, hh_hi⟩ := (hblks0 b hb_dm).mp hb_one
    have hh_s8 := (hfrags0 h0 hh0).2.1
    have h8b_g : 8 * b < g.finish := by rw [hg_finish]; unfold ceilDiv8 at hb_hi; omega
    have h8b_h : 8 * b < h0.finish := by unfold ceilDiv8 at hh_hi; omega
    exact ⟨h0, hh0, Or.inl ⟨by rw [hg_start, hg_finish]; omega, hh_pos, by rw [hg_start]; omega, by omega⟩⟩
  · rintro ⟨h0, hh0, hov0⟩
    have hh_pos : h0.start < h0.finish := hqbase_pos h0 hh0
    have hg_pos : g.start < g.finish := by rw [hg_start, hg_finish]; omega
    have hgl_hh : g.start < h0.finish ∧ h0.start < g.finish := by
      rcases hov0 with ⟨_, _, h1, h2⟩ | ⟨h0', _, _⟩ | ⟨h0', _, _⟩
      · exact ⟨h1, h2⟩
      · omega
      · omega
    let pos := max g.start h0.start
    have hgl : g.start ≤ pos := Nat.le_max_left _ _
    have hhl : h0.start ≤ pos := Nat.le_max_right _ _
    have hgh : pos < g.finish := by dsimp only [pos]; omega
    have hhh : pos < h0.finish := by dsimp only [pos]; omega
    refine ⟨rfl, pos / 8, by rw [← hg_start]; omega, by rw [← hg_finish]; unfold ceilDiv8; omega, ?_⟩
    have hb_dm : pos / 8 < dataMax / 8 := by
      have := (hfrags0 h0 hh0).2.2.1; omega
    exact (hblks0 (pos / 8) hb_dm).mpr ⟨h0, hh0, hh_pos, by omega, by unfold ceilDiv8; omega⟩

end IpLayerV6
