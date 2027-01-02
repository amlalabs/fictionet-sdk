import IpLayer.Lemmas.Queue.Begun
import IpLayer.Lemmas.Queue.Entry
import IpLayer.Lemmas.Queue.FragmentOctets
import IpLayer.Lemmas.Queue.Rehop
import IpLayer.Lemmas.SpecFields.WireFacts
import FictionetLayerIp.Groups.icmp_Icmp_reroute4_loop

/-! # `Icmp::reroute4`: the owed IPv4 messages on one path move to a new gateway

A Redirect changes the first hop of one IPv4 path (RFC 1122 3.2.2.2: "A host receiving a Redirect
message MUST update its routing information accordingly."). `Icmp::reroute4 source destination tos
gateway` sets the next hop of every owed message that is an IPv4 datagram from `source` to
`destination` with TOS `tos` and has not begun to leave, and touches nothing else. This file follows its loop;
`reroute4_spec` (`IpLayer/Top/Reroute4.lean`) says what the call does. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerReroute

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-- An owed frame is an IPv4 datagram on the path `k`. -/
def OnPath4 (f : StackBoundary.Frame) (k : PathKey) : Prop :=
  20 ≤ f.bytes.length ∧ byteAt f.bytes 0 / 16 = 4 ∧ Whole.key4 f.bytes = k

/-- The frame after a Redirect gave path `k` the first hop `gateway`. -/
noncomputable def rerouteFrame (k : PathKey) (gateway : List UInt8) (f : StackBoundary.Frame) :
    StackBoundary.Frame :=
  if OnPath4 f k then { f with nextHop := gateway } else f

theorem rerouteFrame_bytes (k : PathKey) (gateway : List UInt8) (f : StackBoundary.Frame) :
    (rerouteFrame k gateway f).bytes = f.bytes := by
  unfold rerouteFrame; split_ifs <;> rfl

theorem rerouteFrame_tos (k : PathKey) (gateway : List UInt8) (f : StackBoundary.Frame) :
    (rerouteFrame k gateway f).tos = f.tos := by
  unfold rerouteFrame; split_ifs <;> rfl

theorem rerouteFrame_of_not (k : PathKey) (gateway : List UInt8) (f : StackBoundary.Frame)
    (h : ¬ OnPath4 f k) : rerouteFrame k gateway f = f := by
  unfold rerouteFrame; simp [h]

theorem rerouteFrame_of (k : PathKey) (gateway : List UInt8) (f : StackBoundary.Frame)
    (h : OnPath4 f k) : rerouteFrame k gateway f = { f with nextHop := gateway } := by
  unfold rerouteFrame; simp [h]

private theorem idx_ok (s : Slice U8) (k : Usize) (n : Nat) (hkn : k.val = n) (hk : n < s.length) :
    ∃ b, Slice.index_usize s k = ok b ∧ b = s.val[n]'(by simpa [Slice.length] using hk) := by
  have hk' : k.val < s.val.length := by simpa [Slice.length, hkn] using hk
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (show Slice.index_usize s k ⦃ b => b = s.val[k.val]'hk' ⦄ by
    step with Slice.index_usize_spec s k hk' as ⟨b, hb⟩; exact hb)
  exact ⟨b, hb, hbv.trans (by congr 1)⟩

private theorem range_ok (s : Slice U8) (a b : Usize)
    (hab : a.val ≤ b.val) (hb : b.val ≤ s.length) :
    ∃ s1, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
        s { start := a, «end» := b } = ok s1 ∧
      s1.val = s.val.slice a.val b.val ∧
      s1.length = b.val - a.val := by
  rw [Slice.index_SliceIndexRangeUsizeSliceInst]
  exact ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := a, «end» := b } s (by scalar_tac) hb)

/-- Read four consecutive octets after a checked offset. -/
theorem four_bytes (oct : List U8) (o : Nat) (ho : o + 4 ≤ oct.length) :
    (oct.drop o).take 4 = [oct[o]'(by omega), oct[o + 1]'(by omega), oct[o + 2]'(by omega),
      oct[o + 3]'(by omega)] := by
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop]; simp; omega
  · intro i h1 h2
    simp only [List.length_take, List.length_drop] at h1
    have : i < 4 := by omega
    interval_cases i <;> simp

/-- `Icmp::on_path4` reads the octets of the message in place `at` and tests its path. -/
theorem on_path4_spec {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {ms : Slice icmp.Message} {bs : Slice U8} {at' : Usize} {r : icmp.Message} {m : OwedMessage}
    (entry : Entry mem q ms bs at' r m) (src dst : U32) (tos : U8) :
    ∃ b, icmp.Icmp.on_path4 mem q at' src dst tos = ok b ∧
      (b = true ↔ OnPath4 m.toFrame ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩) := by
  obtain ⟨oct, hoct, hfb⟩ := entry.message_bytes
  unfold icmp.Icmp.on_path4
  rw [hoct, bind_ok]
  by_cases h20 : Slice.len oct < 20#usize
  · refine ⟨false, by simp only [h20, ↓reduceIte], ?_⟩
    have : oct.val.length < 20 := (UScalar.lt_equiv _ _).mp h20
    simp only [Bool.false_eq_true, false_iff]
    intro ⟨h1, _⟩
    rw [← hfb, wire_length] at h1; omega
  · have h20' : 20 ≤ oct.val.length := by
      have := mt (UScalar.lt_equiv (Slice.len oct) 20#usize).mpr h20
      simp at this; omega
    have hosl : oct.length = oct.val.length := rfl
    simp only [h20, ↓reduceIte]
    obtain ⟨b0, hb0, hb0v⟩ := idx_ok oct 0#usize 0 rfl (by omega)
    obtain ⟨v4, hv4, hv4v⟩ := ok_of_spec (show b0 >>> 4#i32 ⦃ v => v.val = b0.val >>> 4 ⦄ by
      step as ⟨v, hv, _⟩; exact hv)
    obtain ⟨b12, hb12, hb12v⟩ := idx_ok oct 12#usize 12 rfl (by omega)
    obtain ⟨b13, hb13, hb13v⟩ := idx_ok oct 13#usize 13 rfl (by omega)
    obtain ⟨b14, hb14, hb14v⟩ := idx_ok oct 14#usize 14 rfl (by omega)
    obtain ⟨b15, hb15, hb15v⟩ := idx_ok oct 15#usize 15 rfl (by omega)
    obtain ⟨b16, hb16, hb16v⟩ := idx_ok oct 16#usize 16 rfl (by omega)
    obtain ⟨b17, hb17, hb17v⟩ := idx_ok oct 17#usize 17 rfl (by omega)
    obtain ⟨b18, hb18, hb18v⟩ := idx_ok oct 18#usize 18 rfl (by omega)
    obtain ⟨b19, hb19, hb19v⟩ := idx_ok oct 19#usize 19 rfl (by omega)
    obtain ⟨b1, hb1, hb1v⟩ := idx_ok oct 1#usize 1 rfl (by omega)
    let from_ : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [b12, b13, b14, b15] (by simp))
    let to_ : U32 := core.num.U32.from_be_bytes (Array.make 4#usize [b16, b17, b18, b19] (by simp))
    have hfrom : natBytes 4 from_.val = wire [b12, b13, b14, b15] := by
      have := u32_from_be_bytes_wire (Array.make 4#usize [b12, b13, b14, b15] (by simp))
      rw [Array.make_val] at this; exact this
    have hto : natBytes 4 to_.val = wire [b16, b17, b18, b19] := by
      have := u32_from_be_bytes_wire (Array.make 4#usize [b16, b17, b18, b19] (by simp))
      rw [Array.make_val] at this; exact this
    have hsrc4 : source4 (wire oct.val) = wire [b12, b13, b14, b15] := by
      unfold source4 slice
      rw [← wire_drop, ← wire_take, four_bytes oct.val 12 (by omega)]
      simp only [hb12v, hb13v, hb14v, hb15v]
    have hdst4 : destination4 (wire oct.val) = wire [b16, b17, b18, b19] := by
      unfold destination4 slice
      rw [← wire_drop, ← wire_take, four_bytes oct.val 16 (by omega)]
      simp only [hb16v, hb17v, hb18v, hb19v]
    have hnib : byteAt (wire oct.val) 0 / 16 = v4.val := by
      rw [byteAt_wire _ 0 (by omega), hv4v, Nat.shiftRight_eq_div_pow, ← hb0v]
    have htos : v4Tos (wire oct.val) = b1.val := by
      unfold v4Tos; rw [byteAt_wire _ 1 (by omega), hb1v]
    rw [hb0, bind_ok, hv4, bind_ok]
    by_cases hne : v4 != 4#u8
    · refine ⟨false, by simp only [hne, ↓reduceIte], ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, h1, _⟩
      rw [← hfb, hnib] at h1
      have : v4 = 4#u8 := UScalar.eq_of_val_eq (by rw [h1]; rfl)
      simp [this] at hne
    · have hv4eq : v4.val = 4 := by simpa using hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19,
        hb1, lift, bind_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, OnPath4, ← hfb, Whole.key4, PathKey.mk.injEq,
        hsrc4, hdst4, htos, hnib, hv4eq, wire_length, true_and]
      have hfromeq : (from_ = src) ↔ wire [b12, b13, b14, b15] = natBytes 4 src.val := by
        rw [← hfrom]; constructor
        · intro h; rw [h]
        · intro h; exact UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h)
      have htoeq : (to_ = dst) ↔ wire [b16, b17, b18, b19] = natBytes 4 dst.val := by
        rw [← hto]; constructor
        · intro h; rw [h]
        · intro h; exact UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h)
      have hteq : (b1 = tos) ↔ b1.val = tos.val := ⟨fun h => by rw [h], UScalar.eq_of_val_eq⟩
      rw [hfromeq, htoeq, hteq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by omega, h1, h2, h3⟩
      · rintro ⟨_, h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- The next hop of an owed frame after a Redirect gave path `k` the first hop `gateway`. -/
noncomputable def reroutedHop (k : PathKey) (gateway : List UInt8) (f : StackBoundary.Frame) : List UInt8 :=
  if OnPath4 f k then gateway else f.nextHop

theorem rerouteFrame_eq (k : PathKey) (gateway : List UInt8) (f : StackBoundary.Frame) :
    rerouteFrame k gateway f = { f with nextHop := reroutedHop k gateway f } := by
  unfold rerouteFrame reroutedHop
  split <;> rfl

theorem key4_eq {b : List UInt8} (long : 20 ≤ b.length) :
    Whole.key4 b = ⟨false, natBytes 4 (v4Src b), natBytes 4 (v4Dst b), v4Tos b⟩ := by
  unfold Whole.key4 source4 destination4
  rw [IpLayerWireFacts.slice_natBytes b 12 4 (by omega), IpLayerWireFacts.slice_natBytes b 16 4 (by omega)]
  rfl

/-- A fragment is on the path of its message. -/
theorem onPath4_fragment {m : OwedMessage} (cut : m.Fragmented) (k : PathKey) :
    OnPath4 m.fragment k ↔ OnPath4 m.toFrame k := by
  have waiting := cut.waiting
  unfold OnPath4
  rcases cut.datagram with ⟨four, formed, -, -⟩ | ⟨six, version, -⟩
  · have most := cut.most4 four
    simp only [OwedMessage.header, OwedMessage.fragment, OwedMessage.left, four, ↓reduceIte] at waiting ⊢
    generalize size : min (m.bytes.length - 20 - m.gone) m.piece = data
    have fields := OwedMessage.fragment4_fields m.bytes m.gone data (by omega)
    have wide := (OwedMessage.fragment4_formed m.bytes m.gone data (by omega) (by omega)).1.fields.len_ge_20
    have long := formed.fields.len_ge_20
    rw [key4_eq wide, key4_eq long, fields.source, fields.destination, fields.tos, fields.first]
    simp only [wide, long, formed.fields.version_4, true_and]
  · have not4 : m.nextHop.length ≠ 4 := by omega
    simp only [OwedMessage.fragment, not4, ↓reduceIte, (OwedMessage.fragment6_octets _ _ _ _).1]
    unfold v6Version at version
    omega

/-- A Redirect sends a message and its fragments the same way. -/
theorem reroute_oneWay (k : PathKey) {gateway : List UInt8} (four : gateway.length = 4) :
    OwedMessage.OneWay fun f => some (reroutedHop k gateway f) where
  fragment m cut := by
    unfold reroutedHop
    simp only [onPath4_fragment cut]
    rfl
  family m cut hop chosen := by
    obtain rfl := Option.some.inj chosen
    unfold reroutedHop
    split
    next on =>
      rcases cut.datagram with ⟨same, -⟩ | ⟨-, version, -⟩
      · rw [four, same]
      · have := on.2.1
        unfold v6Version at version
        omega
    next => rfl

/-- The message `m` goes by `gateway` when it is on the path `k`, unless it has begun to leave. -/
noncomputable def rerouteMessage (k : PathKey) (gateway : List UInt8) (m : OwedMessage) : OwedMessage :=
  if m.gone = 0 then { m with nextHop := reroutedHop k gateway m.toFrame } else m

/-- The loop of `Icmp::reroute4`: from message `j` on. -/
theorem reroute4_loop_spec {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    (src dst : U32) (tos : U8) (gw : U32) : ∀ (newer : List OwedMessage) {older : List OwedMessage}
    {q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {j : Usize}, j.val = older.length → Holds mem q (older ++ newer) →
    let move := rerouteMessage ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 gw.val)
    ∃ queue, icmp.Icmp.reroute4_loop mem q src dst tos gw j =
        ok (queue, q.bytes, q.count, q.most, q.kept, q.limit, q.start, q.len, q.tail) ∧
      Holds mem { q with queue } (older ++ newer.map move) := by
  intro newer
  induction newer with
  | nil =>
    intro older q j at_ holds move
    have length := holds.held_len
    simp only [List.append_nil] at length
    exact ⟨q.queue, by rw [icmp.Icmp.reroute4_loop, ite_eq_right (by scalar_tac)], by simpa using holds⟩
  | cons m newer more =>
    intro older q j at_ holds move
    have length := holds.held_len
    have most := holds.len_le
    simp only [List.length_append, List.length_cons] at length
    obtain ⟨ms, bs, _, place, r, _, run, placed, entry, _⟩ := holds.entry at_
    obtain ⟨on, path, decides⟩ := on_path4_spec entry src dst tos
    obtain ⟨j', step, value⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    have value : j'.val = (older ++ [move m]).length := by simp; scalar_tac
    have rest {q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (holds : Holds mem q' (older ++ move m :: newer)) :=
      more (older := older ++ [move m]) (q := q') value (by simpa using holds)
    have passes (stays : move m = m) := rest (stays.symm ▸ holds)
    simp only [List.append_assoc, List.singleton_append] at rest passes
    have gone : m.gone = r.gone.val := congrArg OwedMessage.gone entry.message
    rw [icmp.Icmp.reroute4_loop, ite_eq_left (show j < q.len by scalar_tac)]
    simp only [run, bind_ok, entry.queue, entry.read, List.map_cons]
    by_cases whole : r.gone = 0#usize
    swap
    · simp only [whole, ↓reduceIte, step, bind_ok]
      exact passes (ite_eq_right fun none_ => whole (UScalar.eq_of_val_eq (gone.symm.trans none_)))
    have moved : move m = { m with
        nextHop := reroutedHop ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 gw.val) m.toFrame } :=
      ite_eq_left (gone.trans (congrArg UScalar.val whole))
    simp only [whole, ↓reduceIte, path, bind_ok]
    cases on with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, step, bind_ok]
      refine passes (moved.trans ?_)
      rw [reroutedHop, ite_eq_right fun yes => Bool.false_ne_true (decides.mpr yes)]
    | true =>
      rw [reroutedHop, ite_eq_left (decides.mp rfl)] at moved
      obtain ⟨-, octets⟩ := addrOf_v4 gw
      have next : move m = messageAt { r with hop := .V4 (core.num.U32.to_be_bytes gw) } bs := by
        rw [moved, entry.message, messageAt, messageAt, octets]
      have sound : (move m).Sound :=
        (reroute_oneWay ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (length_natBytes 4 gw.val)).sound
          (holds.sound m (by simp)) (by
            rw [moved, OwedMessage.rehop, reroutedHop, ite_eq_left (decides.mp rfl)]; rfl)
      obtain ⟨queue, write, holds⟩ := holds.set laws entry placed
        (r' := { r with hop := .V4 (core.num.U32.to_be_bytes gw) }) rfl rfl (next ▸ sound) fun _ => congrArg UScalar.val whole
      obtain ⟨queue', loop, holds'⟩ := rest (next ▸ holds)
      refine ⟨queue', ?_, holds'⟩
      obtain ⟨⟨_, _⟩, opened, write⟩ := Library.bind_ok_inv write
      obtain ⟨_, stored, write⟩ := Library.bind_ok_inv write
      cases Library.ok_inj write
      rw [whole] at stored
      simp only [↓reduceIte, lift, opened, bind_ok, uncurry_apply_pair, step, stored]
      exact loop

end IpLayerReroute
