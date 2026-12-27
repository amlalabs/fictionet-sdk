import IpLayer.Lemmas.Queue.Index
import IpLayer.Lemmas.Queue.FragmentOctets
import IpLayer.Lemmas.Queue.Rehop
import IpLayer.Lemmas.Queue.SetMessage
import IpLayer.Lemmas.SpecFields.WireFacts
import FictionetLayerIp.Groups.icmp_Icmp_reroute4_loop

/-! # `Icmp::reroute4`: the owed IPv4 messages on one path move to a new gateway

A Redirect changes the first hop of one IPv4 path (RFC 1122 3.2.2.2: "A host receiving a Redirect
message MUST update its routing information accordingly."). `Icmp::reroute4 source destination tos
gateway` sets the next hop of every owed message that is an IPv4 datagram from `source` to
`destination` with TOS `tos`, and touches nothing else. `reroute4_spec` says that on `Owes`: the
ring after it owes the same frames in the same order, those on the path with the gateway as next
hop (`rerouteFrame`). -/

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
theorem on_path4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ms : Slice icmp.Message) (bs : Slice U8)
    (hms : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms)
    (hbs : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs)
    (hcs : q.count.val * q.size.val ≤ Usize.max) (hbsl : q.count.val * q.size.val ≤ bs.length)
    (at' : Usize) (hat : at'.val < q.count.val) (m : icmp.Message)
    (hm : ms.val[at'.val]? = some m) (hml : m.len.val ≤ q.size.val)
    (src dst : U32) (tos : U8) :
    ∃ b, icmp.Icmp.on_path4 mem q at' src dst tos = ok b ∧
      (b = true ↔ OnPath4 (frameAt m bs q.size.val at'.val)
        ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩) := by
  have hatl : at'.val < ms.val.length := (List.getElem?_eq_some_iff.mp hm).1
  have hmget : ms.val[at'.val]'hatl = m := by
    have := List.getElem?_eq_getElem hatl
    rw [this] at hm; exact Option.some.inj hm
  obtain ⟨m', hm', hm'v⟩ := ok_of_spec (Slice.index_usize_spec ms at' hatl)
  have hmm : m' = m := by rw [hm'v, hmget]
  subst hmm
  have hmul_le : (at'.val + 1) * q.size.val ≤ q.count.val * q.size.val :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hmul_le
  obtain ⟨base, hbase, hbasev⟩ := ok_of_spec (UScalar.mul_spec (x := at') (y := q.size)
    (by rw [UScalar.max_USize_eq]; omega))
  have hbasev' : base.val = at'.val * q.size.val := hbasev
  obtain ⟨en, hen, henv⟩ := ok_of_spec (UScalar.add_spec (x := base) (y := m'.len)
    (by rw [UScalar.max_USize_eq]; omega))
  have henv' : en.val = base.val + m'.len.val := henv
  obtain ⟨oct, hoct, hoctv, hoctl⟩ := range_ok bs base en (by omega) (by omega)
  have hoct_eq : oct.val = (bs.val.drop (at'.val * q.size.val)).take m'.len.val := by
    rw [hoctv]; simp only [List.slice, henv', hbasev', Nat.add_sub_cancel_left]
  have hbsl' : bs.val.length = bs.length := rfl
  have hoct_len : oct.val.length = m'.len.val := by
    rw [hoct_eq]; simp only [List.length_take, List.length_drop]
    omega
  have hfb : (frameAt m' bs q.size.val at'.val).bytes = wire oct.val := by
    rw [hoct_eq]; rfl
  unfold icmp.Icmp.on_path4
  rw [hms, bind_ok, hm', bind_ok, hbase, bind_ok, hbs, bind_ok, hen, bind_ok, hoct, bind_ok]
  by_cases h20 : m'.len < 20#usize
  · refine ⟨false, by simp only [h20, ↓reduceIte], ?_⟩
    have : m'.len.val < 20 := (UScalar.lt_equiv _ _).mp h20
    simp only [Bool.false_eq_true, false_iff]
    intro ⟨h1, _⟩
    rw [hfb, wire_length] at h1; omega
  · have h20' : 20 ≤ m'.len.val := by
      have := mt (UScalar.lt_equiv m'.len 20#usize).mpr h20
      simp at this; omega
    have hl16 : 16 ≤ oct.val.length := by omega
    have hosl : oct.length = m'.len.val := hoct_len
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
      rw [hfb, hnib] at h1
      have : v4 = 4#u8 := UScalar.eq_of_val_eq (by rw [h1]; rfl)
      simp [this] at hne
    · have hv4eq : v4.val = 4 := by simpa using hne
      simp only [hne, Bool.false_eq_true, ↓reduceIte, hb12, hb13, hb14, hb15, hb16, hb17, hb18, hb19,
        hb1, lift, bind_ok]
      refine ⟨_, rfl, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, OnPath4, hfb, Whole.key4, PathKey.mk.injEq,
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

/-- The elements the loop has handled, and those still to handle. -/
theorem list_after_step {α : Type} (l : List α) (r : α → α) (j : Nat) (hj : j < l.length) :
    (l.set j (r l[j])).take (j + 1) ++ ((l.set j (r l[j])).drop (j + 1)).map r = l.take j ++ (l.drop j).map r := by
  have hset : l.set j (r l[j]) = l.take j ++ r l[j] :: l.drop (j + 1) := by
    simp [List.set_eq_take_append_cons_drop, hj]
  have hlt : (l.take j).length = j := by simp; omega
  rw [hset, List.take_append, List.drop_append, hlt]
  simp [List.take_take, -List.map_drop]
  rw [List.drop_eq_getElem_cons hj, List.map_cons]

/-- The loop of `Icmp::reroute4`: from message `j` on. -/
theorem reroute4_loop_spec {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (laws : MemLaws mem)
    (src dst : U32) (tos : U8) (gw : U32) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (held : List OwedMessage)
    (j : Usize) (before : j.val ≤ q.len.val) (holds : Holds mem q held)
    (twice : q.count.val + q.count.val ≤ Usize.max) :
    let way := reroutedHop ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 gw.val)
    ∃ queue, icmp.Icmp.reroute4_loop mem q src dst tos gw j = ok (queue, q.bytes, q.count, q.size, q.start, q.len) ∧
      Holds mem { q with queue := queue }
        (held.take j.val ++ (held.drop j.val).map fun m => { m with nextHop := way m.toFrame }) := by
  intro way
  have length := holds.held_len
  have most := holds.len_le
  induction left : q.len.val - j.val generalizing q held j with
  | zero =>
    have over : ¬ j < q.len := by scalar_tac
    refine ⟨q.queue, ?_, ?_⟩
    · rw [icmp.Icmp.reroute4_loop]
      simp only [over, ↓reduceIte]
    · rw [show j.val = held.length by omega, List.take_length, List.drop_length, List.map_nil, List.append_nil]
      exact holds
  | succ n ih =>
    have inside : j < q.len := by scalar_tac
    have there : j.val < held.length := by omega
    obtain ⟨ms, bs, slices⟩ := holds.slices
    obtain ⟨place, run, at_⟩ := place_spec mem q j holds.start_lt (by omega) twice
    have room : place.val < q.count.val := at_ ▸ Nat.mod_lt _ holds.count_pos
    obtain ⟨r, stored, fits, message⟩ := slices.slots j.val there
    rw [← at_] at stored message
    obtain ⟨on, path, decides⟩ := on_path4_spec mem q ms bs slices.queue_ref slices.bytes_ref holds.arena_bound
      slices.byte_room place room r stored fits src dst tos
    obtain ⟨j', step, value⟩ := ok_of_spec (Usize.add_spec (x := j) (y := 1#usize) (by scalar_tac))
    have value : j'.val = j.val + 1 := value
    have same := list_after_step held (fun m => { m with nextHop := way m.toFrame }) j.val there
    rw [icmp.Icmp.reroute4_loop]
    simp only [inside, ↓reduceIte, run, bind_ok, path]
    cases on with
    | false =>
      have stays : way held[j.val].toFrame = held[j.val].nextHop :=
        ite_eq_right (by rw [message]; exact fun yes => Bool.false_ne_true (decides.mpr yes))
      rw [stays, List.set_getElem_self, ← value] at same
      simp only [Bool.false_eq_true, ↓reduceIte, step, bind_ok]
      rw [← same]
      exact ih q held j' (by omega) holds twice length most (by omega)
    | true =>
      have moves : way held[j.val].toFrame = natBytes 4 gw.val := ite_eq_left (by rw [message]; exact decides.mp rfl)
      obtain ⟨-, octets⟩ := addrOf_v4 gw
      have next : ({ held[j.val] with nextHop := way held[j.val].toFrame } : OwedMessage) =
          messageAt { r with hop := .V4 (core.num.U32.to_be_bytes gw) } bs q.size.val place.val := by
        rw [moves, message, messageAt, messageAt, frameAt, frameAt, octets]
      have sound := (reroute_oneWay ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (length_natBytes 4 gw.val)).sound
        (holds.sound _ (List.getElem_mem there)) (Option.map_some ..)
      obtain ⟨queue, write, holds⟩ := holds.set laws slices there at_
        (r' := { r with hop := .V4 (core.num.U32.to_be_bytes gw) }) fits (next ▸ sound)
      obtain ⟨r', read, value'⟩ := ok_of_spec (Slice.index_usize_spec ms place (room.trans_le slices.message_room))
      rw [List.getElem?_eq_getElem (room.trans_le slices.message_room), Option.some.injEq, ← value'] at stored
      subst stored
      rw [← next] at holds
      obtain ⟨queue', loop, holds'⟩ := ih { q with queue := queue } _ j' (by simp only; omega) holds twice
        (by rw [List.length_set]; exact length) most (by simp only; omega)
      rw [value, same] at holds'
      refine ⟨queue', ?_, holds'⟩
      simp only [↓reduceIte, slices.queue_ref, bind_ok, read, lift, step] at write ⊢
      rw [write, bind_ok]
      exact loop

/-- What `Icmp.reroute4` leaves: the ring `q'`, owing every frame on the path rerouted. -/
structure Reroute4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (src dst : U32) (tos : U8) (gw : U32) (q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : icmp.Icmp.reroute4 mem q src dst tos gw = ok q'
  count_eq : q'.count = q.count
  size_eq : q'.size = q.size
  owes : Owes mem q' (fs.map
    (rerouteFrame ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 gw.val)))

/-- `Icmp::reroute4`: the ring owes the same frames in the same order, those on the path with the
gateway as next hop. -/
theorem reroute4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (src dst : U32) (tos : U8) (gw : U32) (hO : Owes mem q fs)
    (hadd : q.count.val + q.count.val ≤ Usize.max) :
    ∃ q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6, Reroute4Post mem q fs src dst tos gw q' := by
  obtain ⟨held, holds, rfl⟩ := hO
  obtain ⟨queue, loop, moved⟩ := reroute4_loop_spec ml src dst tos gw q held 0#usize (Nat.zero_le _) holds hadd
  refine ⟨{ q with queue := queue }, { run := ?_, count_eq := rfl, size_eq := rfl, owes := ⟨_, moved, ?_⟩ }⟩
  · unfold icmp.Icmp.reroute4
    simp only [loop, bind_ok, uncurry_apply_pair]
  · have frames := (reroute_oneWay ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩
      (length_natBytes 4 gw.val)).owed holds.sound
    simp only [Option.map_some, List.filterMap_eq_map', ← rerouteFrame_eq] at frames
    refine frames.trans (congrArg _ ?_)
    unfold OwedMessage.rehop
    simp

end IpLayerReroute
