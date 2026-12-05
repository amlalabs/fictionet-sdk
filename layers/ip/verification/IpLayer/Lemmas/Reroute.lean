import IpLayer.Lemmas.Queue.SlotPush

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
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerReroute

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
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

private theorem four_bytes (oct : List U8) (h : 16 ≤ oct.length) (o : Nat) (ho : o + 4 ≤ oct.length) :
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
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (ms : Slice icmp.Message) (bs : Slice U8)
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
      rw [← wire_drop, ← wire_take, four_bytes oct.val (by omega) 12 (by omega)]
      simp only [hb12v, hb13v, hb14v, hb15v]
    have hdst4 : destination4 (wire oct.val) = wire [b16, b17, b18, b19] := by
      unfold destination4 slice
      rw [← wire_drop, ← wire_take, four_bytes oct.val (by omega) 16 (by omega)]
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
        hsrc4, hdst4, htos, hnib, hv4eq, wire_length, true_and, Bool.true_eq_false, Nat.reduceEqDiff]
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

/-- Distinct positions of the ring hold distinct places. -/
theorem ring_index_inj (start count i j : Nat) (hs : start < count) (hi : i < count) (hj : j < count)
    (h : (start + i) % count = (start + j) % count) : i = j := by
  have hc : 0 < count := by omega
  have h1 := Nat.div_add_mod (start + i) count
  have h2 := Nat.div_add_mod (start + j) count
  have hq : (start + i) / count = (start + j) / count ∨ True := Or.inr trivial
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exfalso
    have hlt : (start + i) / count ≤ (start + j) / count := Nat.div_le_div_right (by omega)
    have hmul : count * ((start + j) / count - (start + i) / count) = j - i := by
      rw [Nat.mul_sub]; omega
    by_cases hz : (start + j) / count - (start + i) / count = 0
    · rw [hz, Nat.mul_zero] at hmul; omega
    · have hge := Nat.mul_le_mul_left count (show 1 ≤ (start + j) / count - (start + i) / count by omega)
      rw [Nat.mul_one, hmul] at hge; omega
  · exact hij
  · exfalso
    have hlt : (start + j) / count ≤ (start + i) / count := Nat.div_le_div_right (by omega)
    have hmul : count * ((start + i) / count - (start + j) / count) = i - j := by
      rw [Nat.mul_sub]; omega
    by_cases hz : (start + i) / count - (start + j) / count = 0
    · rw [hz, Nat.mul_zero] at hmul; omega
    · have hge := Nat.mul_le_mul_left count (show 1 ≤ (start + i) / count - (start + j) / count by omega)
      rw [Nat.mul_one, hmul] at hge; omega

/-- `Icmp::place` of the `i`-th owed message. -/
theorem place_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (i : Usize)
    (hs : q.start.val < q.count.val) (hi : i.val < q.count.val)
    (hadd : q.count.val + q.count.val ≤ Usize.max) :
    ∃ at', icmp.Icmp.place mem q i = ok at' ∧ at'.val = (q.start.val + i.val) % q.count.val := by
  obtain ⟨a, ha, hav⟩ := ok_of_spec (UScalar.add_spec (x := q.start) (y := i)
    (by rw [UScalar.max_USize_eq]; omega))
  have hav' : a.val = q.start.val + i.val := hav
  unfold icmp.Icmp.place
  rw [ha, bind_ok]
  by_cases hge : a >= q.count
  · have hge' : q.count.val ≤ a.val := (UScalar.le_equiv _ _).mp hge
    obtain ⟨r, hr, hrv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := q.count) hge')
    refine ⟨r, by simp only [hge, ↓reduceIte, hr], ?_⟩
    have hrv' : r.val = a.val - q.count.val := hrv.1
    rw [hrv', hav']
    have : q.start.val + i.val = (q.start.val + i.val - q.count.val) + q.count.val := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have hlt : a.val < q.count.val := by
      have := mt (UScalar.le_equiv q.count a).mpr hge
      simp at this; omega
    refine ⟨a, by simp only [hge, ↓reduceIte], ?_⟩
    rw [hav', Nat.mod_eq_of_lt (by omega)]

/-- The elements the loop has handled, and those still to handle. -/
theorem list_after_step (fs : List StackBoundary.Frame) (r : StackBoundary.Frame → StackBoundary.Frame)
    (j : Nat) (hj : j < fs.length) :
    (fs.set j (r (fs[j]'hj))).take (j + 1) ++ ((fs.set j (r (fs[j]'hj))).drop (j + 1)).map r =
      fs.take j ++ (fs.drop j).map r := by
  have hset : fs.set j (r (fs[j]'hj)) = fs.take j ++ r (fs[j]'hj) :: fs.drop (j + 1) := by
    simp [List.set_eq_take_append_cons_drop, hj]
  have hlt : (fs.take j).length = j := by simp; omega
  rw [hset, List.take_append, List.drop_append, hlt]
  simp [List.take_take, List.drop_eq_nil_of_le, -List.map_drop]
  rw [List.drop_eq_getElem_cons hj, List.map_cons]

/-- What `Icmp.reroute4_loop` from message `j` on leaves: the ring `q'`, its metadata only changed,
owing the frames from `j` on rerouted. -/
structure Reroute4LoopPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (src dst : U32) (tos : U8) (gw : U32)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (fs : List StackBoundary.Frame) (j : Usize)
    (q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  run : icmp.Icmp.reroute4_loop mem q src dst tos gw j =
    ok (q'.queue, q'.bytes, q'.count, q'.size, q'.start, q'.len)
  bytes_eq : q'.bytes = q.bytes
  count_eq : q'.count = q.count
  size_eq : q'.size = q.size
  start_eq : q'.start = q.start
  len_eq : q'.len = q.len
  owes : Owes mem q' (fs.take j.val ++ (fs.drop j.val).map
    (rerouteFrame ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 gw.val)))

/-- The loop of `Icmp::reroute4`: from message `j` on. -/
theorem reroute4_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (ml : MemLaws mem)
    (src dst : U32) (tos : U8) (gw : U32) :
    ∀ (n : Nat) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (fs : List StackBoundary.Frame) (j : Usize),
      q.len.val - j.val ≤ n → j.val ≤ q.len.val → Owes mem q fs →
      q.count.val + q.count.val ≤ Usize.max →
      ∃ q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb, Reroute4LoopPost mem src dst tos gw q fs j q' := by
  have hdone : ∀ (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (fs : List StackBoundary.Frame) (j : Usize),
      j.val ≤ q.len.val → ¬ j < q.len → Owes mem q fs →
      ∃ q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb, Reroute4LoopPost mem src dst tos gw q fs j q' := by
    intro q fs j hj hjlt hO
    have hjl : j.val = q.len.val := by
      have : ¬ j.val < q.len.val := fun h => hjlt ((UScalar.lt_equiv _ _).mpr h)
      omega
    refine ⟨q,
        { run := ?_, bytes_eq := rfl, count_eq := rfl, size_eq := rfl, start_eq := rfl,
          len_eq := rfl, owes := ?_ }⟩
    · rw [icmp.Icmp.reroute4_loop]
      simp [hjlt]
    · have hlen := hO.2.2.2.2.2.1
      rw [hjl, ← hlen, List.take_length, List.drop_length]
      simpa using hO
  intro n
  induction n with
  | zero =>
    intro q fs j hn hj hO hadd
    exact hdone q fs j hj (fun h => by have := (UScalar.lt_equiv _ _).mp h; omega) hO
  | succ n ih =>
    intro q fs j hn hj hO hadd
    by_cases hjlt : j < q.len
    · have hjl : j.val < q.len.val := (UScalar.lt_equiv _ _).mp hjlt
      obtain ⟨hc, hs, hl, hcs, hsz32, hlen, ms, bs, hms, hbs, hmsl, hbsl, hslot⟩ := hO
      have hjfs : j.val < fs.length := by omega
      obtain ⟨at', hat', hatv⟩ := place_spec mem q j hs (by omega) hadd
      obtain ⟨m, hm, hml, hfj⟩ := hslot j.val hjfs
      have hat_lt : at'.val < q.count.val := by rw [hatv]; exact Nat.mod_lt _ hc
      have hm' : ms.val[at'.val]? = some m := by rw [hatv]; exact hm
      obtain ⟨b, hb, hbiff⟩ := on_path4_spec mem q ms bs hms hbs hcs hbsl at' hat_lt m hm' hml src dst tos
      have hfj' : fs[j.val] = frameAt m bs q.size.val at'.val := by rw [hfj, hatv]
      obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec (UScalar.add_spec (x := j) (y := 1#usize)
        (by rw [UScalar.max_USize_eq]; show j.val + 1 ≤ Usize.max; omega))
      have hj1v' : j1.val = j.val + 1 := hj1v
      have hO0 : Owes mem q fs := ⟨hc, hs, hl, hcs, hsz32, hlen, ms, bs, hms, hbs, hmsl, hbsl, hslot⟩
      let rr := rerouteFrame ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 gw.val)
      cases hbv : b with
      | false =>
        have hnot : ¬ OnPath4 fs[j.val] ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ := by
          rw [hfj']; intro h; have := hbiff.mpr h; rw [hbv] at this; exact absurd this (by simp)
        have hrr : rr fs[j.val] = fs[j.val] := rerouteFrame_of_not _ _ _ hnot
        obtain ⟨q', hloopPost⟩ :=
          ih q fs j1 (by omega) (by omega) hO0 hadd
        have hq' := hloopPost.run; have hb' := hloopPost.bytes_eq; have hc' := hloopPost.count_eq
        have hsz' := hloopPost.size_eq; have hst' := hloopPost.start_eq
        have hln' := hloopPost.len_eq; have hO' := hloopPost.owes
        refine ⟨q',
            { run := ?_, bytes_eq := hb', count_eq := hc', size_eq := hsz', start_eq := hst',
              len_eq := hln', owes := ?_ }⟩
        · rw [icmp.Icmp.reroute4_loop]
          simp only [hjlt, ↓reduceIte, hat', bind_ok, hb, hbv, Bool.false_eq_true, hj1]
          exact hq'
        · have := list_after_step fs rr j.val hjfs
          rw [hrr, List.set_getElem_self] at this
          rw [← this]
          rw [hj1v'] at hO'
          exact hO'
      | true =>
        have hon : OnPath4 fs[j.val] ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ := by
          rw [hfj']; exact hbiff.mp hbv
        obtain ⟨backM, hmutM, hrefM⟩ := ml.mutM q.queue ms hms
        have hatl : at'.val < ms.length := by
          have := (List.getElem?_eq_some_iff.mp hm').1; simpa [Slice.length] using this
        obtain ⟨m1, hm1, hm1v⟩ := ok_of_spec (Slice.index_usize_spec ms at' (by simpa [Slice.length] using hatl))
        have hm1m : m1 = m := by
          have := List.getElem?_eq_getElem (show at'.val < ms.val.length by simpa [Slice.length] using hatl)
          rw [this] at hm'; rw [hm1v]; exact Option.some.inj hm'
        subst hm1m
        obtain ⟨hv4, hv4a⟩ := addrOf_v4 gw
        let mnew : icmp.Message := { m1 with hop := fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes gw) }
        obtain ⟨ms', hupd, hms'eq⟩ := ok_of_spec (Slice.update_spec ms at' mnew hatl)
        have hms'v : ms'.val = ms.val.set at'.val mnew := by
          rw [hms'eq]; simp [Slice.set, Slice.setAtNat]
        have hms'_len : ms'.length = ms.length := by
          simp only [Slice.length]; rw [hms'v, List.length_set]
        have hms'_ref : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref (backM ms') = ok ms' :=
          hrefM ms' hms'_len
        let q1 : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb := { q with queue := backM ms' }
        let fs1 := fs.set j.val (rr fs[j.val])
        have hfs1len : fs1.length = fs.length := by simp [fs1]
        have hO1 : Owes mem q1 fs1 := by
          refine ⟨hc, hs, hl, hcs, hsz32, by simp only [fs1, List.length_set]; exact hlen, ms', bs,
            hms'_ref, hbs, by rw [hms'_len]; exact hmsl, hbsl, ?_⟩
          intro i hi
          have hi' : i < fs.length := by simpa [fs1] using hi
          obtain ⟨mi, hmi, hmil, hfi⟩ := hslot i hi'
          by_cases hij : i = j.val
          · subst hij
            have hmeq : mi = m1 := by
              rw [hm] at hmi; exact (Option.some.inj hmi).symm
            subst hmeq
            refine ⟨mnew, ?_, hml, ?_⟩
            · show ms'.val[(q.start.val + j.val) % q.count.val]? = some mnew
              rw [hms'v, ← hatv, List.getElem?_set_self hatl]
            · simp only [fs1, List.getElem_set_self]
              show rr fs[j.val] = _
              simp only [rr]
              rw [rerouteFrame_of _ _ _ hon, hfj']
              simp only [frameAt, mnew, hv4a]
              rw [show (q1.start.val + j.val) % q1.count.val = at'.val from hatv.symm]
          · have hne : (q.start.val + i) % q.count.val ≠ at'.val := by
              rw [hatv]
              intro heq
              exact hij (ring_index_inj q.start.val q.count.val i j.val hs (by omega) (by omega) heq)
            refine ⟨mi, ?_, hmil, ?_⟩
            · show ms'.val[(q.start.val + i) % q.count.val]? = some mi
              rw [hms'v, List.getElem?_set_ne (Ne.symm hne)]
              exact hmi
            · simp only [fs1, List.getElem_set_ne (Ne.symm hij)]
              exact hfi
        obtain ⟨q', hloopPost⟩ :=
          ih q1 fs1 j1 (by simp only [q1]; omega) (by simp only [q1]; omega) hO1 (by simpa [q1] using hadd)
        have hq' := hloopPost.run; have hb' := hloopPost.bytes_eq; have hc' := hloopPost.count_eq
        have hsz' := hloopPost.size_eq; have hst' := hloopPost.start_eq
        have hln' := hloopPost.len_eq; have hO' := hloopPost.owes
        refine ⟨q',
            { run := ?_, bytes_eq := by rw [hb'], count_eq := by rw [hc'], size_eq := by rw [hsz'],
              start_eq := by rw [hst'], len_eq := by rw [hln'], owes := ?_ }⟩
        · have hupd' : Slice.update ms at' { len := m1.len, hop :=
              (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes gw)) } = ok ms' := hupd
          rw [icmp.Icmp.reroute4_loop]
          simp only [hjlt, ↓reduceIte, hat', bind_ok, hb, hbv, ↓reduceIte, hms, hm1, hmutM, hv4, lift,
            hj1]
          change Std.bind (Std.bind (Slice.update ms at' { len := m1.len, hop :=
              (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes gw)) })
              (fun s2 => ok (backM s2)))
            (fun t => icmp.Icmp.reroute4_loop mem { q with queue := t } src dst tos gw j1) = _
          rw [hupd', bind_ok, bind_ok]
          exact hq'
        · have := list_after_step fs rr j.val hjfs
          rw [← this]
          rw [hj1v'] at hO'
          exact hO'
    · exact hdone q fs j hj hjlt hO

/-- What `Icmp.reroute4` leaves: the ring `q'`, owing every frame on the path rerouted. -/
structure Reroute4Post
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (fs : List StackBoundary.Frame)
    (src dst : U32) (tos : U8) (gw : U32) (q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  run : icmp.Icmp.reroute4 mem q src dst tos gw = ok q'
  count_eq : q'.count = q.count
  size_eq : q'.size = q.size
  owes : Owes mem q' (fs.map
    (rerouteFrame ⟨false, natBytes 4 src.val, natBytes 4 dst.val, tos.val⟩ (natBytes 4 gw.val)))

/-- `Icmp::reroute4`: the ring owes the same frames in the same order, those on the path with the
gateway as next hop. -/
theorem reroute4_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (fs : List StackBoundary.Frame)
    (src dst : U32) (tos : U8) (gw : U32) (hO : Owes mem q fs)
    (hadd : q.count.val + q.count.val ≤ Usize.max) :
    ∃ q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb, Reroute4Post mem q fs src dst tos gw q' := by
  obtain ⟨q', hloopPost⟩ :=
    reroute4_loop_spec mem ml src dst tos gw q.len.val q fs 0#usize (by omega) (by simp) hO hadd
  have hq' := hloopPost.run; have hc := hloopPost.count_eq; have hsz := hloopPost.size_eq
  have hO' := hloopPost.owes
  refine ⟨q', { run := ?_, count_eq := hc, size_eq := hsz, owes := ?_ }⟩
  · unfold icmp.Icmp.reroute4
    rw [hq']
    simp only [bind_ok]
    rfl
  · simpa using hO'

end IpLayerReroute
