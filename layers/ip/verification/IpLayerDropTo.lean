import IpLayerReroute
import IpLayerSend
import AddressOctets

/-! # `Icmp::drop_to`: the owed messages to a next hop the link could not resolve are dropped

When the link reports that it could not resolve a next hop (RFC 4861 7.2.2: "If no Neighbor
Advertisement is received after MAX_MULTICAST_SOLICIT solicitations, address resolution has
failed"), the ICMP messages this host owes to that hop can never leave. `Icmp::drop_to hop` keeps
the others, in order, moving each kept message (its octets with it) forward over the places of the
dropped ones. `drop_to_spec` says that on `Owes`: the ring after it owes exactly the frames whose
next hop is not `hop`, in the same order. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerDropTo

/-- A frame the drop keeps: its next hop is not `hop`. -/
def Keep (hop : fictionet_core.addresses.Address) (f : StackBoundary.Frame) : Bool :=
  decide (f.nextHop ≠ addrOf hop)

theorem wire_inj {a b : List U8} (h : wire a = wire b) : a = b := by
  unfold wire at h
  refine (List.map_injective_iff.mpr ?_) h
  intro x y hxy
  have hb : x.bv = y.bv := by
    have := congrArg UInt8.toBitVec hxy
    simpa using this
  exact (UScalar.eq_equiv_bv_eq x y).mpr hb

/-- `same_hop` decides whether the two next hops are the same address. -/
theorem same_hop_spec (a b : fictionet_core.addresses.Address) :
    icmp.same_hop a b = ok (decide (addrOf a = addrOf b)) := by
  cases a with
  | V4 x =>
    cases b with
    | V4 y =>
      unfold icmp.same_hop
      simp only [lift, bind_ok, addrOf]
      congr 1
      refine decide_eq_decide.mpr ⟨?_, ?_⟩
      · intro h
        rw [AddressOctets.u32_from_be_bytes_inj x y h]
      · intro h
        have hv : x.val = y.val := wire_inj h
        have hxy : x = y := (Std.Array.eq_iff x y).mpr hv
        rw [hxy]
    | V6 y =>
      unfold icmp.same_hop
      simp only [addrOf]
      congr 1
      symm
      apply decide_eq_false
      intro h
      have := congrArg List.length h
      simp at this
  | V6 x =>
    cases b with
    | V4 y =>
      unfold icmp.same_hop
      simp only [addrOf]
      congr 1
      symm
      apply decide_eq_false
      intro h
      have := congrArg List.length h
      simp at this
    | V6 y =>
      unfold icmp.same_hop
      simp only [lift, bind_ok, addrOf]
      congr 1
      refine decide_eq_decide.mpr ⟨?_, ?_⟩
      · intro h
        rw [AddressOctets.u128_from_be_bytes_inj x y h]
      · intro h
        have hv : x.val = y.val := wire_inj h
        have hxy : x = y := (Std.Array.eq_iff x y).mpr hv
        rw [hxy]

/-- What the byte loop of `move_message` leaves after `j` octets: the target run's first `j`
octets are the source run's, every other octet as it was. -/
def Copied (bs s : Slice U8) (source target j : Nat) : Prop :=
  s.length = bs.length ∧
    ∀ p, s.val[p]? = if target ≤ p ∧ p < target + j then bs.val[p - target + source]? else bs.val[p]?

/-- The byte loop of `Icmp::move_message`, from octet `j` on. -/
theorem move_message_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (ml : MemLaws mem)
    (m : icmp.Message) (source target : Usize) (bs : Slice U8)
    (hsrc : source.val + m.len.val ≤ bs.length) (htgt : target.val + m.len.val ≤ bs.length)
    (hdisj : source.val + m.len.val ≤ target.val ∨ target.val + m.len.val ≤ source.val) :
    ∀ (n : Nat) (t : Mb) (s : Slice U8) (j : Usize), m.len.val - j.val ≤ n → j.val ≤ m.len.val →
      mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref t = ok s →
      Copied bs s source.val target.val j.val →
      ∃ t' s', icmp.Icmp.move_message_loop mem t m source target j = ok t' ∧
        mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref t' = ok s' ∧
        Copied bs s' source.val target.val m.len.val := by
  have hmax : bs.length ≤ Usize.max := bs.property
  intro n
  induction n with
  | zero =>
    intro t s j hn hj hs hc
    have hjl : j.val = m.len.val := by omega
    refine ⟨t, s, ?_, hs, by rw [← hjl]; exact hc⟩
    rw [icmp.Icmp.move_message_loop]
    have : ¬ j < m.len := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    simp [this]
  | succ n ih =>
    intro t s j hn hj hs hc
    by_cases hjlt : j < m.len
    · have hjl : j.val < m.len.val := (UScalar.lt_equiv _ _).mp hjlt
      obtain ⟨hsl, hsv⟩ := hc
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := source) (y := j)
        (by rw [UScalar.max_USize_eq]; omega))
      have hiv' : i.val = source.val + j.val := hiv
      have hil : i.val < s.length := by omega
      obtain ⟨b, hb, hbv⟩ := ok_of_spec (Slice.index_usize_spec s i (by simpa [Slice.length] using hil))
      obtain ⟨back, hmut, href⟩ := ml.mutB t s hs
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := target) (y := j)
        (by rw [UScalar.max_USize_eq]; omega))
      have hi1v' : i1.val = target.val + j.val := hi1v
      have hi1l : i1.val < s.length := by omega
      obtain ⟨s2, hs2, hs2v⟩ := ok_of_spec (Slice.update_spec s i1 b hi1l)
      have hs2val : s2.val = s.val.set i1.val b := by
        rw [hs2v]; simp [Slice.set, Slice.setAtNat]
      have hs2l : s2.length = s.length := by
        simp only [Slice.length]; rw [hs2val, List.length_set]
      obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec (UScalar.add_spec (x := j) (y := 1#usize)
        (by rw [UScalar.max_USize_eq]; show j.val + 1 ≤ Usize.max; omega))
      have hj1v' : j1.val = j.val + 1 := hj1v
      -- the octet read is the source's own: the source run is not written
      have hbsrc : s.val[i.val]? = some b := by
        rw [hbv, List.getElem?_eq_getElem (by simpa [Slice.length] using hil)]
      have hbsrc' : bs.val[source.val + j.val]? = some b := by
        have hout : ¬ (target.val ≤ source.val + j.val ∧ source.val + j.val < target.val + j.val) := by
          omega
        rw [← hbsrc, hsv, hiv', ite_eq_right hout]
      have hc2 : Copied bs s2 source.val target.val j1.val := by
        refine ⟨by rw [hs2l, hsl], ?_⟩
        intro p
        rw [hs2val, hj1v']
        by_cases hp : p = i1.val
        · subst hp
          rw [List.getElem?_set_self (by simpa [Slice.length] using hi1l)]
          have : target.val ≤ i1.val ∧ i1.val < target.val + (j.val + 1) := by omega
          rw [ite_eq_left this, hi1v']
          rw [show target.val + j.val - target.val + source.val = source.val + j.val by omega, hbsrc']
        · rw [List.getElem?_set_ne (Ne.symm hp), hsv]
          by_cases hin : target.val ≤ p ∧ p < target.val + j.val
          · have hin' : target.val ≤ p ∧ p < target.val + (j.val + 1) := by omega
            rw [ite_eq_left hin, ite_eq_left hin']
          · have hin' : ¬ (target.val ≤ p ∧ p < target.val + (j.val + 1)) := by omega
            rw [ite_eq_right hin, ite_eq_right hin']
      obtain ⟨t', s', hloop, hs', hc'⟩ :=
        ih (back s2) s2 j1 (by omega) (by omega) (href s2 hs2l) hc2
      refine ⟨t', s', ?_, hs', hc'⟩
      rw [icmp.Icmp.move_message_loop]
      simp only [hjlt, ↓reduceIte, hs, bind_ok, hi, hb, hmut, uncurry_apply_pair, hi1, hs2, hj1]
      exact hloop
    · have hjl : j.val = m.len.val := by
        have : ¬ j.val < m.len.val := fun h => hjlt ((UScalar.lt_equiv _ _).mpr h)
        omega
      refine ⟨t, s, ?_, hs, by rw [← hjl]; exact hc⟩
      rw [icmp.Icmp.move_message_loop]
      simp [hjlt]

/-- Places of size `size` below `count` do not overlap. -/
theorem places_apart (a b size : Nat) (hab : a ≠ b) :
    a * size + size ≤ b * size ∨ b * size + size ≤ a * size := by
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · left
    have := Nat.mul_le_mul_right size (show a + 1 ≤ b by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  · right
    have := Nat.mul_le_mul_right size (show b + 1 ≤ a by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this

/-- A place's run lies in the byte arena. -/
theorem place_fits (a size count len : Nat) (ha : a < count) (hl : count * size ≤ len) :
    a * size + size ≤ len := by
  have := Nat.mul_le_mul_right size (show a + 1 ≤ count by omega)
  rw [Nat.add_mul, Nat.one_mul] at this; omega

/-- The loop's state: the first `pre.length` places from `start` hold `pre`, the places from `i`
on hold `post`. -/
def Part {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (i : Nat) (pre post : List StackBoundary.Frame) : Prop :=
  0 < q.count.val ∧ q.start.val < q.count.val ∧ q.len.val ≤ q.count.val ∧
  q.count.val * q.size.val ≤ Usize.max ∧ q.size.val ≤ U32.max ∧
  pre.length ≤ i ∧ i + post.length = q.len.val ∧
  ∃ (ms : Slice icmp.Message) (bs : Slice U8),
    mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms ∧
    mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs ∧
    q.count.val ≤ ms.length ∧ q.count.val * q.size.val ≤ bs.length ∧
    (∀ (k : Nat) (hk : k < pre.length),
      ∃ m, ms.val[(q.start.val + k) % q.count.val]? = some m ∧
        m.len.val ≤ q.size.val ∧ pre[k] = frameAt m bs q.size.val ((q.start.val + k) % q.count.val)) ∧
    (∀ (k : Nat) (hk : k < post.length),
      ∃ m, ms.val[(q.start.val + (i + k)) % q.count.val]? = some m ∧
        m.len.val ≤ q.size.val ∧
        post[k] = frameAt m bs q.size.val ((q.start.val + (i + k)) % q.count.val))

/-- `Icmp::move_message from to`: place `to` holds the message of place `from`, its octets with it;
every other place is as it was. -/
theorem move_message_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (ms : Slice icmp.Message) (bs : Slice U8)
    (hms : mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref q.queue = ok ms)
    (hbs : mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref q.bytes = ok bs)
    (hmsl : q.count.val ≤ ms.length) (hbsl : q.count.val * q.size.val ≤ bs.length)
    (fr tgt : Usize) (hfr : fr.val < q.count.val) (htg : tgt.val < q.count.val) (hne : fr.val ≠ tgt.val)
    (m : icmp.Message) (hm : ms.val[fr.val]? = some m) (hml : m.len.val ≤ q.size.val) :
    ∃ (Q : Ms) (B : Mb), icmp.Icmp.move_message mem q fr tgt = ok { q with queue := Q, bytes := B } ∧
      ∃ (ms' : Slice icmp.Message) (bs' : Slice U8),
        mem.coreconvertAsRefSelf_MessagesSliceMessageInst.as_ref Q = ok ms' ∧
        mem.coreconvertAsRefSelf_MessageBytesSliceU8Inst.as_ref B = ok bs' ∧
        ms'.length = ms.length ∧ bs'.length = bs.length ∧
        ms'.val = ms.val.set tgt.val m ∧
        frameAt m bs' q.size.val tgt.val = frameAt m bs q.size.val fr.val ∧
        ∀ (p : Nat) (m' : icmp.Message), p < q.count.val → p ≠ tgt.val → m'.len.val ≤ q.size.val →
          frameAt m' bs' q.size.val p = frameAt m' bs q.size.val p := by
  have hfrl : fr.val < ms.length := by omega
  obtain ⟨m1, hm1, hm1v⟩ := ok_of_spec (Slice.index_usize_spec ms fr (by simpa [Slice.length] using hfrl))
  have hm1m : m1 = m := by
    have := List.getElem?_eq_getElem (show fr.val < ms.val.length by simpa [Slice.length] using hfrl)
    rw [this] at hm; rw [hm1v]; exact Option.some.inj hm
  subst hm1m
  obtain ⟨backM, hmutM, hrefM⟩ := ml.mutM q.queue ms hms
  have htol : tgt.val < ms.length := by omega
  obtain ⟨ms', hupd, hms'eq⟩ := ok_of_spec (Slice.update_spec ms tgt m1 htol)
  have hms'v : ms'.val = ms.val.set tgt.val m1 := by
    rw [hms'eq]; simp [Slice.set, Slice.setAtNat]
  have hms'l : ms'.length = ms.length := by
    simp only [Slice.length]; rw [hms'v, List.length_set]
  have hfrsz : fr.val * q.size.val + q.size.val ≤ bs.length := place_fits _ _ _ _ hfr hbsl
  have htosz : tgt.val * q.size.val + q.size.val ≤ bs.length := place_fits _ _ _ _ htg hbsl
  obtain ⟨source, hsource, hsourcev⟩ := ok_of_spec (UScalar.mul_spec (x := fr) (y := q.size)
    (by rw [UScalar.max_USize_eq]; have := bs.property; simp only [Slice.length] at hfrsz; omega))
  obtain ⟨target, htarget, htargetv⟩ := ok_of_spec (UScalar.mul_spec (x := tgt) (y := q.size)
    (by rw [UScalar.max_USize_eq]; have := bs.property; simp only [Slice.length] at htosz; omega))
  have hsv : source.val = fr.val * q.size.val := hsourcev
  have htv : target.val = tgt.val * q.size.val := htargetv
  have hapart := places_apart fr.val tgt.val q.size.val hne
  obtain ⟨t, s', hloop, hs', hc'⟩ :=
    move_message_loop_spec mem ml m1 source target bs (by omega) (by omega) (by omega)
      (m1.len.val - 0) q.bytes bs 0#usize (by simp) (by simp) hbs
      ⟨rfl, fun p => by simp⟩
  obtain ⟨hs'l, hs'v⟩ := hc'
  refine ⟨backM ms', t, ?_, ms', s', hrefM ms' hms'l, hs', hms'l, hs'l, hms'v, ?_, ?_⟩
  · unfold icmp.Icmp.move_message
    simp only [hms, bind_ok, hm1, hmutM, uncurry_apply_pair, hupd, hsource, htarget, hloop]
  · unfold frameAt
    congr 2
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_take, List.getElem?_drop]
    split_ifs with hk
    · rw [hs'v, ite_eq_left (by rw [htv]; omega)]
      congr 1
      rw [htv, hsv]; omega
    · rfl
  · intro p m' hp hpt hm'l
    have hpa := places_apart p tgt.val q.size.val hpt
    unfold frameAt
    congr 2
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_take, List.getElem?_drop]
    split_ifs with hk
    · rw [hs'v, ite_eq_right (by rw [htv]; omega)]
    · rfl


/-- The loop of `Icmp::drop_to`, from message `i` on, the `kept` messages before it kept. -/
theorem drop_to_loop_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (ml : MemLaws mem)
    (hop : fictionet_core.addresses.Address) :
    ∀ (n : Nat) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (pre post : List StackBoundary.Frame)
      (kept i : Usize), q.len.val - i.val ≤ n → kept.val = pre.length →
      Part mem q i.val pre post → q.count.val + q.count.val ≤ Usize.max →
      ∃ (qm : Ms) (qb : Mb) (k : Usize),
        icmp.Icmp.drop_to_loop mem q hop kept i = ok (qm, qb, q.count, q.size, q.start, k) ∧
        Owes mem { q with queue := qm, bytes := qb, len := k } (pre ++ post.filter (Keep hop)) := by
  intro n
  induction n with
  | zero =>
    intro q pre post kept i hn hk hP hadd
    obtain ⟨hc, hs, hl, hcs, hsz32, hpre, hpost, ms, bs, hms, hbs, hmsl, hbsl, hslpre, _⟩ := hP
    have hpost0 : post = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hpost0
    have hilt : ¬ i < q.len := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    refine ⟨q.queue, q.bytes, kept, ?_, ?_⟩
    · rw [icmp.Icmp.drop_to_loop]; simp [hilt]
    · simp only [List.filter_nil, List.append_nil]
      exact ⟨hc, hs, by show kept.val ≤ q.count.val; omega, hcs, hsz32, hk.symm, ms, bs, hms, hbs,
        hmsl, hbsl, hslpre⟩
  | succ n ih =>
    intro q pre post kept i hn hk hP hadd
    by_cases hilt : i < q.len
    · have hil : i.val < q.len.val := (UScalar.lt_equiv _ _).mp hilt
      obtain ⟨hc, hs, hl, hcs, hsz32, hpre, hpost, ms, bs, hms, hbs, hmsl, hbsl, hslpre, hslpost⟩ := hP
      cases post with
      | nil => simp at hpost; omega
      | cons f post' =>
        obtain ⟨fr, hfr, hfrv⟩ := place_spec mem q i hs (by omega) hadd
        obtain ⟨m, hm, hml, hf⟩ := hslpost 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at hm hf
        rw [← hfrv] at hm hf
        have hfrl : fr.val < ms.length := by
          have := (List.getElem?_eq_some_iff.mp hm).1; simpa [Slice.length] using this
        obtain ⟨m1, hm1, hm1v⟩ :=
          ok_of_spec (Slice.index_usize_spec ms fr (by simpa [Slice.length] using hfrl))
        have hm1m : m1 = m := by
          have := List.getElem?_eq_getElem (show fr.val < ms.val.length by simpa [Slice.length] using hfrl)
          rw [this] at hm; rw [hm1v]; exact Option.some.inj hm
        subst hm1m
        have hnh : f.nextHop = addrOf m1.hop := by rw [hf]; rfl
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize)
          (by rw [UScalar.max_USize_eq]; show i.val + 1 ≤ Usize.max; omega))
        have hi1v' : i1.val = i.val + 1 := hi1v
        have hfrc : fr.val < q.count.val := by rw [hfrv]; exact Nat.mod_lt _ hc
        -- the places of the messages still to come shift by one
        have hpost' : ∀ (k : Nat) (hk : k < post'.length),
            ∃ m, ms.val[(q.start.val + (i1.val + k)) % q.count.val]? = some m ∧
              m.len.val ≤ q.size.val ∧
              post'[k] = frameAt m bs q.size.val ((q.start.val + (i1.val + k)) % q.count.val) := by
          intro k hk'
          obtain ⟨m', hm', hm'l, hf'⟩ := hslpost (k + 1) (by simp; omega)
          rw [hi1v', show i.val + 1 + k = i.val + (k + 1) by omega]
          exact ⟨m', hm', hm'l, by simpa using hf'⟩
        by_cases hsame : addrOf m1.hop = addrOf hop
        · -- dropped
          have hP' : Part mem q i1.val pre post' :=
            ⟨hc, hs, hl, hcs, hsz32, by omega, by simp at hpost; omega, ms, bs, hms, hbs, hmsl, hbsl,
              hslpre, hpost'⟩
          obtain ⟨qm, qb, k, hloop, hO⟩ := ih q pre post' kept i1 (by omega) hk hP' hadd
          refine ⟨qm, qb, k, ?_, ?_⟩
          · rw [icmp.Icmp.drop_to_loop]
            simp only [hilt, ↓reduceIte, hfr, bind_ok, hms, hm1, same_hop_spec, hsame, decide_true,
              hi1]
            exact hloop
          · have hkf : Keep hop f = false := by simp [Keep, hnh, hsame]
            simpa [List.filter_cons, hkf] using hO
        · -- kept
          have hkf : Keep hop f = true := by simp [Keep, hnh, hsame]
          obtain ⟨k2, hk2, hk2v⟩ := ok_of_spec (UScalar.add_spec (x := kept) (y := 1#usize)
            (by rw [UScalar.max_USize_eq]; show kept.val + 1 ≤ Usize.max; omega))
          have hk2v' : k2.val = kept.val + 1 := hk2v
          have hfilter : pre ++ (f :: post').filter (Keep hop) = (pre ++ [f]) ++ post'.filter (Keep hop) := by
            simp [hkf]
          by_cases hki : kept = i
          · -- nothing to move: the message is already in its place
            have hkiv : kept.val = i.val := by rw [hki]
            have hP' : Part mem q i1.val (pre ++ [f]) post' := by
              refine ⟨hc, hs, hl, hcs, hsz32, by simp; omega, by simp at hpost; omega, ms, bs, hms, hbs,
                hmsl, hbsl, ?_, hpost'⟩
              intro k hk'
              by_cases hkp : k < pre.length
              · rw [List.getElem_append_left hkp]; exact hslpre k hkp
              · have hkeq : k = pre.length := by simp at hk'; omega
                subst hkeq
                rw [List.getElem_append_right (by omega)]
                simp only [Nat.sub_self, List.getElem_cons_zero]
                rw [← hk, hkiv, ← hfrv]
                exact ⟨m1, hm, hml, hf⟩
            obtain ⟨qm, qb, k, hloop, hO⟩ :=
              ih q (pre ++ [f]) post' k2 i1 (by omega) (by simp; omega) hP' hadd
            refine ⟨qm, qb, k, ?_, by rw [hfilter]; exact hO⟩
            have hk2i : k2 = i1 := by
              rw [hki, hi1, ok.injEq] at hk2
              exact hk2.symm
            rw [hk2i] at hloop
            rw [icmp.Icmp.drop_to_loop]
            simp only [hilt, ↓reduceIte, hfr, bind_ok, hms, hm1, same_hop_spec, hsame, decide_false,
              Bool.false_eq_true, hki, bne_self_eq_false, hi1, uncurry_apply_pair]
            exact hloop
          · -- move the message forward to place `kept`
            have hkne : kept.val ≠ i.val := fun h => hki (UScalar.eq_of_val_eq h)
            obtain ⟨tgt, htg, htov⟩ := place_spec mem q kept hs (by omega) hadd
            have htoc : tgt.val < q.count.val := by rw [htov]; exact Nat.mod_lt _ hc
            have hne : fr.val ≠ tgt.val := by
              rw [hfrv, htov]; intro h
              exact hkne (ring_index_inj q.start.val q.count.val kept.val i.val hs (by omega) (by omega) h.symm)
            obtain ⟨Q, B, hmove, ms', bs', hms', hbs', hms'l, hbs'l, hms'v, hfto, hother⟩ :=
              move_message_spec mem ml q ms bs hms hbs hmsl hbsl fr tgt hfrc htoc hne m1 hm hml
            have htol : tgt.val < ms.val.length := by simp only [Slice.length] at hmsl; omega
            have hP' : Part mem { q with queue := Q, bytes := B } i1.val (pre ++ [f]) post' := by
              refine ⟨hc, hs, hl, hcs, hsz32, by simp; omega,
                by simp at hpost; show i1.val + post'.length = q.len.val; omega, ms', bs', hms', hbs',
                by rw [hms'l]; exact hmsl, by rw [hbs'l]; exact hbsl, ?_, ?_⟩
              · intro k hk'
                dsimp only
                by_cases hkp : k < pre.length
                · rw [List.getElem_append_left hkp]
                  obtain ⟨mk, hmk, hmkl, hfk⟩ := hslpre k hkp
                  have hpk : (q.start.val + k) % q.count.val ≠ tgt.val := by
                    rw [htov]; intro h
                    exact (show k ≠ kept.val by omega)
                      (ring_index_inj q.start.val q.count.val k kept.val hs (by omega) (by omega) h)
                  refine ⟨mk, ?_, hmkl, ?_⟩
                  · rw [hms'v, List.getElem?_set_ne (Ne.symm hpk)]; exact hmk
                  · rw [hfk, hother _ mk (Nat.mod_lt _ hc) hpk hmkl]
                · have hkeq : k = pre.length := by simp at hk'; omega
                  subst hkeq
                  rw [List.getElem_append_right (by omega)]
                  simp only [Nat.sub_self, List.getElem_cons_zero]
                  rw [← hk, ← htov]
                  refine ⟨m1, ?_, hml, ?_⟩
                  · rw [hms'v, List.getElem?_set_self htol]
                  · rw [hfto, hf]
              · intro k hk'
                dsimp only
                obtain ⟨mk, hmk, hmkl, hfk⟩ := hpost' k hk'
                have hpk : (q.start.val + (i1.val + k)) % q.count.val ≠ tgt.val := by
                  rw [htov]; intro h
                  exact (show i1.val + k ≠ kept.val by omega)
                    (ring_index_inj q.start.val q.count.val (i1.val + k) kept.val hs
                      (by simp at hpost; omega) (by omega) h)
                refine ⟨mk, ?_, hmkl, ?_⟩
                · rw [hms'v, List.getElem?_set_ne (Ne.symm hpk)]; exact hmk
                · rw [hfk, hother _ mk (Nat.mod_lt _ hc) hpk hmkl]
            obtain ⟨qm, qb, k, hloop, hO⟩ :=
              ih { q with queue := Q, bytes := B } (pre ++ [f]) post' k2 i1
                (by show q.len.val - i1.val ≤ n; omega) (by simp; omega) hP' hadd
            refine ⟨qm, qb, k, ?_, by rw [hfilter]; exact hO⟩
            have hbne : (kept != i) = true := by simp [bne_iff_ne, hki]
            rw [icmp.Icmp.drop_to_loop]
            simp only [hilt, ↓reduceIte, hfr, bind_ok, hms, hm1, same_hop_spec, hsame, decide_false,
              Bool.false_eq_true, hbne, htg, hmove, hk2, hi1]
            exact hloop
    · have hil : ¬ i.val < q.len.val := fun h => hilt ((UScalar.lt_equiv _ _).mpr h)
      obtain ⟨hc, hs, hl, hcs, hsz32, hpre, hpost, ms, bs, hms, hbs, hmsl, hbsl, hslpre, _⟩ := hP
      have hpost0 : post = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hpost0
      refine ⟨q.queue, q.bytes, kept, ?_, ?_⟩
      · rw [icmp.Icmp.drop_to_loop]; simp [hilt]
      · simp only [List.filter_nil, List.append_nil]
        exact ⟨hc, hs, by show kept.val ≤ q.count.val; omega, hcs, hsz32, hk.symm, ms, bs, hms, hbs,
          hmsl, hbsl, hslpre⟩

/-- `Icmp::drop_to hop`: the ring owes the frames whose next hop is not `hop`, in the same order,
in the same places' arenas. -/
theorem drop_to_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb) (fs : List StackBoundary.Frame)
    (hop : fictionet_core.addresses.Address) (hO : Owes mem q fs)
    (hadd : q.count.val + q.count.val ≤ Usize.max) :
    ∃ q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb,
      icmp.Icmp.drop_to mem q hop = ok q' ∧
      q'.count = q.count ∧ q'.size = q.size ∧
      Owes mem q' (fs.filter (Keep hop)) := by
  obtain ⟨hc, hs, hl, hcs, hsz32, hlen, ms, bs, hms, hbs, hmsl, hbsl, hslot⟩ := hO
  have hP : Part mem q (0#usize).val [] fs :=
    ⟨hc, hs, hl, hcs, hsz32, by simp, by simp; omega, ms, bs, hms, hbs, hmsl, hbsl,
      fun k hk => by simp at hk, fun k hk => by simpa using hslot k hk⟩
  obtain ⟨qm, qb, k, hloop, hO'⟩ :=
    drop_to_loop_spec mem ml hop q.len.val q [] fs 0#usize 0#usize (by simp) (by simp) hP hadd
  refine ⟨{ q with queue := qm, bytes := qb, len := k }, ?_, rfl, rfl, by simpa using hO'⟩
  unfold icmp.Icmp.drop_to
  rw [hloop]
  simp only [bind_ok, uncurry_apply_pair]

open IpLayerSend in
/-- `Ip::unreachable hop`: the host owes what it owed, less the messages to `hop`; nothing else
changes. -/
theorem unreachable_spec {M A4 A6 R4 R6 Sl Re Ms Mb : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State) (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hop : fictionet_core.addresses.Address) :
    ∃ s', Ip.unreachable mem s hop = ok s' ∧ s'.host.now = s.host.now ∧
      IpInv mem c e4 e6 g4 g6 s' { q with owed := q.owed.filter (Keep hop) } := by
  obtain ⟨i, hi, hc, hsz, hO⟩ :=
    drop_to_spec mem hinv.memLaws s.host.icmp q.owed hop hinv.owed hinv.icmpCountHalf
  refine ⟨{ s with host := { s.host with icmp := i } }, ?_, rfl, ?_⟩
  · unfold Ip.unreachable; rw [hi, bind_ok]
  · exact
      { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk,
        pmax := hinv.pmax, addr4 := hinv.addr4, addr6 := hinv.addr6,
        groups4 := hinv.groups4, groups6 := hinv.groups6,
        last4 := hinv.last4, last4Redir := hinv.last4Redir,
        last6 := hinv.last6, reasm := hinv.reasm, reasmV4Ok := hinv.reasmV4Ok,
        owed := hO, icmpCountHalf := by rw [hc]; exact hinv.icmpCountHalf,
        icmpSize := by rw [hsz]; exact hinv.icmpSize,
        owedOk := fun f hf => hinv.owedOk f (List.mem_filter.mp hf).1,
        limit := hinv.limit, limit4 := hinv.limit4,
        limitNow := hinv.limitNow, paths := hinv.paths,
        sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, holdNone := hinv.holdNone,
        defaults := hinv.defaults,
        frozen := hinv.frozen_of rfl rfl rfl hc rfl, sound := hinv.sound, v4Live := hinv.v4Live,
        pmtu := hinv.pmtu }

end IpLayerDropTo
