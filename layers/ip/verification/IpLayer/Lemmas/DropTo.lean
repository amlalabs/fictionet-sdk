import IpLayer.Lemmas.Queue.Compact
import AddressOctets
import IpLayer.Lemmas.Redirect

/-! # `Icmp::drop_to`: the owed messages to a next hop the link could not resolve are dropped

This file: `Keep`, `wire_inj`, `same_hop_spec`, `Copied`, `move_message_loop_spec`, `places_apart`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReroute
open FictionetSpec.Ip FictionetSpec.Ip.Host
set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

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

/-- What the loop of `Icmp::drop_to` leaves: the ring with metadata `qm`, octets `qb` and
length `k` owes the kept prefix followed by the frames not to `hop`. -/
structure DropToLoopPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hop : fictionet_core.addresses.Address)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pre post : List StackBoundary.Frame)
    (kept i : Usize) (qm : Ms) (qb : Mb) (k : Usize) : Prop where
  run : icmp.Icmp.drop_to_loop mem q hop kept i = ok (qm, qb, q.count, q.size, q.start, k)
  owes : Owes mem { q with queue := qm, bytes := qb, len := k } (pre ++ post.filter (Keep hop))

/-- The loop of `Icmp::drop_to`, from message `i` on, the `kept` messages before it kept. -/
theorem drop_to_loop_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ml : MemLaws mem)
    (hop : fictionet_core.addresses.Address) :
    ∀ (n : Nat) (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (pre post : List StackBoundary.Frame)
      (kept i : Usize), q.len.val - i.val ≤ n → kept.val = pre.length →
      Part mem q i.val pre post → q.count.val + q.count.val ≤ Usize.max →
      ∃ (qm : Ms) (qb : Mb) (k : Usize), DropToLoopPost mem hop q pre post kept i qm qb k := by
  intro n
  induction n with
  | zero =>
    intro q pre post kept i hn hk hP hadd
    have hc := hP.count_pos; have hs := hP.start_lt; have hl := hP.len_le
    have hcs := hP.arena_bound; have hsz32 := hP.size_le_u32; have hpre := hP.pre_le
    have hpost := hP.cursor_end
    obtain ⟨ms, bs, harenas⟩ := hP.arenas
    have hms := harenas.messages_ref; have hbs := harenas.bytes_ref
    have hmsl := harenas.message_room; have hbsl := harenas.byte_room
    have hslpre := harenas.slots_pre
    have hpost0 : post = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hpost0
    have hilt : ¬ i < q.len := fun h => by have := (UScalar.lt_equiv _ _).mp h; omega
    refine ⟨q.queue, q.bytes, kept, { run := ?_, owes := ?_ }⟩
    · rw [icmp.Icmp.drop_to_loop]; simp [hilt]
    · simp only [List.filter_nil, List.append_nil]
      exact { count_pos := hc, start_lt := hs,
                              len_le := by show kept.val ≤ q.count.val; omega, arena_bound := hcs, size_le := hsz32,
                              frames_len := hk.symm,
                              slices := ⟨ms, bs, { queue_ref := hms, bytes_ref := hbs, message_room := hmsl, byte_room := hbsl, slots := hslpre }⟩ }
  | succ n ih =>
    intro q pre post kept i hn hk hP hadd
    by_cases hilt : i < q.len
    · have hil : i.val < q.len.val := (UScalar.lt_equiv _ _).mp hilt
      have hc := hP.count_pos; have hs := hP.start_lt; have hl := hP.len_le
      have hcs := hP.arena_bound; have hsz32 := hP.size_le_u32; have hpre := hP.pre_le
      have hpost := hP.cursor_end
      obtain ⟨ms, bs, harenas⟩ := hP.arenas
      have hms := harenas.messages_ref; have hbs := harenas.bytes_ref
      have hmsl := harenas.message_room; have hbsl := harenas.byte_room
      have hslpre := harenas.slots_pre; have hslpost := harenas.slots_post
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
            { count_pos := hc, start_lt := hs, len_le := hl, arena_bound := hcs,
              size_le_u32 := hsz32, pre_le := by omega, cursor_end := by simp at hpost; omega,
              arenas := ⟨ms, bs,
                { messages_ref := hms, bytes_ref := hbs, message_room := hmsl, byte_room := hbsl,
                  slots_pre := hslpre, slots_post := hpost' }⟩ }
          obtain ⟨qm, qb, k, hloopPost⟩ := ih q pre post' kept i1 (by omega) hk hP' hadd
          have hloop := hloopPost.run; have hO := hloopPost.owes
          refine ⟨qm, qb, k, { run := ?_, owes := ?_ }⟩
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
              refine { count_pos := hc, start_lt := hs, len_le := hl, arena_bound := hcs,
                       size_le_u32 := hsz32, pre_le := by simp; omega,
                       cursor_end := by simp at hpost; omega,
                       arenas := ⟨ms, bs,
                         { messages_ref := hms, bytes_ref := hbs, message_room := hmsl,
                           byte_room := hbsl, slots_pre := ?_, slots_post := hpost' }⟩ }
              intro k hk'
              by_cases hkp : k < pre.length
              · rw [List.getElem_append_left hkp]; exact hslpre k hkp
              · have hkeq : k = pre.length := by simp at hk'; omega
                subst hkeq
                rw [List.getElem_append_right (by omega)]
                simp only [Nat.sub_self, List.getElem_cons_zero]
                rw [← hk, hkiv, ← hfrv]
                exact ⟨m1, hm, hml, hf⟩
            obtain ⟨qm, qb, k, hloopPost⟩ :=
              ih q (pre ++ [f]) post' k2 i1 (by omega) (by simp; omega) hP' hadd
            have hloop := hloopPost.run; have hO := hloopPost.owes
            refine ⟨qm, qb, k, { run := ?_, owes := by rw [hfilter]; exact hO }⟩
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
              exact hkne (ring_index_inj q.start.val q.count.val kept.val i.val (by omega) (by omega) h.symm)
            obtain ⟨Q, B, hmovePost⟩ :=
              move_message_spec mem ml q ms bs hms hbs hmsl hbsl fr tgt hfrc htoc hne m1 hm hml
            have hmove := hmovePost.run
            obtain ⟨ms', bs', hmoved⟩ := hmovePost.arenas
            have hms' := hmoved.messages_ref; have hbs' := hmoved.bytes_ref
            have hms'l := hmoved.message_length; have hbs'l := hmoved.byte_length
            have hms'v := hmoved.messages_eq; have hfto := hmoved.frame_moved
            have hother := hmoved.frames_kept
            have htol : tgt.val < ms.val.length := by simp only [Slice.length] at hmsl; omega
            have hP' : Part mem { q with queue := Q, bytes := B } i1.val (pre ++ [f]) post' := by
              refine { count_pos := hc, start_lt := hs, len_le := hl, arena_bound := hcs,
                       size_le_u32 := hsz32, pre_le := by simp; omega,
                       cursor_end := by simp at hpost; show i1.val + post'.length = q.len.val; omega,
                       arenas := ⟨ms', bs',
                         { messages_ref := hms', bytes_ref := hbs',
                           message_room := by rw [hms'l]; exact hmsl,
                           byte_room := by rw [hbs'l]; exact hbsl, slots_pre := ?_,
                           slots_post := ?_ }⟩ }
              · intro k hk'
                dsimp only
                by_cases hkp : k < pre.length
                · rw [List.getElem_append_left hkp]
                  obtain ⟨mk, hmk, hmkl, hfk⟩ := hslpre k hkp
                  have hpk : (q.start.val + k) % q.count.val ≠ tgt.val := by
                    rw [htov]; intro h
                    exact (show k ≠ kept.val by omega)
                      (ring_index_inj q.start.val q.count.val k kept.val (by omega) (by omega) h)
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
                    (ring_index_inj q.start.val q.count.val (i1.val + k) kept.val
                      (by simp at hpost; omega) (by omega) h)
                refine ⟨mk, ?_, hmkl, ?_⟩
                · rw [hms'v, List.getElem?_set_ne (Ne.symm hpk)]; exact hmk
                · rw [hfk, hother _ mk (Nat.mod_lt _ hc) hpk hmkl]
            obtain ⟨qm, qb, k, hloopPost⟩ :=
              ih { q with queue := Q, bytes := B } (pre ++ [f]) post' k2 i1
                (by show q.len.val - i1.val ≤ n; omega) (by simp; omega) hP' hadd
            have hloop := hloopPost.run
            refine ⟨qm, qb, k, { run := ?_, owes := by rw [hfilter]; exact hloopPost.owes }⟩
            have hbne : (kept != i) = true := by simp [bne_iff_ne, hki]
            rw [icmp.Icmp.drop_to_loop]
            simp only [hilt, ↓reduceIte, hfr, bind_ok, hms, hm1, same_hop_spec, hsame, decide_false,
              Bool.false_eq_true, hbne, htg, hmove, hk2, hi1]
            exact hloop
    · have hil : ¬ i.val < q.len.val := fun h => hilt ((UScalar.lt_equiv _ _).mpr h)
      have hc := hP.count_pos; have hs := hP.start_lt; have hl := hP.len_le
      have hcs := hP.arena_bound; have hsz32 := hP.size_le_u32; have hpre := hP.pre_le
      have hpost := hP.cursor_end
      obtain ⟨ms, bs, harenas⟩ := hP.arenas
      have hms := harenas.messages_ref; have hbs := harenas.bytes_ref
      have hmsl := harenas.message_room; have hbsl := harenas.byte_room
      have hslpre := harenas.slots_pre
      have hpost0 : post = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hpost0
      refine ⟨q.queue, q.bytes, kept, { run := ?_, owes := ?_ }⟩
      · rw [icmp.Icmp.drop_to_loop]; simp [hilt]
      · simp only [List.filter_nil, List.append_nil]
        exact { count_pos := hc, start_lt := hs,
                                len_le := by show kept.val ≤ q.count.val; omega, arena_bound := hcs, size_le := hsz32,
                                frames_len := hk.symm,
                                slices := ⟨ms, bs, { queue_ref := hms, bytes_ref := hbs, message_room := hmsl, byte_room := hbsl, slots := hslpre }⟩ }

/-- What `Icmp::drop_to hop` leaves: the ring `q'` with the same `count` and `size` owes the
frames whose next hop is not `hop`. -/
structure DropToPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (hop : fictionet_core.addresses.Address) (q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  run : icmp.Icmp.drop_to mem q hop = ok q'
  count_eq : q'.count = q.count
  size_eq : q'.size = q.size
  owes : Owes mem q' (fs.filter (Keep hop))

/-- `Icmp::drop_to hop`: the ring owes the frames whose next hop is not `hop`, in the same order,
in the same places' arenas. -/
theorem drop_to_spec
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ml : MemLaws mem)
    (q : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (fs : List StackBoundary.Frame)
    (hop : fictionet_core.addresses.Address) (hO : Owes mem q fs)
    (hadd : q.count.val + q.count.val ≤ Usize.max) :
    ∃ q' : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6, DropToPost mem q fs hop q' := by
  have hlen := hO.frames_len
  obtain ⟨ms, bs, arenas⟩ := hO.slices
  have hP : Part mem q (0#usize).val [] fs :=
    { count_pos := hO.count_pos, start_lt := hO.start_lt, len_le := hO.len_le,
      arena_bound := hO.arena_bound, size_le_u32 := hO.size_le,
      pre_le := by simp, cursor_end := by simp; omega,
      arenas := ⟨ms, bs,
        { messages_ref := arenas.queue_ref, bytes_ref := arenas.bytes_ref,
          message_room := arenas.message_room, byte_room := arenas.byte_room,
          slots_pre := fun k hk => by simp at hk,
          slots_post := fun k hk => by simpa using arenas.slots k hk }⟩ }
  obtain ⟨qm, qb, k, hloopPost⟩ :=
    drop_to_loop_spec mem ml hop q.len.val q [] fs 0#usize 0#usize (by simp) (by simp) hP hadd
  have hloop := hloopPost.run; have hO' := hloopPost.owes
  refine ⟨{ q with queue := qm, bytes := qb, len := k },
      { run := ?_, count_eq := rfl, size_eq := rfl, owes := by simpa using hO' }⟩
  unfold icmp.Icmp.drop_to
  rw [hloop]
  simp only [bind_ok, uncurry_apply_pair]

end IpLayerDropTo
